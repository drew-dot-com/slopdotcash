# Card gate

Operator decision, 23 December 2026: a maintainer of a public repository
that has no Slop project may ask new contributors to save a card before a
maintainer reviews their work. A merged pull request costs nothing. One a
maintainer rejects costs $2, after a three-day notice. The
[submission fee gate](./submissionFeeGate.md) stays the gate of a registered
project and is unchanged by this one, and a direct installation is enough: no
[Marketplace](./marketplace.md) plan is needed.

Slopbot owns GitHub: it asks, labels, closes, and records who rejected what in
`card_repositories`, `card_trusted`, `card_asks` and `card_rejections`. The
card service is a separate Worker that alone holds the payment key and writes
`card_holders` and `card_charges`. They meet only in those tables. Slopbot
never charges, and the card service charges only a rejection confirmed under an
hour ago whose ask carries a comment.

`CARD_MODE` is `off`, `record`, `test` or `live`, and any other value is off.
When it is off Slopbot reads and writes none of these tables and queues no
card job. In record mode it notes what it would ask and what it would confirm,
and writes nothing to GitHub. An ask belongs to the mode that made it: a
recorded ask has no close time and no comment, and only record mode acts on
it; only test and live act on an ask that was really made.

## Story: Ask a new contributor to save a card, and record what a maintainer decided

> As a maintainer who does not want to deal with strangers' junk, I want
> Slopbot to ask a new contributor to save a card before I look, to close the
> pull request after a day without one, and to charge only for work I reject,
> after a notice I can waive.

### The gate runs only on an enabled public repository with no Slop project

Turning the gate on needs write access to the repository. The repository must
be public, covered by an active installation, owned by an unrestricted
account, and neither registered as a Slop project under its permanent ID or
path nor enrolled for the gate-only deposit. Each job reads these again, so a
repository that turns the gate off, removes Slopbot, goes private or registers
a project stops being asked and nothing more is confirmed there. Turning the
gate off ends every notice that has not been charged.

```quint
type CardMode = CardOff | CardRecord | CardTest | CardLive
type Fact = FactYes | FactNo | FactUnknown
type CardRepository = { registered: bool, depositGate: bool, installed: bool, publicRepo: bool,
  ownerRestricted: bool }
type EnableOutcome = Enabled | NoWriteAccess | AccessUnread | HasProject | NotEligible
pure def cardEligible(repo: CardRepository): bool =
  not(repo.registered) and not(repo.depositGate) and repo.installed and repo.publicRepo and not(repo.ownerRestricted)
pure def cardAuthorized(mode: CardMode, turnedOn: bool, repo: CardRepository): bool =
  mode != CardOff and turnedOn and cardEligible(repo)
pure def enableOutcome(access: Fact, repo: CardRepository): EnableOutcome =
  if (access == FactUnknown) AccessUnread
  else if (access == FactNo) NoWriteAccess
  else if (repo.registered or repo.depositGate) HasProject
  else if (not(cardEligible(repo))) NotEligible
  else Enabled
pure def lawOffAuthorizesNothing(turnedOn: bool, repo: CardRepository): bool = not(cardAuthorized(CardOff, turnedOn, repo))
pure def lawEnablingNeedsWriteAccess(access: Fact, repo: CardRepository): bool =
  enableOutcome(access, repo) == Enabled implies (access == FactYes and cardEligible(repo))
pure def lawAProjectNeverUsesCards(mode: CardMode, turnedOn: bool, repo: CardRepository): bool =
  repo.registered implies not(cardAuthorized(mode, turnedOn, repo))
pure def lawAPrivateRepositoryNeverUsesCards(mode: CardMode, turnedOn: bool, repo: CardRepository): bool =
  not(repo.publicRepo) implies not(cardAuthorized(mode, turnedOn, repo))
```

### Only a new contributor's new pull request is asked, and at most five undecided ones a person

Never asked: bots, people with write access, organization members, people on
the repository's trusted list, and anyone with a merged pull request there.
When GitHub cannot say, nobody is asked. A draft is asked once it is ready.
Only a pull request opened after the gate was turned on is asked.

The ask is one comment and the label `slopbot:card-needed`. A contributor whose
card is already saved gets the comment and `slopbot:card-saved` at once. An ask
is claimed by its row before anything is written, and a failed write removes
the claim, so the retry finds the comment by its marker and the App's own
account and never posts two. A person's undecided pull requests are the ones
asked or carded in the last 30 days, over every repository. A sixth is closed
with a comment, and reopened once one of the others is decided and a card is
saved.

```quint
type Standing = Newcomer | Excused | StandingUnknown
type AuthorFacts = { bot: bool, trusted: bool, insider: Fact, mergedBefore: Fact }
type AskState = NoAsk | Asked | Carded | ClosedForCard | Settled
type AskView = { state: AskState, made: bool, askedAt: int, closeAt: int }
type AskFacts = { mode: CardMode, authorized: bool, enabledSince: int, openedAt: int, draft: bool,
  standing: Standing, holder: bool, undecided: int, waived: bool, reopenedByAuthor: bool, now: int }
type OpenStep = LeaveOpen | RecordAsk | AskForCard | NoteSavedCard | RefuseOverLimit | MarkCarded | TakeAskBack
  | CloseWithoutCard | AskAgain
pure val daySeconds = 86400
pure val cardCloseSeconds = 86400
pure val noticeSeconds = 259200
pure val undecidedSeconds = 2592000
pure val recheckSeconds = 3600
pure val claimSeconds = 600
pure val undecidedLimit = 5
pure val rejectionCents = 200
pure def standingOf(author: AuthorFacts): Standing =
  if (author.bot or author.trusted or author.insider == FactYes or author.mergedBefore == FactYes) Excused
  else if (author.insider == FactUnknown or author.mergedBefore == FactUnknown) StandingUnknown
  else Newcomer
pure def belongsTo(mode: CardMode, ask: AskView): bool =
  mode != CardOff and ask.made == (mode != CardRecord)
pure def stillUndecided(ask: AskView, now: int): bool = now < ask.askedAt + undecidedSeconds
pure def asksFor(facts: AskFacts): bool =
  facts.mode != CardOff and facts.authorized and not(facts.draft) and not(facts.waived) and facts.standing == Newcomer
    and facts.enabledSince > 0 and facts.openedAt > facts.enabledSince
pure def firstStep(facts: AskFacts): OpenStep =
  if (not(asksFor(facts))) LeaveOpen
  else if (facts.undecided >= undecidedLimit) (if (facts.mode == CardRecord) LeaveOpen else RefuseOverLimit)
  else if (facts.mode == CardRecord) RecordAsk
  else if (facts.holder) NoteSavedCard
  else AskForCard
pure def resumeStep(ask: AskView, facts: AskFacts): OpenStep =
  if (not(asksFor(facts)) or not(stillUndecided(ask, facts.now)) or facts.undecided >= undecidedLimit) LeaveOpen
  else if (facts.mode == CardRecord or facts.holder) MarkCarded
  else if (facts.reopenedByAuthor) AskAgain
  else LeaveOpen
```

### An ask without a card closes the pull request once, a day later, and a saved card lifts it

The comment gives 24 hours. After that Slopbot closes the pull request, once: it
moves the row to closed before it asks GitHub to close, and a maintainer's
reopen is never undone. Saving a card at any time in the 30 days changes the
label, and reopens the pull request when Slopbot was the one that closed it. A
maintainer's own close stands. A pull request its author closed and reopened
without a card keeps its first close time. An ask that stops applying, because
the author became trusted or a member, a maintainer waived it or the gate was
turned off, is taken back, and one closed for want of a card is reopened when
its author was excused or a maintainer waived it.

```quint
pure def openStep(ask: AskView, facts: AskFacts): OpenStep =
  if (facts.mode == CardOff) LeaveOpen
  else if (ask.state == NoAsk) firstStep(facts)
  else if (not(belongsTo(facts.mode, ask)) or ask.state == Carded) LeaveOpen
  else if (ask.state == Settled) resumeStep(ask, facts)
  else if (not(facts.authorized) or facts.standing == Excused or facts.waived) TakeAskBack
  else if (facts.holder and facts.undecided < undecidedLimit and stillUndecided(ask, facts.now)) MarkCarded
  else if (ask.state == Asked and facts.now >= ask.closeAt) CloseWithoutCard
  else LeaveOpen
pure def lawOnlyANewcomerIsAsked(ask: AskView, facts: AskFacts): bool =
  Set(RecordAsk, AskForCard, NoteSavedCard, RefuseOverLimit, AskAgain).contains(openStep(ask, facts)) implies
    (facts.authorized and facts.standing == Newcomer and not(facts.draft) and not(facts.waived) and facts.openedAt > facts.enabledSince)
pure def lawOffChangesNothing(ask: AskView, facts: AskFacts): bool = facts.mode == CardOff implies openStep(ask, facts) == LeaveOpen
pure def lawRecordWritesNothingToGithub(ask: AskView, facts: AskFacts): bool =
  (facts.mode == CardRecord and not(ask.made)) implies Set(LeaveOpen, RecordAsk, MarkCarded, TakeAskBack, CloseWithoutCard).contains(openStep(ask, facts))
pure def lawTheSixthIsRefused(ask: AskView, facts: AskFacts): bool =
  facts.undecided >= undecidedLimit implies
    not(Set(RecordAsk, AskForCard, NoteSavedCard, MarkCarded, AskAgain).contains(openStep(ask, facts)))
pure def lawClosesOnlyAStandingAskAfterADay(ask: AskView, facts: AskFacts): bool =
  openStep(ask, facts) == CloseWithoutCard implies (ask.state == Asked and facts.now >= ask.closeAt and not(facts.waived))
pure def lawAReopenAfterTheCloseStands(ask: AskView, facts: AskFacts): bool =
  ask.state == ClosedForCard implies openStep(ask, facts) != CloseWithoutCard
pure def lawUnknownStandingIsNotAsked(author: AuthorFacts): bool =
  standingOf(author) == Newcomer implies
    (author.insider == FactNo and author.mergedBefore == FactNo and not(author.bot) and not(author.trusted))
```

### A close counts as a rejection only when someone with write access closed carded work that did not land

The closer is the account GitHub names, by permanent ID. Slopbot itself, any
other bot, the author, and an account without write access reject nothing. A
close more than 30 days after the ask is too late to charge and is recorded as
expired. Work that reached the repository another way is recorded as landed:
its last commit is already in the base branch, a commit closed the pull
request, or the base branch holds a commit by the same author with the same
first line as one of its commits. A rewritten version cannot be seen, so the
notice asks the maintainer to waive it.

When GitHub cannot name the closer, their access or whether the work landed,
the rejection is kept pending with no closer and read again every hour. Slopbot
closes nothing whose card is saved, so a carded pull request closed by Slopbot
is an interrupted reopen, and is reopened. The
notice is one comment naming the day of the charge, at least three days after
the comment. A pull request nobody saved a card for owes nothing.

```quint
type Closer = CloserUnknown | CloserSlopbot | CloserBot | CloserAuthor | CloserMaintainer | CloserOther
type CloserFacts = { id: int, appId: int, authorId: int, bot: bool, access: Fact }
type CloseFacts = { merged: bool, closer: Closer, landed: Fact, closedAt: int }
type ClosedStep = LeaveClosed | ReopenCarded | ReopenFree | SettleOnly | RecordLate | RecordLanded | HoldUnidentified | GiveNotice
pure def closerOf(who: CloserFacts): Closer =
  if (who.id <= 0) CloserUnknown
  else if (who.id == who.appId) CloserSlopbot
  else if (who.id == who.authorId) CloserAuthor
  else if (who.bot) CloserBot
  else if (who.access == FactYes) CloserMaintainer
  else if (who.access == FactNo) CloserOther
  else CloserUnknown
pure def rejects(closer: Closer): bool = closer == CloserMaintainer
pure def closedStep(ask: AskView, closed: CloseFacts, facts: AskFacts): ClosedStep =
  if (not(belongsTo(facts.mode, ask)) or ask.state == NoAsk or ask.state == Settled) LeaveClosed
  else if (closed.merged) SettleOnly
  else if (ask.state == ClosedForCard)
    (if (closed.closer == CloserSlopbot)
      (if (not(facts.authorized)) LeaveClosed
       else if (facts.waived or facts.standing == Excused) ReopenFree
       else if (facts.holder and facts.undecided < undecidedLimit and stillUndecided(ask, facts.now)) ReopenCarded
       else LeaveClosed)
     else if (closed.closer == CloserUnknown) LeaveClosed
     else SettleOnly)
  else if (ask.state == Asked) (if (closed.closer == CloserUnknown) LeaveClosed else SettleOnly)
  else if (not(facts.authorized) or facts.waived) SettleOnly
  else if (closed.closer == CloserSlopbot and facts.mode != CardRecord) ReopenCarded
  else if (closed.closer != CloserUnknown and not(rejects(closed.closer))) SettleOnly
  else if (closed.closedAt >= ask.askedAt + undecidedSeconds) RecordLate
  else if (closed.landed == FactYes) RecordLanded
  else if (closed.closer == CloserUnknown or closed.landed == FactUnknown) HoldUnidentified
  else GiveNotice
pure def lawOnlyAMaintainersCloseGivesNotice(ask: AskView, closed: CloseFacts, facts: AskFacts): bool =
  closedStep(ask, closed, facts) == GiveNotice implies
    (closed.closer == CloserMaintainer and not(closed.merged) and closed.landed == FactNo and facts.authorized and not(facts.waived)
      and ask.state == Carded and closed.closedAt < ask.askedAt + undecidedSeconds)
pure def lawNoCardOwesNothing(ask: AskView, closed: CloseFacts, facts: AskFacts): bool =
  ask.state != Carded implies
    not(Set(GiveNotice, HoldUnidentified, RecordLate, RecordLanded).contains(closedStep(ask, closed, facts)))
pure def lawAMaintainersCloseIsNotReopened(ask: AskView, closed: CloseFacts, facts: AskFacts): bool =
  closedStep(ask, closed, facts) == ReopenCarded implies (closed.closer == CloserSlopbot and facts.authorized and not(facts.waived))
pure def lawMissingAccessIsNotAMaintainer(who: CloserFacts): bool = who.access != FactYes implies closerOf(who) != CloserMaintainer
```

### A rejection is confirmed from a fresh read after its notice, and every doubt ends or delays it

Once the notice ends Slopbot reads GitHub again and confirms only when the pull
request is still closed at the same time, unmerged and not landed, its author's
account is the same, the closer still has write access and the repository still
uses the gate. The confirmation is refreshed every hour until the card service
has recorded a charge. A missing answer waits for the next hour. Thirty days
after the close an unanswered rejection ends unclear, and one that was
confirmed but never charged ends expired. A pull request that was reopened ends
the notice, and closing it again starts a new one. A repository that lost
Slopbot or turned the gate off, and an author whose account is gone, end
unclear. Reads use the permanent repository ID, so a rename changes nothing. A
later merge marks it landed, even after a charge.

```quint
type Rejection = { noticed: bool, closedAt: int, noticeEnds: int, confirmed: bool }
type RecheckFacts = { readable: bool, authorized: bool, sameAuthor: bool, open: bool, merged: bool, closer: Closer,
  landed: Fact, closedAt: int, now: int }
type RecheckStep = LookAgain | RestartNotice | EndReopened | EndLanded | EndUnclear | EndExpired | ConfirmRejection
pure def recheckStep(rejection: Rejection, seen: RecheckFacts): RecheckStep =
  val over = seen.now >= rejection.closedAt + undecidedSeconds
  if (not(seen.readable)) (if (over) EndUnclear else LookAgain)
  else if (seen.merged) EndLanded
  else if (not(seen.authorized) or not(seen.sameAuthor)) EndUnclear
  else if (seen.open) EndReopened
  else if (seen.closer != CloserUnknown and not(rejects(seen.closer))) EndUnclear
  else if (seen.landed == FactYes) EndLanded
  else if (over) (if (rejection.confirmed) EndExpired else EndUnclear)
  else if (seen.closer == CloserUnknown or seen.landed == FactUnknown) LookAgain
  else if (not(rejection.noticed) or seen.closedAt != rejection.closedAt) RestartNotice
  else if (seen.now < rejection.noticeEnds) LookAgain
  else ConfirmRejection
pure def noticeEnd(now: int): int = now + noticeSeconds
pure def lawConfirmsOnlyACertainRejection(rejection: Rejection, seen: RecheckFacts): bool =
  recheckStep(rejection, seen) == ConfirmRejection implies
    (seen.readable and seen.authorized and seen.sameAuthor and not(seen.open) and not(seen.merged) and seen.closer == CloserMaintainer
      and seen.landed == FactNo and rejection.noticed and seen.closedAt == rejection.closedAt and seen.now >= rejection.noticeEnds
      and seen.now < rejection.closedAt + undecidedSeconds)
pure def lawAMissingAnswerNeverConfirms(rejection: Rejection, seen: RecheckFacts): bool =
  (not(seen.readable) or seen.closer == CloserUnknown or seen.landed == FactUnknown) implies recheckStep(rejection, seen) != ConfirmRejection
pure def lawAReopenedPullIsNeverConfirmed(rejection: Rejection, seen: RecheckFacts): bool =
  seen.open implies recheckStep(rejection, seen) != ConfirmRejection
```

### Waive and trust work only for someone with write access

`/slopbot waive` on a pull request ends its charge for good, whether it is
still open, in its notice or already charged, and takes back an ask that
stands. The card service refunds a waived charge. `/slopbot trust @login` adds
that account, by permanent ID, to this repository's trusted list and takes back
its standing asks here. The sender is the signed webhook's sender, checked
against GitHub's own answer about their permission. Anyone else's command does
nothing, and an unanswered permission read is tried again.

```quint
type CommandStep = RunCommand | IgnoreCommand | RetryCommand
type RejectionMark = Pending | Confirmed | Waived | Reopened | Landed | Unclear | Expired
pure def commandStep(authorized: bool, access: Fact): CommandStep =
  if (not(authorized) or access == FactNo) IgnoreCommand
  else if (access == FactUnknown) RetryCommand
  else RunCommand
pure def mayNotice(mark: RejectionMark): bool = mark == Pending or mark == Reopened or mark == Confirmed
pure def mayConfirm(mark: RejectionMark): bool = mark == Pending or mark == Confirmed
pure def lawOnlyAMaintainerCommands(authorized: bool, access: Fact): bool =
  commandStep(authorized, access) == RunCommand implies (authorized and access == FactYes)
pure def lawAWaivedRejectionStays(mark: RejectionMark): bool =
  mark == Waived implies (not(mayNotice(mark)) and not(mayConfirm(mark)))
```

### Samples cover each mode, ask and answer

```quint
pure val repoBase: CardRepository = { registered: false, depositGate: false, installed: true, publicRepo: true,
  ownerRestricted: false }
pure val repoValues = Set(repoBase, { ...repoBase, registered: true }, { ...repoBase, depositGate: true },
  { ...repoBase, installed: false }, { ...repoBase, publicRepo: false }, { ...repoBase, ownerRestricted: true })
pure val authorBase: AuthorFacts = { bot: false, trusted: false, insider: FactNo, mergedBefore: FactNo }
pure val authorValues = Set(authorBase, { ...authorBase, bot: true }, { ...authorBase, trusted: true },
  { ...authorBase, insider: FactYes }, { ...authorBase, insider: FactUnknown }, { ...authorBase, mergedBefore: FactYes },
  { ...authorBase, mergedBefore: FactUnknown })
pure val askBase: AskView = { state: Asked, made: true, askedAt: 1000000, closeAt: 1086400 }
pure val askValues = Set(askBase, { ...askBase, state: NoAsk, made: false, askedAt: 0, closeAt: 0 }, { ...askBase, state: Carded },
  { ...askBase, state: ClosedForCard }, { ...askBase, state: Settled },
  { ...askBase, state: Carded, made: false, closeAt: 0 }, { ...askBase, state: Settled, made: false, closeAt: 0 })
pure val askFactsBase: AskFacts = { mode: CardLive, authorized: true, enabledSince: 1000, openedAt: 999000, draft: false,
  standing: Newcomer, holder: false, undecided: 0, waived: false, reopenedByAuthor: false, now: 1000600 }
pure val factsValues = Set(askFactsBase, { ...askFactsBase, mode: CardOff }, { ...askFactsBase, mode: CardRecord },
  { ...askFactsBase, mode: CardTest, holder: true }, { ...askFactsBase, authorized: false }, { ...askFactsBase, draft: true },
  { ...askFactsBase, standing: Excused }, { ...askFactsBase, standing: StandingUnknown }, { ...askFactsBase, holder: true },
  { ...askFactsBase, holder: true, undecided: 4 }, { ...askFactsBase, holder: true, undecided: 5 }, { ...askFactsBase, undecided: 5 },
  { ...askFactsBase, waived: true }, { ...askFactsBase, now: 1086400 }, { ...askFactsBase, reopenedByAuthor: true },
  { ...askFactsBase, openedAt: 1000 }, { ...askFactsBase, holder: true, now: 3592000 })
pure val closerFactsBase: CloserFacts = { id: 7, appId: 1, authorId: 2, bot: false, access: FactYes }
pure val closeBase: CloseFacts = { merged: false, closer: CloserMaintainer, landed: FactNo, closedAt: 1200000 }
pure val whoValues = Set(closerFactsBase, { ...closerFactsBase, id: 0 }, { ...closerFactsBase, id: 1 }, { ...closerFactsBase, id: 2 },
  { ...closerFactsBase, bot: true }, { ...closerFactsBase, access: FactNo }, { ...closerFactsBase, access: FactUnknown })
pure val closedValues = Set(closeBase, { ...closeBase, merged: true }, { ...closeBase, closer: CloserUnknown },
  { ...closeBase, closer: CloserSlopbot }, { ...closeBase, closer: CloserBot }, { ...closeBase, closer: CloserAuthor },
  { ...closeBase, closer: CloserOther }, { ...closeBase, landed: FactYes }, { ...closeBase, landed: FactUnknown },
  { ...closeBase, closedAt: 3592000 })
pure val recheckBase: RecheckFacts = { readable: true, authorized: true, sameAuthor: true, open: false, merged: false,
  closer: CloserMaintainer, landed: FactNo, closedAt: 1200000, now: 1459200 }
pure val seenValues = Set(recheckBase, { ...recheckBase, readable: false }, { ...recheckBase, authorized: false },
  { ...recheckBase, sameAuthor: false }, { ...recheckBase, open: true }, { ...recheckBase, merged: true },
  { ...recheckBase, closer: CloserUnknown }, { ...recheckBase, closer: CloserBot }, { ...recheckBase, landed: FactYes },
  { ...recheckBase, landed: FactUnknown }, { ...recheckBase, closedAt: 1300000 }, { ...recheckBase, now: 1459199 },
  { ...recheckBase, now: 3792000 }, { ...recheckBase, readable: false, now: 3792000 })
pure val rejectionValues = Set({ noticed: true, closedAt: 1200000, noticeEnds: 1459200, confirmed: false },
  { noticed: false, closedAt: 1200000, noticeEnds: 1203600, confirmed: false },
  { noticed: true, closedAt: 1200000, noticeEnds: 1459200, confirmed: true })
```
