# Card service

Operator decision, 23 December 2026: one Worker, `slop-cards`, talks to Stripe
for the [card gate](../slopbot/cardGate.md). It has no public address. The site
reaches it through a service binding, and it reads Slopbot's asks and
rejections from the shared database. It owns `card_holders`, `card_charges`,
`card_consents`, `card_refunds` and `card_alerts`. It keeps Stripe's
references and an opaque card fingerprint, and never a card number, a name or
an expiry. A log line carries counts, states and error codes only.

## Story: Charge a saved card once for a rejected pull request, and give the money back when it is due

> As a contributor who agreed to pay for rejected work, I want one $2 charge
> at most for each pull request, only while the maintainer's rejection still
> stands, so that a crash, a retry or a changed mind never costs me twice.

### Off is inert, record writes only a note, and a key works only in its own mode

`CARD_MODE` is `off`, `record`, `test`, `live` or `paused`, and any other value is off.
Off is for before launch. It contacts nobody, and a release without either secret succeeds. Record
notes what it would charge and never contacts Stripe. Test and live need the
webhook secret and a key of the same kind, read from its prefix: a test key in
live mode, or a live key in test mode, stops everything with an error. Test
mode also needs `CARD_PILOT_REPOSITORIES`, and works only for the repositories
it names. In live mode that list limits the service when it is set, and an
empty list opens it. A list that cannot be read stops everything.

Every saved card and every charge carries its mode. A Stripe notice, payment,
card or charge of the other mode is ignored.

```quint
import cardGate as G from "../slopbot/cardGate"
type KeyKind = NoKey | TestKey | LiveKey | OtherKey
type Readiness = Idle | Recording | Ready | RefundsOnly | Misconfigured
type Money = NoMoney | TestMoney | LiveMoney
pure def readiness(mode: G::CardMode, key: KeyKind, webhookSecret: bool, listReadable: bool, listed: int): Readiness =
  if (mode == G::CardOff) Idle
  else if (not(listReadable)) Misconfigured
  else if (mode == G::CardRecord) Recording
  else if (not(webhookSecret)) Misconfigured
  else if (mode == G::CardPaused) (if (key == TestKey or key == LiveKey) RefundsOnly else Misconfigured)
  else if (mode == G::CardTest) (if (key == TestKey and listed > 0) Ready else Misconfigured)
  else (if (key == LiveKey) Ready else Misconfigured)
pure def moneyOf(mode: G::CardMode, key: KeyKind): Money =
  if (mode == G::CardLive or (mode == G::CardPaused and key == LiveKey)) LiveMoney
  else if (mode == G::CardTest or (mode == G::CardPaused and key == TestKey)) TestMoney
  else NoMoney
pure def lawATestKeyNeverServesLive(mode: G::CardMode, key: KeyKind, webhookSecret: bool, listReadable: bool, listed: int): bool =
  readiness(mode, key, webhookSecret, listReadable, listed) == Ready implies
    ((mode == G::CardLive and key == LiveKey) or (mode == G::CardTest and key == TestKey))
pure def lawAKeyMovesOnlyItsOwnMoney(mode: G::CardMode, key: KeyKind, webhookSecret: bool, listReadable: bool, listed: int): bool =
  Set(Ready, RefundsOnly).contains(readiness(mode, key, webhookSecret, listReadable, listed)) implies
    ((moneyOf(mode, key) == LiveMoney and key == LiveKey) or (moneyOf(mode, key) == TestMoney and key == TestKey))
pure def lawTestModeWorksOnlyWhereNamed(mode: G::CardMode, listed: int, named: bool): bool =
  (mode == G::CardTest and not(named)) implies not(G::repositoryServed(mode, listed, named))
```

### Paused stops new cards and charges, and money still goes back

`paused` is the emergency stop once cards are live. No card page opens, a page
that was already open saves nothing and its card is detached, nothing is
claimed and nothing is sent. Refunds, removals, Stripe's notices and the daily
comparison go on, for the kind of money the key moves. A charge that was
already claimed is only looked up: one that Stripe has is settled, and the row
of one it does not know is removed.

```quint
pure def takesNewWork(ready: Readiness): bool = ready == Ready
pure def returnsMoney(ready: Readiness): bool = ready == Ready or ready == RefundsOnly
pure def lawPausedTakesNothingNew(mode: G::CardMode, key: KeyKind, webhookSecret: bool, listReadable: bool, listed: int): bool =
  mode == G::CardPaused implies not(takesNewWork(readiness(mode, key, webhookSecret, listReadable, listed)))
pure def lawPausedStillReturnsMoney(mode: G::CardMode, key: KeyKind, webhookSecret: bool, listReadable: bool, listed: int): bool =
  (mode == G::CardPaused and listReadable and webhookSecret and Set(TestKey, LiveKey).contains(key)) implies
    returnsMoney(readiness(mode, key, webhookSecret, listReadable, listed))
```

### Consent is written before Stripe is asked, and only the author of a standing ask may save a card

A person starts from a pull request of their own that carries Slopbot's
comment. The ask must be under 30 days old, not settled and made in the mode
the service runs in, the repository must still use the gate, and the version of
the terms they accept must be the current one. A blocked or failed account
cannot start. One person starts at most ten times a day, and everyone together
at most 500 times a UTC day. At 500 an administrator is told once. The consent
row, with the terms version and time, is written first. Then Stripe opens a page
of its own that collects one card, charges nothing, and names the GitHub account
the card is for, so that someone who was sent the page sees whose it is. When
Stripe no longer knows the person's customer, the page makes a new one.

```quint
type StartAnswer = MayStart | CardsOff | NotAsked | TermsChanged | PersonBlocked | TooManyStarts
type StartFacts = { ready: bool, allowed: bool, enabled: bool, commented: bool, settled: bool, authorIsPerson: bool,
  sameMode: bool, askedAt: int, blocked: bool, failed: bool, currentTerms: bool, startsToday: int, pagesToday: int, now: int }
pure val termsVersion = "2026-12-23"
pure val startsPerDay = 10
pure val pagesPerDay = 500
pure def startAnswer(start: StartFacts): StartAnswer =
  if (not(start.ready)) CardsOff
  else if (not(start.allowed) or not(start.enabled) or not(start.commented) or start.settled or not(start.authorIsPerson) or not(start.sameMode)
    or start.now >= start.askedAt + G::undecidedSeconds) NotAsked
  else if (start.blocked or start.failed) PersonBlocked
  else if (not(start.currentTerms)) TermsChanged
  else if (start.startsToday >= startsPerDay or start.pagesToday >= pagesPerDay) TooManyStarts
  else MayStart
pure def lawOnlyTheAuthorOfAStandingAskStarts(start: StartFacts): bool =
  startAnswer(start) == MayStart implies (start.ready and start.commented and start.authorIsPerson and start.sameMode and not(start.blocked)
    and not(start.failed) and start.currentTerms)
pure def lawTheDayOpensAtMost500Pages(start: StartFacts): bool = start.pagesToday >= pagesPerDay implies startAnswer(start) != MayStart
```

### A card is saved from Stripe's own record, and backs at most three GitHub accounts

A signed notice says a card page was finished. The service then reads the card
from Stripe, matches it to the consent that opened the page, and saves it in
one statement that counts the other accounts that ever saved the same
fingerprint in the same mode. The fingerprint is kept on the consent, so an
account that removed or replaced the card still counts. A fourth account is
refused, and so is a card that a now blocked account ever saved. A consent is
used once: a repeated notice changes nothing, and a page finished after its
owner removed their card saves nothing. A live card is never replaced by a test
one, and a blocked or failed account stays so.

Two pages opened before a first card make two customers at Stripe, so the
customer is kept on the consent too. After every saved, refused, replaced or
removed card, each of that person's customers is cleaned: every card but the
one they hold is detached. Which card they hold is read again just before each
detach, so a card saved meanwhile stays. A customer Stripe no longer has counts
as clean. One that cannot be cleaned waits for the next run and holds up no
other.

```quint
type SaveFacts = { consentOpen: bool, sameMode: bool, attached: bool, personBlocked: bool, personFailed: bool, liveAlready: bool,
  takingNew: bool, testCard: bool, otherAccounts: int, blockedAccount: bool }
pure val accountsPerCard = 3
pure def savesCard(save: SaveFacts): bool =
  save.consentOpen and save.sameMode and save.attached and save.takingNew and not(save.personBlocked) and not(save.personFailed) and not(save.testCard and save.liveAlready)
    and save.otherAccounts < accountsPerCard and not(save.blockedAccount)
pure def lawAFourthAccountIsRefused(save: SaveFacts): bool = save.otherAccounts >= accountsPerCard implies not(savesCard(save))
pure def lawAUsedConsentSavesNothing(save: SaveFacts): bool = not(save.consentOpen) implies not(savesCard(save))
```

### One statement claims a charge, and it needs a fresh confirmation, a real ask and an active card of the same mode

The claim is one statement, so nothing can change between the check and the
row. A run claims every five minutes, so a confirmation is seen in time. It
requires a confirmed rejection confirmed under 15 minutes ago, an ask with a
comment that was made in the same mode, an active card of the same mode saved
by the author, a repository that still uses the gate, an author who is not on
its trusted list, and no earlier row for that pull request in any mode. All
charges claimed in one UTC day and mode stay within $100. At the limit nothing
more is claimed that day, an administrator is told once, and each waiting
rejection is charged after its next fresh confirmation on a day with room. In
record mode the row is only a note, and needs a recorded
ask instead of a card.

```quint
type ClaimFacts = { confirmed: bool, confirmedAt: int, commented: bool, askedInMode: bool, activeCard: bool,
  sameMode: bool, enabled: bool, allowed: bool, trusted: bool, charged: bool, claimedToday: int, now: int }
pure val dailyLimitCents = 10000
pure val claimEverySeconds = 300
pure def freshlyConfirmed(confirmed: bool, confirmedAt: int, now: int): bool =
  confirmed and confirmedAt <= now and now < confirmedAt + G::confirmationSeconds
pure def withinLimit(claimedToday: int): bool = claimedToday + G::rejectionCents <= dailyLimitCents
pure def claimsCharge(claim: ClaimFacts): bool =
  freshlyConfirmed(claim.confirmed, claim.confirmedAt, claim.now) and claim.commented and claim.askedInMode and claim.activeCard and claim.sameMode
    and claim.enabled and claim.allowed and not(claim.trusted) and not(claim.charged) and withinLimit(claim.claimedToday)
pure def lawASecondChargeIsNeverClaimed(claim: ClaimFacts): bool = claim.charged implies not(claimsCharge(claim))
pure def lawAStaleConfirmationIsNeverCharged(claim: ClaimFacts): bool =
  claim.now >= claim.confirmedAt + G::confirmationSeconds implies not(claimsCharge(claim))
pure def lawTheDayNeverPassesTheLimit(claim: ClaimFacts): bool =
  claimsCharge(claim) implies claim.claimedToday + G::rejectionCents <= dailyLimitCents
```

### A claimed charge is looked up at Stripe before every send, and never sent blindly

The row says `sending` before Stripe hears anything. Before each send the
service lists Stripe's payments made since the claim and looks for the pull
request in their metadata. One that is there is taken as the answer, whatever
the reason ours was lost. When there is none, one more statement checks that
the rejection is still freshly confirmed, the repository still allowed, the
author still not trusted and the card the charge was claimed on still the
active one, and the send uses the same idempotency key as every other attempt
for that pull request. Stripe forgets a key after a day, so the row is never
sent again later than 15 minutes after its last confirmation, and never more
than 23 hours after the claim. When Stripe cannot be read, the row waits.

A row that Stripe does not know and that may not be sent any more is removed.
The look comes at least four minutes after the last send, so nothing is still
on its way. Slopbot confirms a rejection again only while no row stands for it,
so the same rejection is claimed anew after its next fresh confirmation, with
the same idempotency key, and only a card Stripe refused ends as failed. A
rejection that the day's limit held back never had a row, and waits the same
way.

A refused card ends the charge, with no retry. Any other error, and an answer
that never arrives, leaves the row for the next look, and the pass stops there.

```quint
type Seen = SeenNothing | SeenPaid | SeenRefunded | SeenDisputed | SeenFailed | SeenMoving | Unreadable
type SendStep = Wait | TakePaid | TakeRefunded | TakeDisputed | TakeFailed | SendCharge | ReleaseClaim
pure val claimSeconds = 240
pure val resendSeconds = 82800
pure def sendStep(seen: Seen, claimedAt: int, stillDue: bool, now: int): SendStep =
  match seen {
    | SeenPaid => TakePaid
    | SeenRefunded => TakeRefunded
    | SeenDisputed => TakeDisputed
    | SeenFailed => TakeFailed
    | SeenMoving => Wait
    | Unreadable => Wait
    | SeenNothing => if (stillDue and now < claimedAt + resendSeconds) SendCharge else ReleaseClaim
  }
pure def lawNeverSentUnlessStripeHasNothing(seen: Seen, claimedAt: int, stillDue: bool, now: int): bool =
  sendStep(seen, claimedAt, stillDue, now) == SendCharge implies (seen == SeenNothing and stillDue and now < claimedAt + resendSeconds)
pure def lawAChargeStripeNeverTookIsNotFailed(claimedAt: int, stillDue: bool, now: int): bool =
  sendStep(SeenNothing, claimedAt, stillDue, now) != TakeFailed
pure def lawAMovedPaymentIsNeverReleased(seen: Seen, claimedAt: int, stillDue: bool, now: int): bool =
  sendStep(seen, claimedAt, stillDue, now) == ReleaseClaim implies seen == SeenNothing
pure def lawAnUnreadableStripeWaits(claimedAt: int, stillDue: bool, now: int): bool =
  sendStep(Unreadable, claimedAt, stillDue, now) == Wait
```

### A failed charge, or a card removed during a notice, locks the account until Slop Cash clears it

A charge the card refused marks the account failed, and so does removing the
card while a rejection of the same mode is in its notice: a named closer, no
charge yet, and neither waived nor ended. A failed account saves no new card
until Slop Cash clears it by hand. Nobody is asked for the money. A refusal that
arrives after the person replaced that card changes nothing for the newer one,
and a charge that was never sent locks nobody. The card of a failed account is
detached like a removed one.

```quint
type CardState = CardActive | CardFailed | CardBlocked | CardRemoved
pure def afterRefusal(card: CardState, sameCard: bool): CardState = if (card == CardActive and sameCard) CardFailed else card
pure def afterRemoval(card: CardState, inNotice: bool): CardState =
  if (card != CardActive) card else if (inNotice) CardFailed else CardRemoved
pure def lawRemovalNeverUnlocks(card: CardState, inNotice: bool): bool =
  (card == CardFailed or card == CardBlocked) implies afterRemoval(card, inNotice) == card
pure def lawANewerCardIsNotFailed(card: CardState): bool = afterRefusal(card, false) == card
```

### Waived and landed work is refunded whatever the repository does now, and a first charge on request

A paid charge is refunded in full once its rejection is waived or its work
landed. That holds after the gate was turned off, the repository went private
or was removed, and the card was removed. A person may also ask once, within
60 days, for their first charge back. The request is recorded in one statement
and the next run sends it. Stripe refunds a payment in full only once, so a
repeated refund changes nothing, and one that Stripe says is already refunded
is recorded so. A disputed payment is not refunded, because the bank decides.

```quint
type ChargeState = Recorded | Sending | Paid | Failed | Refunded | Disputed
type RefundAnswer = RefundRecorded | NoCharge | RefundTooLate | AlreadyAsked
pure val refundSeconds = 5184000
pure def refundsNow(held: ChargeState, refundFailed: bool, waived: bool, landed: bool, requested: bool): bool =
  held == Paid and not(refundFailed) and (waived or landed or requested)
pure def refundAnswer(first: ChargeState, chargedAt: int, askedBefore: bool, now: int): RefundAnswer =
  if (askedBefore) AlreadyAsked
  else if (first != Paid) NoCharge
  else if (now >= chargedAt + refundSeconds) RefundTooLate
  else RefundRecorded
pure def lawOnlyPaidMoneyGoesBack(held: ChargeState, refundFailed: bool, waived: bool, landed: bool, requested: bool): bool =
  refundsNow(held, refundFailed, waived, landed, requested) implies held == Paid
pure def lawOneRequestAPerson(first: ChargeState, chargedAt: int, now: int): bool =
  refundAnswer(first, chargedAt, true, now) == AlreadyAsked
```

### A refund that fails or waits a day is told to an administrator

Stripe repeats a server error for the same key for at least a day, so a refund
it does not answer goes to the back of the line and the others go on. A run
stops asking after five in a row without an answer. A refund still due a day
after it was first due is told to an administrator, once a day until it is made.

A bank can send a refund back weeks later. The charge is then no longer called
refunded, an administrator is told, and nothing is sent again by itself, because
the person has to get the money another way. Notices arrive in any order, so
both a refund and its failure are checked against Stripe's own list of refunds
for that payment once one has failed.

```quint
pure val refundAlertSeconds = 86400
pure val refundPatience = 5
pure def refundOverdue(dueSince: int, now: int): bool = now >= dueSince + refundAlertSeconds
pure def lawAFailedRefundIsNotSentAgain(held: ChargeState, waived: bool, landed: bool, requested: bool): bool =
  not(refundsNow(held, true, waived, landed, requested))
```

### Stripe's notices count only with a valid signature over the exact bytes received

The signature covers the time and the untouched bytes, and must match one of
the `v1` entries. A notice signed more than five minutes away from now is
refused, and so is one of the other mode. Notices repeat and arrive out of
order, so each one only moves a charge forward: a payment Stripe reports as
succeeded is paid even if ours was lost, and a refund or a dispute stands. A
dispute marks the charge disputed and blocks the person: their card is never
charged again and they cannot save another.

```quint
type Notice = PaymentSucceeded | PaymentFailed | PaymentRefunded | PaymentRefundFailed | PaymentDisputed
pure val toleranceSeconds = 300
pure def signedInTime(signedAt: int, now: int): bool =
  signedAt <= now + toleranceSeconds and now <= signedAt + toleranceSeconds
pure def afterNotice(held: ChargeState, notice: Notice): ChargeState =
  if (held == Recorded or held == Disputed) held
  else if (notice == PaymentDisputed) Disputed
  else if (notice == PaymentRefundFailed) (if (held == Refunded) Paid else held)
  else if (held == Refunded) Refunded
  else if (notice == PaymentRefunded) Refunded
  else if (held == Paid) Paid
  else if (notice == PaymentSucceeded) Paid
  else Failed
pure def lawADisputeStands(held: ChargeState, notice: Notice): bool = held == Disputed implies afterNotice(held, notice) == Disputed
pure def lawARepeatedNoticeChangesNothing(held: ChargeState, notice: Notice): bool =
  afterNotice(afterNotice(held, notice), notice) == afterNotice(held, notice)
pure def lawAPaymentIsNeverForgotten(held: ChargeState, notice: Notice): bool =
  held == Paid implies Set(Paid, Refunded, Disputed).contains(afterNotice(held, notice))
```

### A person can remove their card at any time, and records are compared with Stripe every day

Removal works in every mode. The card stops being chargeable at once and is
then detached at Stripe for good. When Stripe cannot be reached, the next run
detaches it. A blocked person's card is detached too, and they stay blocked.

Once a day the service lists the disputes Stripe opened in the last three days
and applies any whose notice never came. Then it lists Stripe's card-gate payments of the last three
days and compares them with its own rows. A payment without a row, a row
without its payment, a state the two disagree on, and a row left `sending` for
an hour each count as a difference, and any difference tells an administrator
once that day. Apart from the disputes, the comparison changes nothing.

```quint
pure val compareSeconds = 259200
pure val stuckSeconds = 3600
pure def agrees(held: ChargeState, seen: Seen): bool =
  match held {
    | Recorded => seen == SeenNothing
    | Sending => false
    | Paid => seen == SeenPaid
    | Failed => seen == SeenNothing or seen == SeenFailed
    | Refunded => seen == SeenRefunded
    | Disputed => seen == SeenDisputed
  }
pure def lawAMissedDisputeDiffers(held: ChargeState): bool = held != Disputed implies not(agrees(held, SeenDisputed))
pure def lawAPaymentWeCallFailedDiffers(held: ChargeState): bool = held == Failed implies not(agrees(held, SeenPaid))
```

### Samples cover each mode, answer and edge

```quint
pure val listedValues = Set(0, 1, 2)
pure val startBase: StartFacts = { ready: true, allowed: true, enabled: true, commented: true, settled: false, authorIsPerson: true,
  sameMode: true, askedAt: 1000000, blocked: false, failed: false, currentTerms: true, startsToday: 0, pagesToday: 0, now: 1000600 }
pure val saveBase: SaveFacts = { consentOpen: true, sameMode: true, attached: true, personBlocked: false, personFailed: false, liveAlready: false,
  takingNew: true, testCard: false, otherAccounts: 0, blockedAccount: false }
pure val claimBase: ClaimFacts = { confirmed: true, confirmedAt: 1000000, commented: true, askedInMode: true, activeCard: true, sameMode: true,
  enabled: true, allowed: true, trusted: false, charged: false, claimedToday: 0, now: 1000600 }
pure val claimedAtValues = Set(1000000)
pure val chargedAtValues = Set(1000000)
pure val confirmedAtValues = Set(1000000)
pure val dueSinceValues = Set(1000000)
pure val signedAtValues = Set(1000000)
pure val claimedTodayValues = Set(0, 9800, 9801, 10000)
pure val nowValues = Set(999699, 999700, 1000000, 1000300, 1000301, 1000899, 1000900, 1082799, 1082800, 6183999, 6184000)
pure val startValues = Set(startBase, { ...startBase, ready: false }, { ...startBase, allowed: false }, { ...startBase, enabled: false },
  { ...startBase, commented: false }, { ...startBase, settled: true }, { ...startBase, authorIsPerson: false },
  { ...startBase, blocked: true }, { ...startBase, failed: true }, { ...startBase, sameMode: false }, { ...startBase, currentTerms: false }, { ...startBase, startsToday: 9 },
  { ...startBase, startsToday: 10 }, { ...startBase, pagesToday: 499 }, { ...startBase, pagesToday: 500 }, { ...startBase, now: 3592000 })
pure val saveValues = Set(saveBase, { ...saveBase, consentOpen: false }, { ...saveBase, sameMode: false }, { ...saveBase, attached: false },
  { ...saveBase, personBlocked: true }, { ...saveBase, personFailed: true }, { ...saveBase, takingNew: false }, { ...saveBase, testCard: true, liveAlready: true }, { ...saveBase, otherAccounts: 2 },
  { ...saveBase, otherAccounts: 3 }, { ...saveBase, blockedAccount: true })
pure val claimValues = Set(claimBase, { ...claimBase, confirmed: false }, { ...claimBase, now: 1000900 }, { ...claimBase, now: 999999 },
  { ...claimBase, commented: false }, { ...claimBase, askedInMode: false }, { ...claimBase, activeCard: false }, { ...claimBase, sameMode: false }, { ...claimBase, enabled: false },
  { ...claimBase, allowed: false }, { ...claimBase, trusted: true }, { ...claimBase, charged: true }, { ...claimBase, claimedToday: 9800 },
  { ...claimBase, claimedToday: 9801 })
```
