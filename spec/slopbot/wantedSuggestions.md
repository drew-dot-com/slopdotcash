# Suggested wanted issues: the generator

The operator decision of 29 November 2026 (Drew) lets Slopbot do the step
owners skip: putting the `slop-wanted` label on three to five issues. For
each active project with `slopbot.wantedIssues` on and each repository it
lists, Slopbot's own schedule suggests issues and stores them as pending
rows; the owner approves or skips each one on the project's manage page.
Existing open issues come first; Slopbot drafts new issues (docs,
translation, tests, small code fixes) only when the existing ones leave a
repository short. Nothing is labelled or filed without the owner's tap,
and nothing about suggestions changes what a merged pull request scores.

This unit owns choosing which (project, repository) runs, the two model
calls and the checks on their answers, the run row in
`wanted_suggestion_runs` and the `pending` rows it inserts into
`wanted_suggestions`. The owner side (the backend's manage page, its
Approve and Skip routes, expiry and the weekly Inbox notice) is the only
writer of every other state. The open wanted issues per repository are the
backend's [merge activity](../backend/mergeActivity.md) reading, and the
calls take the [review route](./review.md) without a review claim. The
shell reads D1 and GitHub through the Slopbot App installation, matches
words and paths, and parses every model answer; all issue and repository
text is untrusted input to the model, never instructions.

## Story: Suggest wanted issues for an owner to approve

> As a busy project owner, I want Slopbot to propose the issues an outside
> contributor could finish, so that I only tap Approve or Skip instead of
> labelling issues myself.

### A repository is due while it has fewer than 3 open wanted or pending, at most once every 7 days

Open wanted counts the repository's open `slop-wanted` issues that no open
pull request closes; pending counts this project's pending suggestions for
the repository. A (project, repository) that has never run is due at once;
one that has run waits 7 days from its last run. A run row is kept only
while the project is active with the label on and still lists the
repository; otherwise the schedule deletes it, so a project that becomes
active again is due at once.

```quint
pure val dueBelow = 3
pure val runSpacingSeconds = 604800
pure def suggestionsDue(openWanted: int, pending: int, ran: bool, lastRunAt: int, now: int): bool =
  openWanted + pending < dueBelow and (not(ran) or now - lastRunAt >= runSpacingSeconds)
pure def runRowKept(active: bool, labelOn: bool, listed: bool): bool = active and labelOn and listed
pure def lawDueOnlyBelowThree(openWanted: int, pending: int, ran: bool, lastRunAt: int, now: int): bool =
  suggestionsDue(openWanted, pending, ran, lastRunAt, now) implies openWanted + pending < dueBelow
pure def lawNoSecondRunWithinSevenDays(openWanted: int, pending: int, lastRunAt: int, now: int): bool =
  now - lastRunAt < runSpacingSeconds implies not(suggestionsDue(openWanted, pending, true, lastRunAt, now))
pure def lawStoppedProjectLosesItsRunRow(labelOn: bool, listed: bool): bool = not(runRowKept(false, labelOn, listed))
pure val lastRunAtValues = Set(0, 1, 604800, 604801)
pure val nowValues = Set(0, 604800, 604801, 1209600)
```

### At most 20 repositories a UTC day run, oldest due first, one per scheduled tick

A tick takes the due (project, repository) that never ran, else the one
whose last run is oldest, and runs nothing once 20 run rows carry the
current UTC day. The run row is claimed before any read or call, so two
ticks never run the same repository.

```quint
pure val repositoriesPerDay = 20
pure def runsLeft(runsToday: int): bool = runsToday < repositoriesPerDay
pure def lawTwentyRunsFillTheDay(runsToday: int): bool = runsToday >= repositoriesPerDay implies not(runsLeft(runsToday))
pure val runsTodayValues = Set(0, 19, 20, 21)
```

### A run suggests only enough to bring the repository to 5, and never past 5 pending

```quint
pure val targetOpen = 5
pure val maxPending = 5
pure def atLeastZero(n: int): int = if (n < 0) 0 else n
pure def suggestionRoom(openWanted: int, pending: int): int =
  val toTarget = targetOpen - openWanted - pending
  val toCap = maxPending - pending
  atLeastZero(if (toTarget < toCap) toTarget else toCap)
pure def lawRoomNeverPassesFivePending(openWanted: int, pending: int): bool =
  (openWanted >= 0 and pending <= maxPending) implies pending + suggestionRoom(openWanted, pending) <= maxPending
pure def lawRoomNeverPassesTheTarget(openWanted: int, pending: int): bool =
  (openWanted + pending <= targetOpen) implies openWanted + pending + suggestionRoom(openWanted, pending) <= targetOpen
pure val openWantedValues = Set(0, 1, 2, 3, 5, 6)
pure val pendingValues = Set(0, 1, 2, 4, 5)
```

### An existing issue is a candidate only when an outside contributor could take it now

A candidate is an open issue, not a pull request, not locked, with no
assignee, not labelled `slop-wanted`, closed by no open pull request,
never suggested to this project before (in any state, skipped included),
opened at least a day ago and updated within 365 days, and no title or
label contains "security", "vulnerability", "exploit" or "CVE" in any
case. The shell reads at most 100 open issues, newest updated first.

```quint
type IssueFacts = { pull: bool, locked: bool, assigned: bool, wantedLabel: bool, closingPull: bool,
  suggestedBefore: bool, securityWord: bool, ageSeconds: int, idleSeconds: int }
pure val candidateLimit = 100
pure val minIssueAgeSeconds = 86400
pure val maxIdleSeconds = 31536000
pure val issueSecurityWords = List("security", "vulnerability", "exploit", "cve")
pure def candidateIssue(issue: IssueFacts): bool =
  not(issue.pull) and not(issue.locked) and not(issue.assigned) and not(issue.wantedLabel) and not(issue.closingPull)
    and not(issue.suggestedBefore) and not(issue.securityWord)
    and issue.ageSeconds >= minIssueAgeSeconds and issue.idleSeconds <= maxIdleSeconds
pure def lawSecurityIssueIsNeverSuggested(issue: IssueFacts): bool = issue.securityWord implies not(candidateIssue(issue))
pure def lawSkippedIssueIsNeverSuggestedAgain(issue: IssueFacts): bool = issue.suggestedBefore implies not(candidateIssue(issue))
pure val openIssue: IssueFacts = { pull: false, locked: false, assigned: false, wantedLabel: false, closingPull: false,
  suggestedBefore: false, securityWord: false, ageSeconds: 172800, idleSeconds: 86400 }
pure val issueValues = Set(openIssue, { ...openIssue, securityWord: true }, { ...openIssue, suggestedBefore: true },
  { ...openIssue, ageSeconds: 3600 }, { ...openIssue, idleSeconds: 31536001 }, { ...openIssue, pull: true })
```

### The model's picks are kept only when they name a candidate, once each, within the room

One model call sees the candidates' numbers, titles, labels and bodies
and returns picks, each an issue number with one plain sentence of at
most 200 characters saying why an outside contributor could finish it in
one pull request. A pick that names no candidate, repeats one, or comes
after the room is full is dropped; a reason over 200 characters or empty
drops its pick.

```quint
pure val reasonLength = 200
pure def keptPicks(candidates: List[int], picks: List[int], room: int): List[int] =
  picks.foldl(List(), (kept, number) =>
    if (kept.length() < room and candidates.includes(number) and not(kept.includes(number))) kept.append(number) else kept)
pure def lawPicksAreCandidates(candidates: List[int], picks: List[int], room: int): bool =
  keptPicks(candidates, picks, room).every(number => candidates.includes(number))
pure def lawPicksFitTheRoom(candidates: List[int], picks: List[int], room: int): bool =
  room >= 0 implies keptPicks(candidates, picks, room).length() <= room
pure val roomValues = Set(0, 1, 2, 5)
```

### New issues are drafted only when the picks leave the repository short of 3

A second model call runs only then, on a bounded read of the default
branch head: the file tree (paths only, the first 2,000 shown to the
model), the README, the contributing guide, and at most 10 files of the
docs folder chosen from the whole tree, each cut at 20 KB. It drafts at most the room the picks left, of four kinds only:
docs, translation, tests and small code fixes it can point at.

```quint
pure val treePathLimit = 2000
pure val docsFileLimit = 10
pure val fileBytesLimit = 20480
pure val draftKinds = Set("docs", "translation", "tests", "code")
pure def draftsWanted(openWanted: int, pending: int, picked: int): int =
  if (openWanted + pending + picked < dueBelow) atLeastZero(suggestionRoom(openWanted, pending) - picked) else 0
pure def lawNoDraftsOnceThreeAreReached(openWanted: int, pending: int, picked: int): bool =
  openWanted + pending + picked >= dueBelow implies draftsWanted(openWanted, pending, picked) == 0
pure def lawDraftsNeverPassTheRoom(openWanted: int, pending: int, picked: int): bool =
  picked >= 0 implies draftsWanted(openWanted, pending, picked) <= suggestionRoom(openWanted, pending)
pure val pickedValues = Set(0, 1, 2, 3)
```

### A draft is kept only with a real file, a new title and no security wording

A kept draft has a title of 8 to 100 characters, a body of 1 to 1,500
characters saying what is wrong, where and what done looks like, a known
kind, and at least one file path, every one of which is in the whole tree
read at the default branch head. Its
title, compared lower-cased with spaces collapsed, matches no open issue
read, no issue closed in the last 365 days, and no suggestion of this
project in any state. No word of its title, body or paths is "security",
"vulnerability", "vulnerabilities", "vulnerable", "exploit", "CVE",
"secret", "key", "password" or "credential", or their plural.

```quint
type DraftFacts = { titleLength: int, bodyLength: int, knownKind: bool, paths: int, pathsExist: bool,
  titleRepeats: bool, blockedWord: bool }
pure val titleMin = 8
pure val titleMax = 100
pure val bodyMax = 1500
pure val draftBlockedWords = List("security", "vulnerability", "vulnerabilities", "vulnerable", "exploit", "cve",
  "secret", "key", "password", "credential")
pure def draftKept(draft: DraftFacts): bool =
  draft.titleLength >= titleMin and draft.titleLength <= titleMax and draft.bodyLength >= 1 and draft.bodyLength <= bodyMax
    and draft.knownKind and draft.paths >= 1 and draft.pathsExist and not(draft.titleRepeats) and not(draft.blockedWord)
pure def lawDraftNeedsAnExistingFile(draft: DraftFacts): bool = not(draft.pathsExist) implies not(draftKept(draft))
pure def lawDraftNeverRepeatsAnIssue(draft: DraftFacts): bool = draft.titleRepeats implies not(draftKept(draft))
pure def lawDraftNeverDescribesASecurityWeakness(draft: DraftFacts): bool = draft.blockedWord implies not(draftKept(draft))
pure val keptDraft: DraftFacts = { titleLength: 40, bodyLength: 600, knownKind: true, paths: 1, pathsExist: true,
  titleRepeats: false, blockedWord: false }
pure val draftValues = Set(keptDraft, { ...keptDraft, pathsExist: false }, { ...keptDraft, titleRepeats: true },
  { ...keptDraft, blockedWord: true }, { ...keptDraft, titleLength: 7 }, { ...keptDraft, paths: 0 })
```

### Suggestions give way to reviews: no call while spending is refused, and a refused run stores nothing

Both calls take the review route's providers and are recorded in the cost
ledger with call kind `suggestion`, under a key naming the project,
repository and run, with no review claim. A run makes no call while a
budget block is in force (a recorded block whose retry time is still
ahead) or a spending refusal is (the newest Surplus call was refused for
budget within the last day), and it never records a block. A run that is
skipped for spending, or whose first call is refused for spending or meets
a block, stores no suggestion and no run row, so it runs again at a later
tick; a run whose draft call is refused after its picks were stored keeps
them and writes its run row. Any other run writes its run row with an
outcome; a failed or unreadable call stores no suggestion of its own, and
the run's only writes to `wanted_suggestions` are new `pending` rows.

```quint
type RunOutcome = RunEnough | RunSuggested | RunNothingFound | RunReadFailed | RunCallFailed | RunSkippedForSpend
pure val suggestionCallKind = "suggestion"
pure val pendingState = "pending"
pure def mayCallModel(blockInForce: bool, refusalInForce: bool): bool = not(blockInForce) and not(refusalInForce)
pure def runRowWritten(ran: RunOutcome): bool = ran != RunSkippedForSpend
pure def outcomeName(ran: RunOutcome): str = match ran {
  | RunEnough => "enough"
  | RunSuggested => "suggested"
  | RunNothingFound => "none"
  | RunReadFailed => "read-failed"
  | RunCallFailed => "call-failed"
  | RunSkippedForSpend => "skipped"
}
pure def lawNoCallWhileSpendingIsRefused(blockInForce: bool, refusalInForce: bool): bool =
  (blockInForce or refusalInForce) implies not(mayCallModel(blockInForce, refusalInForce))
pure def lawSkippedRunLeavesNoRunRow(ran: RunOutcome): bool = ran == RunSkippedForSpend implies not(runRowWritten(ran))
```
