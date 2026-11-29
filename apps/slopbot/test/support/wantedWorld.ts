// spec/slopbot/wantedSuggestions.md, "Story: Suggest wanted issues for an owner to approve"
import { githubFake } from "@repo/platform/testing/github";

const dayMillis = 86_400_000;

export function wantedWorld(t0: number) {
  const ago = (millis: number) => new Date(t0 - millis).toISOString();
  const github = githubFake();
  const world = github.world;
  world.addUser({ id: 100, login: "ada" });
  world.addUser({ id: 301, login: "bo" });
  world.addUser({ id: 302, login: "cy" });
  world.addRepo({ id: 8201, owner: "ada", name: "widgets", files: { "README.md": "# Widgets\n\nRun `npm test`.", "CONTRIBUTING.md": "Open a pull request.", "docs/guide.md": "# Guide\n\nSee the config section.", "src/a.ts": "export const a = 1" } });
  world.addRepo({ id: 8202, owner: "ada", name: "gadgets", files: { "README.md": "# Gadgets" } });
  world.addRepo({ id: 8203, owner: "ada", name: "gizmos", files: { "README.md": "# Gizmos" } });
  world.addIssue({ repo: "ada/widgets", number: 1, author: "bo", title: "Document the retry flag", body: "The --retry flag is missing from docs/guide.md. Done: one paragraph with an example.", createdAt: ago(10 * dayMillis) });
  world.addIssue({ repo: "ada/widgets", number: 2, author: "bo", title: "Security: token printed in logs", body: "Logs show the token.", createdAt: ago(10 * dayMillis) });
  world.addIssue({ repo: "ada/widgets", number: 3, author: "bo", title: "Add a dark theme", body: "Assigned already.", createdAt: ago(10 * dayMillis), assignees: ["cy"] });
  world.addIssue({ repo: "ada/widgets", number: 5, author: "ada", title: "Translate the README", body: "Wanted.", createdAt: ago(10 * dayMillis), labels: ["slop-wanted"] });
  world.addIssue({ repo: "ada/widgets", number: 6, author: "bo", title: "Fix typo in guide", body: "Opened an hour ago.", createdAt: ago(3_600_000) });
  world.addIssue({ repo: "ada/widgets", number: 7, author: "bo", title: "Rename the build script", body: "The owner skipped this one.", createdAt: ago(10 * dayMillis) });
  world.addIssue({ repo: "ada/widgets", number: 8, author: "bo", title: "Fix the broken link in README", body: "Closed as won't fix.", state: "closed", createdAt: ago(40 * dayMillis), closedAt: ago(20 * dayMillis) });
  world.addInstallation({ id: 9401, account: "ada", repositories: "all", permissions: { metadata: "read", issues: "read", contents: "read" } });
  return github;
}
