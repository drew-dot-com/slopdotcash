// spec/slopbot/cardGate.md, "Story: Ask a new contributor to save a card, and record what a maintainer decided"
import { githubFake } from "@repo/platform/testing/github";
import { asFetch } from "@repo/platform/testing/quotes";

export interface CardRepo {
  readonly name: string;
  readonly path: string;
  readonly repositoryId: number;
}

export type CardGitHub = ReturnType<typeof cardGitHub>;

type Permission = "write" | "triage" | "none";

/** @throws {never} */
export function cardGitHub(now: () => number, ownerId: number, maintainerId: number, installId: number) {
  const fake = githubFake({ now });
  const { world } = fake;
  let serial = 1000;
  const nextId = () => {
    serial += 1;
    return serial;
  };
  world.addUser({ id: ownerId, login: "ada" });
  world.addUser({ id: maintainerId, login: "mona" });
  world.addInstallation({ id: installId, account: "ada", repositories: "all", permissions: { contents: "read", metadata: "read", issues: "write", pull_requests: "write" } });
  return {
    fake,
    /** @throws {never} */
    fetch: (async (input: Parameters<typeof globalThis.fetch>[0], init?: RequestInit) => {
      const headers = new Headers(init?.headers);
      headers.set("authorization", `Bearer ${fake.tokens.installation(installId)}`);
      return await asFetch(fake.handler)(input, { ...init, headers });
    }) as typeof globalThis.fetch,
    botId: fake.app.bot.id,
    /** @throws {never} */
    nextId(): number {
      return nextId();
    },
    /** @throws {never} */
    repo(name: string, id: number = nextId(), hidden = false): CardRepo {
      world.addRepo({ id, owner: "ada", name, private: hidden });
      world.addCommit(`ada/${name}`, { message: "Start", author: "ada" });
      world.setPermission(`ada/${name}`, "mona", "write");
      return { name, path: `ada/${name}`, repositoryId: id };
    },
    /** @throws {never} */
    user(login: string, type: "User" | "Bot" = "User"): number {
      return world.addUser({ id: nextId(), login, type }).id;
    },
    /** @throws {never} */
    pull(repo: CardRepo, author: string, title: string, draft = false): number {
      const branch = `${author}-${nextId()}`;
      const base = world.repo(repo.path).branches.get("main") ?? "";
      const headSha = world.addCommit(repo.path, { branch, parents: [base], message: title, author, files: { [`${branch}.txt`]: title } });
      return world.addPull({ repo: repo.path, author, title, body: "", createdAt: new Date(now()).toISOString(), headSha, commits: [headSha], headRef: branch, draft });
    },
    /** @throws {never} */
    merge(repo: CardRepo, number: number): void {
      world.mergePull(repo.path, number, { by: "mona" });
    },
    /** @throws {never} */
    commit(repo: CardRepo, author: string, message: string): void {
      world.addCommit(repo.path, { author, message });
    },
    /** @throws {never} */
    pushHead(repo: CardRepo, number: number): void {
      world.setBranch(repo.path, "main", world.pull(repo.path, number).headSha);
    },
    /** @throws {never} */
    permission(repo: CardRepo, login: string, permission: Permission): void {
      world.setPermission(repo.path, login, permission);
    },
    /** @throws {never} */
    rename(repo: CardRepo, name: string): void {
      world.renameRepo(repo.path, name);
    },
    /** @throws {never} */
    hide(repo: CardRepo): void {
      Object.assign(world.repo(repo.path), { private: true });
    },
    /** @throws {never} */
    deleteAuthor(repo: CardRepo, number: number): void {
      Object.assign(world.pull(repo.path, number), { author: world.findAccount("ghost") ?? world.addUser({ id: 10_137, login: "ghost" }) });
    },
    /** @throws {never} */
    fail(match: string | RegExp, status: number, times: number): void {
      for (let failure = 0; failure < times; failure++) fake.failNext(match, { status });
    },
    /** @throws {never} */
    view(repo: CardRepo, number: number) {
      const pull = world.pull(repo.path, number);
      return { state: pull.state, labels: pull.labels.map((label) => label.name), comments: pull.comments.map((comment) => comment.body) };
    },
    /** @throws {never} */
    async setState(repo: CardRepo, number: number, login: string, state: "open" | "closed"): Promise<number> {
      const answer = await asFetch(fake.handler)(`${fake.authority}/repos/${repo.path}/pulls/${number}`, {
        method: "PATCH",
        headers: { authorization: `Bearer ${fake.tokens.user(login)}`, "content-type": "application/json", "user-agent": "card-journeys" },
        body: JSON.stringify({ state }),
      });
      return answer.status;
    },
  };
}
