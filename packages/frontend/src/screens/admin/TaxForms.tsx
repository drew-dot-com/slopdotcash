// spec/cards/payouts.md, "A tax form counts once an administrator recorded it, under the same name and before it expires"
import type { CardCoinPerson, CardTaxFormPerson, CardTaxFormsView } from "@repo/slopbot/client";
import { Alert, Button, Field, Input, Select, Skeleton } from "@repo/ui";
import { useState } from "react";
import type { PageRuntime } from "../../app/runtime.vibe";
import { useRun } from "../setup/proposal/run.ts";
import { dollars } from "../cards/money.ts";
import { adminReadMessages, recordTaxForm, taxFormsRead } from "./actions.vibe";
import { Fact, Facts, LoadFailure } from "./parts.tsx";
import { useChange } from "./useChange.ts";

type Props = { readonly runtime: PageRuntime; readonly actorId: string; readonly onAccessLost: () => void };
const kinds = ["W-9", "W-8BEN", "W-8BEN-E", "other"] as const;
type Kind = (typeof kinds)[number];

function RecordForm({ onRecorded, ...props }: Props & { readonly onRecorded: (view: CardTaxFormsView, name: string) => void }) {
  const [githubId, setGithubId] = useState("");
  const [name, setName] = useState("");
  const [kind, setKind] = useState<Kind>("W-9");
  const [signedOn, setSignedOn] = useState("");
  const [expiresOn, setExpiresOn] = useState("");
  const { busy, error, run } = useChange<CardTaxFormsView>({ ...props, onChanged: (view) => onRecorded(view, name.trim()) });
  const clear = () => {
    setGithubId("");
    setName("");
    setSignedOn("");
    setExpiresOn("");
  };
  return (
    <form
      aria-label="Record a tax form"
      className="flex flex-col gap-4"
      onSubmit={(event) => {
        event.preventDefault();
        void run(recordTaxForm(props.actorId, { githubId: Number(githubId.trim()), name: name.trim(), kind, signedOn, expiresOn: expiresOn === "" ? null : expiresOn }), clear);
      }}
    >
      <Field label="GitHub number of the person paid">
        <Input inputMode="numeric" pattern="[1-9][0-9]*" maxLength={15} required value={githubId} onChange={(event) => setGithubId(event.target.value)} />
      </Field>
      <Field label="Name on the form" hint="Exactly as shown above, if the person is listed. Never a tax number.">
        <Input autoComplete="off" maxLength={500} required value={name} onChange={(event) => setName(event.target.value)} />
      </Field>
      <Field label="Kind of form">
        <Select value={kind} onChange={(event) => setKind(kinds.find((each) => each === event.target.value) ?? "W-9")}>
          {kinds.map((each) => (
            <option key={each} value={each}>
              {each === "other" ? "Another form" : each}
            </option>
          ))}
        </Select>
      </Field>
      <Field label="Signed on">
        <Input type="date" required value={signedOn} onChange={(event) => setSignedOn(event.target.value)} />
      </Field>
      <Field label="Expires on" hint="Leave it empty if the form has no date. A W-8 then counts until the end of the third year after it was signed.">
        <Input type="date" value={expiresOn} onChange={(event) => setExpiresOn(event.target.value)} />
      </Field>
      {error ? <Alert variant="destructive">{error}</Alert> : null}
      <div>
        <Button type="submit" variant="outline" size="sm" loading={busy} disabled={busy}>
          Record that it is on file
        </Button>
      </div>
    </form>
  );
}

function Person({ person }: { readonly person: CardTaxFormPerson }) {
  return (
    <li className="rounded-lg border border-border p-4">
      <Facts>
        <Fact term="Account">{`${String(person.githubId)} (${person.login})`}</Fact>
        <Fact term="Name at Stripe">{person.name ?? "Not known yet"}</Fact>
        <Fact term="Projects">{person.repositories.join(", ")}</Fact>
        <Fact term="Tax form">{person.form ? "On file" : "None"}</Fact>
      </Facts>
    </li>
  );
}

function CoinPerson({ person }: { readonly person: CardCoinPerson }) {
  return (
    <li className="rounded-lg border border-border p-4">
      <Facts>
        <Fact term="Account">{person.login === null ? String(person.githubId) : `${String(person.githubId)} (${person.login})`}</Fact>
        <Fact term="Paid this year">{`US${dollars(person.paidMinor)}`}</Fact>
        <Fact term="Waiting">{`US${dollars(person.waitingMinor)}`}</Fact>
        <Fact term="Tax form">{person.form ? "On file" : "None"}</Fact>
      </Facts>
    </li>
  );
}

export function TaxForms(props: Props) {
  const { runtime, actorId } = props;
  const [attempt, setAttempt] = useState(0);
  const [changed, setChanged] = useState<CardTaxFormsView | null>(null);
  const [said, setSaid] = useState("");
  const read = useRun(runtime, `tax-forms:${actorId}:${String(attempt)}`, () => taxFormsRead(actorId), adminReadMessages.taxForms);
  const shown = changed ?? (read?.status === "done" ? read.value : null);
  if (shown?.on === false) return null;
  return (
    <section aria-labelledby="admin-tax-forms" className="flex flex-col gap-4">
      <h2 id="admin-tax-forms" className="text-lg font-semibold text-foreground">
        Tax forms
      </h2>
      {shown !== null ? (
        <>
          <p className="text-sm text-muted-foreground">
            A form is needed only from a person whose payments for the year would reach US$2,000. Keep the signed form outside our systems. Record here only that it is on file.
            {shown.mayRecord ? "" : " Only an owner can record one."}
          </p>
          {shown.people.length === 0 ? (
            <p className="text-sm text-muted-foreground">Nobody is named to be paid by bank</p>
          ) : (
            <ul className="flex flex-col gap-4">
              {shown.people.map((person) => (
                <Person key={person.githubId} person={person} />
              ))}
            </ul>
          )}
          {shown.coinPeople.length === 0 ? null : (
            <>
              <h3 className="font-medium text-foreground">Paid only in stablecoins</h3>
              <ul className="flex flex-col gap-4">
                {shown.coinPeople.map((person) => (
                  <CoinPerson key={person.githubId} person={person} />
                ))}
              </ul>
            </>
          )}
          {shown.mayRecord ? (
            <RecordForm
              {...props}
              onRecorded={(view, name) => {
                setChanged(view);
                setSaid(`Recorded. A form for ${name} is on file.`);
              }}
            />
          ) : null}
          <div aria-live="polite" className="contents">
            {said ? (
              <p role="status" className="text-sm font-medium">
                {said}
              </p>
            ) : null}
          </div>
        </>
      ) : read?.status === "failed" ? (
        <LoadFailure message={read.message} onRetry={() => setAttempt((count) => count + 1)} />
      ) : (
        <Skeleton shape="table" count={1} label="Loading tax forms" />
      )}
    </section>
  );
}
