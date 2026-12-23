// spec/cards/charges.md, "A claimed charge is looked up at Stripe before every send, and never sent blindly"
import { createHmac } from "node:crypto";

export type Fate = "succeed" | "decline" | "loseAnswer" | "loseRequest" | "unavailable" | "limited";

interface FakePayment {
  readonly id: string;
  readonly livemode: boolean;
  status: string;
  readonly amount: number;
  readonly currency: string;
  readonly customer: string;
  readonly metadata: Record<string, string>;
  readonly created: number;
  latest_charge: { id: string; refunded: boolean; disputed: boolean };
}

interface FakePage {
  readonly id: string;
  readonly consent: string;
  readonly customer: string;
  readonly setupIntent: string;
  method: { id: string; fingerprint: string } | undefined;
}

interface Saved {
  readonly at: number;
  readonly form: string;
  readonly status: number;
  readonly body: unknown;
}

export interface StripeCall {
  readonly method: string;
  readonly path: string;
  readonly key: string | null;
  readonly form: Readonly<Record<string, string>>;
}

const keyLifetime = 24 * 60 * 60 * 1000;

function failure(type: string, code: string, extra: object = {}) {
  return { error: { type, code, message: "4242 is a private message", ...extra } };
}

/** @throws {never} */
export function stripeFake(now: () => number, live: boolean) {
  let serial = 0;
  const next = (prefix: string) => {
    serial += 1;
    return `${prefix}_${String(serial)}`;
  };
  const payments: FakePayment[] = [];
  const pages: FakePage[] = [];
  const attached = new Map<string, string>();
  const saved = new Map<string, Saved>();
  const calls: StripeCall[] = [];
  const fates: Fate[] = [];
  let readable = true;
  let detachable = true;

  function pay(form: Record<string, string>) {
    const fate = fates[0] === "decline" ? fates.shift() : "succeed";
    const method = form.payment_method ?? "";
    if (attached.get(method) !== form.customer) return { status: 400, body: failure("invalid_request_error", "resource_missing") };
    const payment: FakePayment = {
      id: next("pi"),
      livemode: live,
      status: fate === "decline" ? "requires_payment_method" : "succeeded",
      amount: Number(form.amount),
      currency: form.currency ?? "",
      customer: form.customer ?? "",
      metadata: Object.fromEntries(Object.entries(form).flatMap(([name, value]) => {
        const field = /^metadata\[(\w+)\]$/u.exec(name)?.[1];
        return field === undefined ? [] : [[field, value]];
      })),
      created: Math.floor(now() / 1000),
      latest_charge: { id: next("ch"), refunded: false, disputed: false },
    };
    payments.push(payment);
    return fate === "decline" ? { status: 402, body: failure("card_error", "card_declined", { payment_intent: payment }) } : { status: 200, body: payment };
  }

  function posted(path: string, form: Record<string, string>): { status: number; body: unknown } {
    if (path === "/v1/checkout/sessions") {
      const page: FakePage = { id: next("cs"), consent: form["metadata[consent]"] ?? "", customer: form.customer ?? next("cus"), setupIntent: next("seti"), method: undefined };
      pages.push(page);
      return { status: 200, body: { id: page.id, livemode: live, url: `https://checkout.stripe.com/c/${page.id}` } };
    }
    if (path === "/v1/payment_intents") return pay(form);
    if (path === "/v1/refunds") {
      const payment = payments.find((entry) => entry.id === form.payment_intent);
      if (payment === undefined) return { status: 404, body: failure("invalid_request_error", "resource_missing") };
      if (payment.latest_charge.refunded) return { status: 400, body: failure("invalid_request_error", "charge_already_refunded") };
      payment.latest_charge = { ...payment.latest_charge, refunded: true };
      return { status: 200, body: { id: next("re"), status: "succeeded" } };
    }
    const method = /^\/v1\/payment_methods\/(\w+)\/detach$/u.exec(path)?.[1];
    if (method !== undefined && detachable) {
      attached.delete(method);
      return { status: 200, body: { id: method } };
    }
    return { status: 503, body: failure("api_error", "down") };
  }

  function got(url: URL): { status: number; body: unknown } {
    const intent = /^\/v1\/setup_intents\/(\w+)$/u.exec(url.pathname)?.[1];
    if (intent !== undefined) {
      const page = pages.find((entry) => entry.setupIntent === intent);
      const method = page?.method;
      if (page === undefined || method === undefined) return { status: 404, body: failure("invalid_request_error", "resource_missing") };
      return { status: 200, body: { id: intent, livemode: live, status: "succeeded", metadata: { consent: page.consent }, customer: page.customer, payment_method: { id: method.id, livemode: live, customer: attached.get(method.id) ?? null, card: { fingerprint: method.fingerprint, last4: "4242" } } } };
    }
    if (url.pathname === "/v1/payment_intents") {
      const since = Number(url.searchParams.get("created[gte]"));
      const after = url.searchParams.get("starting_after");
      const listed = payments.filter((entry) => entry.created >= since).toReversed();
      const from = after === null ? 0 : listed.findIndex((entry) => entry.id === after) + 1;
      return { status: 200, body: { data: listed.slice(from, from + 2), has_more: listed.length > from + 2 } };
    }
    const one = /^\/v1\/payment_intents\/(\w+)$/u.exec(url.pathname)?.[1];
    const payment = payments.find((entry) => entry.id === one);
    if (payment !== undefined) return { status: 200, body: payment };
    const customer = /^\/v1\/customers\/(\w+)\/payment_methods$/u.exec(url.pathname)?.[1];
    if (customer !== undefined) return { status: 200, body: { data: [...attached].filter(([, owner]) => owner === customer).map(([id]) => ({ id })), has_more: false } };
    return { status: 404, body: failure("invalid_request_error", "resource_missing") };
  }

  return {
    payments,
    pages,
    calls,
    attached,
    fates,
    /** @throws {never} */
    setReadable(value: boolean): void {
      readable = value;
    },
    /** @throws {never} */
    setDetachable(value: boolean): void {
      detachable = value;
    },
    /** @throws {never} */
    finish(page: FakePage, fingerprint: string) {
      page.method = { id: next("pm"), fingerprint };
      attached.set(page.method.id, page.customer);
      return { mode: "setup", metadata: { consent: page.consent }, setup_intent: page.setupIntent };
    },
    /** @throws {never} */
    fetch: (async (input: Parameters<typeof globalThis.fetch>[0], init?: RequestInit) => {
      const request = new Request(input, init);
      const url = new URL(request.url);
      if (url.origin !== "https://api.stripe.com") throw new TypeError(`unexpected host ${url.origin}`);
      const text = await request.text();
      const form = Object.fromEntries(new URLSearchParams(text));
      const key = request.headers.get("idempotency-key");
      calls.push({ method: request.method, path: url.pathname, key, form });
      if (request.headers.get("authorization") !== `Bearer ${live ? "rk_live_abc" : "rk_test_abc"}`) return Response.json(failure("invalid_request_error", "bad_key"), { status: 401 });
      if (request.method === "GET") {
        if (!readable) throw new TypeError("connection lost");
        const answer = got(url);
        return Response.json(answer.body, { status: answer.status });
      }
      const fate = url.pathname === "/v1/payment_intents" && fates[0] !== "decline" ? fates.shift() : undefined;
      if (fate === "loseRequest") throw new TypeError("connection lost");
      if (fate === "unavailable") return Response.json(failure("api_error", "down"), { status: 500 });
      if (fate === "limited") return Response.json(failure("invalid_request_error", "rate_limit"), { status: 429 });
      const before = key === null ? undefined : saved.get(key);
      if (before !== undefined && now() - before.at < keyLifetime) {
        if (before.form !== text) return Response.json(failure("idempotency_error", "idempotency_key_in_use"), { status: 400 });
        return Response.json(before.body, { status: before.status });
      }
      const answer = posted(url.pathname, form);
      if (key !== null && answer.status < 400) saved.set(key, { at: now(), form: text, status: answer.status, body: structuredClone(answer.body) });
      if (fate === "loseAnswer") throw new TypeError("connection lost");
      return Response.json(answer.body, { status: answer.status });
    }) as typeof globalThis.fetch,
  };
}

/** @throws {never} */
export function signature(secret: string, at: number, body: string): string {
  return `t=${String(at)},v0=deadbeef,v1=${"0".repeat(64)},v1=${createHmac("sha256", secret).update(`${String(at)}.${body}`).digest("hex")},payload=abc`;
}
