-- Operator decision, 29 November 2026: suggested wanted issues record their
-- model calls in the one cost ledger under the call kind 'suggestion'.
-- Recreate only the parent under its original name, every row and id kept.
-- Deferred foreign keys keep failure notices and failure details intact in
-- the D1 transaction; the triggers return after the copy, so no notice is
-- raised twice.
PRAGMA defer_foreign_keys = ON;
CREATE TABLE slopbot_costs_0209_copy AS SELECT * FROM slopbot_costs;
DROP TABLE slopbot_costs;
CREATE TABLE slopbot_costs (
 id INTEGER PRIMARY KEY AUTOINCREMENT, review_key TEXT NOT NULL, installation_id INTEGER NOT NULL,
 call_kind TEXT NOT NULL CHECK(call_kind IN ('triage','confirm','suggestion')), route_step INTEGER NOT NULL,
 provider TEXT NOT NULL, requested_model TEXT NOT NULL, served_model TEXT,
 outcome TEXT NOT NULL CHECK(outcome IN ('ok','failed')), failure TEXT,
 input_tokens INTEGER NOT NULL, cache_write_tokens INTEGER NOT NULL, cache_read_tokens INTEGER NOT NULL,
 output_tokens INTEGER NOT NULL, price_version TEXT NOT NULL, cost_micro_usd INTEGER NOT NULL,
 billed_micro_usdc INTEGER NOT NULL, reconciliation TEXT NOT NULL CHECK(reconciliation IN ('list-price','estimated','reconciled')),
 created_at TEXT NOT NULL,
 provider_cost_micro_usd INTEGER CHECK(provider_cost_micro_usd IS NULL OR provider_cost_micro_usd >= 0),
 provider_request_id TEXT CHECK(provider_request_id IS NULL OR (
   length(provider_request_id) BETWEEN 1 AND 128
   AND provider_request_id NOT GLOB '*[^A-Za-z0-9_-]*'
 )),
 billing_rule TEXT NOT NULL DEFAULT 'call-v1' CHECK(billing_rule IN ('call-v1','review-v2')),
 billable_cost_micro_usd INTEGER NOT NULL DEFAULT 0 CHECK(billable_cost_micro_usd >= 0)
) STRICT;
INSERT INTO slopbot_costs (id, review_key, installation_id, call_kind, route_step, provider, requested_model, served_model,
  outcome, failure, input_tokens, cache_write_tokens, cache_read_tokens, output_tokens, price_version, cost_micro_usd,
  billed_micro_usdc, reconciliation, created_at, provider_cost_micro_usd, provider_request_id, billing_rule, billable_cost_micro_usd)
SELECT id, review_key, installation_id, call_kind, route_step, provider, requested_model, served_model,
  outcome, failure, input_tokens, cache_write_tokens, cache_read_tokens, output_tokens, price_version, cost_micro_usd,
  billed_micro_usdc, reconciliation, created_at, provider_cost_micro_usd, provider_request_id, billing_rule, billable_cost_micro_usd
FROM slopbot_costs_0209_copy ORDER BY id;
DROP TABLE slopbot_costs_0209_copy;
CREATE INDEX slopbot_costs_installation ON slopbot_costs(installation_id, created_at);
CREATE INDEX slopbot_costs_review_call ON slopbot_costs(review_key, call_kind, id);
CREATE TRIGGER slopbot_costs_no_delete BEFORE DELETE ON slopbot_costs
BEGIN SELECT RAISE(ABORT, 'slopbot cost rows are append-only'); END;
CREATE TRIGGER slopbot_provider_cost_immutable BEFORE UPDATE ON slopbot_costs
WHEN NEW.provider_cost_micro_usd IS NOT OLD.provider_cost_micro_usd
BEGIN SELECT RAISE(ABORT, 'slopbot provider cost is immutable'); END;
CREATE TRIGGER slopbot_costs_immutable BEFORE UPDATE ON slopbot_costs
BEGIN SELECT RAISE(ABORT, 'slopbot cost rows are immutable'); END;
CREATE TRIGGER slopbot_costs_no_replace BEFORE INSERT ON slopbot_costs
WHEN EXISTS (SELECT 1 FROM slopbot_costs WHERE id = NEW.id)
BEGIN SELECT RAISE(ABORT, 'slopbot cost rows cannot be replaced'); END;
CREATE TRIGGER slopbot_provider_failure_notice AFTER INSERT ON slopbot_costs
WHEN NEW.provider IN ('orbio','surplus') AND NEW.outcome='failed'
BEGIN INSERT INTO slopbot_provider_failure_notices(call_id) VALUES (NEW.id); END;
