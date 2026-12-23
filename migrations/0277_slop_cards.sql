-- spec/cards/charges.md, "Story: Charge a saved card once for a rejected pull request, and give the money back when it is due"
CREATE TABLE card_consents (
  consent_id TEXT PRIMARY KEY CHECK (length(consent_id) = 36),
  github_id INTEGER NOT NULL CHECK (github_id > 0),
  repository_id INTEGER NOT NULL CHECK (repository_id > 0),
  pull_number INTEGER NOT NULL CHECK (pull_number > 0),
  terms_version TEXT NOT NULL CHECK (length(terms_version) BETWEEN 1 AND 100),
  agreed_at TEXT NOT NULL,
  test_mode INTEGER NOT NULL CHECK (test_mode IN (0, 1)),
  session_ref TEXT CHECK (session_ref IS NULL OR length(session_ref) BETWEEN 1 AND 255),
  result TEXT NOT NULL CHECK (result IN ('open', 'saved', 'refused', 'withdrawn'))
) STRICT;

CREATE INDEX card_consents_person ON card_consents (github_id, agreed_at);

CREATE TABLE card_refunds (
  github_id INTEGER NOT NULL CHECK (github_id > 0),
  mode TEXT NOT NULL CHECK (mode IN ('test', 'live')),
  repository_id INTEGER NOT NULL CHECK (repository_id > 0),
  pull_number INTEGER NOT NULL CHECK (pull_number > 0),
  requested_at TEXT NOT NULL,
  PRIMARY KEY (github_id, mode)
) STRICT;

CREATE TABLE card_alerts (
  day TEXT NOT NULL CHECK (length(day) = 10),
  kind TEXT NOT NULL CHECK (kind IN ('daily-limit', 'records-differ')),
  mode TEXT NOT NULL CHECK (mode IN ('test', 'live')),
  sent_at TEXT NOT NULL,
  PRIMARY KEY (day, kind, mode)
) STRICT;

CREATE INDEX card_charges_working ON card_charges (state, created_at);
