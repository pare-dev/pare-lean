# Stability & Versioning Policy

All `pare-*` tools follow Semantic Versioning (`MAJOR.MINOR.PATCH`) aligned with `pare-spec`:

- **`0.0.x` (Namespace Reservation):** Minimal CLI stub confirming package registry ownership (`--version`). No analysis rules active.
- **`0.1.x` (Reference & Calibration):** Core rule namespaces (`dag/*`, `dedup/*`, `hygiene/*`, `coverage/*`) calibrated against real repositories. Individual rule thresholds and default severities may adjust between minor releases; locked ergonomics contracts remain stable.
- **`1.0.0+` (Stable):**
  - **Frozen Contracts:** Rule IDs, `[governance]` lock semantics, inline directive grammar, exit codes (`0`, `1`, `2`), `.pare-baseline.json` fingerprint stability, and `--format json` / SARIF schemas will not break within a major version.
  - **Rule Lifecycle:** New rules enter as `candidate` / `warn` before graduating to `stable` / `error`. Deprecated rules emit a migration warning for at least one minor release before removal.
