# Architecture (`pare-lean`)

`pare-lean` implements the **`pare-spec`** deterministic structural hygiene pipeline for **Lean 4** with zero foreign runtime dependencies.

## 4-Stage Pipeline

1. **Config & Governance Resolution:** Walks upward to VCS root (`CLI > inline > pare.toml > native manifest > defaults`) and locks immutable `[governance]` policies before scanning.
2. **Single-Pass Native Indexing:** Parses Lean 4 source files once into normalized ASTs, import/dependency graphs, symbol tables, test-target mappings, and inline `pare:` directives.
3. **Rule Evaluation & Suppression Filtering:** Executes enabled `<namespace>/<slug>` rules (`dag, dedup, hygiene, autofix`), applies burst circuit-breakers, and downgrades suppressed findings to `strong` (`warning`) or `weak` (`note`) diagnostics—never silent drops.
4. **Baseline & Reporting:** Filters known `(rule_id, file, fingerprint)` entries from `.pare-baseline.json` and renders human text, `--format json`, or SARIF 2.1.0 with exit codes `0` (pass), `1` (policy error), or `2` (runtime/config error).
