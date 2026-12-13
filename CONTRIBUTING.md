# Contributing

This tool implements the **`pare-spec`** boundary-first specification. Before proposing a new rule or feature, please check our two core guardrails:

1. **Anti-Objectives:** Does this overlap with formatting, type checking, or flagship linters? If yes, it belongs in those tools, not here.
2. **The Three-Gate Admission Test:** Every rule proposal MUST include:
   - A minimal fixture that **passes** the ecosystem's flagship linters/typecheckers under strict settings yet fails the proposed rule.
   - A deterministic, local-only implementation strategy (zero LLMs, zero external servers).
   - Evidence of low false positives (or a clean mode/circuit-breaker) on real-world repositories.

*(This file is synced from `pare-spec/template/managed/CONTRIBUTING.md`.)*
