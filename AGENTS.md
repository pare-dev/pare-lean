# Agent Guidelines (`pare` Ecosystem)

This repository is part of the **`pare`** family of deterministic, zero-config structural hygiene tools governed by [`pare-spec`](https://github.com/pare-dev/pare-spec).

## Non-Negotiable Constraints
1. **Zero Foreign Runtime Tax:** Implement exclusively in the repository's native language and standard/native AST ecosystem. Never invoke Python from Rust/Go/Lean/TS, Node from Python, or external servers/LLMs.
2. **Boundary Discipline:** Never re-implement formatting (`ruff format`, `rustfmt`, `gofmt`, `prettier`) or compiler/type-checker diagnostics (`mypy`, `clippy`, `tsc`, Lean kernel). See `docs/SPEC-CONTRACT.md` and `pare-spec/spec/ANTI-OBJECTIVES.md`.
3. **Locked Contracts:** Rule IDs (`^[a-z][a-z0-9]*/[a-z][a-z0-9-]*$`), `[governance]` immutability, inline directive syntax (`<prefix> pare: <action> <rules> [-- <reason>]`), never-silent suppression tiers (`warn` unreasoned, `note` reasoned), and JSON/SARIF output schemas are frozen.
4. **Two-Way Sync:** Do not edit `LICENSE`, `AGENTS.md`, `CODE_OF_CONDUCT.md`, `SECURITY.md`, `STABILITY.md`, `CONTRIBUTING.md`, `docs/SPEC-CONTRACT.md`, or managed sections of `skills/*/SKILL.md` in isolation without syncing back to `pare-spec` via `sync_template.py pull`.
5. **Dogfooding:** Before finishing any task, run this tool's own `check` command against this repository with zero errors.
