# pare-lean

Deterministic, zero-config structural hygiene for **Lean 4**—part of the [`pare`](https://github.com/pare-dev/pare-spec) tool family.

- **Spec Contract:** See [`docs/SPEC-CONTRACT.md`](docs/SPEC-CONTRACT.md) and [`pare-spec`](https://github.com/pare-dev/pare-spec).
- **Capabilities:** `dag, dedup, hygiene, autofix`

## Quick Start (Zero Config)

\`\`\`bash
pare-lean check
\`\`\`

## Inline Suppressions

\`\`\`text
-- pare: ignore dedup/similar-signature -- distinct domain operation
\`\```

- Silencing **without** `-- <reason>` emits a **Strong Warning**.
- Silencing **with** `-- <reason>` emits a **Weak Warning** with your rationale attached so debt is never silently buried.

## License

MIT — see [`LICENSE`](LICENSE).
