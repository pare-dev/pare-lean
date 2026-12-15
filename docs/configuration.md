# Configuration (`pare-lean`)

`pare-lean` runs with **zero configuration** out of the box. To customize rules or governance locks, add a `pare.toml` at your repository root.

## Precedence (Highest Wins)
1. CLI flags (`--strict`, `--forbid-inline`, `--select`, `--ignore`)
2. File metadata blocks (`-- /// pare` ... `-- ///`) — cannot relax `[governance]`
3. `pare.toml` or `.pare.toml`
4. Ecosystem-native manifest section
5. Built-in zero-config defaults

See [`SPEC-CONTRACT.md`](SPEC-CONTRACT.md) and [`pare-spec/examples/pare.toml`](https://github.com/pare-dev/pare-spec/blob/main/examples/pare.toml) for the full schema.
