# `pare` Spec Contract Quick Reference (v0.1)

*(Synced from `pare-spec`. Do not fork core semantics locally—propose upstream changes in `pare-spec`.)*

- **Rule ID grammar:** `^[a-z][a-z0-9]*/[a-z][a-z0-9-]*$`
- **Config precedence:** `CLI > inline (gated by [governance]) > pare.toml > native manifest > zero-config defaults`
- **Inline directive:** `<comment> pare: ignore <rule-id[, ...]> [-- <reason>]`
- **Never-silent suppressions:**
  - Without reason $\rightarrow$ **Strong Warning** (`warn`), or `error` if `require_suppression_reason = true`.
  - With reason $\rightarrow$ **Weak Warning** (`note`) with reason attached.
- **Exit codes:** `0` pass, `1` policy error, `2` config/runtime error.
