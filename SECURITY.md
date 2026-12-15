# Security Policy

## Scope & Threat Model
`pare` tools execute statically over local source trees, configuration files (`pare.toml`, native manifests), and coverage artifacts (`coverage.json`, `coverprofile`, `llvm-cov`). While `pare` never executes target repository code during `check`, maliciously crafted source files, deeply nested ASTs, symlink loops, or malformed TOML/JSON inputs could attempt denial-of-service (stack overflow / unbounded memory) or path traversal.

## Reporting a Vulnerability
Please **do not** open a public GitHub issue for security vulnerabilities.

1. Use **GitHub Private Vulnerability Reporting** (`Security` tab $\rightarrow$ `Report a vulnerability`) on the affected `pare-dev` repository, or email the maintainers directly.
2. Include reproduction steps, a minimal malformed fixture if applicable, and the tool version (`pare-<lang> --version`).
3. We aim to acknowledge reports within 72 hours and publish a patched release promptly once verified.
