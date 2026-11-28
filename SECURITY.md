# Security Policy

## Supported Versions

| Version | Supported |
| :--- | :---: |
| `3.2.x` | Yes |
| `< 3.2.0` | No |

## Security Invariants

- Zero `exec()` / `eval()` on candidate ASTs (`PureASTBoundedEvaluatorV32` enforces AST node allowlists, call-graph acyclicity, real-scalar bounds, and step caps).
- Zero external runtime dependencies (`dependencies = []`).
- Strict path-traversal normalization and CSP headers on `/v1/synth/evomem-vas-dag`.

Report vulnerabilities via GitHub Security Advisories at `https://github.com/alpalbayrak91-boop/alplab-vendi-ast-synth/security/advisories/new`.
