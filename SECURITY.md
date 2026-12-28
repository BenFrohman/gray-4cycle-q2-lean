# Security Policy

## Scope

This repository is a pure Lean 4 core formalization and an accompanying manuscript. It has no network services, no package dependencies, and no credentials.

## Reporting a Vulnerability

If you find a problem that makes the build accept an unsound proof, or a mismatch between the locked statements and the paper:

1. Open a private security advisory on GitHub at [BenFrohman/gray-4cycle-q2-lean/security/advisories](https://github.com/BenFrohman/gray-4cycle-q2-lean/security/advisories).
2. Include the commit SHA, the affected file, and the observed versus expected checker output.

## Security Notes

- The Truth Gate rejects `sorry`, `admit`, `native_decide`, and axioms outside `propext`, `Classical.choice`, and `Quot.sound`.
- No secrets are stored in this repository.
- Commits on `main` are signed by Benjamin Stanley Frohman.
