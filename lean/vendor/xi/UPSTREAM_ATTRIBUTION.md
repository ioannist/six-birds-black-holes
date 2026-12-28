# Selected source imports

The manifest records every copied file's original path and content hash. `python3 scripts/vendor_lean_reuse.py --copy` computes the transitive source import closure from the selected roots; `--check` verifies local bytes without accessing the sibling repositories.

- `xi/`: the five-file XiCore chain from **Ioannis Tsiokos, Adequacy Residuals and Blind-Spot Currency**, owning repository `six-birds-needles`. Copyright 2026 Ioannis Tsiokos / Automorph Inc.; the upstream CC BY 4.0 LICENSE is preserved.
- `tower/`: the reached-tower and sharp product-bound chain from **Ioannis Tsiokos, Foundations VIII / Does the Ladder Compose**, owning source under `six-birds-theory-extended/projects/4_does-ladder-compose`. Files and namespaces are preserved, with complete original attribution in the source map and manifest.
- `quantum/`: the two Sbtq pinching modules from **Ioannis Tsiokos, A Six Birds Eye View of Quantum Theory**, owning repository `six-birds-quantum`. Their original 4.27.0 source compiles unchanged against this package's 4.28.0 pin.

Both closures build against the target's declared Mathlib dependency. No predecessor compiled overlay or ignored sibling build path is imported. The source statements still need the target's typed adapters before they discharge a quantum theorem.
