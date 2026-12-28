# Six black-hole puzzles on one five-qubit evaporation circuit

This repository holds the paper, the continuum proof supplement, the Lean 4 developments, the code and the exact certificates behind them.

**Author:** Ioannis Tsiokos (ORCID [0009-0009-7659-5964](https://orcid.org/0009-0009-7659-5964)).

## What the paper shows

The paper takes six classic black-hole puzzles:
- entropy and thermodynamics;
- no-hair versus soft hair;
- information loss, the Page curve and islands;
- the AMPS firewall;
- Hayden–Preskill recovery versus decoding complexity;
- the singularity.

It treats each of them as an interface phenomenon of one finite unitary system, seen across a one-way horizon. Its main results are:
- one fixed five-qubit evaporation circuit that carries scoped, source-linked readouts for all six puzzles, together with an impossibility theorem that holds at every wire count;
- a conditional finite closure theorem on a constructed finite layer;
- a four-dimensional history (separately constructed, with engineered total source and prescribed late mass loss, and no map claimed from the circuit) that joins coupled formation and endpoint, outgoing radiation and entropy, and a propagated field state with its receiver.

The paper states each result with its scope and its evidence grade.
- The manuscript is in [`paper/manuscript/`](paper/manuscript); build it with:
  `cd paper/manuscript && latexmk -pdf -outdir=build main.tex`
- The continuum proof supplement is in [`paper/supplement/`](paper/supplement); build it (after building the manuscript so cross-references resolve) with:
  `cd paper/supplement && latexmk -pdf -outdir=build main.tex`

## What the evidence is

Every claim of the paper rests on material in this repository:

| Grade | What carries it | Where |
|---|---|---|
| Lean-core, Lean-theory | Kernel-checked in the two main audited builds | [`lean/SixBirdsBH/`](lean/SixBirdsBH), audits `lean/AxiomAudit.lean`, `lean/AxiomAuditTheory.lean` |
| Lean-focused | Kernel-checked modules outside the two main builds; the verifier runs a focused axiom audit for each | `lean/SixBirdsBH/` |
| Standalone Lean | The five-qubit development, with its own audit | [`lean/SixBirdsBH/AllSixFinite/`](lean/SixBirdsBH/AllSixFinite), `lean/AxiomAuditAllSixFinite.lean` |
| Exact code | Exact rational, finite-field or symbolic recomputation by the verifier | [`scripts/`](scripts), [`src/`](src), [`certificates/`](certificates), [`bridges/`](bridges), [`closure/`](closure) |
| Published input | A cited theorem from the literature that a Lean proof takes as a hypothesis | the paper's bibliography |
| Written analysis | The continuum steps that a Lean proof takes as hypotheses, because Mathlib has no theory of four-dimensional PDE, quantum fields on curved spacetime or infinite-dimensional operator algebras | the proof supplement, [`paper/supplement/`](paper/supplement) |

Every audit admits only the three standard axioms: `propext`, `Classical.choice` and `Quot.sound`. No audited declaration uses `sorry` or a project axiom.

Appendix M of the paper lists, for each result and clause, the Lean modules and declarations, the verifier families, the published inputs and the supplement sections that carry it. [`paper/prep/verification/EVIDENCE_INDEX.tsv`](paper/prep/verification/EVIDENCE_INDEX.tsv) gives the SHA-256 of every file behind each row, and [`paper/prep/tools/evidence_index.py`](paper/prep/tools/evidence_index.py) regenerates and checks it.

## How to verify

You need Python 3.11 or later with `sympy>=1.12`, `mpmath`, and `pytest`, plus Git LFS (`git lfs pull`) to materialize the four large exact certificates. The Lean steps need `elan`, which installs the toolchain pinned in `lean/lean-toolchain` (Lean 4.28.0); the mathlib revision is pinned in `lean/lakefile.toml`.

```bash
# Everything: the Lean build, every axiom audit, every exact-code family and the test suite
python3 -B scripts/verify_claims.py --claim all --json verify_claims_rerun.json

# Lean only (with an existing build, add --no-lean-build)
python3 -B scripts/verify_claims.py --claim lean-axioms

# Quick finite-model spot checks
python3 -B scripts/verify_claims.py --claim quick

# List the verifier families; run one with --claim NAME
python3 -B scripts/verify_claims.py --list

# Paper constants, evidence index, and glossary index checks
python3 -B paper/prep/tools/constants_check.py
python3 -B paper/prep/tools/evidence_index.py
python3 -B paper/prep/tools/glossary_index.py

# The five-qubit development alone
cd lean && lake build SixBirdsBH.AllSixFinite.Main && lake env lean AxiomAuditAllSixFinite.lean
```

A full run takes about eight hours, more than half of it the Lean build. The receipts of the run of 27 December 2026, on a fresh copy of this repository, are in [`paper/prep/verification/public_run_00057b337/`](paper/prep/verification/public_run_00057b337) with their SHA-256 sums.

## Repository layout

| Path | Contents |
|---|---|
| `paper/manuscript/` | The paper (LaTeX), figures and bibliography |
| `paper/supplement/` | The proof supplement: written proofs of the continuum steps |
| `paper/prep/tools/`, `paper/prep/verification/` | The three public paper-checking scripts (`constants_check.py`, `evidence_index.py`, `glossary_index.py`), the evidence index, structural numerals, and verification receipts |
| `lean/` | The Lean 4 developments and their axiom audits |
| `src/`, `scripts/`, `tests/` | The finite models, the checkers, the verifier `scripts/verify_claims.py` and the test suite |
| `certificates/`, `bridges/`, `closure/` | Exact certificates and the data the checkers read |
| `proposal_black_holes_six_birds/` | The research proposal (`FINAL_PROPOSAL.md`), companion specification (`DICTIONARY_AND_DEMARCATIONS.md`; Appendix C cites its §3.1), and witness checker |

The four certificate files larger than 20 MB (`certificates/primary_clifford_v1/models.json`, `certificates/recovery/rank_v1/models.json`, `certificates/recovery/optimized_v1/models.json`, and `certificates/resolutions_v1/models.json`) are stored with Git LFS.

## Licence

[Creative Commons Attribution 4.0 International](LICENSE) (CC BY 4.0).
