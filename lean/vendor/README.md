# Selected shared quantum proofs

The original `qggr/` bundle contains unmodified copies from `../six-birds-qg-gr/lean`, selected by `scripts/vendor_lean_reuse.py`. The module roots remain `SixBirdsQGGR`. Its original manifest records twelve transitive source files, full hashes, source worktree paths and configuration hashes. Those four selected roots are partial-trace transport, Rényi entropy, Frobenius formulas and finite cut reduction.

The source root has no LICENSE file. Preserve the copied text and its QG-GR ownership/provenance; no additional license is asserted here. These are local research copies authorized by the repository task.

`--check` validates only the owned copy and its full import closure. It does not depend on the live sibling worktree. Source updates require a deliberate `--copy`, followed by this repo's standalone build and exported-axiom audit. Never edit these copies locally. XiCore/adequacy and tower imports, when needed, require their own complete source/provenance closure; they are not part of this bundle.

The additional `c2_schwarzschild_manifest.json` records eight exact source
copies for the Schwarzschild/Kruskal metric, sphere, EF measure and native
patch closure. Its standalone source/axiom checks are in
`review/execution/P7_C2_SCHWARZSCHILD_20261110_v01/`. The actual BH source,
clock and causal-readout adapter is owned in
`SixBirdsBH/Singularity/C2/SchwarzschildSource.lean`. This additional bundle
does not import Kerr, evaporation, native capacity-profile convergence or C4's
area/entropy coefficient. The original source bundle and manifest are unchanged.
