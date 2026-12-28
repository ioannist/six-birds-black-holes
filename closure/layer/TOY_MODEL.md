# P9.LAYER common-source witness

The original physical input has three physical qubits and one external
reference. Physical qubits 0 and 1 hold Bell plus/minus according to a hidden
diary bit; the reference and physical qubit 2 hold an independent Bell pair.
The evolution schedule emits wires 0, 1, 2 in that order with identity steps.
Thus arbitrary original input correlations are genuine source data, and the
unchanged reference has nonzero off-diagonal correlations throughout.

Six independently selected contexts use the same input: idle; current Z;
native phase decoding after two emissions; visible Z insertion before that
decoding; a private two-Kraus dephasing insertion; and an ancilla copy/uncompute
chronology. All native gates and measurements act only on the radiation
available at their actual clock and a fresh zero ancilla where declared.
Infaller dephasing has its separate declared primitive count. It is not
priced as an exterior native gate. Every full visible history is retained;
private Kraus alternatives and final trace indices remain hidden.

The producer composes whole Kraus operators, including actual preparation
and final trace. The checker independently evolves exact rational density
entries through the word. It checks full branches and preserved reference
correlations, all visible prefix masses, the constructed conditional-chain
return including null histories, all Boolean handlers of each complete
record, the independent context/source marginals, and cancellation of the
setting weight in supported conditional quantum states.

The two diaries have identical one-qubit current densities. After two
emissions their full spectra and all one-body densities still agree, while
the bounded native decoder distinguishes them exactly. Adding a Z
measurement changes the phase-decoding success from one to one half. A
private dephasing has the same loss of interference without producing the
extra visible measurement outcome. Copying into an ancilla and later
uncomputing restores certainty when the ancilla is retained; tracing and
re-preparing it at the prefix gives one half. This directly distinguishes
chronological quantum retention from repeatedly terminating a context.

The uniform setting law is 1/6 and the hidden source prior is 1/2. Their
actual joint record law is prior times setting times Born probability, never
a product of incompatible context outcomes. The checker rejects 18
corruptions. It constructs each expected physical case once and reuses it
for the corruption checks; no accepted old model is rerun.

These six choices are a subfamily of the complete admitted-word class. The
toy does not enumerate that whole class or evaluate its much larger uniform
setting table. Formal exact coverage and nonemptiness cover the whole class.
The proved context-conditioning and supported-state returns are independent
of the positive setting weight, so the same selected contexts return their
actual laws and states under either the subfamily or full-class setting.

Reproduce only this witness with `make layer-join`. The artifact is
`certificates/layer_join_v1.json`; it is a finite physical instrument witness,
not a continuum observer, gravitational smoothness claim or finite-shot
oracle for exact statistical coordinates. The old P285 fixture remains
accepted on its original alphabet; this new witness separately instantiates
the same coarse-profile/record separation in the new compiled class.
