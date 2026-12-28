The translation witness uses the actual identity-emission source at clock 1
with physical wire 0 in radiation and physical wire 1 still interior. The
initial state is Bell(Ref,0) times Bell(E_F,1). The inaccessible reference
contains both Ref and E_F, including their off-diagonal matrix entries.

`make translation-quantum-output` produces and independently checks
`certificates/translation_quantum_output_v1.json`. The producer composes
rectangular Kraus maps, fresh-zero preparation and the actual selected-output
trace. The checker uses separate analytic density-entry formulas for this
fixed source; it does not import the producer or run an old model family.

Six complete at-cut decoder cases exercise the output interface:

- Zero ancillas and an empty word retain the original radiation wire.
- Three literal CX gates swap that wire into one paid fresh output.
- A literal T/Tdg pair followed by the same swap retains the same state and
  charges both T gates and their two layers.
- A radiation Z measurement before the swap gives two branches of mass 1/2
  and unconditional Bell fidelity 1/2.
- A Z measurement of the vacated old wire after the swap has one supported
  and one null branch; the selected fresh output has fidelity 1.
- Keeping the old wire after the swap gives fidelity 1/4.

Every branch includes the full retained Ref/E_F/Hole/output matrix, the diary
output matrix, E_F/Hole matrix and classical end state obtained by tracing all
fresh wires. This last trace is the accepted classical-record interface; it is
distinct from the selected quantum-output interface. All eight branches, the
null branch and the exact native bills are checked. Eighteen deliberate source,
clock, operation, output, bill, coherence and probability corruptions are rejected.
The producer and independent checker pass; a second production is byte identical.

The general selected-output compiler return is proved in
`Translation/QuantumOutput.lean`, using the actual native wire transport in
`Translation/NativeRelabel.lean`. These finite checks corroborate the source and
selector convention. They do not assert a new Lean/Python interpreter equivalence,
unrestricted-channel optimality, an unproved decoder-depth minimum or a physical
infalling-horizon interpretation.
