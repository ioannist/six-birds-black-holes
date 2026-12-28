# Standalone black hole formalization

Lean `4.28.0`, Mathlib `8f9d9cff6bd728b17a24e163c9402775d9e6a365`. The lockfile pins all nine dependencies. This root imports owned sources, twelve hash-pinned copies of selected QG–GR quantum modules, and its own Lake packages. No imports resolve through a live sibling directory.

For a new checkout with the pinned toolchain installed:

```sh
cd lean
lake exe cache get
lake build
```

Run `make lean-check` from the repository root for a stable-source build and a fresh transitive axiom receipt. The current root accepts only `propext`, `Classical.choice` and `Quot.sound`. Ordinary physical hypotheses remain explicit theorem arguments.

Current modules:

- `Foundation/FiniteLaw`: finite normalized real laws, pushforwards, mixtures, constructed Bayes and conditional rows, and disintegration including zero current weight.
- `Information/FiniteKL`: actual real-log extended KL with zeros, support-loss infinity, equality iff identical laws, ordinary-log return under absolute continuity, and point-law loss.
- `Information/{ConditionalRows,WeightedKL,MarkovDecomposition}`: derived expectation transport, weighted support cases, full extended-real predictive decomposition and supported-row minimizer uniqueness.
- `Information/{DeterministicDeficit,FiniteMarkovHost}`: supported lumpability, deterministic conditional entropy and split-pair criterion, actual finite kernel powers, and minimum attainment over admissible classes containing the true kernel.
- `Prediction/Saturation`: persistence and the actual clamped Hawking mismatch from explicit entropy bounds.
- `Evaporation/{PauliMatrix,PauliSpectral,CatalogPreparation}`: actual finite tensor Paulis, their isometry, computational-basis preparation, matrix normalizer algebra, marginal characteristic-polynomial/Rényi invariance and the return to ordinary-trace purity in bits.
- `Evaporation/EntropyBounds`: actual density positivity, inverse-dimension purity bound, entropy dimension bound, pure complementary equality and shifted complementary qubit bound.
- `Evaporation/{PartialTraceBounds,EmissionStep,PureEvolution}`: partial-trace Frobenius/purity bound, actual coordinate regrouping, ±1-bit pure-state emission bound, preservation of ket factorization and radiation marginal under interior-only isometries.
- `Prediction/PauliDeficit`: matrix-derived zero intrinsic deficit and loss equal to misspecification for any fixed Clifford normalizer and Pauli-related catalog. Initial densities can be mixed or entangled with the complement; `CircuitDeficit` now supplies normalizer recognition from typed gate words.
- `Prediction/QuantumSaturation`: saturation propagation and clamped Hawking disagreement on actual pure emission-step densities with matching register counts; a concrete one-qubit classical boundary instance.
- `Evaporation/{PauliTransport,CliffordEmbedding}`: signed tensor Pauli splitting/joining, full wire-basis relocation, normalizer tensor/relabel closure and return to the radiation/complement cut predicate.
- `Evaporation/{CliffordPrimitives,CliffordCircuit,CliffordGateSemantics}`: actual H/S/Sdg/X/Z/CX matrices, signed conjugation identities, arbitrary labeled-wire embeddings, chronological finite words and cut normalizer recognition. Entrywise identities verify action on selected wires and identity on the rest.
- `Prediction/CircuitDeficit`: intrinsic-zero and loss-equals-misspecification returns with normalizer recognition constructed from the typed word.
- `Examples/CliffordRecognition`: a nontrivial typed Bell word, actual normalized output density, one-qubit marginal `diag(1/2,1/2)` and one bit of intrinsic Rényi-2 entropy.
- `Examples/FiniteInformation`: actual support-loss, fair conditional-row, positive log-two loss, zero-mass-row and Bell-boundary controls.
- `Examples/MarkovControls`: full decomposition controls, including infinite misspecification, zero-weight rows, and checked refutations of dropping the intrinsic term or treating an incorrect kernel as optimal.
- `Evaporation/{StateTransport,FiniteBell,WireCatalog}`: actual normalized finite Bell densities, derived maximally mixed marginals/entropy, state/tensor/encoding transport and return from direct full-state evolution to cut-based Pauli laws.
- `Evaporation/ConditionedStates` and `Prediction/ConditionedCatalogs`: actual classical and Bell-reference quantum conditioned states; constructed Pauli preparations; full reduced characteristic-polynomial/Rényi-2 invariance and zero-deficit/loss returns for fixed typed words/cuts. No caller-supplied frame or normalizer hypothesis remains.
- `Evaporation/FormationPurification`: uniform basis-mixture construction, inaccessible formation purification, and actual partial-trace return before and after retained-system evolution.
- `Evaporation/{PureStates,ReferenceReturn}`: proved full pure-ket witnesses, state transport/purity laws, actual Ref marginal, conditioned quantum terminal radiation entropy `m` under physical-only evolution and classical full-state entropy zero.
- `Examples/ConditionedControls`: actual `n=m=1` quantum saturation/Hawking boundary and a proved conditioned-versus-traced-formation entropy discrepancy.

- `Evaporation/{FormationRegisters,Formation,FormationPhysical}`: complete quantum formation catalog average and inaccessible purification, initial/evolved trace and mixture laws, actual joint Ref/E_F marginal, proved physical/reference diagram and terminal `m+k` return to the original averaged physical density.
- `Evaporation/ClassicalFormation`: complete classical class formation average/purification with fixed diary, initial/evolved catalog/trace laws, constructed full pure ket and terminal entropy `k` under arbitrary physical isometry.
- `Examples/FormationControls`: actual quantum conditioned entropy one versus averaged two, nonzero classical diary entropy zero versus averaged one, and `m=k=0` with a nonempty physical spectator.

- `Evaporation/{ScheduleCuts,ScheduleDynamics,ScheduleEmission,ScheduleTerminal}`: legal hole-only typed gate words, bijective emission order, chronological cumulative normalizer, actual moving cuts and emission/terminal diagrams; derived one-bit, dimension and terminal entropy returns on complete legal block schedules. Full state evolution preserves every inaccessible environment coordinate.
- `Evaporation/ScheduleClock`: bounded absorbing clock, fixed-label finite microhost, normalized deterministic kernel and actual density-derived terminal observation.
- `Prediction/ScheduleSaturation`: constructed conditioned classical/quantum sources, first saturation and minimality, persistence and clamped Hawking mismatch on the complete emission tail. Classical/quantum terminal values are derived rather than supplied.
- `Examples/ScheduleControls`: earlier mismatch before saturation on a two-qubit identity schedule; an actual nonempty one-qubit Hadamard/Bell-diary schedule with entropy `0,1,1`, empty post-saturation emission interval and absorbing bounded clock.

- `Evaporation/{GateTransport,ScheduleCompiler}`: primitive and word matrix transport under relabeling/identity extension; flat named-wire schedule compilation with exact cumulative-matrix equality, active-hole support legality and terminal list absorption.
- `Evaporation/ScheduleWireBridge`: full density equality between the flat wire circuit and the schedule's product-register evolution at the moving cut; actual radiation readout return and product-source marginal adapter.
- `Prediction/ScheduleCatalogs`: constructed classical/quantum schedule preparations, actual label-independent entropy, native microkernel observation pushforward, clock-retaining zero-intrinsic/loss return and total true kernels attaining zero loss with all terminal rows absorbing.
- `Examples/CompilerControls`: actual H/CX Bell schedule compiles to the original Bell word, has entropy `0,1,0` and absorbs; hiding the clock while mixing times zero and two gives a proved positive scalar entropy deficit.

- `Evaporation/{PauliTrace,StabilizerExpansion}`: actual phase-sensitive tensor trace, full Z-word zero-density expansion, transported complete signed-Pauli state interpretation and Hilbert–Schmidt orthogonality for every typed Clifford word.
- `Evaporation/{OrthogonalPurity,StabilizerCut,StabilizerRank}`: actual cut expansion/purity supported-count return; constructed operator-local coefficient F2 submodule; power-of-two support cardinal, rank entropy formula and integrality. Rank and purity are derived, not fields of an input record.
- `Evaporation/StabilizerReturn` and `Prediction/StabilizerSchedule`: return to arbitrary named cuts and the original classical conditioned schedule; actual entropy has an integer value within the radiation grid at every clock.
- `Examples/StabilizerControls`: Bell density/rank/count/purity return, arbitrary zero-cut support rank and a sign-sensitive state control with equal scalar entropies.

- `Evaporation/{PauliArithmetic,BinaryTableau,GeneratorRows}`: full signed multiplication and label recovery, a constructed binary complement-restriction linear map, its support-kernel identity, generator row-span/range equality and rank–nullity entropy return.
- `Evaporation/{SignedTableau,TableauState}`: explicit named-wire signed row updates with full matrix conjugation and direct selected-bit formula proofs; ordered n-row products give the complete normalized actual density. The actual cut entropy is `r-(n-rank)` with mathematical row-span rank, constructed from the word.
- `Examples/TableauControls`: literal Bell XX/ZZ and X/Sdg signed rows, failed wrong-sign matrix recognition, Bell/empty-word restriction ranks and empty-cut boundaries.

- `Certificates/{PackedBits,PackedRank}`: bit decoding/XOR algebra, bounded injectivity and a structurally terminating packed column algorithm with general F2 finrank soundness.
- `Certificates/{CutRank,RankInput}`: compact complement-coordinate equivalence, actual entropy return from computed integer rank, executable numeric wire/gate/word decoding with exact round trips and source-aware numeric rank certificate acceptance soundness.
- `Examples/{PackedRankControls,RankInputControls}`: kernel-checked Bell/product/empty-cut returns and source/row/high-bit/slot/count/scalar/code/wire/self-CX/unused-field rejection controls.

- `Certificates/{PaddedCut,PhysicalInput,PhysicalMask}`: original zero-padded physical-coordinate span/rank return, actual AND/OR/shift mask laws, lossless physical gate source interpretation and a physical mask/source checker returning to the original full-word cut density.
- `Examples/PhysicalInputControls`: padded versus compact rows, non-prefix radiation, missing environment, outside masks, extra rows and empty-wire controls.
- `Examples/PhysicalSamples`: 49 generated, independently source/dense/literal-checked numeric inputs, each with kernel acceptance and actual entropy return. They cover all 13 original trajectory readouts and 36 Ref/E_F controls. `make reproduce-small` regenerates and checks these inputs before the stable-source audit.

- `Evaporation/{WordPreparation,BellFactorization,BellPreparation}`: actual typed Clifford preparation closure, full Bell factorization/normalization and constructed preparations for all finite computational basis and Bell registers. Witness selection is classical, without a runtime/cost bound.
- `Evaporation/ConditionedPreparation`: full-density preparation identities for the original classical/quantum conditioned sources and both formation purifications with separate Ref/E_F.
- `Evaporation/{PreparedEntropy,PreparedMarginals}`: actual prepended-word density/rank/integrality returns on arbitrary cuts and a complete environment trace returning integral readouts to the original formation averages.
- `Prediction/PreparedSchedule`: every original conditioned quantum legal schedule has a bounded integer readout at every clock, including absorption; the original classical theorem remains proved.
- `Examples/PreparationControls`: multi-register/empty/source/schedule instances and a proof that a mixed formation average cannot be a full zero-input unitary-prepared state.

Full packed signed execution interpretation, active-register/fresh-slot equivalence and complete total fixed-grid Hawking/island/ensemble-host returns remain open. The rank result is Rényi-2 under the execution contract, not a supplied full-spectrum/von Neumann theorem. Existing state constructors and previously proved quantum/formation laws retain their scopes. See `review/execution/current_axioms.json` for the latest audit; historical packet receipts are retained separately.

The initial machine used a copied dependency cache from the sibling's matching pinned build. The copy is owned here; `make source-check` checks every package revision and tracked-source cleanliness as well as the selected quantum source closure. Build caches are excluded from version control. Further sibling imports require their own complete source closure and hash manifest; the selected quantum bundle does not deliver the absent generic adequacy or compact-witness APIs.

The physical-source inputs use the original wire order and padded X/Z blocks. Source/literal equality is independently executed and hash-bound; it is not a general formal JSON parser/Python interpreter claim. P12 proves general full-density preparation witnesses for the original Lean conditioned-state constructors. It does not identify those classical selected words with a canonical Python execution order or bound their runtime/gate cost.
