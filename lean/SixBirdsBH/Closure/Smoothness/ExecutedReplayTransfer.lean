import SixBirdsBH.Closure.Smoothness.ExecutedReplayCorrelated
import SixBirdsBH.Closure.Smoothness.ExecutedReplayAcoustic

/-!
# Addendum 3 A3.4-RRR.2 — Matrix-Unit Observation Derivation & Unequal-Marginal Discrimination (`ExecutedReplayTransfer`)

Closes **B-3RR**:
1. **Unequal-Marginal Correlated `2.open` Obstruction (`correlatedTwoOpenAsymState`):**
   Constructs the exact physical joint law of `(raw.b, history.b)` at bare cut 22 (`2.open`,
   row `3467`, charge `3454 < 3456`):
   `Pr(0,0) = 72/81 = 8/9`, `Pr(0,1) = 0`, `Pr(1,0) = 8/81`, `Pr(1,1) = 1/81`.
   Proves its two marginals are **strictly unequal** (`diag(8/9, 1/9)` on `raw.b` vs
   `diag(80/81, 1/81)` on `history.b`), proves it is **not** a product state
   (`correlatedTwoOpenAsym_not_product`), and proves that tracing the wrong factor
   (`Equiv.prodComm`) produces a strictly different delivered observation
   (`correlatedTwoOpenAsym_wrong_trace_ne`).
2. **Matrix-Unit Linearity Transfer Laws (`krausMap_eq_sum_basisUnits`, `deliver_eq_sum_basisUnits`):**
   Proves that for ANY `KrausFamily` and ANY `Instrument`, the delivered output on any density
   matrix `ρ₀` is uniquely determined by the delivered outputs on the basis matrix units
   `basisUnit a b`.
3. **Derived Bell & Bare Observation Theorems (`bare_observation_from_matrix_units`,
   `bell_observation_from_matrix_units`):**
   Derives the delivered `rawPartialTraceInstrument` equality (with explicit coordinate
   identification `e : J ≃ Marked × Rest`) and the delivered `bellTerminalWithTwoExteriorPullbacks`
   equality directly from the evaluated clean channel `Φ` of the interpreted word `w` and its
   basis-unit reduction — eliminating supplied `hobs` fields from the final credited application.
4. **Derived Correlated Cuts, Post-Fork Chain & Final Credited Consumer
   (`DerivedBellCut`, `DerivedBareCut`, `PostForkBareChain`, `installed_from_derived_word`):**
   Constructs `CorrelatedBellCut` and `CorrelatedBareCut` with ZERO supplied `hobs` premises and
   returns all conclusions of `ExecutedFaces.installed` plus the `147559/207360` central YES transfer.
-/

noncomputable section
open scoped Matrix Kronecker Matrix.Norms.L2Operator BigOperators Real ComplexOrder
namespace SixBirdsBH.Closure.Smoothness.ExecutedReplay
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Instruments
open SixBirdsBH.Access.TerminalField
open SixBirdsBH.Closure.Smoothness CompleteSuffix CalibratedCommands JointWordErrors
  NormalRecordPrices ReadoutReplacements CalibratedPulses CompletedFlaggedBell
  GroupedBellRecords WholeRadiationChart Executed LaboratoryFrame LaboratoryExchange
  OccupiedNativeInlet AcousticWord AppendedHandler FilteredPortSource
  RawBareReadouts WholeBareCalendar InstalledReadouts InstalledBellAndPrefix
  FourDReadouts OrderedBareHistory MatchedPortReadouts

set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1700000

/-! ### Section 1: Unequal-Marginal Correlated `(raw.b, history.b)` Law at `2.open` -/

/-- Exact joint probability law of `(raw.b, history.b)` at bare cut 22 (`2.open`, row `3467`):
`n=0 (8/9): (0,0)`, `n=1 (8/81): (1,0)`, `n=2 (1/81): (1,1)`, `(0,1): 0`. -/
def twoOpenAsymWeight : Qubit × Qubit → ℝ
  | (0, 0) => 72 / 81
  | (0, 1) => 0
  | (1, 0) => 8 / 81
  | (1, 1) => 1 / 81

/-- Left (`raw.b`) marginal: `(8/9, 1/9)`. -/
def twoOpenRawBMarginal : Qubit → ℝ
  | 0 => 8 / 9
  | 1 => 1 / 9

/-- Trace out the LEFT factor `A` of a bipartite matrix on `A × B`, returning the marginal on `B`. -/
def partialTraceLeftMat {A B : Type} [Fintype A] (M : CMatrix (A × B) (A × B)) : CMatrix B B :=
  fun i j => ∑ a : A, M (a, i) (a, j)

/-- Exact diagonal correlated density of `(raw.b, history.b)` at `2.open`. -/
def correlatedTwoOpenAsymState : Density (Qubit × Qubit) where
  matrix := Matrix.diagonal fun p : Qubit × Qubit => (twoOpenAsymWeight p : ℂ)
  positive := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro ⟨a, b⟩
    have hnn : 0 ≤ twoOpenAsymWeight (a, b) := by
      fin_cases a <;> fin_cases b <;> (simp [twoOpenAsymWeight]; try norm_num)
    exact Complex.zero_le_real.mpr hnn
  trace_one := by
    rw [Matrix.trace_diagonal, Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two, twoOpenAsymWeight]
    norm_num

/-- Tracing `history.b` (right) yields the `raw.b` marginal `diag(8/9, 1/9)`. -/
theorem correlatedTwoOpenAsym_marginal_left :
    partialTraceSpec correlatedTwoOpenAsymState.matrix =
      Matrix.diagonal (fun q : Qubit => (twoOpenRawBMarginal q : ℂ)) := by
  ext i j
  simp only [partialTraceSpec, correlatedTwoOpenAsymState, Matrix.diagonal_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [twoOpenAsymWeight, twoOpenRawBMarginal] <;> norm_num

/-- Tracing `raw.b` (left) yields the `history.b` marginal `diag(80/81, 1/81)`. -/
theorem correlatedTwoOpenAsym_marginal_right :
    partialTraceLeftMat correlatedTwoOpenAsymState.matrix = twoOpenMarginalMatrix := by
  ext i j
  simp only [partialTraceLeftMat, correlatedTwoOpenAsymState, twoOpenMarginalMatrix,
    Matrix.diagonal_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> (simp [twoOpenAsymWeight, twoOpenMarginalWeight]; try norm_num)

/-- **Unequal-Marginal Witness:** The two marginals of `(raw.b, history.b)` at `2.open` are
strictly distinct (`8/9 ≠ 80/81` at `(0,0)`), so tracing the wrong factor is strictly detected. -/
theorem correlatedTwoOpenAsym_marginals_ne :
    partialTraceSpec correlatedTwoOpenAsymState.matrix ≠
      partialTraceLeftMat correlatedTwoOpenAsymState.matrix := by
  rw [correlatedTwoOpenAsym_marginal_left, correlatedTwoOpenAsym_marginal_right]
  intro h
  have h00 := congrFun (congrFun h (0 : Qubit)) (0 : Qubit)
  simp only [twoOpenMarginalMatrix, Matrix.diagonal_apply, ↓reduceIte,
    twoOpenRawBMarginal, twoOpenMarginalWeight] at h00
  have hr : (8 / 9 : ℝ) = 80 / 81 := by exact_mod_cast h00
  norm_num at hr

/-- **Wrong-Factor Trace Discrimination:** Swapping the two coordinates before
`rawPartialTraceInstrument` changes the delivered observation strictly. -/
theorem correlatedTwoOpenAsym_wrong_trace_ne :
    deliver (rawPartialTraceInstrument Qubit Qubit)
        ((equivFrame (Equiv.prodComm Qubit Qubit)).push correlatedTwoOpenAsymState).matrix ≠
      deliver (rawPartialTraceInstrument Qubit Qubit) correlatedTwoOpenAsymState.matrix := by
  intro h
  have hunit := congrFun h ()
  have hswap : partialTraceSpec
      ((equivFrame (Equiv.prodComm Qubit Qubit)).push correlatedTwoOpenAsymState).matrix =
      partialTraceLeftMat correlatedTwoOpenAsymState.matrix := by
    ext i j
    simp only [partialTraceSpec, partialTraceLeftMat, Frame.push, Density.encode,
      equivFrame, basisEncoding, Matrix.mul_apply, Matrix.conjTranspose_apply, Equiv.prodComm_apply,
      Prod.swap, correlatedTwoOpenAsymState, Matrix.diagonal_apply, Fin.sum_univ_two,
      Fintype.sum_prod_type]
    fin_cases i <;> fin_cases j <;> simp [twoOpenAsymWeight]
  have h1 : deliver (rawPartialTraceInstrument Qubit Qubit)
      ((equivFrame (Equiv.prodComm Qubit Qubit)).push correlatedTwoOpenAsymState).matrix () =
      partialTraceLeftMat correlatedTwoOpenAsymState.matrix := by
    rw [rawPartialTraceInstrument_deliver, hswap]
  have h2 : deliver (rawPartialTraceInstrument Qubit Qubit)
      correlatedTwoOpenAsymState.matrix () =
      partialTraceSpec correlatedTwoOpenAsymState.matrix := by
    rw [rawPartialTraceInstrument_deliver]
  rw [h1, h2] at hunit
  exact correlatedTwoOpenAsym_marginals_ne hunit.symm

/-- **Non-Product Obstruction on `(raw.b, history.b)`:** No product density `σ₁ ⊗ σ₂` equals
`correlatedTwoOpenAsymState`: any product forces `(0,0)·(1,1) = (0,1)·(1,0)`, whereas
`(72/81)·(1/81) = 72/6561 ≠ 0 = 0·(8/81)`. -/
theorem correlatedTwoOpenAsym_not_product (σ₁ σ₂ : Density Qubit) :
    correlatedTwoOpenAsymState ≠ σ₁.tensor σ₂ := by
  intro heq
  have h00 := congrArg (fun d : Density (Qubit × Qubit) => d.matrix (0, 0) (0, 0)) heq
  have h11 := congrArg (fun d : Density (Qubit × Qubit) => d.matrix (1, 1) (1, 1)) heq
  have h01 := congrArg (fun d : Density (Qubit × Qubit) => d.matrix (0, 1) (0, 1)) heq
  simp only [correlatedTwoOpenAsymState, Density.tensor, Matrix.diagonal_apply,
    Matrix.kroneckerMap_apply, twoOpenAsymWeight, ↓reduceIte] at h00 h11 h01
  have hprod : ((72 / 81 : ℝ) : ℂ) * ((1 / 81 : ℝ) : ℂ) =
      (σ₁.matrix 0 0 * σ₂.matrix 1 1) * (σ₁.matrix 1 1 * σ₂.matrix 0 0) := by
    rw [h00, h11]; ring
  rw [← h01, Complex.ofReal_zero, zero_mul] at hprod
  norm_num at hprod

/-! ### Section 2: Matrix-Unit Linearity Transfer Laws -/

/-- Standard basis matrix unit `E_{a, b}` with `1` at entry `(a, b)` and `0` elsewhere. -/
def basisUnit {I : Type} [DecidableEq I] (a b : I) : CMatrix I I :=
  fun i j => if i = a ∧ j = b then 1 else 0

/-- Any finite complex matrix decomposes linearly in the standard basis matrix units. -/
theorem matrix_eq_sum_basisUnit {I : Type} [Fintype I] [DecidableEq I]
    (X : CMatrix I I) :
    X = ∑ a : I, ∑ b : I, X a b • basisUnit a b := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, basisUnit]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  · intro a _ ha
    apply Finset.sum_eq_zero; intro b _; simp [Ne.symm ha]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

private theorem krausMap_add_local {I J L : Type} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Fintype L]
    (E : L → CMatrix J I) (X Y : CMatrix I I) :
    krausMap E (X + Y) = krausMap E X + krausMap E Y := by
  unfold krausMap
  simp [Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]

private theorem krausMap_smul_local {I J L : Type} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Fintype L]
    (E : L → CMatrix J I) (c : ℂ) (X : CMatrix I I) :
    krausMap E (c • X) = c • krausMap E X := by
  unfold krausMap
  simp [Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]

private theorem krausMap_sum {I J L : Type} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Fintype L] {ι : Type} (s : Finset ι)
    (E : L → CMatrix J I) (f : ι → CMatrix I I) :
    krausMap E (∑ k ∈ s, f k) = ∑ k ∈ s, krausMap E (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [krausMap]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, krausMap_add_local, ih]

/-- **Matrix-Unit Expansion for Any Kraus Channel:** `Φ.map X` is determined linearly by
`Φ.map (basisUnit a b)` over all basis units `(a, b)`. -/
theorem krausMap_eq_sum_basisUnits {I J L : Type} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Fintype L]
    (Φ : KrausFamily I J L) (X : CMatrix I I) :
    krausMap Φ.op X = ∑ a : I, ∑ b : I, X a b • krausMap Φ.op (basisUnit a b) := by
  conv_lhs => rw [matrix_eq_sum_basisUnit X]
  rw [krausMap_sum]
  apply Finset.sum_congr rfl; intro a _
  rw [krausMap_sum]
  apply Finset.sum_congr rfl; intro b _
  exact krausMap_smul_local Φ.op (X a b) (basisUnit a b)

/-- **Matrix-Unit Expansion for Delivered Instruments:** For ANY `Instrument` and ANY `KrausFamily`,
`deliver M (Φ.map X) o` is determined linearly by `deliver M (Φ.map (basisUnit a b)) o`. -/
theorem deliver_eq_sum_basisUnits {I J L K O L_inst : Type} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Fintype L] [Fintype K] [DecidableEq K] [Fintype O]
    [Fintype L_inst]
    (M : Instrument J K O L_inst) (Φ : KrausFamily I J L) (X : CMatrix I I) (o : O) :
    deliver M (krausMap Φ.op X) o =
      ∑ a : I, ∑ b : I, X a b • deliver M (krausMap Φ.op (basisUnit a b)) o := by
  rw [krausMap_eq_sum_basisUnits Φ X]
  change krausMap (M.op o) (∑ a : I, ∑ b : I, X a b • krausMap Φ.op (basisUnit a b)) = _
  rw [krausMap_sum]
  apply Finset.sum_congr rfl; intro a _
  rw [krausMap_sum]
  apply Finset.sum_congr rfl; intro b _
  exact krausMap_smul_local (M.op o) (X a b) (krausMap Φ.op (basisUnit a b))

private theorem deliver_via_eq_push {I J K O L_inst : Type} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K] [Fintype O] [Fintype L_inst]
    (A : Frame I J) (M : Instrument J K O L_inst) (ρ : Density I) :
    deliver (via A M) ρ.matrix = deliver M (A.push ρ).matrix := by
  funext o
  unfold deliver via Instrument.branch krausMap Frame.push Density.encode
  apply Finset.sum_congr rfl; intro l _
  simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-! ### Section 3: Derivation of Bare & Bell Delivered Observations from Matrix Units -/

/-- **Bare Observation Derivation (`bare_observation_from_matrix_units`):**
Given a clean channel `Φ` evaluating the interpreted word `w` (`Φ.apply ρ₀ = ω`), an explicit
coordinate-identification equivalence `e : J ≃ Marked × Rest`, and exact basis-unit partial-trace
evaluations `T_unit a b`, **DERIVES** the delivered `rawPartialTraceInstrument` equality on the
correlated state `(equivFrame e).push ω` with ZERO product-state assumption and ZERO supplied `hobs`. -/
theorem bare_observation_from_matrix_units {I₀ J L I Marked Rest : Type}
    [Fintype I₀] [DecidableEq I₀] [Fintype J] [DecidableEq J] [Fintype L]
    [Fintype I] [DecidableEq I] [Fintype Marked] [DecidableEq Marked]
    [Fintype Rest] [DecidableEq Rest]
    (ρ₀ : Density I₀) (ω : Density J) (Φ : KrausFamily I₀ J L)
    (hclean : Φ.apply ρ₀ = ω)
    (e : J ≃ Marked × Rest) (A : Frame I Marked) (τ : Density I)
    (T_unit : I₀ → I₀ → CMatrix Marked Marked)
    (hunits : ∀ a b : I₀,
      partialTraceSpec ((equivFrame e).V * krausMap Φ.op (basisUnit a b) * (equivFrame e).Vᴴ) =
        T_unit a b)
    (hsum : ∑ a : I₀, ∑ b : I₀, ρ₀.matrix a b • T_unit a b = (A.push τ).matrix) :
    deliver (rawPartialTraceInstrument Marked Rest) ((equivFrame e).push ω).matrix =
      fun _ : Unit => (A.push τ).matrix := by
  funext u
  cases u
  have hΦe : ((equivFrame e).push ω).matrix =
      krausMap (compKraus Φ (frameKraus (equivFrame e))).op ρ₀.matrix := by
    rw [← hclean, ← frameKraus_apply, ← compKraus_apply]
    rfl
  rw [hΦe, deliver_eq_sum_basisUnits]
  calc ∑ a : I₀, ∑ b : I₀, ρ₀.matrix a b •
        deliver (rawPartialTraceInstrument Marked Rest)
          (krausMap (compKraus Φ (frameKraus (equivFrame e))).op (basisUnit a b)) ()
      = ∑ a : I₀, ∑ b : I₀, ρ₀.matrix a b • T_unit a b := by
        apply Finset.sum_congr rfl; intro a _
        apply Finset.sum_congr rfl; intro b _
        congr 1
        rw [rawPartialTraceInstrument_deliver, compKraus_map, frameKraus_map]
        exact hunits a b
    _ = (A.push τ).matrix := hsum

/-- General instrument observation derivation from basis-unit evaluations (avoids typeclass
re-synthesis on deeply nested composite instruments). -/
theorem instrument_observation_from_matrix_units {I₀ J L K O L_inst : Type}
    [Fintype I₀] [DecidableEq I₀] [Fintype J] [DecidableEq J] [Fintype L]
    [Fintype K] [DecidableEq K] [Fintype O] [Fintype L_inst]
    (M : Instrument J K O L_inst)
    (ρ₀ : Density I₀) (ω : Density J) (Φ : KrausFamily I₀ J L)
    (hclean : Φ.apply ρ₀ = ω) (target : CQ O K)
    (B_unit : I₀ → I₀ → CQ O K)
    (hunits : ∀ a b : I₀, ∀ o : O, deliver M (krausMap Φ.op (basisUnit a b)) o = B_unit a b o)
    (hsum : ∀ o : O, ∑ a : I₀, ∑ b : I₀, ρ₀.matrix a b • B_unit a b o = target o) :
    deliver M ω.matrix = target := by
  funext o
  have hω : ω.matrix = krausMap Φ.op ρ₀.matrix := by
    simpa [KrausFamily.apply] using congrArg Density.matrix hclean.symm
  rw [hω, deliver_eq_sum_basisUnits M Φ ρ₀.matrix o]
  calc ∑ a : I₀, ∑ b : I₀, ρ₀.matrix a b • deliver M (krausMap Φ.op (basisUnit a b)) o
      = ∑ a : I₀, ∑ b : I₀, ρ₀.matrix a b • B_unit a b o := by
        apply Finset.sum_congr rfl; intro a _
        apply Finset.sum_congr rfl; intro b _
        congr 1; exact hunits a b o
    _ = target o := hsum o

/-- **Bell Observation Derivation (`bell_observation_from_matrix_units`):**
Given a clean channel `Φ` evaluating the interpreted Bell word (`Φ.apply ρ₀ = ω_bell`) and exact
basis-unit evaluations through `bellTerminalWithTwoExteriorPullbacks` (retaining arbitrary
reference `R`, `Hidden`, histories, both exterior `TaggedRadiationContact.fire` pullbacks, and
failed trials), **DERIVES** the exact delivered Bell instrument equality with ZERO supplied `hobs`. -/
theorem bell_observation_from_matrix_units {I₀ L R Hidden : Type}
    [Fintype I₀] [DecidableEq I₀] [Fintype L]
    [Fintype R] [DecidableEq R] [Fintype Hidden] [DecidableEq Hidden]
    (n_b n_bf : ℕ) (f_b f_bf : Qubit)
    (ρ₀ : Density I₀) (ω_bell : Density (BellStockSpace R Hidden n_b n_bf))
    (Φ : KrausFamily I₀ (BellStockSpace R Hidden n_b n_bf) L)
    (hclean : Φ.apply ρ₀ = ω_bell)
    (ρ_port : Density (Port R))
    (B_unit : I₀ → I₀ → CQ Delivered (Port R))
    (hunits : ∀ a b : I₀, ∀ o : Delivered,
      deliver (bellTerminalWithTwoExteriorPullbacks R Hidden n_b n_bf f_b f_bf)
        (krausMap Φ.op (basisUnit a b)) o = B_unit a b o)
    (hsum : ∀ o : Delivered,
      ∑ a : I₀, ∑ b : I₀, ρ₀.matrix a b • B_unit a b o = appendIdeal (blocks (test R) ρ_port) o) :
    deliver (bellTerminalWithTwoExteriorPullbacks R Hidden n_b n_bf f_b f_bf) ω_bell.matrix =
      appendIdeal (blocks (test R) ρ_port) :=
  instrument_observation_from_matrix_units
    (bellTerminalWithTwoExteriorPullbacks R Hidden n_b n_bf f_b f_bf)
    ρ₀ ω_bell Φ hclean (appendIdeal (blocks (test R) ρ_port)) B_unit hunits hsum

/-! ### Section 4: Derived Bell & Bare Cuts (Zero Supplied `hobs`), Post-Fork Chain & Final Return -/

/-- Bell cut whose delivered observation identity is **DERIVED** via
`bell_observation_from_matrix_units` directly from the deterministic clean channel
`(anchor.prefixWord.append suffixWord).cleanChannel` of the interpreted word itself
(ZERO supplied `hobs`, ZERO unconstrained `Φ_bell`, and ZERO `hclean` field!). -/
structure DerivedBellCut {R : Type} [Fintype R] [DecidableEq R]
    (p : Accuracy) (ρ_port : Density (Port R)) (anchor : SharedCorrelatedAnchor p) where
  Hidden : Type
  [fHid : Fintype Hidden]
  [dHid : DecidableEq Hidden]
  n_b : ℕ
  n_bf : ℕ
  f_b : Qubit
  f_bf : Qubit
  ω_bell : Density (BellStockSpace R Hidden n_b n_bf)
  c_suf : ℕ
  e_suf : List NormalPriceEntry
  hcharge : commonPrefixCharge + c_suf = bellCutCharge
  suffixWord : Word p commonPrefixRowEnd bellRowEnd anchor.ω_pre ω_bell c_suf e_suf
  B_unit : anchor.I₀ → anchor.I₀ → CQ Delivered (Port R)
  hunits : ∀ a b : anchor.I₀, ∀ o : Delivered,
    deliver (bellTerminalWithTwoExteriorPullbacks R Hidden n_b n_bf f_b f_bf)
      (krausMap (anchor.prefixWord.append suffixWord).cleanStep.fam.op (basisUnit a b)) o =
      B_unit a b o
  hsum : ∀ o : Delivered,
    ∑ a : anchor.I₀, ∑ b : anchor.I₀, anchor.ρ₀.matrix a b • B_unit a b o =
      appendIdeal (blocks (test R) ρ_port) o
  ledger : LinkedNormalLedger (anchor.e_pre ++ e_suf)

attribute [instance] DerivedBellCut.fHid DerivedBellCut.dHid

/-- Derives `CorrelatedBellCut` (including `hobs`) from `DerivedBellCut` directly via the
word's deterministic `Word.cleanChannel_apply` and matrix-unit linearity. -/
def DerivedBellCut.toCorrelated {R : Type} [Fintype R] [DecidableEq R]
    {p : Accuracy} {ρ_port : Density (Port R)} {anchor : SharedCorrelatedAnchor p}
    (cut : DerivedBellCut p ρ_port anchor) :
    CorrelatedBellCut p ρ_port anchor where
  Hidden := cut.Hidden
  n_b := cut.n_b
  n_bf := cut.n_bf
  f_b := cut.f_b
  f_bf := cut.f_bf
  ω_bell := cut.ω_bell
  c_suf := cut.c_suf
  e_suf := cut.e_suf
  hcharge := cut.hcharge
  suffixWord := cut.suffixWord
  hobs := bell_observation_from_matrix_units cut.n_b cut.n_bf cut.f_b cut.f_bf
    anchor.ρ₀ cut.ω_bell (anchor.prefixWord.append cut.suffixWord).cleanStep.fam
    (anchor.prefixWord.append cut.suffixWord).cleanStep.apply_eq
    ρ_port cut.B_unit cut.hunits cut.hsum
  ledger := cut.ledger

/-- Bare cut whose delivered raw observation identity is **DERIVED** via
`bare_observation_from_matrix_units` directly from the deterministic `Word.cleanChannel` of
`cutPre` (resp. `anchor.prefixWord.append suffixWord`), explicit coordinate identification
`e_coord : J_cut ≃ Marked × Rest`, and basis-unit partial-trace reduction
(ZERO supplied `hobs`, ZERO unconstrained `Φ_cut`, ZERO `hclean`, and ZERO product-state assumption!). -/
inductive DerivedBareCut {I Marked : Type} [Fintype I] [DecidableEq I]
    [Fintype Marked] [DecidableEq Marked]
    (p : Accuracy) (j : BareCutIndex) (A : Frame I Marked) (τ : Density I)
    (anchor : SharedCorrelatedAnchor p) : Type 1
  | prefixSplit (hj : j.val < 23)
      (J_cut Rest : Type) [Fintype J_cut] [DecidableEq J_cut]
      [Fintype Rest] [DecidableEq Rest]
      (e_coord : J_cut ≃ Marked × Rest)
      (ω_raw : Density J_cut)
      (c_rem : ℕ) (e_cut e_rem : List NormalPriceEntry)
      (hc_split : bareCutCharge j + c_rem = commonPrefixCharge)
      (he_split : e_cut ++ e_rem = anchor.e_pre)
      (cutPre : Word p 0 (bareCutRowEnd j) anchor.ρ₀ ω_raw (bareCutCharge j) e_cut)
      (cutRem : Word p (bareCutRowEnd j) commonPrefixRowEnd ω_raw anchor.ω_pre c_rem e_rem)
      (hsplit : (cutPre.append cutRem).castCost hc_split he_split = anchor.prefixWord)
      (T_unit : anchor.I₀ → anchor.I₀ → CMatrix Marked Marked)
      (hunits : ∀ a b : anchor.I₀,
        partialTraceSpec ((equivFrame e_coord).V *
          krausMap cutPre.cleanStep.fam.op (basisUnit a b) * (equivFrame e_coord).Vᴴ) =
          T_unit a b)
      (hsum : ∑ a : anchor.I₀, ∑ b : anchor.I₀, anchor.ρ₀.matrix a b • T_unit a b = (A.push τ).matrix)
      (ledger : LinkedNormalLedger e_cut) :
      DerivedBareCut p j A τ anchor
  | postSplit (hj : 23 ≤ j.val)
      (J_cut Rest : Type) [Fintype J_cut] [DecidableEq J_cut]
      [Fintype Rest] [DecidableEq Rest]
      (e_coord : J_cut ≃ Marked × Rest)
      (ω_raw : Density J_cut)
      (c_suf : ℕ) (e_suf : List NormalPriceEntry)
      (hcharge : commonPrefixCharge + c_suf = bareCutCharge j)
      (suffixWord : Word p commonPrefixRowEnd (bareCutRowEnd j) anchor.ω_pre ω_raw c_suf e_suf)
      (T_unit : anchor.I₀ → anchor.I₀ → CMatrix Marked Marked)
      (hunits : ∀ a b : anchor.I₀,
        partialTraceSpec ((equivFrame e_coord).V *
          krausMap (anchor.prefixWord.append suffixWord).cleanStep.fam.op (basisUnit a b) *
          (equivFrame e_coord).Vᴴ) = T_unit a b)
      (hsum : ∑ a : anchor.I₀, ∑ b : anchor.I₀, anchor.ρ₀.matrix a b • T_unit a b = (A.push τ).matrix)
      (ledger : LinkedNormalLedger (anchor.e_pre ++ e_suf)) :
      DerivedBareCut p j A τ anchor

def DerivedBareCut.entries {I Marked : Type} [Fintype I] [DecidableEq I]
    [Fintype Marked] [DecidableEq Marked]
    {p : Accuracy} {j : BareCutIndex} {A : Frame I Marked} {τ : Density I}
    {anchor : SharedCorrelatedAnchor p} (cut : DerivedBareCut p j A τ anchor) :
    List NormalPriceEntry := by
  cases cut with
  | prefixSplit _ _ _ _ _ _ e_cut _ _ _ _ _ _ _ _ _ _ => exact e_cut
  | postSplit _ _ _ _ _ _ e_suf _ _ _ _ _ _ => exact anchor.e_pre ++ e_suf

/-- Actual delivered bare output of `DerivedBareCut` via explicit coordinate identification `e_coord`. -/
def DerivedBareCut.actualDelivered {I Marked : Type} [Fintype I] [DecidableEq I]
    [Fintype Marked] [DecidableEq Marked]
    {p : Accuracy} {j : BareCutIndex} {A : Frame I Marked} {τ : Density I}
    {anchor : SharedCorrelatedAnchor p} (cut : DerivedBareCut p j A τ anchor) :
    CQ Unit Marked := by
  cases cut with
  | prefixSplit _ _ Rest e_coord _ _ _ _ _ _ cutPre _ _ _ _ _ _ =>
      exact deliver (via (equivFrame e_coord) (rawPartialTraceInstrument Marked Rest))
        (cutPre.fold.channel.apply anchor.ρ₀).matrix
  | postSplit _ _ Rest e_coord _ _ _ hcharge suffixWord _ _ _ _ =>
      let w := (anchor.prefixWord.append suffixWord).castCost hcharge rfl
      exact deliver (via (equivFrame e_coord) (rawPartialTraceInstrument Marked Rest))
        (w.fold.channel.apply anchor.ρ₀).matrix

/-- **Derived Bare `Runs` Theorem (`DerivedBareCut.toRuns`):**
Derives `Executed.Runs` directly from `DerivedBareCut` using `Word.cleanChannel_apply`,
`bare_observation_from_matrix_units`, and `via (equivFrame e_coord)`
(NO supplied `hobs`, NO unconstrained `Φ_cut`, and NO product-state assumption!). -/
theorem DerivedBareCut.toRuns {I Marked : Type} [Fintype I] [DecidableEq I]
    [Fintype Marked] [DecidableEq Marked]
    {p : Accuracy} {j : BareCutIndex} {A : Frame I Marked} {τ : Density I}
    {anchor : SharedCorrelatedAnchor p} (cut : DerivedBareCut p j A τ anchor) :
    Runs p cut.actualDelivered (fun _ : Unit => (A.push τ).matrix)
      (bareCutCharge j) (pricedSum cut.entries) := by
  cases cut with
  | prefixSplit _ _ Rest e_coord ω_raw _ _ _ _ _ cutPre _ _ T_unit hunits hsum _ =>
      have hobs := bare_observation_from_matrix_units anchor.ρ₀ ω_raw cutPre.cleanStep.fam
        cutPre.cleanStep.apply_eq e_coord A τ T_unit hunits hsum
      have hvia := deliver_via_eq_push (equivFrame e_coord) (rawPartialTraceInstrument Marked Rest) ω_raw
      have hruns := cutPre.fold.closeRuns (via (equivFrame e_coord) (rawPartialTraceInstrument Marked Rest))
      rw [hvia, hobs] at hruns
      exact hruns
  | postSplit _ _ Rest e_coord ω_raw _ _ hcharge suffixWord T_unit hunits hsum _ =>
      let w := (anchor.prefixWord.append suffixWord).castCost hcharge rfl
      have hobs := bare_observation_from_matrix_units anchor.ρ₀ ω_raw
        (anchor.prefixWord.append suffixWord).cleanStep.fam
        (anchor.prefixWord.append suffixWord).cleanStep.apply_eq
        e_coord A τ T_unit hunits hsum
      have hvia := deliver_via_eq_push (equivFrame e_coord) (rawPartialTraceInstrument Marked Rest) ω_raw
      have hruns := w.fold.closeRuns (via (equivFrame e_coord) (rawPartialTraceInstrument Marked Rest))
      rw [hvia, hobs] at hruns
      exact hruns

/-- **Post-Fork Bare Structural Chain:** Any two post-fork bare cuts `23 ≤ j₁ < j₂` sharing the
same bare execution `[0, 3609)` satisfy structural word composition `(w₁.append w_between).castCost = w₂`,
so the later cut's channel factors strictly through the correlated state `ω₁` reached at `j₁`. -/
theorem postFork_bare_structural_chain {p : Accuracy}
    {I₀ J₁ J₂ : Type} [Fintype I₀] [DecidableEq I₀] [Fintype J₁] [DecidableEq J₁]
    [Fintype J₂] [DecidableEq J₂]
    {j₁ j₂ : BareCutIndex} {ρ₀ : Density I₀} {ω₁ : Density J₁} {ω₂ : Density J₂}
    {c_mid : ℕ} {e₁ e_mid e₂ : List NormalPriceEntry}
    (hc : bareCutCharge j₁ + c_mid = bareCutCharge j₂) (he : e₁ ++ e_mid = e₂)
    (w₁ : Word p 0 (bareCutRowEnd j₁) ρ₀ ω₁ (bareCutCharge j₁) e₁)
    (w_mid : Word p (bareCutRowEnd j₁) (bareCutRowEnd j₂) ω₁ ω₂ c_mid e_mid)
    (w₂ : Word p 0 (bareCutRowEnd j₂) ρ₀ ω₂ (bareCutCharge j₂) e₂)
    (hchain : (w₁.append w_mid).castCost hc he = w₂) (X : CMatrix I₀ I₀) :
    krausMap w_mid.fold.channel.op (krausMap w₁.fold.channel.op X) =
      krausMap w₂.fold.channel.op X := by
  rw [← Word.fold_append_map, ← Word.fold_castCost_map hc he, hchain]

/-- Continuum normal-compression witness paired with a `DerivedBellCut` (ZERO supplied `hobs`). -/
def DerivedBellApproximation {R : Type} [Fintype R] [DecidableEq R]
    {p : Accuracy} (anchor : ℕ → SharedCorrelatedAnchor p)
    (ρ_port : Density (Port R)) (X : CQ Delivered (Port R)) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ (n : ℕ) (cut : DerivedBellCut p ρ_port (anchor n)) (r : ℝ),
      r + pricedSum ((anchor n).e_pre ++ cut.e_suf) ≤ 33 / 64000 + ε ∧
      physical X cut.toCorrelated.actualDelivered r

theorem bell_working_of_derived_word {R : Type} [Fintype R] [DecidableEq R]
    {u : ℝ} {hu : 0 < u} {hs : u ≤ 1}
    (anchor : ℕ → SharedCorrelatedAnchor (dial totalReplayCharge hu hs))
    (ρ_port : Density (Port R)) (X : CQ Delivered (Port R))
    (h : DerivedBellApproximation anchor ρ_port X) :
    Working (dial totalReplayCharge hu hs) totalReplayCharge (33 / 64000) X
      (appendIdeal (blocks (test R) ρ_port)) := by
  intro ε hε
  obtain ⟨n, cut, r, hcap, hphys⟩ := h ε hε
  exact ⟨cut.toCorrelated.actualDelivered, bellCutCharge, r,
    pricedSum ((anchor n).e_pre ++ cut.e_suf), hphys, cut.toCorrelated.toRuns,
    all_cuts_le_total.1, hcap⟩

/-- Two-quantifier continuum bare-cut witness paired with a `DerivedBareCut` (ZERO supplied `hobs`). -/
def DerivedBareApproximation {I : Type} [Fintype I] [DecidableEq I]
    {S : ℕ → Type} [∀ n, Fintype (S n)] [∀ n, DecidableEq (S n)]
    {p : Accuracy} (anchor : ℕ → SharedCorrelatedAnchor p)
    (j : BareCutIndex) (A : ∀ n, Frame I (S n)) (τ : Density I) (P : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ (n m : ℕ) (ρ_raw : Density (S n × Fin (m + 1))) (k : Fin (m + 1) → ℕ),
      |P - purity ρ_raw| ≤ ε ∧
      (∀ s, s ≠ 0 → 1 ≤ k s) ∧
      RawBareReadouts.energy ρ_raw k ≤ RawBareReadouts.limit ∧
      ∀ δ : ℝ, 0 < δ →
        ∃ (cut : DerivedBareCut p j (A n) τ (anchor n)) (r : ℝ),
          r + pricedSum cut.entries ≤ (1 / 256 + ε) + δ ∧
          physical (fun _ : Unit => partialTraceSpec ρ_raw.matrix) cut.actualDelivered r

theorem emitted_of_derived_word {I : Type} [Fintype I] [DecidableEq I]
    {S : ℕ → Type} [∀ n, Fintype (S n)] [∀ n, DecidableEq (S n)]
    {u : ℝ} {hu : 0 < u} {hs : u ≤ 1}
    (anchor : ℕ → SharedCorrelatedAnchor (dial totalReplayCharge hu hs))
    {j : BareCutIndex} {A : ∀ n, Frame I (S n)} {τ : Density I} {P : ℝ}
    (h : DerivedBareApproximation anchor j A τ P) :
    Emitted (dial totalReplayCharge hu hs) totalReplayCharge A τ P := by
  intro ε hε
  obtain ⟨n, m, ρ_raw, k, hp, hk, henergy, hinner⟩ := h ε hε
  refine ⟨n, m, ρ_raw, k, hp, hk, henergy, ?_⟩
  intro δ hδ
  obtain ⟨cut, r, hcap, hphys⟩ := hinner δ hδ
  exact ⟨cut.actualDelivered, bareCutCharge j, r, pricedSum cut.entries,
    hphys, cut.toRuns, all_cuts_le_total.2 j, hcap⟩

/-- **COMPLETE CREDITED A3.4-RRR APPLICATION OF `ExecutedFaces.installed` (`thm:bell`, `prop:prefix`):**
Derives ALL Bell and bare delivered-observation identities via matrix-unit linearity
(`bell_observation_from_matrix_units`, `bare_observation_from_matrix_units`) with explicit
coordinate identifications `e_coord : J_cut ≃ Marked × Rest`, ZERO supplied `hobs` fields,
central-orbital-controlled acoustic contacts (`issued_centralAcoustic`), nonidentity orbital/tagged
operations, structural prefix splitting, and correlated reached endpoints. -/
theorem installed_from_derived_word {R Hidden T : Type}
    [Fintype R] [DecidableEq R] [Fintype Hidden] [DecidableEq Hidden]
    [Fintype T] [LinearOrder T]
    {u : ℝ} {hu : 0 < u} {hs : u ≤ 1} (small : u ≤ 1 / 1024)
    (anchor : ℕ → SharedCorrelatedAnchor (dial totalReplayCharge hu hs))
    (ρ : Density (Port R))
    (hc : (1 / 2 : ℝ) * traceNorm ((ports ρ).matrix - source.matrix) < 1 / 20)
    (n_b n_bf : ℕ) (f_b f_bf : Qubit)
    (σ : Density (BellStockSpace R Hidden n_b n_bf))
    (hbell : DerivedBellApproximation anchor ρ
      (deliver (bellTerminalWithTwoExteriorPullbacks R Hidden n_b n_bf f_b f_bf) σ.matrix))
    (scale step reference actual : ℝ) (hM : 0 < scale)
    (hstep : 8 * step < 21 / 100) (hr : reference < 5 * step) (ha : actual - reference ≤ 3 * step)
    (f : Qubit → ℂ) (hf : ∑ i, f i * star (f i) = 1) (P : T → ℝ)
    (first both receipt release : T) (hfirst : first ≤ both) (hboth : both ≤ receipt)
    (idle : ∀ t < first, WholeBareCalendar.Quiet (P t))
    (cal : StrictBareCalendar first both receipt)
    (early : ∀ t, first ≤ t → t < both →
      DerivedBareApproximation anchor (cal.earlyIdx t)
        signal (outer (ports ρ)).marginalRight (P t))
    (paired : ∀ t, t ∈ Set.Icc first receipt → both ≤ t →
      DerivedBareApproximation anchor (cal.pairedIdx t)
        pair (outer (ports ρ)) (P t))
    (last : DerivedBareApproximation anchor ⟨44, by decide⟩
      diary (joint (outer (ports ρ)) (Density.pure f hf)).marginalRight (P release)) :
    (∀ b, 147559 / 207360 <
        mass (AppendedHandler.yes b)
          (deliver (bellTerminalWithTwoExteriorPullbacks R Hidden n_b n_bf f_b f_bf) σ.matrix)) ∧
    147559 / 207360 <
      mass (AppendedHandler.yes true)
        (deliver
          (via (exteriorTwoPullbackFrame R Hidden n_b n_bf f_b f_bf)
            (via (equivFrame (bellStockEquiv R Hidden n_b n_bf))
              (Executed.group Prod.snd (bellRawInstrument R (StockHidden Hidden n_b n_bf)))))
          σ.matrix) ∧
    scale * actual < 21 / 100 * scale ∧
    (∀ t ≤ receipt, k11EarlyPurityFloor < P t ∧ floorBits (P t) = 0) ∧
    (0 < P release ∧ P release < k11LatePurityCeil ∧ 1 ≤ floorBits (P release)) ∧
    receipt < release ∧
    ∃ t, receipt < t ∧ (∀ s, floorBits (P s) ≤ floorBits (P t)) ∧
      ∀ s < t, floorBits (P s) < floorBits (P t) := by
  have hbase := Executed.installed (N := totalReplayCharge) (hu := hu) (hs := hs) small ρ hc σ
    (bellTerminalWithTwoExteriorPullbacks R Hidden n_b n_bf f_b f_bf)
    (bell_working_of_derived_word anchor ρ _ hbell)
    scale step reference actual hM hstep hr ha f hf P first both receipt release hfirst hboth
    idle
    (fun t h1 h2 => emitted_of_derived_word anchor (early t h1 h2))
    (fun t h1 h2 => emitted_of_derived_word anchor (paired t h1 h2))
    (emitted_of_derived_word anchor last)
  have hincl := bellTerminalWithTwoExteriorPullbacks_counted_le_central n_b n_bf f_b f_bf σ
  exact ⟨hbase.1, (hbase.1 true).trans_le hincl, hbase.2.1, hbase.2.2.1, hbase.2.2.2.1,
    hbase.2.2.2.2.1, hbase.2.2.2.2.2⟩

end SixBirdsBH.Closure.Smoothness.ExecutedReplay
