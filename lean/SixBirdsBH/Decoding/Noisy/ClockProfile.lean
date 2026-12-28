import SixBirdsBH.Decoding.Noisy.FidelityReturn
import SixBirdsBH.Decoding.Noisy.LateReturn
import SixBirdsBH.Recovery.LogicalEncoding

/-! Exact tolerance-indexed recovery clocks for the same original H-prepared D1/F0/Z1 source. Actual complete-channel optima are quarter, (2+sqrt(2))/4 and one. The empty native cap-zero class at clock zero is kept separate. Full-emission inverse costs are literal for both preparations. Named authors this source, with Root final helper repair; component Source review is tracked separately.
Working source SHA256 ae6a829ab229c2770f41d8ed7c62aab142a38362e5c2ede2d90424024c50a398. -/
noncomputable section
set_option maxHeartbeats 1000000
open scoped BigOperators Matrix Kronecker ComplexOrder
namespace SixBirdsBH.Decoding.Noisy.ClockProfile
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Decoding
open SixBirdsBH.Research.WeakNoisyOriginal
open SixBirdsBH.Prediction
open SixBirdsBH.Decoding.Noisy.CodeReturn SixBirdsBH.Decoding.Noisy.FidelityReturn
universe u v

abbrev ZeroAccess := Selected (accessSet (order:=noisyOrder) (0 : EvaporationClock 2) ∅)

instance zeroAccessEmpty : IsEmpty ZeroAccess := ⟨by
  intro p
  have hz : accessSet (order:=noisyOrder) (0 : EvaporationClock 2) ∅ = ∅ :=
    accessSet_initial ∅
  have hempty : p.val ∈ (∅ : Finset NoisyPhysical) :=
    (congrArg (fun A : Finset NoisyPhysical => p.val ∈ A) hz).mp p.property
  exact Finset.notMem_empty p.val hempty⟩

def zeroAccessChart : Basis ZeroAccess ≃ Unit where
  toFun _ := ()
  invFun _ := zeroWord ZeroAccess
  left_inv _ := Subsingleton.elim _ _
  right_inv u := by cases u; rfl

/-- The original clock-zero radiation input, obtained from coherentInitial
through the actual cut, with only its unique empty-register value renamed. -/
def zeroInput : Density (Qubit × Unit) :=
  (referenceAccess (jointAt (noisySchedule true) 0 ∅)).reindex
    (Equiv.prodCongr noisyDiaryChart zeroAccessChart)

private theorem state_zero {P E : Type*} [Fintype P] [DecidableEq P]
    [Fintype E] [DecidableEq E] {n : ℕ} {order : P ≃ Fin n}
    (S : GateSchedule order) (ρ : Density (Basis P × E)) : S.state ρ 0 = ρ := by
  apply density_ext
  simp [GateSchedule.state,GateSchedule.cumulative,GateSchedule.compiled,
    placedWordMatrix,Density.encode,Matrix.one_kronecker_one]

private theorem single_formation_access {D Z : Type*}
    [Fintype D] [DecidableEq D] [Fintype Z] [DecidableEq Z]
    {n : ℕ} {order : ClassicalWires D (Fin 0) Z ≃ Fin n}
    (S : GateSchedule order) (clock : EvaporationClock n)
    (J : Finset (ClassicalWires D (Fin 0) Z)) :
    referenceAccess (jointAt S clock J) = conditionedAccess S clock J (default : Fin 0 → Bool) := by
  apply density_ext
  calc
    (referenceAccess (jointAt S clock J)).matrix =
      (Fintype.card (Fin 0 → Bool) : ℂ)⁻¹ •
        ∑ f,(conditionedAccess S clock J f).matrix := access_formation_average S clock J
    _ = _ := by
      have hc : (Fintype.card (Fin 0 → Bool) : ℂ) = 1 := by
        norm_num [Fintype.card_fun]
      rw [hc,inv_one,one_smul,Fintype.sum_unique]
      exact congrArg (fun f : Fin 0 → Bool => (conditionedAccess S clock J f).matrix)
        (Subsingleton.elim _ _)

private theorem conditioned_zero_reference {D F Z : Type*}
    [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]
    [Fintype Z] [DecidableEq Z] {n : ℕ} {order : ClassicalWires D F Z ≃ Fin n}
    (S : GateSchedule order) (J : Finset (ClassicalWires D F Z)) (f : F → Bool) :
    (conditionedAccess S 0 J f).marginalRight = maximallyMixed (Basis D) := by
  classical
  have hchoi := diaryPreparationChannel_choi (D:=D) (Z:=Z) f
  have hs := quantum_reference_marginal
    (diaryPreparationChannel (D:=D) (Z:=Z) f) (bellDensity (Basis D))
  rw [hchoi,bellDensity_marginal] at hs
  unfold conditionedAccess
  simp only [Fin.val_zero]
  rw [state_zero]
  have h := quantum_reference_marginal
    (traceFamily (physicalSelectionChart (accessSet (order:=order) (0 : EvaporationClock n) J)))
    ((quantumScheduleInitial (D:=D) (Z:=Z) f).reindex (Equiv.prodComm _ _))
  rw [traceFamily_reference,density_reindex_trans,physical_reference_selection_diagram] at h
  exact h.trans hs

theorem zero_input_reference : zeroInput.marginalRight = maximallyMixed Qubit := by
  have href : (referenceAccess (jointAt (noisySchedule true) 0 ∅)).marginalRight =
      maximallyMixed (Basis (Fin 1)) :=
    (congrArg Density.marginalRight (single_formation_access (noisySchedule true) 0 ∅)).trans
      (conditioned_zero_reference (noisySchedule true) ∅ default)
  rw [zeroInput,density_marginal_reindex_prod,href]
  apply density_ext
  ext r s
  simp [maximallyMixed,Density.reindex,noisyDiaryChart.symm.injective.eq_iff,
    Fintype.card_fun,Qubit,Function.comp_def,Matrix.diagonal_apply]

theorem zero_input_product :
    zeroInput = (maximallyMixed Qubit).tensor (basisState ()) := by
  apply density_ext
  ext ⟨r,u⟩ ⟨s,v⟩
  cases u
  cases v
  have h := congrArg (fun ρ : Density Qubit => ρ.matrix r s) zero_input_reference
  simpa [Density.marginalRight,partialTraceRight,Density.tensor,Matrix.kronecker_apply,
    basisState,Density.pure,Matrix.vecMulVec] using h

private theorem mixed_product_fidelity (σ : Density Qubit) :
    oneBellFidelity ((maximallyMixed Qubit).tensor σ) = 1/4 := by
  have ht := congrArg Complex.re σ.trace_one
  norm_num [Matrix.trace,Fin.sum_univ_succ,Qubit,Complex.add_re] at ht
  norm_num [oneBellFidelity,Density.tensor,Matrix.kronecker_apply,maximallyMixed,
    Matrix.trace,Matrix.mul_apply,Fintype.sum_prod_type,Fin.sum_univ_succ,
    bell_density_entry,Matrix.one_apply,Qubit,Complex.mul_re,Complex.add_re]
  linarith

/-- Every complete channel on the one-dimensional actual radiation input has
the same quarter overlap. This includes arbitrary finite private Kraus rank. -/
theorem every_zero_channel_quarter {K : Type*} [Fintype K]
    (M : KrausFamily Unit Qubit K) :
    oneBellFidelity ((M.withReference Qubit).apply zeroInput) = 1/4 := by
  have ho : (M.withReference Qubit).apply zeroInput =
      (maximallyMixed Qubit).tensor (M.apply (basisState ())) := by
    apply density_ext
    ext ⟨r,a⟩ ⟨s,b⟩
    rw [M.withReference_entry,zero_input_product]
    simp only [Density.tensor,Matrix.kronecker_apply,KrausFamily.apply,krausMap,
      Matrix.sum_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,Fintype.sum_unique,
      basisState,Density.pure,Matrix.vecMulVec_apply,Pi.star_apply,
      if_pos rfl,if_true,star_one,mul_one,PUnit.default_eq_unit]
    change (∑ k,M.op k a () * (maximallyMixed Qubit).matrix r s * star (M.op k b ())) =
      (maximallyMixed Qubit).matrix r s * (∑ k,M.op k a () * star (M.op k b ()))
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [ho,mixed_product_fidelity]

def zeroPreparation : KrausFamily Unit Qubit Unit :=
  isometryFamily (fun q _ => if q=0 then 1 else 0) (by
    ext u v
    cases u
    cases v
    norm_num [IsEncoding,Matrix.mul_apply,Matrix.conjTranspose_apply,
      Fin.sum_univ_succ,Qubit])

/-- At cap zero the actual empty radiation register has no selected diary wire,
at ANY instruction-depth bound. The all-channel quarter optimum is distinct. -/
theorem zero_native_cap_zero_empty (depth : ℕ) :
    ¬Nonempty (QuantumCode ZeroAccess (Fin 1) 0 depth) := by
  rintro ⟨⟨⟨a,w,out,handler⟩,chart⟩⟩
  rcases a with ⟨a,ha⟩
  cases a with
  | zero =>
    have p := (chart.symm (0 : Fin 1)).val
    change ZeroAccess at p
    exact isEmptyElim p
  | succ a => omega

/-- Actual terminal radiation of the same noisySchedule true, keeping the
entire physical register as decoder input and only renaming Ref's wire value. -/
def twoInput : Density (Qubit × Basis NoisyPhysical) :=
  (latePurifiedInput (noisySchedule true)).reindex
    (Equiv.prodCongr noisyDiaryChart (Equiv.refl _))

/- The original finite private Kraus index is reindexed while still generic
in the code. Specializing the channel never enumerates a concrete word type. -/
private def codeOutputCoordinates {W : Type u} {D : Type v}
    [Fintype W] [DecidableEq W] [Fintype D] [DecidableEq D]
    {cap depth : ℕ} (c : QuantumCode W D cap depth) (e : Basis D ≃ Qubit) :=
  (channelCoordinates (quantumCodeFamily c) (Equiv.refl _) e).toFin

private theorem codeOutputCoordinates_return {W : Type u} {D : Type v}
    [Fintype W] [DecidableEq W] [Fintype D] [DecidableEq D]
    {cap depth : ℕ} (c : QuantumCode W D cap depth) (e : Basis D ≃ Qubit)
    (ρ : Density (Basis D × Basis W)) :
    ((codeOutputCoordinates c e).withReference Qubit).apply
      (ρ.reindex (Equiv.prodCongr e (Equiv.refl _))) =
      (quantumCodeRun c ρ).reindex (Equiv.prodCongr e e) := by
  exact (KrausFamily.withReference_toFin Qubit
    (channelCoordinates (quantumCodeFamily c) (Equiv.refl _) e)
    (ρ.reindex (Equiv.prodCongr e (Equiv.refl _)))).trans
      ((channelCoordinates_reference (quantumCodeFamily c) (Equiv.refl _) e e ρ).trans
        (congrArg (fun σ : Density (Basis D × Basis D) =>
          σ.reindex (Equiv.prodCongr e e)) (quantumCodeFamily_run c ρ)))

def twoDecoder := codeOutputCoordinates (lateQuantumCode (noisySchedule true)) noisyDiaryChart

/-- The actual inverse code selects the original diary port. Both preparations
use zero ancillas and one charged T-family primitive; optional source H adds
one inverse gate. No Clifford-only zero-T bill is used. -/
theorem noisy_late_native_bill (prepH : Bool) :
    (lateQuantumCode (noisySchedule prepH)).1.1.val = 0 ∧
    multiGateDepth (lateQuantumCode (noisySchedule prepH)).1.2.1.val =
      (if prepH then 6 else 5) ∧
    multiMeasurementRounds (lateQuantumCode (noisySchedule prepH)).1.2.1.val = 0 ∧
    multiDepth (lateQuantumCode (noisySchedule prepH)).1.2.1.val =
      (if prepH then 6 else 5) ∧
    multiTCount (lateQuantumCode (noisySchedule prepH)).1.2.1.val = 1 ∧
    (lateQuantumCode (noisySchedule prepH)).1.2.2.1 =
      diarySet (D:=Fin 1) (F:=Fin 0) (Z:=Fin 1) := by
  have h := late_quantum_resources (noisySchedule prepH)
  refine ⟨h.1,?_,h.2.2.2.2.1,?_,?_,rfl⟩
  · change multiGateDepth (lateQuantumProgram (noisySchedule prepH)) = _
    rw [h.2.2.1,noisy_compiled_at_terminal]
    cases prepH <;> rfl
  · change multiDepth (lateQuantumProgram (noisySchedule prepH)) = _
    rw [h.2.1,noisy_compiled_at_terminal]
    cases prepH <;> rfl
  · change multiTCount (lateQuantumProgram (noisySchedule prepH)) = 1
    rw [h.2.2.2.2.2,noisy_compiled_at_terminal]
    cases prepH <;>
      norm_num [noisySourceWord,noisyWord,noisyCoupling,placedInverseWord,
        PlacedGate.inverse,PlacedGate.tCost,OneGate.inverse]

theorem two_decoder_returns :
    (twoDecoder.withReference Qubit).apply twoInput = bellDensity Qubit := by
  have h : quantumCodeRun (lateQuantumCode (noisySchedule true))
      (latePurifiedInput (noisySchedule true)) = bellDensity (Basis (Fin 1)) :=
    late_quantum_code_purified (noisySchedule true)
  calc
    _ = (quantumCodeRun (lateQuantumCode (noisySchedule true))
      (latePurifiedInput (noisySchedule true))).reindex
        (Equiv.prodCongr noisyDiaryChart noisyDiaryChart) :=
      codeOutputCoordinates_return (lateQuantumCode (noisySchedule true))
        noisyDiaryChart (latePurifiedInput (noisySchedule true))
    _ = (bellDensity (Basis (Fin 1))).reindex
      (Equiv.prodCongr noisyDiaryChart noisyDiaryChart) := congrArg
        (fun ρ => ρ.reindex (Equiv.prodCongr noisyDiaryChart noisyDiaryChart)) h
    _ = _ := bellDensity_reindex noisyDiaryChart

theorem every_two_channel_le_one {K : Type*} [Fintype K]
    (M : KrausFamily (Basis NoisyPhysical) Qubit K) :
    oneBellFidelity ((M.withReference Qubit).apply twoInput) ≤ 1 :=
  Counting.Fidelity.pure_fidelity_upper _ _ ⟨_,rfl⟩

/-- These are the actual three different radiation Hilbert spaces, not three
fresh sources. All three inputs below use noisySchedule true and J=empty. -/
def Carrier : Fin 3 → Type := Fin.cases Unit (Fin.cases Qubit (fun _ => Basis NoisyPhysical))

instance carrierFintype : (c : Fin 3) → Fintype (Carrier c) :=
  Fin.cases (inferInstance : Fintype Unit)
    (Fin.cases (inferInstance : Fintype Qubit)
      (fun _ => inferInstanceAs (Fintype (Basis NoisyPhysical))))
instance carrierDecidable : (c : Fin 3) → DecidableEq (Carrier c) :=
  Fin.cases (inferInstance : DecidableEq Unit)
    (Fin.cases (inferInstance : DecidableEq Qubit)
      (fun _ => inferInstanceAs (DecidableEq (Basis NoisyPhysical))))

def input : (c : Fin 3) → Density (Qubit × Carrier c) :=
  Fin.cases zeroInput (Fin.cases (qubitInput true) (fun _ => twoInput))

def optimum : Fin 3 → ℝ := Fin.cases (1/4) (Fin.cases noisyQ (fun _ => 1))

/-- Exact all-channel optima and actual attaining complete channels. The last
witness is the costed literal native inverse, transported by wire charts only. -/
theorem actual_clock_optimum (c : Fin 3) :
    (∀ (K : Type*) [Fintype K] (M : KrausFamily (Carrier c) Qubit K),
      oneBellFidelity ((M.withReference Qubit).apply (input c)) ≤ optimum c) ∧
    ∃ k : ℕ, ∃ M : KrausFamily (Carrier c) Qubit (Fin k),
      oneBellFidelity ((M.withReference Qubit).apply (input c)) = optimum c := by
  fin_cases c
  · constructor
    · intro K _ M
      exact le_of_eq (every_zero_channel_quarter M)
    · refine ⟨Fintype.card Unit,zeroPreparation.toFin,?_⟩
      rw [KrausFamily.withReference_toFin]
      exact every_zero_channel_quarter _
  · constructor
    · exact actual_qubit_optimum.1
    · refine ⟨Fintype.card Unit,(oneWordChannel [.h]).toFin,?_⟩
      rw [KrausFamily.withReference_toFin]
      exact actual_qubit_optimum.{0}.2
  · constructor
    · intro K _ M
      change oneBellFidelity ((M.withReference Qubit).apply twoInput) ≤ 1
      exact every_two_channel_le_one M
    · refine ⟨_,twoDecoder.toFin,?_⟩
      change oneBellFidelity ((twoDecoder.toFin.withReference Qubit).apply twoInput) = 1
      rw [KrausFamily.withReference_toFin,two_decoder_returns]
      exact bell_fidelity_one

/-- Existence of an unrestricted complete recovery channel at the ACTUAL cut.
No assertion that this class equals the native cap-zero code class is made. -/
def ApproxAt (c : Fin 3) (ε : ℝ) : Prop :=
  ∃ k : ℕ, ∃ M : KrausFamily (Carrier c) Qubit (Fin k),
    0 ≤ ε ∧ ε ≤ 1 ∧ 1-ε ≤ oneBellFidelity ((M.withReference Qubit).apply (input c))

theorem actual_clock_tolerance (c : Fin 3) (ε : ℝ) :
    ApproxAt c ε ↔ 0 ≤ ε ∧ ε ≤ 1 ∧ 1-optimum c ≤ ε := by
  constructor
  · rintro ⟨k,M,h0,h1,hf⟩
    have hu := (actual_clock_optimum c).1 (Fin k) M
    exact ⟨h0,h1,by linarith⟩
  · rintro ⟨h0,h1,he⟩
    obtain ⟨k,M,hm⟩ := (actual_clock_optimum.{0} c).2
    refine ⟨k,M,h0,h1,?_⟩
    rw [hm]
    linarith

def earliest (ε : ℝ) : Fin 3 := if 3/4 ≤ ε then 0 else if noisyP ≤ ε then 1 else 2

/-- The complete 0/1/2 clock profile, with both tolerance endpoints included.
The branch at ε=0 is the exact full-emission return, not an early approximation. -/
theorem earliest_clock_profile (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    ApproxAt (earliest ε) ε ∧
      ∀ c : Fin 3, c.val < (earliest ε).val → ¬ApproxAt c ε := by
  have hp : noisyP = 1-noisyQ := rfl
  by_cases he : 3/4 ≤ ε
  · rw [earliest,if_pos he]
    constructor
    · exact (actual_clock_tolerance 0 ε).mpr ⟨h0,h1,by norm_num [optimum]; linarith⟩
    · intro c hc
      omega
  · by_cases hep : noisyP ≤ ε
    · rw [earliest,if_neg he,if_pos hep]
      constructor
      · exact (actual_clock_tolerance 1 ε).mpr ⟨h0,h1,by simpa [optimum,hp] using hep⟩
      · intro c hc h
        have hc0 : c=0 := by apply Fin.ext; omega
        subst c
        have hh := (actual_clock_tolerance 0 ε).mp h
        norm_num [optimum] at hh
        linarith
    · rw [earliest,if_neg he,if_neg hep]
      constructor
      · apply (actual_clock_tolerance 2 ε).mpr
        refine ⟨h0,h1,?_⟩
        change (1 : ℝ)-1 ≤ ε
        linarith
      · intro c hc h
        fin_cases c
        · have hh := (actual_clock_tolerance 0 ε).mp h
          norm_num [optimum] at hh
          linarith
        · have hh := (actual_clock_tolerance 1 ε).mp h
          change 0 ≤ ε ∧ ε ≤ 1 ∧ 1-noisyQ ≤ ε at hh
          linarith
        · change (2 : ℕ) < 2 at hc
          omega

theorem zero_tolerance_first_clock : earliest 0 = 2 := by
  have hp := noisy_weights_probability.2.1
  simp [earliest,not_le.mpr hp]

end SixBirdsBH.Decoding.Noisy.ClockProfile
