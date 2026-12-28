import SixBirdsBH.Access.PauliTomography
import SixBirdsBH.Access.BellMarginal
import SixBirdsBH.Decoding.QuantumCompiler

/-! The signed output endpoint for partial-radiation decoding.

The premise is a +1 LEFT relation, not mere density conjugation symmetry.
These lemmas identify an actual native QuantumCode output once its signed
logical relations have been established. They do not construct that code or
assume that source success already supplies a native circuit.
-/

noncomputable section
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Decoding.BellReturn
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
open SixBirdsBH.Access SixBirdsBH.Decoding

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- Real X^x Z^z convention. In particular XZ=-iY, so the doubled
operator contributes -Y tensor Y, the Bell sign required on Y. -/
def binaryPauliMatrix (s : W → Bool × Bool) : CMatrix (Basis W) (Basis W) :=
  FiniteTensor.matrix (fun w => qubitPauli (s w).1 (s w).2)

theorem binaryPauliMatrix_actual (s : W → Bool × Bool) :
    binaryPauliMatrix s = (Pauli.mk 0 (fun w => (s w).1) (fun w => (s w).2)).matrix := by
  simp [binaryPauliMatrix, Pauli.matrix, phase]

theorem binaryPauliMatrix_split (s : W → Bool × Bool) :
    binaryPauliMatrix s =
      binaryPauliMatrix (fun w => ((s w).1, false)) *
        binaryPauliMatrix (fun w => (false, (s w).2)) := by
  unfold binaryPauliMatrix
  rw [← FiniteTensor.matrix_mul]
  congr 1
  funext w
  simp [qubitPauli]

theorem binaryPauliMatrix_isometry (s : W → Bool × Bool) :
    IsEncoding (binaryPauliMatrix s) :=
  FiniteTensor.matrix_isometry _ (fun w => qubitPauli_isometry (s w).1 (s w).2)

theorem local_binary_contraction (a b c d : Qubit) :
    (∑ s : Bool × Bool, qubitPauli s.1 s.2 a b * qubitPauli s.1 s.2 c d) =
      if a = c ∧ b = d then (2 : ℂ) else 0 := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [Fintype.sum_prod_type, Fintype.sum_bool, qubitPauli,
      xMatrix, zMatrix, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_succ]

theorem binary_contraction (a b c d : Basis W) :
    (∑ s : W → Bool × Bool, binaryPauliMatrix s a b * binaryPauliMatrix s c d) =
      if a = c ∧ b = d then (Fintype.card (Basis W) : ℂ) else 0 := by
  simp only [binaryPauliMatrix, FiniteTensor.matrix_apply, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun w (s : Bool × Bool) =>
    qubitPauli s.1 s.2 (a w) (b w) * qubitPauli s.1 s.2 (c w) (d w))]
  simp_rw [local_binary_contraction]
  by_cases h : a = c ∧ b = d
  · simp [h.1, h.2, Basis, Qubit]
  · rw [if_neg h]
    obtain ⟨w, hw⟩ : ∃ w, ¬(a w = c w ∧ b w = d w) := by
      by_contra! he
      exact h ⟨funext (fun w => (he w).1), funext (fun w => (he w).2)⟩
    exact Finset.prod_eq_zero (Finset.mem_univ w) (by simp [hw])

/-- Full signed Bell projector expansion, valid also for zero wires. -/
theorem binary_bell_sum :
    (∑ s : W → Bool × Bool, binaryPauliMatrix s ⊗ₖ binaryPauliMatrix s) =
      (Fintype.card (Basis W) : ℂ)^2 • (bellDensity (Basis W)).matrix := by
  ext ⟨r, o⟩ ⟨s, p⟩
  simp only [Matrix.sum_apply, Matrix.kronecker_apply, Matrix.smul_apply, smul_eq_mul]
  rw [binary_contraction, bellDensity_matrix]
  have hd : (Fintype.card (Basis W) : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  by_cases h : r = o ∧ s = p <;> simp [h, pow_two, hd]

theorem binary_label_card :
    (Fintype.card (W → Bool × Bool) : ℂ) = (Fintype.card (Basis W) : ℂ)^2 := by
  simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_bool,
    Basis, Qubit, Fintype.card_fin, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat]
  rw [← pow_mul, Nat.mul_comm (Fintype.card W) 2, pow_mul]
  norm_num

/-- All matching signed Pauli +1 relations force the ENTIRE normalized
output density to be Bell, not merely its diagonal or reference marginal. -/
theorem bell_of_binary_left_fixed (ρ : Density (Basis W × Basis W))
    (h : ∀ s : W → Bool × Bool,
      (binaryPauliMatrix s ⊗ₖ binaryPauliMatrix s) * ρ.matrix = ρ.matrix) :
    ρ = bellDensity (Basis W) := by
  have hs : (∑ s : W → Bool × Bool, binaryPauliMatrix s ⊗ₖ binaryPauliMatrix s) *
      ρ.matrix = (Fintype.card (W → Bool × Bool) : ℂ) • ρ.matrix := by
    rw [Matrix.sum_mul]
    simp_rw [h]
    rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ]
  rw [binary_bell_sum, Matrix.smul_mul, binary_label_card] at hs
  have hd : (Fintype.card (Basis W) : ℂ)^2 ≠ 0 := by
    exact pow_ne_zero _ (by exact_mod_cast Fintype.card_ne_zero)
  have hp : (bellDensity (Basis W)).matrix * ρ.matrix = ρ.matrix :=
    (smul_right_injective _ hd) hs
  apply bell_overlap_one
  rw [hp, ρ.trace_one]
  rfl

/-- The conclusion is the existing native coherent-code predicate. The
code, its output chart, and all charged instructions stay those of c. -/
theorem quantum_code_exact_of_binary_left_fixed
    {A D : Type*} [Fintype A] [DecidableEq A] [Fintype D] [DecidableEq D]
    {a d : ℕ} (ρ : Density (Basis D × Basis A)) (c : QuantumCode A D a d)
    (h : ∀ s : D → Bool × Bool,
      (binaryPauliMatrix s ⊗ₖ binaryPauliMatrix s) * (quantumCodeRun c ρ).matrix =
        (quantumCodeRun c ρ).matrix) :
    QuantumExactSuccess ρ c :=
  bell_of_binary_left_fixed (quantumCodeRun c ρ) h

/-- It suffices to establish matching X and Z group relations separately.
Their PRODUCT fixes the XZ sign; no unsigned Y relation is substituted. -/
theorem bell_of_xz_left_fixed (ρ : Density (Basis W × Basis W))
    (hx : ∀ x : W → Bool,
      (binaryPauliMatrix (fun w => (x w, false)) ⊗ₖ
        binaryPauliMatrix (fun w => (x w, false))) * ρ.matrix = ρ.matrix)
    (hz : ∀ z : W → Bool,
      (binaryPauliMatrix (fun w => (false, z w)) ⊗ₖ
        binaryPauliMatrix (fun w => (false, z w))) * ρ.matrix = ρ.matrix) :
    ρ = bellDensity (Basis W) := by
  apply bell_of_binary_left_fixed
  intro s
  rw [binaryPauliMatrix_split, Matrix.mul_kronecker_mul, Matrix.mul_assoc, hz, hx]

def axisLabels (zAxis : Bool) (s : Finset W) (w : W) : Bool × Bool :=
  if w ∈ s then (if zAxis then (false, true) else (true, false)) else (false, false)

theorem axis_insert (zAxis : Bool) (s : Finset W) (w : W) (hw : w ∉ s) :
    binaryPauliMatrix (axisLabels zAxis (insert w s)) =
      binaryPauliMatrix (axisLabels zAxis {w}) * binaryPauliMatrix (axisLabels zAxis s) := by
  unfold binaryPauliMatrix
  rw [← FiniteTensor.matrix_mul]
  congr 1
  funext q
  by_cases hq : q = w
  · subst q
    cases zAxis <;> simp [axisLabels, hw, qubitPauli]
  · cases zAxis <;> simp [axisLabels, hq, qubitPauli]

theorem axis_left_fixed_of_generators (ρ : Density (Basis W × Basis W)) (zAxis : Bool)
    (h : ∀ w : W,
      (binaryPauliMatrix (axisLabels zAxis {w}) ⊗ₖ binaryPauliMatrix (axisLabels zAxis {w})) *
        ρ.matrix = ρ.matrix) (s : Finset W) :
    (binaryPauliMatrix (axisLabels zAxis s) ⊗ₖ binaryPauliMatrix (axisLabels zAxis s)) *
      ρ.matrix = ρ.matrix := by
  induction s using Finset.induction_on with
  | empty =>
      have he : binaryPauliMatrix (axisLabels zAxis (∅ : Finset W)) = 1 := by
        simp [binaryPauliMatrix, axisLabels, qubitPauli, FiniteTensor.matrix_one]
      rw [he, Matrix.one_kronecker_one, Matrix.one_mul]
  | @insert w s hw ih =>
      rw [axis_insert zAxis s w hw, Matrix.mul_kronecker_mul,
        Matrix.mul_assoc, ih, h w]

/-- Only the 2|W| actual logical X/Z generators are required. Finite products
derive all other left relations rather than adding them as input fields. -/
theorem bell_of_generator_left_fixed (ρ : Density (Basis W × Basis W))
    (hx : ∀ w : W,
      (binaryPauliMatrix (axisLabels false {w}) ⊗ₖ binaryPauliMatrix (axisLabels false {w})) *
        ρ.matrix = ρ.matrix)
    (hz : ∀ w : W,
      (binaryPauliMatrix (axisLabels true {w}) ⊗ₖ binaryPauliMatrix (axisLabels true {w})) *
        ρ.matrix = ρ.matrix) :
    ρ = bellDensity (Basis W) := by
  apply bell_of_xz_left_fixed
  · intro x
    let s := Finset.univ.filter (fun w => x w = true)
    have he : axisLabels false s = fun w => (x w, false) := by
      funext w
      cases h : x w <;> simp [axisLabels, s, h]
    simpa only [he] using axis_left_fixed_of_generators ρ false hx s
  · intro z
    let s := Finset.univ.filter (fun w => z w = true)
    have he : axisLabels true s = fun w => (false, z w) := by
      funext w
      cases h : z w <;> simp [axisLabels, s, h]
    simpa only [he] using axis_left_fixed_of_generators ρ true hz s

/-- A signed LEFT relation survives discarding an arbitrary environment.
Unlike unitary conjugation invariance this retains its +1 eigenvalue. -/
theorem partialTrace_left_mul {I E : Type*} [Fintype I] [DecidableEq I]
    [Fintype E] [DecidableEq E] (P : CMatrix I I)
    (M : CMatrix (I × E) (I × E)) :
    partialTraceRight ((P ⊗ₖ (1 : CMatrix E E)) * M) = P * partialTraceRight M := by
  ext a b
  simp only [partialTraceRight, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.kronecker_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero,
    ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]

theorem bell_marginal_of_binary_left_fixed
    {E : Type*} [Fintype E] [DecidableEq E]
    (ρ : Density ((Basis W × Basis W) × E))
    (h : ∀ s : W → Bool × Bool,
      ((binaryPauliMatrix s ⊗ₖ binaryPauliMatrix s) ⊗ₖ (1 : CMatrix E E)) *
        ρ.matrix = ρ.matrix) :
    ρ.marginalRight = bellDensity (Basis W) := by
  apply bell_of_binary_left_fixed
  intro s
  have hh := congrArg partialTraceRight (h s)
  rw [partialTrace_left_mul] at hh
  exact hh

/-- Original formation-uniform return with the SAME native code. The
average is the actual original Ref/access state, not a newly chosen source. -/
theorem original_source_uniform_of_binary_left_fixed
    {D F Z : Type*} [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]
    [Fintype Z] [DecidableEq Z] {n a d : ℕ}
    {order : ClassicalWires D F Z ≃ Fin n}
    (S : LegalSchedule order) (clock : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z))
    (code : QuantumCode (Selected (accessSet (order:=order) clock J)) D a d)
    (h : ∀ s : D → Bool × Bool,
      (binaryPauliMatrix s ⊗ₖ binaryPauliMatrix s) *
          (quantumCodeRun code (referenceAccess (coherentScheduleState S clock J))).matrix =
        (quantumCodeRun code (referenceAccess (coherentScheduleState S clock J))).matrix) :
    ∀ f : F → Bool, QuantumExactSuccess (conditionedReferenceAccess S clock J f) code := by
  classical
  letI : Fintype (MultiHistory code.1.2.1.val) :=
    SixBirdsBH.Instruments.programHistoryFintype _
  letI : Fintype (Unselected code.1.2.2.1) := inferInstance
  letI : Fintype (Basis (Unselected code.1.2.2.1)) := inferInstance
  have havg := quantum_code_exact_of_binary_left_fixed
    (referenceAccess (coherentScheduleState S clock J)) code h
  have hM := coherent_recovery_uniform_formation S clock J (quantumCodeFamily code)
    ((quantumCodeFamily_run code _).trans havg)
  intro f
  exact (quantumCodeFamily_run code _).symm.trans (hM f)

/-- Negative control: all these conjugation symmetries also hold for a
completely mixed output, which need not be Bell. Thus left fixation is a
substantive input, not a consequence of conjugation symmetry alone. -/
theorem mixed_binary_conjugation (s : W → Bool × Bool) :
    (binaryPauliMatrix s ⊗ₖ binaryPauliMatrix s) *
        (maximallyMixed (Basis W × Basis W)).matrix *
        (binaryPauliMatrix s ⊗ₖ binaryPauliMatrix s)ᴴ =
      (maximallyMixed (Basis W × Basis W)).matrix := by
  let U := binaryPauliMatrix s ⊗ₖ binaryPauliMatrix s
  have hU : Uᴴ * U = 1 := local_product_isometry _ _
    (binaryPauliMatrix_isometry s) (binaryPauliMatrix_isometry s)
  have hm : (maximallyMixed (Basis W × Basis W)).matrix =
      (Fintype.card (Basis W × Basis W) : ℂ)⁻¹ •
        (1 : CMatrix (Basis W × Basis W) _) := by
    ext a b
    simp [maximallyMixed, Matrix.diagonal_apply, Matrix.one_apply]
  change U * _ * Uᴴ = _
  rw [hm, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, mul_eq_one_comm.mp hU]

theorem mixed_qubit_not_bell : maximallyMixed (Qubit × Qubit) ≠ bellDensity Qubit := by
  intro h
  have he := congrArg (fun ρ : Density (Qubit × Qubit) => ρ.matrix (0, 0) (1, 1)) h
  norm_num [maximallyMixed, Matrix.diagonal_apply, bellDensity_matrix, Qubit] at he

end SixBirdsBH.Decoding.BellReturn

#print axioms SixBirdsBH.Decoding.BellReturn.binary_bell_sum
#print axioms SixBirdsBH.Decoding.BellReturn.bell_of_binary_left_fixed
#print axioms SixBirdsBH.Decoding.BellReturn.quantum_code_exact_of_binary_left_fixed
#print axioms SixBirdsBH.Decoding.BellReturn.bell_of_xz_left_fixed
#print axioms SixBirdsBH.Decoding.BellReturn.bell_of_generator_left_fixed
#print axioms SixBirdsBH.Decoding.BellReturn.bell_marginal_of_binary_left_fixed
#print axioms SixBirdsBH.Decoding.BellReturn.original_source_uniform_of_binary_left_fixed
#print axioms SixBirdsBH.Decoding.BellReturn.mixed_binary_conjugation
#print axioms SixBirdsBH.Decoding.BellReturn.mixed_qubit_not_bell
