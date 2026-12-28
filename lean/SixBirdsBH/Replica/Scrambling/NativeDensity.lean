import SixBirdsBH.Replica.Scrambling.NativeIrrationalRotation
import SixBirdsBH.Replica.Scrambling.NativeGramReturn
import SixBirdsBH.Replica.Scrambling.RotationProducts
import SixBirdsBH.Limits.NativeCliffordFixed
import SixBirdsBH.Limits.UniformPurity.Codec
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-! Projective approximation in the declared finite H/S/T/CX alphabet. -/
noncomputable section
open scoped BigOperators Matrix Kronecker Matrix.Norms.L2Operator
open NormedSpace

namespace SixBirdsBH.Replica.Scrambling
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Decoding SixBirdsBH.Access
open SixBirdsBH.Limits.NativeWordSource SixBirdsBH.Limits.NativeCliffordFixed
open SixBirdsBH.Limits.UniformPurity SixBirdsBH.Evaporation.GeneratorFaithfulness
open SixBirdsBH.Decoding.ControlledPauli

variable {W : Type*} [Fintype W] [DecidableEq W]

private abbrev WireMatrix (W : Type*) := CMatrix (Basis W) (Basis W)

local instance : NormedAlgebra ℚ (WireMatrix W) := NormedAlgebra.restrictScalars ℚ ℂ _
local instance : NormedAlgebra ℚ (CMatrix Qubit Qubit) := NormedAlgebra.restrictScalars ℚ ℂ _
local instance nativeDensityMeasurable (K : Type*) : MeasurableSpace (CMatrix K K) := borel _
local instance nativeDensityBorel (K : Type*) : BorelSpace (CMatrix K K) := ⟨rfl⟩

private def phasedNativeWords (W : Type*) [Fintype W] [DecidableEq W] : Submonoid (WireMatrix W) where
  carrier := {A | ∃ (word : List (NativeLetter W)) (z : ℂ), ‖z‖ = 1 ∧ A = z • nativeListMatrix word}
  one_mem' := ⟨[], 1, norm_one, by simp [nativeListMatrix, placedWordMatrix]⟩
  mul_mem' := by
    rintro A B ⟨a, z, hz, rfl⟩ ⟨b, w, hw, rfl⟩
    refine ⟨b ++ a, z * w, by simp [hz, hw], ?_⟩
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, native_list_append]

private def nativeClosure (W : Type*) [Fintype W] [DecidableEq W] : Submonoid (WireMatrix W) :=
  (phasedNativeWords W).topologicalClosure

private def nativeDirections (W : Type*) [Fintype W] [DecidableEq W] : Submodule ℝ (WireMatrix W) where
  carrier := {X | star X = -X ∧ ∀ t : ℝ, exp ((t : ℂ) • X) ∈ nativeClosure W}
  zero_mem' := by simp
  add_mem' := by
    rintro X Y ⟨hx, hX⟩ ⟨hy, hY⟩
    exact ⟨by rw [star_add, hx, hy, neg_add],
      rotation_add_mem_closed_submonoid _ isClosed_closure X Y hx hy hX hY⟩
  smul_mem' := by
    rintro c X ⟨hx, hX⟩
    refine ⟨by simp [hx], fun t => ?_⟩
    change exp ((t : ℂ) • ((c : ℂ) • X)) ∈ nativeClosure W
    rw [smul_smul, ← Complex.ofReal_mul]
    exact hX (t * c)

private theorem scalar_unitary_native (z : ℂ) (hz : ‖z‖ = 1) : z • 1 ∈ nativeClosure W :=
  subset_closure (show z • (1 : WireMatrix W) ∈ phasedNativeWords W from ⟨[], z, hz, rfl⟩)

private theorem directions_unitary_conj (U : Matrix.unitaryGroup (Basis W) ℂ)
    (hU : U.val ∈ nativeClosure W) (hV : U.valᴴ ∈ nativeClosure W)
    (X : WireMatrix W) (hX : X ∈ nativeDirections W) :
    Unitary.conjStarAlgAut ℂ _ U X ∈ nativeDirections W := by
  obtain ⟨hx, hX⟩ := hX
  let e := Unitary.conjStarAlgAut ℂ (WireMatrix W) U
  have he : Continuous e := by
    change Continuous (fun X => U.val * X * U.valᴴ)
    exact (continuous_const.mul continuous_id).mul continuous_const
  refine ⟨by change star (e X) = -(e X); rw [← map_star, hx, map_neg], fun t => ?_⟩
  change exp ((t : ℂ) • e X) ∈ nativeClosure W
  rw [← map_smul e, ← NormedSpace.map_exp e he]
  exact (nativeClosure W).mul_mem ((nativeClosure W).mul_mem hU (hX t)) hV

private theorem nativeWord_matrix_mem (word : List (NativeLetter W)) : nativeListMatrix word ∈ nativeClosure W :=
  subset_closure (show nativeListMatrix word ∈ phasedNativeWords W from ⟨word, 1, norm_one, (one_smul _ _).symm⟩)

private theorem directions_clifford_conj (word : List (CliffordGate W))
    (X : WireMatrix W) (hX : X ∈ nativeDirections W) :
    conjugate (cliffordCircuitMatrix word) X ∈ nativeDirections W := by
  let U : Matrix.unitaryGroup (Basis W) ℂ :=
    ⟨cliffordCircuitMatrix word, Matrix.mem_unitaryGroup_iff'.mpr
      ((native_clifford_word_matrix word) ▸ native_list_isometry (nativeCliffordWord word))⟩
  apply directions_unitary_conj U _ _ X hX
  · rw [show U.val = _ from (native_clifford_word_matrix word).symm]
    exact nativeWord_matrix_mem _
  · rw [show U.val = _ from (native_clifford_word_matrix word).symm, ← native_inverse_matrix]
    exact nativeWord_matrix_mem _

private def wireLift (q : W) : CMatrix Qubit Qubit →ₐ[ℂ] WireMatrix W :=
  { singleLift q with
    map_zero' := by simp [singleLift, tensorOnSum, relocate]
    map_add' := by
      intro A B
      apply Matrix.ext
      intro i j
      change (A _ _ + B _ _) * _ = A _ _ * _ + B _ _ * _
      exact add_mul _ _ _
    commutes' := by
      intro z
      have h (A : CMatrix Qubit Qubit) : singleLift q (z • A) = z • singleLift q A := by
        simp [singleLift, relocate_smul, tensorOnSum, Matrix.smul_kronecker]
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
      exact (h 1).trans (by rw [map_one]) }

private theorem wireLift_continuous (q : W) : Continuous (wireLift q) := by
  apply continuous_matrix
  intro i j
  change Continuous fun A : CMatrix Qubit Qubit =>
    A _ _ * (1 : CMatrix (Basis {w // w ≠ q}) (Basis {w // w ≠ q})) _ _
  exact (continuous_id.matrix_elem _ _).mul continuous_const

private theorem wireLift_adjoint (q : W) (A : CMatrix Qubit Qubit) : (wireLift q A)ᴴ = wireLift q Aᴴ := by
  change (singleLift q A)ᴴ = singleLift q Aᴴ
  simp only [singleLift, MonoidHom.coe_mk, OneHom.coe_mk, tensorOnSum, ← relocate_adjoint,
    Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one]

private theorem exp_diagonal_z (t : ℝ) :
    exp ((t : ℂ) • (Complex.I • zMatrix)) = circleDiagonal (Circle.exp t) := by
  have h : (t : ℂ) • (Complex.I • zMatrix) = Matrix.diagonal ![(t : ℂ) * Complex.I, -(t * Complex.I)] := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [zMatrix, Matrix.smul_apply, smul_eq_mul]
  rw [h, Matrix.exp_diagonal]
  congr 1
  funext i
  fin_cases i <;> simp [← Complex.exp_eq_exp_ℂ, Circle.coe_exp, Complex.exp_neg]

set_option maxHeartbeats 600000 in
private theorem native_axis_direction (q : W) : ∃ Q : Matrix.unitaryGroup Qubit ℂ,
    wireLift q (Complex.I • Unitary.conjStarAlgAut ℂ _ Q zMatrix) ∈ nativeDirections W := by
  obtain ⟨Q, hQ⟩ := nativeRotation_placed_axis q
  let e := Unitary.conjStarAlgAut ℂ (CMatrix Qubit Qubit) Q
  have he : Continuous e := by
    change Continuous (fun X => Q.val * X * Q.valᴴ)
    exact (continuous_const.mul continuous_id).mul continuous_const
  have hz : star zMatrix = zMatrix := by simpa [localPauli] using local_pauli_hermitian (3 : Fin 4)
  refine ⟨Q, ?_, ?_⟩
  · change (wireLift q (Complex.I • e zMatrix))ᴴ = -(wireLift q (Complex.I • e zMatrix))
    rw [wireLift_adjoint, Matrix.conjTranspose_smul]
    change wireLift q (star Complex.I • star (e zMatrix)) = _
    rw [← map_star e, hz, Complex.star_def, Complex.conj_I, neg_smul, map_neg]
  · intro t
    change exp ((t : ℂ) • wireLift q (Complex.I • e zMatrix)) ∈ nativeClosure W
    rw [← map_smul (wireLift q), ← NormedSpace.map_exp (wireLift q) (wireLift_continuous q),
      ← map_smul e, ← map_smul e, ← NormedSpace.map_exp e he, exp_diagonal_z]
    apply Metric.mem_closure_iff.mpr
    intro η hη
    obtain ⟨word, p, hp, h⟩ := hQ (Circle.exp t) η hη
    refine ⟨p • nativeListMatrix word, ⟨word, p, hp, rfl⟩, ?_⟩
    rw [dist_eq_norm]
    exact h

private theorem pauli_trace_is_real {I : Type*} [Fintype I] (P A : CMatrix I I)
    (hP : Pᴴ = P) (hA : Aᴴ = A) : (↑(P * A).trace.re : ℂ) = (P * A).trace := by
  have h : star (P * A).trace = (P * A).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hP, hA, Matrix.trace_mul_comm]
  have him := congrArg Complex.im h
  apply Complex.ext
  · simp
  · simp at him ⊢
    linarith

private theorem local_pauli_proj (A : CMatrix Qubit Qubit) (htrace : A.trace = 0)
    (a : Fin 4) (ha : a ≠ 0) :
    A + localPauli a * A * localPauli a = (localPauli a * A).trace • localPauli a := by
  have hd : A 0 0 + A 1 1 = 0 := by simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_two] using htrace
  have hcase : localPauli a = xMatrix ∨ localPauli a = yMatrix ∨ localPauli a = zMatrix := by
    by_cases h : a = 1
    · exact Or.inl (h ▸ rfl)
    by_cases h' : a = 2
    · exact Or.inr (Or.inl (h' ▸ rfl))
    have h'' : a = 3 := by omega
    exact Or.inr (Or.inr (h'' ▸ rfl))
  apply Matrix.ext
  intro i j
  rcases hcase with h | h | h <;> rw [h] <;> fin_cases i <;> fin_cases j <;>
    norm_num [xMatrix, yMatrix, zMatrix, Matrix.add_apply, Matrix.smul_apply,
      Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
      smul_eq_mul, ← pow_two, Complex.I_sq]
  all_goals
    (try ring_nf) <;> (try simp [Complex.I_sq]) <;>
      (first | exact hd | exact (add_comm _ _).trans hd | linear_combination hd)

private theorem local_pauli_detects (A : CMatrix Qubit Qubit) (htrace : A.trace = 0) (hA : A ≠ 0) :
    ∃ a : Fin 4, a ≠ 0 ∧ (localPauli a * A).trace ≠ 0 := by
  by_contra! h
  have hx : (xMatrix * A).trace = 0 := h 1 (by decide)
  have hy : (yMatrix * A).trace = 0 := h 2 (by decide)
  have hz : (zMatrix * A).trace = 0 := h 3 (by decide)
  norm_num [xMatrix, yMatrix, zMatrix, Matrix.trace, Matrix.diag,
    Matrix.mul_apply, Fin.sum_univ_two] at hx hy hz htrace
  have hy' : A 0 1 - A 1 0 = 0 := by
    refine (mul_eq_zero.mp ?_).resolve_left Complex.I_ne_zero
    linear_combination hy
  apply hA
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j
  · change A 0 0 = 0
    linear_combination (htrace + hz) / 2
  · change A 0 1 = 0
    linear_combination (hx + hy') / 2
  · change A 1 0 = 0
    linear_combination (hx - hy') / 2
  · change A 1 1 = 0
    linear_combination (htrace - hz) / 2

private theorem wireLift_eq_placed (q : W) (A : CMatrix Qubit Qubit) : wireLift q A = placed q A := by
  apply Matrix.ext
  intro a b
  change singleLift q A a b = tensorSingle q A a b
  rw [tensorSingle_apply]
  rfl

private theorem single_clifford_wireLift (q : W) (g : SingleClifford) :
    (CliffordGate.single g q).matrix = wireLift q (g.matrix hadamardCoefficient) := rfl

private theorem local_pauli_clifford (q : W) (a : Fin 4) :
    ∃ word : List (CliffordGate W), cliffordCircuitMatrix word = wireLift q (localPauli a) := by
  fin_cases a
  · refine ⟨[], ?_⟩
    simp [localPauli, cliffordCircuitMatrix]
  · exact ⟨[.single .x q], by simp [cliffordCircuitMatrix, single_clifford_wireLift, localPauli,
      SingleClifford.matrix]⟩
  · refine ⟨[.single .sdg q, .single .x q, .single .s q], ?_⟩
    simp only [cliffordCircuitMatrix, single_clifford_wireLift, Matrix.one_mul, ← map_mul]
    congr 1
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [SingleClifford.matrix, localPauli,
      xMatrix, yMatrix, Matrix.mul_apply, Fin.sum_univ_two, Complex.I_sq]
  · exact ⟨[.single .z q], by simp [cliffordCircuitMatrix, single_clifford_wireLift, localPauli,
      SingleClifford.matrix]⟩

private theorem wireLift_local_pauli (q : W) (a : Fin 4) :
    wireLift q (localPauli a) = (tensorPauli (fun w => if w = q then a else 0)).matrix := by
  rw [tensorPauli_matrix, wireLift_eq_placed]
  unfold placed tensorSingle pauliTensor
  apply congrArg FiniteTensor.matrix
  funext w
  by_cases h : w = q <;> simp [h, localPauli]

/-- Isolate a nonzero Hermitian Pauli component of the available rotation by
adding the original direction and its conjugate by that Pauli. -/
private theorem native_local_pauli_direction (q : W) :
    ∃ (p : Pauli W), p.matrixᴴ = p.matrix ∧ p.binary ≠ 0 ∧
      Complex.I • p.matrix ∈ nativeDirections W := by
  obtain ⟨Q, hQ⟩ := native_axis_direction q
  let e := Unitary.conjStarAlgAut ℂ (CMatrix Qubit Qubit) Q
  let A := e zMatrix
  have hA : Aᴴ = A := by
    have hz : star zMatrix = zMatrix := by simpa [localPauli] using local_pauli_hermitian (3 : Fin 4)
    change star (e zMatrix) = e zMatrix
    rw [← map_star, hz]
  have htrace : A.trace = 0 := by
    change (Q.val * zMatrix * star Q.val).trace = 0
    rw [Matrix.trace_mul_cycle]
    have hh : star Q.val * Q.val = 1 := Q.property.1
    rw [hh, Matrix.one_mul]
    norm_num [zMatrix, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
  have hne : A ≠ 0 := by
    intro h
    have hz : zMatrix = 0 := e.injective (h.trans (map_zero e).symm)
    have hh := congrArg (fun M : CMatrix Qubit Qubit => M 0 0) hz
    norm_num [zMatrix] at hh
  obtain ⟨a, ha, hr⟩ := local_pauli_detects A htrace hne
  let P := localPauli a
  let r := (P * A).trace.re
  have hp := local_pauli_hermitian a
  have hr' : (r : ℂ) = (P * A).trace := pauli_trace_is_real P A hp hA
  have hreal : r ≠ 0 := fun h => hr (by rw [← hr', h, Complex.ofReal_zero])
  let X := wireLift q (Complex.I • A)
  obtain ⟨word, hword⟩ := local_pauli_clifford q a
  have hc := directions_clifford_conj word X hQ
  rw [hword] at hc
  have hl : conjugate (wireLift q P) X = wireLift q (Complex.I • (P * A * P)) := by
    rw [conjugate, wireLift_adjoint, hp]
    change wireLift q P * wireLift q (Complex.I • A) * wireLift q P = _
    rw [← map_mul, ← map_mul, Matrix.mul_smul, Matrix.smul_mul]
  rw [hl] at hc
  have hadd := (nativeDirections W).add_mem hQ hc
  have hs : X + wireLift q (Complex.I • (P * A * P)) = r • wireLift q (Complex.I • P) := by
    change wireLift q (Complex.I • A) + wireLift q (Complex.I • (P * A * P)) =
      (r : ℂ) • wireLift q (Complex.I • P)
    rw [← map_smul (wireLift q), ← map_add, ← smul_add, local_pauli_proj A htrace a ha, ← hr', smul_comm]
  rw [hs] at hadd
  have hP := (nativeDirections W).smul_mem r⁻¹ hadd
  rw [smul_smul, inv_mul_cancel₀ hreal, one_smul] at hP
  let s : W → Fin 4 := fun w => if w = q then a else 0
  have hs0 : s ≠ fun _ => 0 := by
    intro h
    exact ha (by simpa [s] using congrFun h q)
  refine ⟨tensorPauli s, tensorPauli_hermitian s, tensorPauli_noncentral s hs0, ?_⟩
  rwa [map_smul (wireLift q), wireLift_local_pauli] at hP

private theorem scalar_rotation_direction : Complex.I • (1 : WireMatrix W) ∈ nativeDirections W := by
  refine ⟨by simp, fun t => ?_⟩
  have he : exp ((t : ℂ) • (Complex.I • (1 : WireMatrix W))) =
      Complex.exp ((t : ℂ) * Complex.I) • 1 := by
    rw [smul_smul, ← Algebra.algebraMap_eq_smul_one, ← NormedSpace.map_exp (algebraMap ℂ (WireMatrix W)),
      Algebra.algebraMap_eq_smul_one, ← Complex.exp_eq_exp_ℂ]
    exact continuous_algebraMap _ _
  rw [he]
  apply scalar_unitary_native
  simp [Complex.norm_exp]

private theorem native_pauli_directions (q : W) (s : W → Fin 4) :
    Complex.I • pauliTensor s ∈ nativeDirections W := by
  by_cases hs : s = fun _ => 0
  · rw [hs, pauli_tensor_zero]
    exact scalar_rotation_direction
  · obtain ⟨p, hp, hn, hdir⟩ := native_local_pauli_direction q
    obtain ⟨word, hword⟩ := actual_noncentral_transitive q p (tensorPauli s) hp
      (tensorPauli_hermitian s) hn (tensorPauli_noncentral s hs)
    have h := directions_clifford_conj word (Complex.I • p.matrix) hdir
    rwa [conjugate, Matrix.mul_smul, Matrix.smul_mul, ← conjugate, hword, tensorPauli_matrix] at h

private theorem native_all_skew_directions (q : W) (X : WireMatrix W) (hX : star X = -X) :
    X ∈ nativeDirections W := by
  let A := (-Complex.I) • X
  have hA : Aᴴ = A := by
    change star ((-Complex.I) • X) = (-Complex.I) • X
    rw [star_smul, hX]
    simp [smul_neg]
  have hreturn : X = Complex.I • A := by
    change X = Complex.I • ((-Complex.I) • X)
    rw [smul_smul, mul_neg, ← pow_two, Complex.I_sq, neg_neg, one_smul]
  let d := Fintype.card (Basis W)
  have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let c (s : W → Fin 4) : ℝ := ((pauliTensor s * A).trace).re / (d : ℝ)
  have hrecon : ∑ s : W → Fin 4, c s • (Complex.I • pauliTensor s) = X := by
    have hcoord (s : W → Fin 4) : c s • (Complex.I • pauliTensor s) =
        (Complex.I / (d : ℂ)) • ((pauliTensor s * A).trace • pauliTensor s) := by
      change ((c s : ℂ) • (Complex.I • pauliTensor s)) = _
      simp only [c, Complex.ofReal_div, Complex.ofReal_natCast, smul_smul]
      rw [pauli_trace_is_real _ _ (pauli_tensor_hermitian s) hA]
      congr 1
      ring
    simp_rw [hcoord]
    rw [← Finset.smul_sum, pauli_matrix_reconstruction, smul_smul, div_mul_cancel₀ _ hd]
    exact hreturn.symm
  rw [← hrecon]
  exact (nativeDirections W).sum_mem fun s _ =>
    (nativeDirections W).smul_mem (c s) (native_pauli_directions q s)

/-- The literal native alphabet is projectively dense, uniformly at every
positive target radius. No depth bound or gate-sampling claim is used. -/
theorem native_projective_density (q : W) (U : {U : WireMatrix W // IsEncoding U}) {η : ℝ}
    (hη : 0 < η) : ∃ (L : ℕ) (word : NativeWord W L), phaseClose η (nativeWordMatrix word) U.val := by
  let V : Matrix.unitaryGroup (Basis W) ℂ := ⟨U, Matrix.mem_unitaryGroup_iff'.mpr U.property⟩
  obtain ⟨X, hX, hU⟩ := matrix_unitary_exponential V
  obtain ⟨_, hx⟩ := native_all_skew_directions q X hX
  have hm := hx 1
  rw [Complex.ofReal_one, one_smul, hU] at hm
  have hm' : U.val ∈ closure (phasedNativeWords W : Set (WireMatrix W)) := hm
  obtain ⟨_, ⟨word, z, hz, rfl⟩, h⟩ := Metric.mem_closure_iff.mp hm' η hη
  refine ⟨word.length, word.get, z⁻¹, by simp [norm_inv, hz], ?_⟩
  have hz0 : z ≠ 0 := by intro h; simp [h] at hz
  have he : nativeListMatrix word - z⁻¹ • U.val = -(z⁻¹ • (U.val - z • nativeListMatrix word)) := by
    rw [smul_sub, smul_smul, inv_mul_cancel₀ hz0, one_smul, neg_sub]
  rw [nativeWordMatrix, List.ofFn_get, he, norm_neg, norm_smul, norm_inv, hz, inv_one, one_mul]
  simpa only [dist_eq_norm] using h

/-- Choose the first qualifying word in a finite native net at any positive radius. -/
theorem native_projective_selector (q : W) {η : ℝ} (hη : 0 < η) :
    ∃ (k : ℕ) (L : Fin k → ℕ) (word : (i : Fin k) → NativeWord W (L i))
      (choice : Matrix.unitaryGroup (Basis W) ℂ → Fin k),
      Measurable choice ∧ ∀ U, phaseClose η (nativeWordMatrix (word (choice U))) U.val := by
  obtain ⟨k, L, word, cover⟩ := nativeGram_finite_net (fun U => native_projective_density q U hη)
  obtain ⟨select, hm, hclose, _⟩ := measurable_native_net_selector η L word cover
  let e (U : Matrix.unitaryGroup (Basis W) ℂ) : {M : WireMatrix W // IsEncoding M} :=
    ⟨U.val, U.property.1⟩
  refine ⟨k, L, word, select ∘ e, hm.comp measurable_subtype_coe.subtype_mk, ?_⟩
  exact fun U => (hclose (e U)).1

/-- At any positive radius there is one finite native net and one measurable
phase-invariant selector whose diamond bound holds at every moment order. -/
theorem nativeGram_unconditional (q : W) {η : ℝ} (hη : 0 < η) :
    ∃ (k : ℕ) (L : Fin k → ℕ) (word : (i : Fin k) → NativeWord W (L i))
      (choice : Matrix.unitaryGroup (Basis W) ℂ → Fin k),
      Measurable choice ∧
      (∀ U V {z : ℂ}, ‖z‖ = 1 → V.val = z • U.val → choice V = choice U) ∧
      ∀ ν : ℕ, momentChannelDiamondDistance (frameHaar (I := Basis W)) ν id
        (nativeGramWordUnitary L word ∘ choice) ≤ min 2 (2 * ν * η) := by
  obtain ⟨k, L, word, cover⟩ := nativeGram_finite_net (fun U => native_projective_density q U hη)
  obtain ⟨choice, hchoice⟩ := nativeGram_moment_diamond hη L word cover
  exact ⟨k, L, word, choice, hchoice⟩

#print axioms native_local_pauli_direction
#print axioms native_all_skew_directions
#print axioms native_projective_density
#print axioms native_projective_selector
#print axioms nativeGram_unconditional

end SixBirdsBH.Replica.Scrambling
