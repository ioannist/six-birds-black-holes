import SixBirdsBH.Limits.NativeWordSource
import Mathlib.FieldTheory.IsAlgClosed.Spectrum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup

/-! An actual Clifford+T word with infinite projective order. -/
noncomputable section
open scoped Matrix Matrix.Norms.L2Operator

namespace SixBirdsBH.Replica.Scrambling
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Decoding
open SixBirdsBH.Limits.NativeWordSource

private theorem integral_trace_of_finite_order {I : Type*} [Fintype I] [DecidableEq I]
    [Nonempty I] (A : CMatrix I I) {m : ℕ} (hm : 0 < m) (h : A ^ m = 1) :
    IsIntegral ℤ A.trace := by
  classical
  rw [Matrix.trace_eq_sum_roots_charpoly]
  generalize hs : A.charpoly.roots = roots
  have hr (z : ℂ) (hz : z ∈ roots) : IsIntegral ℤ z := by
    rw [← hs, Polynomial.mem_roots A.charpoly_monic.ne_zero] at hz
    have hspec := spectrum.pow_mem_pow A m (Matrix.mem_spectrum_iff_isRoot_charpoly.mpr hz)
    rw [h, spectrum.one_eq] at hspec
    have he : z ^ m = 1 := Set.mem_singleton_iff.mp hspec
    exact IsIntegral.of_pow hm (he ▸ isIntegral_one)
  clear hs
  induction roots using Multiset.induction_on with
  | empty => exact isIntegral_zero
  | cons z rest ih =>
    rw [Multiset.sum_cons]
    exact (hr z (Multiset.mem_cons_self _ _)).add (ih fun y hy => hr y (Multiset.mem_cons_of_mem hy))

private theorem coefficient_square : hadamardCoefficient ^ 2 = (1 / 2 : ℂ) := by
  simpa only [pow_two, hadamardCoefficient_star] using hadamardCoefficient_norm

private theorem coefficient_not_integral : ¬ IsIntegral ℤ hadamardCoefficient := by
  intro h
  have hC : IsIntegral ℤ (algebraMap ℚ ℂ (1 / 2 : ℚ)) := by
    have he : algebraMap ℚ ℂ (1 / 2 : ℚ) = (1 / 2 : ℂ) := by norm_num
    rw [he]
    rw [← coefficient_square]
    exact h.pow 2
  have hQ : IsIntegral ℤ (1 / 2 : ℚ) :=
    (isIntegral_algHom_iff (IsScalarTower.toAlgHom ℤ ℚ ℂ)
      (IsScalarTower.toAlgHom ℤ ℚ ℂ).injective).mp hC
  obtain ⟨z, hz⟩ := (IsIntegrallyClosedIn.isIntegral_iff.mp hQ)
  have hz' : (z : ℚ) = 1 / 2 := hz
  have hz₂ : ((2 * z : ℤ) : ℚ) = 1 := by push_cast; linarith
  have : 2 * z = 1 := by exact_mod_cast hz₂
  omega

private def eighthRoot : ℂ := hadamardCoefficient * (1 + Complex.I)

private theorem eighthRoot_unit : star eighthRoot * eighthRoot = 1 := by
  have h := congrArg (fun M : CMatrix Qubit Qubit => M 1 1) tMatrix_isometry
  simpa [eighthRoot, IsEncoding, tMatrix, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] using h

/-- Determinant-one representative of the literal `(TH)²` native word. -/
def nativeRotation : CMatrix Qubit Qubit :=
  star eighthRoot • (OneGate.t.matrix * OneGate.h.matrix) ^ 2

theorem nativeRotation_trace : nativeRotation.trace = 1 + hadamardCoefficient := by
  have hconj : star eighthRoot = hadamardCoefficient * (1 - Complex.I) := by
    rw [eighthRoot, star_mul, hadamardCoefficient_star, mul_comm, star_add, star_one]
    simp [sub_eq_add_neg]
  have htrace : ((OneGate.t.matrix * OneGate.h.matrix) ^ 2).trace =
      hadamardCoefficient ^ 2 * (1 + eighthRoot) ^ 2 := by
    norm_num [pow_two, OneGate.matrix, SingleClifford.matrix, tMatrix, eighthRoot, Matrix.trace,
      Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  rw [nativeRotation, Matrix.trace_smul, smul_eq_mul, htrace, coefficient_square]
  calc
    _ = (star eighthRoot + 2 * (star eighthRoot * eighthRoot) +
          (star eighthRoot * eighthRoot) * eighthRoot) / 2 := by ring
    _ = _ := by rw [eighthRoot_unit, hconj, eighthRoot]; ring

theorem nativeRotation_det : nativeRotation.det = 1 := by
  have hh : OneGate.h.matrix.det = -1 := by
    norm_num [OneGate.matrix, SingleClifford.matrix, Matrix.det_fin_two, ← pow_two, coefficient_square]
  have ht : OneGate.t.matrix.det = eighthRoot := by
    norm_num [OneGate.matrix, tMatrix, eighthRoot, Matrix.det_fin_two]
  rw [nativeRotation, Matrix.det_smul, Matrix.det_pow, Matrix.det_mul, hh, ht]
  change (star eighthRoot) ^ 2 * (eighthRoot * -1) ^ 2 = 1
  rw [show (eighthRoot * -1) ^ 2 = eighthRoot ^ 2 by ring, ← mul_pow, eighthRoot_unit, one_pow]

/-- The phase-normalized word is realized by the declared placements of H and T. -/
theorem nativeRotation_placed {W : Type*} [Fintype W] [DecidableEq W] (q : W) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ singleLift q nativeRotation = z •
      nativeListMatrix [.single .h q, .single .t q, .single .h q, .single .t q] := by
  refine ⟨star eighthRoot, ?_, ?_⟩
  · have h := congrArg norm eighthRoot_unit
    rw [norm_mul, norm_star, norm_one] at h
    rw [norm_star]
    nlinarith [norm_nonneg eighthRoot]
  · have hword : nativeListMatrix [.single .h q, .single .t q, .single .h q, .single .t q] =
        singleLift q ((OneGate.t.matrix * OneGate.h.matrix) ^ 2) := by
      simp only [nativeListMatrix, List.map_cons, List.map_nil, NativeLetter.toPlaced, NativeSingle.toOne,
        placedWordMatrix, PlacedGate.matrix, ← singleLift_oneGate, Matrix.one_mul, pow_two, map_mul,
        Matrix.mul_assoc]
    rw [hword]
    change (singleLift q) (star eighthRoot • (OneGate.t.matrix * OneGate.h.matrix) ^ 2) = _
    simp [singleLift, relocate_smul, tensorOnSum, Matrix.smul_kronecker]

/-- No positive power of this native word is a scalar matrix up to its
determinant-normalizing phase. Infinite order by itself does not prove density. -/
theorem nativeRotation_infinite_projective_order {m : ℕ} (hm : 0 < m) (z : ℂ) :
    nativeRotation ^ m ≠ z • (1 : CMatrix Qubit Qubit) := by
  intro h
  have hz : z ^ 2 = 1 := by
    have hd := congrArg Matrix.det h
    simpa [Matrix.det_pow, Matrix.det_smul, nativeRotation_det, Fintype.card_fin] using hd.symm
  have hp : nativeRotation ^ (m * 2) = 1 := by
    rw [pow_mul, h, smul_pow, hz, one_pow, one_smul]
  have ht := integral_trace_of_finite_order nativeRotation (by omega) hp
  rw [nativeRotation_trace] at ht
  exact coefficient_not_integral (by simpa using ht.sub (isIntegral_one : IsIntegral ℤ (1 : ℂ)))

private theorem nativeRotation_unitary : nativeRotation ∈ Matrix.unitaryGroup Qubit ℂ := by
  have hH := Matrix.mem_unitaryGroup_iff'.mpr (OneGate.isometry .h)
  have hT := Matrix.mem_unitaryGroup_iff'.mpr (OneGate.isometry .t)
  have hB := (Matrix.unitaryGroup Qubit ℂ).pow_mem ((Matrix.unitaryGroup Qubit ℂ).mul_mem hT hH) 2
  apply Matrix.mem_unitaryGroup_iff'.mpr
  change (star eighthRoot • (OneGate.t.matrix * OneGate.h.matrix) ^ 2)ᴴ *
    (star eighthRoot • (OneGate.t.matrix * OneGate.h.matrix) ^ 2) = 1
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, star_star,
    mul_comm eighthRoot, eighthRoot_unit, one_smul]
  exact hB.1

private theorem trace_add_adjoint : nativeRotation + nativeRotationᴴ = nativeRotation.trace • 1 := by
  have he := Matrix.aeval_self_charpoly nativeRotation
  rw [Matrix.charpoly_fin_two, nativeRotation_det] at he
  simp only [map_add, map_sub, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
    Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul, map_one] at he
  have h := congrArg (fun M : CMatrix Qubit Qubit => M * nativeRotationᴴ) he
  dsimp only at h
  have hr : nativeRotation * nativeRotationᴴ = 1 := nativeRotation_unitary.2
  rw [add_mul, sub_mul, pow_two, Matrix.mul_assoc nativeRotation,
    hr, Matrix.mul_one, Matrix.smul_mul, hr,
    Matrix.one_mul, Matrix.zero_mul] at h
  exact sub_eq_zero.mp (by simpa [sub_add_eq_add_sub] using h)

private def rotationGenerator : CMatrix Qubit Qubit :=
  (-Complex.I / 2) • (nativeRotation - nativeRotationᴴ)

private theorem rotationGenerator_hermitian : rotationGenerator.IsHermitian := by
  unfold rotationGenerator
  change ((-Complex.I / 2) • (nativeRotation - nativeRotationᴴ))ᴴ =
    (-Complex.I / 2) • (nativeRotation - nativeRotationᴴ)
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_conjTranspose]
  have h : star (-Complex.I / 2) = -(-Complex.I / 2) := by norm_num; ring
  rw [h, neg_smul, ← smul_neg]
  abel_nf

private theorem nativeRotation_generator : nativeRotation =
    (nativeRotation.trace / 2) • 1 + Complex.I • rotationGenerator := by
  have h : Complex.I * (-Complex.I / 2) = (1 / 2 : ℂ) := by
    calc
      _ = -(Complex.I ^ 2) / 2 := by ring
      _ = _ := by rw [Complex.I_sq]; ring
  rw [rotationGenerator, smul_smul, h,
    show nativeRotation.trace / 2 = (1 / 2 : ℂ) * nativeRotation.trace by ring,
    ← smul_smul, ← trace_add_adjoint]
  module

/-- A determinant-one diagonal rotation on a single qubit. -/
def circleDiagonal (z : Circle) : CMatrix Qubit Qubit :=
  Matrix.diagonal ![(z : ℂ), ((z⁻¹ : Circle) : ℂ)]

private theorem circleDiagonal_mul (z w : Circle) :
    circleDiagonal (z * w) = circleDiagonal z * circleDiagonal w := by
  rw [circleDiagonal, circleDiagonal, circleDiagonal, Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  fin_cases i <;> simp [mul_comm]

private def circleDiagonalHom (Q : Matrix.unitaryGroup Qubit ℂ) : Circle →* CMatrix Qubit Qubit where
  toFun z := Unitary.conjStarAlgAut ℂ _ Q (circleDiagonal z)
  map_one' := by
    have h : circleDiagonal 1 = 1 := by
      rw [circleDiagonal, ← Matrix.diagonal_one]
      congr 1
      funext i
      fin_cases i <;> simp
    simp [h]
  map_mul' z w := by rw [circleDiagonal_mul, map_mul]

private theorem nativeRotation_diagonal : ∃ (Q : Matrix.unitaryGroup Qubit ℂ) (z : Circle),
    nativeRotation = circleDiagonalHom Q z := by
  let Q := rotationGenerator_hermitian.eigenvectorUnitary
  let d : Qubit → ℂ := fun i => nativeRotation.trace / 2 + Complex.I *
    (rotationGenerator_hermitian.eigenvalues i : ℂ)
  let F := Unitary.conjStarAlgAut ℂ (CMatrix Qubit Qubit) Q
  let D := Matrix.diagonal (RCLike.ofReal ∘ rotationGenerator_hermitian.eigenvalues : Qubit → ℂ)
  have hD : rotationGenerator = F D := rotationGenerator_hermitian.spectral_theorem
  have hd : Matrix.diagonal d = (nativeRotation.trace / 2) • 1 + Complex.I • D := by
    apply Matrix.ext
    intro i j
    by_cases h : i = j
    · subst j
      simp [d, D, Matrix.smul_apply, smul_eq_mul]
    · simp [D, Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]
  have hform : nativeRotation = F (Matrix.diagonal d) := calc
    _ = (nativeRotation.trace / 2) • 1 + Complex.I • rotationGenerator := nativeRotation_generator
    _ = _ := by rw [hd, map_add F, map_smul F, map_smul F, map_one F, hD]
  have hunit : (Matrix.diagonal d)ᴴ * Matrix.diagonal d = 1 := by
    apply F.injective
    change F (star (Matrix.diagonal d) * Matrix.diagonal d) = F 1
    rw [map_mul F, map_star F, ← hform, map_one F]
    exact nativeRotation_unitary.1
  have hnorm : ‖d 0‖ = 1 := by
    have h := congrArg (fun M : CMatrix Qubit Qubit => M 0 0) hunit
    dsimp only at h
    rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq,
      Matrix.one_apply_eq] at h
    have hn := congrArg norm h
    change ‖star (d 0) * d 0‖ = ‖(1 : ℂ)‖ at hn
    rw [norm_mul, norm_star, norm_one] at hn
    nlinarith [norm_nonneg (d 0)]
  let z : Circle := ⟨d 0, by simpa [Submonoid.unitSphere] using hnorm⟩
  have hdet : d 0 * d 1 = 1 := by
    rw [← Fin.prod_univ_two, ← Matrix.det_diagonal]
    have h := nativeRotation_det
    rw [hform] at h
    change (Unitary.conjStarAlgAut ℂ _ Q (Matrix.diagonal d)).det = 1 at h
    have hQ : Q.val * star Q.val = 1 := Q.property.2
    rwa [Unitary.conjStarAlgAut_apply, Matrix.det_mul, Matrix.det_mul, mul_comm Q.val.det,
      mul_assoc, ← Matrix.det_mul, hQ, Matrix.det_one, mul_one] at h
  have h₁ : d 1 = (d 0)⁻¹ := by
    exact eq_inv_of_mul_eq_one_right hdet
  refine ⟨Q, z, hform.trans ?_⟩
  change Unitary.conjStarAlgAut ℂ _ Q (Matrix.diagonal d) =
    Unitary.conjStarAlgAut ℂ _ Q (circleDiagonal z)
  congr 2
  funext i
  fin_cases i
  · rfl
  · exact h₁

private theorem circle_dense_powers (z : Circle) (hz : ∀ n : ℕ, 0 < n → z ^ n ≠ 1) :
    DenseRange (z ^ · : ℕ → Circle) := by
  haveI : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
  let e := AddCircle.homeomorphCircle (T := 1) one_ne_zero
  let a := e.symm z
  have he (n : ℤ) : e (n • a) = z ^ n := by
    rw [AddCircle.homeomorphCircle_apply, AddCircle.toCircle_zsmul,
      ← AddCircle.homeomorphCircle_apply (T := 1) one_ne_zero, e.apply_symm_apply]
  have ha : addOrderOf a = 0 := by
    apply addOrderOf_eq_zero_iff'.mpr
    intro n hn h
    have heq := congrArg (fun b => e b) h
    change AddCircle.homeomorphCircle (T := 1) one_ne_zero (n • a) =
      AddCircle.homeomorphCircle (T := 1) one_ne_zero 0 at heq
    simp only [AddCircle.homeomorphCircle_apply, AddCircle.toCircle_nsmul, AddCircle.toCircle_zero] at heq
    rw [← AddCircle.homeomorphCircle_apply (T := 1) one_ne_zero, e.apply_symm_apply] at heq
    exact hz n hn heq
  apply denseRange_zpow_iff_pow.mp
  have hd : DenseRange (fun n : ℤ => e (n • a)) :=
    e.surjective.denseRange.comp (AddCircle.denseRange_zsmul_iff.mpr ha) e.continuous
  rwa [← funext he]

private theorem circleDiagonalHom_continuous (Q : Matrix.unitaryGroup Qubit ℂ) :
    Continuous (circleDiagonalHom Q) := by
  have hd : Continuous circleDiagonal := by
    apply Continuous.matrix_diagonal
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_subtype_val
    · exact continuous_subtype_val.comp continuous_inv
  change Continuous (fun z => Unitary.conjStarAlgAut ℂ _ Q (circleDiagonal z))
  simp only [Unitary.conjStarAlgAut_apply]
  exact (continuous_const.mul hd).mul continuous_const

/-- Positive powers of the determinant-normalized native word approximate
the entire circle of rotations in its eigenbasis. -/
theorem nativeRotation_dense_axis : ∃ Q : Matrix.unitaryGroup Qubit ℂ,
    ∀ z : Circle, Unitary.conjStarAlgAut ℂ _ Q (circleDiagonal z) ∈
      closure (Set.range (nativeRotation ^ · : ℕ → CMatrix Qubit Qubit)) := by
  obtain ⟨Q, z, hz⟩ := nativeRotation_diagonal
  have hzpow (n : ℕ) : circleDiagonalHom Q (z ^ n) = nativeRotation ^ n := by
    rw [map_pow, ← hz]
  have hDense := circle_dense_powers z fun n hn he => by
    apply nativeRotation_infinite_projective_order hn (1 : ℂ)
    rw [← hzpow, he, map_one, one_smul]
  refine ⟨Q, fun w => ?_⟩
  have hclose := mem_closure_image (circleDiagonalHom_continuous Q).continuousAt (hDense w)
  apply closure_mono _ hclose
  rintro _ ⟨x, ⟨n, rfl⟩, rfl⟩
  exact ⟨n, (hzpow n).symm⟩

private theorem singleLift_continuous {W : Type*} [Fintype W] [DecidableEq W] (q : W) :
    Continuous (singleLift q) := by
  apply continuous_matrix
  intro i j
  change Continuous fun A : CMatrix Qubit Qubit =>
    A _ _ * (1 : CMatrix (Basis {w // w ≠ q}) (Basis {w // w ≠ q})) _ _
  exact (continuous_id.matrix_elem _ _).mul continuous_const

private theorem nativeListMatrix_power {W : Type*} [Fintype W] [DecidableEq W]
    (word : List (NativeLetter W)) (n : ℕ) :
    ∃ w : List (NativeLetter W), nativeListMatrix w = nativeListMatrix word ^ n := by
  induction n with
  | zero => exact ⟨[], rfl⟩
  | succ n ih =>
    obtain ⟨w, hw⟩ := ih
    refine ⟨word ++ w, ?_⟩
    rw [native_list_append, hw, pow_succ]

/-- At any actual wire, repetitions of the same native word approximate
the entire one-parameter rotation family up to phase. -/
theorem nativeRotation_placed_axis {W : Type*} [Fintype W] [DecidableEq W] (q : W) :
    ∃ Q : Matrix.unitaryGroup Qubit ℂ, ∀ (z : Circle) (η : ℝ), 0 < η →
      ∃ (word : List (NativeLetter W)) (p : ℂ), ‖p‖ = 1 ∧
        ‖singleLift q (Unitary.conjStarAlgAut ℂ _ Q (circleDiagonal z)) -
          p • nativeListMatrix word‖ < η := by
  obtain ⟨Q, hQ⟩ := nativeRotation_dense_axis
  obtain ⟨p, hp, hword⟩ := nativeRotation_placed q
  refine ⟨Q, fun z η hη => ?_⟩
  have h := mem_closure_image (singleLift_continuous q).continuousAt (hQ z)
  obtain ⟨_, ⟨M, ⟨n, rfl⟩, rfl⟩, hn⟩ := Metric.mem_closure_iff.mp h η hη
  obtain ⟨word, hpow⟩ := nativeListMatrix_power
    [.single .h q, .single .t q, .single .h q, .single .t q] n
  refine ⟨word, p ^ n, by simp [norm_pow, hp], ?_⟩
  rw [dist_eq_norm, map_pow, hword, smul_pow, ← hpow] at hn
  exact hn

#print axioms nativeRotation_trace
#print axioms nativeRotation_det
#print axioms nativeRotation_placed
#print axioms nativeRotation_infinite_projective_order
#print axioms nativeRotation_dense_axis
#print axioms nativeRotation_placed_axis

end SixBirdsBH.Replica.Scrambling
