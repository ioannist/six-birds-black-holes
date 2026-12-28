import SixBirdsBH.Replica.Gravitational.WallSwapTransport
import SixBirdsBH.Closure.Approximate.MeckesConcentration
import SixBirdsBH.Replica.Scrambling.HaarRowMoments
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Probability.Independence.Basic

/-! Universal conditional product-Haar concentration for normalized trace words of the
physical coarse-block conjugation sample via the authorized Meckes–Meckes Corollary 17
inequality, exact second-moment and centering identities on pulled-back joint fibres,
and superpolynomial decay of `¬ haarAdmitted` at literal tolerance `D^{-1/4}` without
concentrating the square root. -/
noncomputable section
namespace SixBirdsBH.Replica.Gravitational.WallFactory
open Matrix Filter MeasureTheory MeasureTheory.Measure Set Real ProbabilityTheory
open scoped ENNReal Topology BigOperators ComplexConjugate Matrix.Norms.L2Operator
open SixBirdsQGGR
open SixBirdsBH.Replica.Gravitational
open SixBirdsBH.Replica.Gravitational.WallInverse
open SixBirdsBH.Replica.Gravitational.Joint
open SixBirdsBH.Replica.Scrambling
open SixBirdsBH.Closure.Approximate.MeckesConcentration
open SixBirdsBH.Closure.Approximate.SelectedEarlyEstimate
set_option maxHeartbeats 650000

local instance {I : Type*} : MeasurableSpace (Matrix I I ℂ) := borel _
local instance {I : Type*} : BorelSpace (Matrix I I ℂ) := ⟨rfl⟩
local instance {I : Type*} [Fintype I] [DecidableEq I] :
    CompactSpace (Matrix.unitaryGroup I ℂ) := matrixUnitary_compact
local instance {I : Type*} [Fintype I] [DecidableEq I] :
    IsProbabilityMeasure (frameHaar (I := I)) := isProbabilityMeasure_frameHaar
local instance {I : Type*} [Fintype I] [DecidableEq I] :
    IsHaarMeasure (frameHaar (I := I)) := by
  unfold frameHaar; infer_instance

/-! ### Section 1: Product-Haar measure and subpower head-cell count -/

/-- Literal conditional product-Haar measure on `Fin J₀ → U(D / J₀)` matching `factoryMeasure`. -/
def coarseHaarMeasure (D J₀ : ℕ) :
    Measure (Fin J₀ → Matrix.unitaryGroup (Fin (D / J₀)) ℂ) :=
  Measure.pi fun _ : Fin J₀ => frameHaar (I := Fin (D / J₀))

theorem coarseHaarMeasure_isProbability (D J₀ : ℕ) :
    IsProbabilityMeasure (coarseHaarMeasure D J₀) := by
  unfold coarseHaarMeasure
  exact Measure.pi.instIsProbabilityMeasure _

local instance {D J₀ : ℕ} : IsProbabilityMeasure (coarseHaarMeasure D J₀) :=
  coarseHaarMeasure_isProbability D J₀

/-- Subpower growth of the total joint-cell count `K = J₀ * slotsAt c D J₀`:
for every `ε > 0`, eventually `K ≤ D ^ ε`. -/
theorem cell_count_subpower {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε)
    {d k : ℕ → ℕ} (hd : Tendsto (fun i => (2 ^ d i : ℕ)) atTop atTop)
    (hk : ∀ᶠ i in atTop, (1 : ℝ) ≤ (2 ^ k i : ℕ) ∧ ((2 ^ k i : ℕ) : ℝ) ≤ Real.log (2 ^ d i)) :
    ∀ᶠ i in atTop,
      (Fintype.card (Fin (2 ^ k i) × Fin (slotsAt c (2 ^ d i) (2 ^ k i))) : ℝ) ≤
        ((2 ^ d i : ℕ) : ℝ) ^ ε := by
  have hD_real : Tendsto (fun i => ((2 ^ d i : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hd
  have hlogD : Tendsto (fun i => Real.log ((2 ^ d i : ℕ) : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp hD_real
  have hloglogD : Tendsto (fun i => Real.log (Real.log ((2 ^ d i : ℕ) : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlogD
  have hll_div : Tendsto (fun i => Real.log (Real.log ((2 ^ d i : ℕ) : ℝ)) /
      Real.log ((2 ^ d i : ℕ) : ℝ)) atTop (𝓝 0) := by
    have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp hlogD
    simpa [pow_one, one_mul, add_zero] using h
  have h1 : ∀ᶠ i in atTop, (1 : ℝ) < (2 ^ d i : ℕ) :=
    hD_real.eventually (eventually_gt_atTop 1)
  have h2 : ∀ᶠ i in atTop, (1 : ℝ) ≤ Real.log (Real.log ((2 ^ d i : ℕ) : ℝ)) :=
    hloglogD.eventually (eventually_ge_atTop 1)
  have h3 : ∀ᶠ i in atTop, 36 * c / ε ≤ Real.log (Real.log ((2 ^ d i : ℕ) : ℝ)) :=
    hloglogD.eventually (eventually_ge_atTop (36 * c / ε))
  have h4 : ∀ᶠ i in atTop,
      Real.log (Real.log ((2 ^ d i : ℕ) : ℝ)) / Real.log ((2 ^ d i : ℕ) : ℝ) < ε / 6 :=
    hll_div.eventually (Iio_mem_nhds (by positivity))
  have h5 : ∀ᶠ i in atTop, 3 * (c + 1) / ε ≤ Real.log ((2 ^ d i : ℕ) : ℝ) :=
    hlogD.eventually (eventually_ge_atTop (3 * (c + 1) / ε))
  filter_upwards [hk, h1, h2, h3, h4, h5] with i hki hD1 hll1 hll_big hll_ratio hlog_big
  let D : ℝ := (2 ^ d i : ℕ)
  let J₀ : ℝ := (2 ^ k i : ℕ)
  let y : ℝ := Real.log (Real.log D)
  have hDpos : 0 < D := by positivity
  have hlogD_pos : 0 < Real.log D := Real.log_pos hD1
  have hy_pos : 0 < y := lt_of_lt_of_le zero_lt_one hll1
  have hJ₀_pos : 0 < J₀ := lt_of_lt_of_le zero_lt_one hki.1
  have hlt2 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have ht2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcard : (Fintype.card (Fin (2 ^ k i) × Fin (slotsAt c (2 ^ d i) (2 ^ k i))) : ℝ) =
      J₀ * Joint.head c D J₀ := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.cast_mul]
    congr 1
    unfold slotsAt Joint.head
    dsimp only [D, J₀]
    push_cast
    rfl
  rw [hcard]
  have hhead_pos : 0 < Joint.head c D J₀ := lt_of_lt_of_le zero_lt_one (head_one hki.1)
  have hprod_pos : 0 < J₀ * Joint.head c D J₀ := mul_pos hJ₀_pos hhead_pos
  rw [← Real.exp_log hprod_pos, Real.rpow_def_of_pos hDpos]
  apply Real.exp_le_exp.mpr
  rw [Real.log_mul hJ₀_pos.ne' hhead_pos.ne', Joint.head, Real.log_mul hJ₀_pos.ne' (by positivity),
    Real.log_pow]
  have hD_cast : D = (2 : ℝ) ^ d i := by dsimp [D]; push_cast; rfl
  have hki2 : J₀ ≤ Real.log D := by rw [hD_cast]; exact hki.2
  have hlogJ₀ : Real.log J₀ ≤ y := Real.log_le_log hJ₀_pos hki2
  have h1_bound : 2 * y ≤ (ε / 3) * Real.log D := by
    have := (div_lt_iff₀ hlogD_pos).mp hll_ratio
    linarith
  have h2_bound : c * (12 * Real.log D / y) ≤ (ε / 3) * Real.log D := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hy_pos).mpr
    have hmul := mul_le_mul_of_nonneg_right hll_big hlogD_pos.le
    have hmul' : 36 * c * Real.log D ≤ ε * (y * Real.log D) := by
      have : (36 * c / ε) * Real.log D = 36 * c * Real.log D / ε := by ring
      rw [this, div_le_iff₀ hε] at hmul
      linarith
    linarith
  have hceil1 : (⌈12 * Real.log D / y⌉₊ : ℝ) ≤ 12 * Real.log D / y + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  let r : ℝ := c * (⌈12 * Real.log D / y⌉₊ : ℝ)
  have hceil2 : ((⌈r / Real.log 2⌉₊ : ℕ) : ℝ) * Real.log 2 ≤ r + Real.log 2 := by
    have := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (by positivity : 0 ≤ r / Real.log 2)).le ht2.le
    rw [add_mul, div_mul_cancel₀ _ ht2.ne', one_mul] at this
    exact this
  have h3_bound : c + 1 ≤ (ε / 3) * Real.log D := by
    have hmul := (div_le_iff₀ hε).mp hlog_big
    linarith
  have hr_le : r ≤ (ε / 3) * Real.log D + c := by
    dsimp only [r]
    have := mul_le_mul_of_nonneg_left hceil1 hc.le
    linarith
  linarith

/-! ### Section 2: Hilbert–Schmidt norm algebra and universal trace-word concentration -/

open scoped Matrix.Norms.Frobenius in
theorem hsNorm_nonneg_gen {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (A : CMatrix I J) : 0 ≤ hsNorm A := norm_nonneg A

open scoped Matrix.Norms.Frobenius in
theorem hsNorm_sq_eq_sum {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (A : CMatrix I J) :
    hsNorm A ^ 2 = ∑ i : I, ∑ j : J, Complex.normSq (A i j) := by
  have h := Matrix.frobenius_norm_def A
  change hsNorm A = _ at h
  rw [h]
  have hnn : 0 ≤ ∑ i : I, ∑ j : J, ‖A i j‖ ^ (2 : ℝ) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by positivity
  rw [← Real.rpow_natCast, ← Real.rpow_mul hnn]
  norm_num
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.normSq_eq_norm_sq]

theorem hsNorm_sq_eq_mass {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (A : CMatrix I J) : hsNorm A ^ 2 = mass A := by
  rw [hsNorm_sq_eq_sum]
  unfold mass Joint.gram
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.normSq_apply]
  ring

theorem hsNorm_conjTranspose {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (A : CMatrix I J) : hsNorm Aᴴ = hsNorm A := by
  have hsq : hsNorm Aᴴ ^ 2 = hsNorm A ^ 2 := by
    rw [hsNorm_sq_eq_sum, hsNorm_sq_eq_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp [Matrix.conjTranspose_apply, Complex.normSq_conj]
  nlinarith [hsNorm_nonneg_gen Aᴴ, hsNorm_nonneg_gen A]

theorem hsNorm_submatrix_equiv {I J : Type} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] (e : J ≃ I) (A : CMatrix I I) :
    hsNorm (A.submatrix e e) = hsNorm A := by
  have hsq : hsNorm (A.submatrix e e) ^ 2 = hsNorm A ^ 2 := by
    rw [hsNorm_sq_eq_sum, hsNorm_sq_eq_sum]
    simp only [Matrix.submatrix_apply]
    rw [e.sum_comp (fun i => ∑ j : J, Complex.normSq (A i (e j)))]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact e.sum_comp (fun j => Complex.normSq (A i j))
  nlinarith [hsNorm_nonneg_gen (A.submatrix e e), hsNorm_nonneg_gen A]

open scoped Matrix.Norms.Frobenius in
theorem hsNorm_add_le {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (A B : CMatrix I J) : hsNorm (A + B) ≤ hsNorm A + hsNorm B := norm_add_le A B

theorem hsNorm_one {I : Type} [Fintype I] [DecidableEq I] :
    hsNorm (1 : CMatrix I I) = Real.sqrt (Fintype.card I : ℝ) := by
  have hsq : hsNorm (1 : CMatrix I I) ^ 2 = (Fintype.card I : ℝ) := by
    rw [hsNorm_sq_eq_sum]
    have hrow (i : I) : (∑ j : I, Complex.normSq ((1 : CMatrix I I) i j)) = 1 := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj; simp [hj.symm]
      · intro hi; exact (hi (Finset.mem_univ _)).elim
    simp [hrow]
  rw [← Real.sqrt_sq (hsNorm_nonneg_gen _), hsq]

theorem hsNorm_mul_le_opNorm_mul_hsNorm {I J K : Type} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]
    (A : CMatrix I J) (B : CMatrix J K) :
    hsNorm (A * B) ≤ ‖A‖ * hsNorm B := by
  have hsq : hsNorm (A * B) ^ 2 ≤ (‖A‖ * hsNorm B) ^ 2 := by
    rw [hsNorm_sq_eq_sum, mul_pow, hsNorm_sq_eq_sum]
    rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ) (f := fun i j => Complex.normSq (B i j)),
      Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have hcol : (∑ i : I, Complex.normSq ((A * B) i k)) = power (A *ᵥ fun j => B j k) := by
      unfold power
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
    rw [hcol]
    exact power_estimate A (fun j => B j k)
  exact (sq_le_sq₀ (hsNorm_nonneg_gen _) (mul_nonneg (norm_nonneg _) (hsNorm_nonneg_gen _))).mp hsq

theorem hsNorm_mul_le_hsNorm_mul_opNorm {I J K : Type} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]
    (A : CMatrix I J) (B : CMatrix J K) :
    hsNorm (A * B) ≤ hsNorm A * ‖B‖ := by
  have h1 := hsNorm_mul_le_opNorm_mul_hsNorm Bᴴ Aᴴ
  rw [← Matrix.conjTranspose_mul, hsNorm_conjTranspose, hsNorm_conjTranspose,
    Matrix.l2_opNorm_conjTranspose] at h1
  linarith

theorem hsNorm_le_opNorm_mul_sqrt {I : Type} [Fintype I] [DecidableEq I] (A : CMatrix I I) :
    hsNorm A ≤ ‖A‖ * Real.sqrt (Fintype.card I : ℝ) := by
  have h := hsNorm_mul_le_opNorm_mul_hsNorm A (1 : CMatrix I I)
  simpa [Matrix.mul_one, hsNorm_one] using h

theorem norm_trace_mul_le_hsNorm {I : Type} [Fintype I] [DecidableEq I] (A B : CMatrix I I) :
    ‖(A * B).trace‖ ≤ hsNorm A * hsNorm B := by
  have hcs : (∑ i : I, ∑ j : I, ‖A i j‖ * ‖B j i‖) ^ 2 ≤
      (∑ i : I, ∑ j : I, ‖A i j‖ ^ 2) * (∑ i : I, ∑ j : I, ‖B j i‖ ^ 2) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (I × I))
      (fun p => ‖A p.1 p.2‖) (fun p => ‖B p.2 p.1‖)
    simpa only [Fintype.sum_prod_type] using h
  have hA : ∑ i : I, ∑ j : I, ‖A i j‖ ^ 2 = hsNorm A ^ 2 := by
    rw [hsNorm_sq_eq_sum]; exact Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => (Complex.normSq_eq_norm_sq _).symm
  have hB : ∑ i : I, ∑ j : I, ‖B j i‖ ^ 2 = hsNorm B ^ 2 := by
    rw [hsNorm_sq_eq_sum, Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => (Complex.normSq_eq_norm_sq _).symm
  rw [hA, hB, ← mul_pow] at hcs
  have hsum : ∑ i : I, ∑ j : I, ‖A i j‖ * ‖B j i‖ ≤ hsNorm A * hsNorm B :=
    (sq_le_sq₀ (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)
      (mul_nonneg (hsNorm_nonneg_gen _) (hsNorm_nonneg_gen _))).mp hcs
  calc ‖(A * B).trace‖
      = ‖∑ i : I, ∑ j : I, A i j * B j i‖ := by simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    _ ≤ ∑ i : I, ‖∑ j : I, A i j * B j i‖ := norm_sum_le _ _
    _ ≤ ∑ i : I, ∑ j : I, ‖A i j * B j i‖ := Finset.sum_le_sum fun i _ => norm_sum_le _ _
    _ = ∑ i : I, ∑ j : I, ‖A i j‖ * ‖B j i‖ := Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun j _ => norm_mul _ _
    _ ≤ hsNorm A * hsNorm B := hsum

theorem hsNorm_coarseBlockMatrix_sub {D J₀ : ℕ} (hJ₀D : J₀ ∣ D)
    (U V : Fin J₀ → Matrix.unitaryGroup (Fin (D / J₀)) ℂ) :
    hsNorm (coarseBlockMatrix hJ₀D V - coarseBlockMatrix hJ₀D U) ^ 2 =
      ∑ α : Fin J₀, hsNorm ((V α).val - (U α).val) ^ 2 := by
  let e := coarseEquiv hJ₀D
  let M : CMatrix (Fin J₀ × Fin (D / J₀)) (Fin J₀ × Fin (D / J₀)) :=
    Matrix.of fun p q => if p.1 = q.1 then (V p.1).val p.2 q.2 - (U p.1).val p.2 q.2 else 0
  have hsub : coarseBlockMatrix hJ₀D V - coarseBlockMatrix hJ₀D U = M.submatrix e.symm e.symm := by
    ext i j
    simp only [coarseBlockMatrix, M, Matrix.sub_apply, Matrix.submatrix_apply, Matrix.of_apply]
    by_cases h : ((coarseEquiv hJ₀D).symm i).1 = ((coarseEquiv hJ₀D).symm j).1 <;> simp [e, h]
  rw [hsub, hsNorm_submatrix_equiv e.symm M, hsNorm_sq_eq_sum]
  simp only [Fintype.sum_prod_type, M, Matrix.of_apply]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [hsNorm_sq_eq_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single_of_mem α (Finset.mem_univ _)]
  · simp
  · intro β _ hβα; simp [hβα.symm]

theorem hsNorm_conjugateSample_sub_le {D J₀ : ℕ} (hJ₀D : J₀ ∣ D)
    (perm : Equiv.Perm (Fin D)) {Q₀ : CMatrix (Fin D) (Fin D)} {M : ℝ} (hM : 0 ≤ M)
    (hQ : ‖Q₀‖ ≤ M) (U V : Fin J₀ → Matrix.unitaryGroup (Fin (D / J₀)) ℂ) :
    hsNorm (conjugateSample hJ₀D perm V Q₀ - conjugateSample hJ₀D perm U Q₀) ≤
      2 * M * Real.sqrt (∑ α : Fin J₀, hsNorm ((V α).val - (U α).val) ^ 2) := by
  let BV := coarseBlockMatrix hJ₀D V
  let BU := coarseBlockMatrix hJ₀D U
  have hBV : ‖BV‖ ≤ 1 := l2_opNorm_unitary_le ⟨BV, coarseBlockMatrix_mem_unitary hJ₀D V⟩
  have hBU : ‖BU‖ ≤ 1 := l2_opNorm_unitary_le ⟨BU, coarseBlockMatrix_mem_unitary hJ₀D U⟩
  have hBVh : ‖BVᴴ‖ ≤ 1 := by simpa [Matrix.l2_opNorm_conjTranspose] using hBV
  have hsub : conjugateSample hJ₀D perm V Q₀ - conjugateSample hJ₀D perm U Q₀ =
      (BV * Q₀ * BVᴴ - BU * Q₀ * BUᴴ).submatrix perm.symm perm.symm := by
    ext i j; simp [conjugateSample, BV, BU]
  rw [hsub, hsNorm_submatrix_equiv perm.symm]
  have htel : BV * Q₀ * BVᴴ - BU * Q₀ * BUᴴ =
      (BV - BU) * (Q₀ * BVᴴ) + (BU * Q₀) * (BV - BU)ᴴ := by
    rw [Matrix.conjTranspose_sub]
    noncomm_ring
  rw [htel]
  have h1 : hsNorm ((BV - BU) * (Q₀ * BVᴴ)) ≤ M * hsNorm (BV - BU) := by
    calc hsNorm ((BV - BU) * (Q₀ * BVᴴ))
        ≤ hsNorm (BV - BU) * ‖Q₀ * BVᴴ‖ := hsNorm_mul_le_hsNorm_mul_opNorm _ _
      _ ≤ hsNorm (BV - BU) * (‖Q₀‖ * ‖BVᴴ‖) :=
            mul_le_mul_of_nonneg_left (Matrix.l2_opNorm_mul _ _) (hsNorm_nonneg_gen _)
      _ ≤ hsNorm (BV - BU) * (M * 1) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul hQ hBVh (norm_nonneg _) hM) (hsNorm_nonneg_gen _)
      _ = M * hsNorm (BV - BU) := by ring
  have h2 : hsNorm ((BU * Q₀) * (BV - BU)ᴴ) ≤ M * hsNorm (BV - BU) := by
    calc hsNorm ((BU * Q₀) * (BV - BU)ᴴ)
        ≤ ‖BU * Q₀‖ * hsNorm (BV - BU)ᴴ := hsNorm_mul_le_opNorm_mul_hsNorm _ _
      _ = ‖BU * Q₀‖ * hsNorm (BV - BU) := by rw [hsNorm_conjTranspose]
      _ ≤ (‖BU‖ * ‖Q₀‖) * hsNorm (BV - BU) :=
            mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (hsNorm_nonneg_gen _)
      _ ≤ (1 * M) * hsNorm (BV - BU) := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul hBU hQ (norm_nonneg _) zero_le_one) (hsNorm_nonneg_gen _)
      _ = M * hsNorm (BV - BU) := by ring
  have hrt : hsNorm (BV - BU) = Real.sqrt (∑ α : Fin J₀, hsNorm ((V α).val - (U α).val) ^ 2) := by
    rw [← Real.sqrt_sq (hsNorm_nonneg_gen (BV - BU)), hsNorm_coarseBlockMatrix_sub]
  calc hsNorm ((BV - BU) * (Q₀ * BVᴴ) + (BU * Q₀) * (BV - BU)ᴴ)
      ≤ hsNorm ((BV - BU) * (Q₀ * BVᴴ)) + hsNorm ((BU * Q₀) * (BV - BU)ᴴ) := hsNorm_add_le _ _
    _ ≤ M * hsNorm (BV - BU) + M * hsNorm (BV - BU) := add_le_add h1 h2
    _ = 2 * M * Real.sqrt (∑ α : Fin J₀, hsNorm ((V α).val - (U α).val) ^ 2) := by rw [hrt]; ring

/-- Noncommuting alternating matrix word `B 0 * Y * B 1 * Y * ... * B (k-1) * Y`. -/
def wordProd {I : Type*} [Fintype I] [DecidableEq I] :
    ∀ k : ℕ, (Fin k → Matrix I I ℂ) → Matrix I I ℂ → Matrix I I ℂ
  | 0, _, _ => 1
  | k + 1, B, Y => wordProd k (fun r => B r.castSucc) Y * (B (Fin.last k) * Y)

theorem wordProd_opNorm_le {I : Type} [Fintype I] [DecidableEq I] :
    ∀ (k : ℕ) (B : Fin k → CMatrix I I) (Y : CMatrix I I) {M : ℝ},
      0 ≤ M → (∀ r, ‖B r‖ ≤ 1) → ‖Y‖ ≤ M → ‖wordProd k B Y‖ ≤ M ^ k
  | 0, _, _, M, _, _, _ => by
      simp only [wordProd, pow_zero]
      have h1 : (1 : CMatrix I I) = Matrix.diagonal (fun _ : I => (1 : ℂ)) := by
        ext i j; simp [Matrix.one_apply, Matrix.diagonal_apply]
      rw [h1, Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
      intro _; simp
  | k + 1, B, Y, M, hM, hB, hY => by
      simp only [wordProd]
      have hprev := wordProd_opNorm_le k (fun r => B r.castSucc) Y hM (fun r => hB r.castSucc) hY
      have hlast : ‖B (Fin.last k) * Y‖ ≤ M :=
        (Matrix.l2_opNorm_mul _ _).trans <|
          (mul_le_mul (hB (Fin.last k)) hY (norm_nonneg _) zero_le_one).trans_eq (one_mul M)
      calc ‖wordProd k (fun r => B r.castSucc) Y * (B (Fin.last k) * Y)‖
          ≤ ‖wordProd k (fun r => B r.castSucc) Y‖ * ‖B (Fin.last k) * Y‖ := Matrix.l2_opNorm_mul _ _
        _ ≤ M ^ k * M := mul_le_mul hprev hlast (norm_nonneg _) (pow_nonneg hM k)
        _ = M ^ (k + 1) := by rw [pow_succ]

/-- Stronger Hilbert–Schmidt Lipschitz bound for `wordProd`:
`hsNorm (wordProd k B Y₁ - wordProd k B Y₂) ≤ k * M ^ (k - 1) * hsNorm (Y₁ - Y₂)`. -/
theorem hsNorm_wordProd_sub_le {I : Type} [Fintype I] [DecidableEq I] :
    ∀ (k : ℕ) (B : Fin k → CMatrix I I) (Y₁ Y₂ : CMatrix I I) {M : ℝ},
      0 ≤ M → (∀ r, ‖B r‖ ≤ 1) → ‖Y₁‖ ≤ M → ‖Y₂‖ ≤ M →
      hsNorm (wordProd k B Y₁ - wordProd k B Y₂) ≤
        (k : ℝ) * M ^ (k - 1) * hsNorm (Y₁ - Y₂) := by
  intro k
  induction k with
  | zero =>
    intro B Y₁ Y₂ M _ _ _ _
    simp only [wordProd, Nat.cast_zero, zero_mul]
    have h11 : (1 : CMatrix I I) - 1 = 0 := sub_self _
    have h0 : hsNorm (0 : CMatrix I I) = 0 := by
      open scoped Matrix.Norms.Frobenius in exact norm_zero
    rw [h11, h0]
  | succ k ih =>
    intro B Y₁ Y₂ M hM hB hY₁ hY₂
    let B' : Fin k → CMatrix I I := fun r => B r.castSucc
    let P₁ := wordProd k B' Y₁
    let P₂ := wordProd k B' Y₂
    let L := B (Fin.last k)
    have hP₂ : ‖P₂‖ ≤ M ^ k := wordProd_opNorm_le k B' Y₂ hM (fun r => hB r.castSucc) hY₂
    have hL : ‖L‖ ≤ 1 := hB (Fin.last k)
    have hLY₁ : ‖L * Y₁‖ ≤ M :=
      (Matrix.l2_opNorm_mul _ _).trans <|
        (mul_le_mul hL hY₁ (norm_nonneg _) zero_le_one).trans_eq (one_mul M)
    have hsplit : wordProd (k + 1) B Y₁ - wordProd (k + 1) B Y₂ =
        (P₁ - P₂) * (L * Y₁) + (P₂ * L) * (Y₁ - Y₂) := by
      simp only [wordProd, P₁, P₂, B', L]; noncomm_ring
    rw [hsplit]
    have hterm1 : hsNorm ((P₁ - P₂) * (L * Y₁)) ≤ (k : ℝ) * M ^ k * hsNorm (Y₁ - Y₂) := by
      cases k with
      | zero =>
        have hPeq : P₁ - P₂ = 0 := by simp [P₁, P₂, wordProd]
        rw [hPeq, Matrix.zero_mul]
        have h0 : hsNorm (0 : CMatrix I I) = 0 := by
          open scoped Matrix.Norms.Frobenius in exact norm_zero
        rw [h0]; simp
      | succ m =>
        have hih := ih B' Y₁ Y₂ hM (fun r => hB r.castSucc) hY₁ hY₂
        simp only [Nat.add_sub_cancel] at hih
        calc hsNorm ((P₁ - P₂) * (L * Y₁))
            ≤ hsNorm (P₁ - P₂) * ‖L * Y₁‖ := hsNorm_mul_le_hsNorm_mul_opNorm _ _
          _ ≤ (((m + 1 : ℕ) : ℝ) * M ^ m * hsNorm (Y₁ - Y₂)) * M :=
                mul_le_mul hih hLY₁ (norm_nonneg _)
                  (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hM _)) (hsNorm_nonneg_gen _))
          _ = ((m + 1 : ℕ) : ℝ) * M ^ (m + 1) * hsNorm (Y₁ - Y₂) := by rw [pow_succ]; ring
    have hterm2 : hsNorm ((P₂ * L) * (Y₁ - Y₂)) ≤ M ^ k * hsNorm (Y₁ - Y₂) := by
      have hP₂L : ‖P₂ * L‖ ≤ M ^ k :=
        (Matrix.l2_opNorm_mul _ _).trans <|
          (mul_le_mul hP₂ hL (norm_nonneg _) (pow_nonneg hM k)).trans_eq (mul_one _)
      exact (hsNorm_mul_le_opNorm_mul_hsNorm _ _).trans
        (mul_le_mul_of_nonneg_right hP₂L (hsNorm_nonneg_gen _))
    simp only [Nat.add_sub_cancel]
    calc hsNorm ((P₁ - P₂) * (L * Y₁) + (P₂ * L) * (Y₁ - Y₂))
        ≤ hsNorm ((P₁ - P₂) * (L * Y₁)) + hsNorm ((P₂ * L) * (Y₁ - Y₂)) := hsNorm_add_le _ _
      _ ≤ (k : ℝ) * M ^ k * hsNorm (Y₁ - Y₂) + M ^ k * hsNorm (Y₁ - Y₂) := add_le_add hterm1 hterm2
      _ = ((k + 1 : ℕ) : ℝ) * M ^ k * hsNorm (Y₁ - Y₂) := by push_cast; ring

/-- Normalized trace word `W(U₀) = D⁻¹ Tr(B_0 Y(U₀) ⋯ B_{k-1} Y(U₀))` for `Y(U₀) = Π U₀ Q₀ U₀* Π*`. -/
def traceWord {D J₀ : ℕ} (hJ₀D : J₀ ∣ D) (perm : Equiv.Perm (Fin D))
    (Q₀ : CMatrix (Fin D) (Fin D)) {k : ℕ} (B : Fin k → CMatrix (Fin D) (Fin D))
    (U₀ : Fin J₀ → Matrix.unitaryGroup (Fin (D / J₀)) ℂ) : ℂ :=
  ((D : ℂ))⁻¹ * (wordProd k B (conjugateSample hJ₀D perm U₀ Q₀)).trace

theorem traceWord_lipschitz {D J₀ : ℕ} (hD : 0 < D) (hJ₀D : J₀ ∣ D)
    (perm : Equiv.Perm (Fin D)) {Q₀ : CMatrix (Fin D) (Fin D)} {M : ℝ} (hM : 0 ≤ M)
    (hQ : ‖Q₀‖ ≤ M) {k : ℕ} (hk : 1 ≤ k) (B : Fin k → CMatrix (Fin D) (Fin D))
    (hB : ∀ r, ‖B r‖ ≤ 1) (U V : Fin J₀ → Matrix.unitaryGroup (Fin (D / J₀)) ℂ) :
    ‖traceWord hJ₀D perm Q₀ B V - traceWord hJ₀D perm Q₀ B U‖ ≤
      (2 * (k : ℝ) * M ^ k / Real.sqrt (D : ℝ)) *
        Real.sqrt (∑ α : Fin J₀, hsNorm ((V α).val - (U α).val) ^ 2) := by
  have hDpos : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  have hY_norm (W : Fin J₀ → Matrix.unitaryGroup (Fin (D / J₀)) ℂ) :
      ‖conjugateSample hJ₀D perm W Q₀‖ ≤ M :=
    (conjugateSample_opNorm_le hJ₀D perm W Q₀).trans hQ
  have hsub : traceWord hJ₀D perm Q₀ B V - traceWord hJ₀D perm Q₀ B U =
      ((D : ℂ))⁻¹ * ((wordProd k B (conjugateSample hJ₀D perm V Q₀) -
        wordProd k B (conjugateSample hJ₀D perm U Q₀)) * 1).trace := by
    unfold traceWord
    rw [Matrix.mul_one, Matrix.trace_sub, mul_sub]
  rw [hsub, norm_mul, norm_inv, Complex.norm_natCast]
  have htr := norm_trace_mul_le_hsNorm
    (wordProd k B (conjugateSample hJ₀D perm V Q₀) -
      wordProd k B (conjugateSample hJ₀D perm U Q₀))
    (1 : CMatrix (Fin D) (Fin D))
  rw [hsNorm_one, Fintype.card_fin] at htr
  have hwp := hsNorm_wordProd_sub_le k B (conjugateSample hJ₀D perm V Q₀)
    (conjugateSample hJ₀D perm U Q₀) hM hB (hY_norm V) (hY_norm U)
  have hYsub := hsNorm_conjugateSample_sub_le hJ₀D perm hM hQ U V
  have hpow : M ^ (k - 1) * M = M ^ k := by
    cases k with
    | zero => omega
    | succ m => simp [pow_succ]
  calc (D : ℝ)⁻¹ * ‖((wordProd k B (conjugateSample hJ₀D perm V Q₀) -
          wordProd k B (conjugateSample hJ₀D perm U Q₀)) * 1).trace‖
      ≤ (D : ℝ)⁻¹ * (hsNorm (wordProd k B (conjugateSample hJ₀D perm V Q₀) -
          wordProd k B (conjugateSample hJ₀D perm U Q₀)) * Real.sqrt (D : ℝ)) :=
        mul_le_mul_of_nonneg_left htr (by positivity)
    _ ≤ (D : ℝ)⁻¹ * (((k : ℝ) * M ^ (k - 1) *
          (2 * M * Real.sqrt (∑ α : Fin J₀, hsNorm ((V α).val - (U α).val) ^ 2))) *
          Real.sqrt (D : ℝ)) := by
        gcongr
        exact hwp.trans (mul_le_mul_of_nonneg_left hYsub (by positivity))
    _ = (2 * (k : ℝ) * (M ^ (k - 1) * M) * (Real.sqrt (D : ℝ) / (D : ℝ))) *
          Real.sqrt (∑ α : Fin J₀, hsNorm ((V α).val - (U α).val) ^ 2) := by ring
    _ = (2 * (k : ℝ) * M ^ k / Real.sqrt (D : ℝ)) *
          Real.sqrt (∑ α : Fin J₀, hsNorm ((V α).val - (U α).val) ^ 2) := by
        rw [hpow]
        have hsqrt : Real.sqrt (D : ℝ) / (D : ℝ) = (Real.sqrt (D : ℝ))⁻¹ := by
          have hspos : 0 < Real.sqrt (D : ℝ) := Real.sqrt_pos.mpr hDpos
          rw [div_eq_iff hDpos.ne', eq_comm, inv_mul_eq_iff_eq_mul₀ hspos.ne', Real.mul_self_sqrt hDpos.le]
        rw [hsqrt, div_eq_mul_inv]

/-- Direct upper-tail concentration on `coarseHaarMeasure D J₀` from `MeckesMeckesCor17`. -/
theorem coarseHaar_upper_tail (published : MeckesMeckesCor17) {D J₀ : ℕ}
    (hJ₀ : 0 < J₀) (hn₀ : 0 < D / J₀)
    (F : (Fin J₀ → Matrix.unitaryGroup (Fin (D / J₀)) ℂ) → ℝ) {L : ℝ} (hL : 0 < L)
    (hLip : ∀ U V, |F V - F U| ≤ L * Real.sqrt (∑ α : Fin J₀, hsNorm ((V α).val - (U α).val) ^ 2))
    {t : ℝ} (ht : 0 < t) :
    (coarseHaarMeasure D J₀).real {U₀ | (∫ x, F x ∂coarseHaarMeasure D J₀) + t ≤ F U₀} ≤
      Real.exp (-((D / J₀ : ℕ) : ℝ) * t ^ 2 / (12 * L ^ 2)) := by
  haveI : Nonempty (Fin J₀) := ⟨⟨0, hJ₀⟩⟩
  haveI : Nonempty (Fin (D / J₀)) := ⟨⟨0, hn₀⟩⟩
  let μ := coarseHaarMeasure D J₀
  have hmp : ∀ α : Fin J₀, MeasurePreserving (fun U₀ : Fin J₀ → Matrix.unitaryGroup (Fin (D / J₀)) ℂ => U₀ α)
      μ (frameHaar (I := Fin (D / J₀))) := fun α =>
    MeasureTheory.measurePreserving_eval (fun _ : Fin J₀ => frameHaar (I := Fin (D / J₀))) α
  have hindep : iIndepFun (fun (α : Fin J₀) (U₀ : Fin J₀ → Matrix.unitaryGroup (Fin (D / J₀)) ℂ) => U₀ α) μ :=
    ProbabilityTheory.iIndepFun_pi (fun _ => aemeasurable_id)
  have h := published (Fin J₀) (fun _ => Fin (D / J₀))
    (Fin J₀ → Matrix.unitaryGroup (Fin (D / J₀)) ℂ) μ (fun α U₀ => U₀ α)
    hmp hindep F L hL hLip t ht
  simp only [Fintype.card_fin, Finset.inf'_const] at h
  exact h

/-- Two-sided real concentration on `coarseHaarMeasure D J₀`. -/
theorem coarseHaar_two_sided_tail (published : MeckesMeckesCor17) {D J₀ : ℕ}
    (hJ₀ : 0 < J₀) (hn₀ : 0 < D / J₀)
    (F : (Fin J₀ → Matrix.unitaryGroup (Fin (D / J₀)) ℂ) → ℝ) {L : ℝ} (hL : 0 < L)
    (hLip : ∀ U V, |F V - F U| ≤ L * Real.sqrt (∑ α : Fin J₀, hsNorm ((V α).val - (U α).val) ^ 2))
    {t : ℝ} (ht : 0 < t) :
    (coarseHaarMeasure D J₀).real {U₀ | t ≤ |F U₀ - ∫ x, F x ∂coarseHaarMeasure D J₀|} ≤
      2 * Real.exp (-((D / J₀ : ℕ) : ℝ) * t ^ 2 / (12 * L ^ 2)) := by
  let μ := coarseHaarMeasure D J₀
  let m := ∫ x, F x ∂μ
  have hup := coarseHaar_upper_tail published hJ₀ hn₀ F hL hLip ht
  have hdn := coarseHaar_upper_tail published hJ₀ hn₀ (fun x => -F x) hL
    (fun U V => by
      rw [show -F V - -F U = -(F V - F U) by ring, abs_neg]
      exact hLip U V) ht
  rw [integral_neg] at hdn
  calc μ.real {U₀ | t ≤ |F U₀ - m|}
      ≤ μ.real ({U₀ | m + t ≤ F U₀} ∪ {U₀ | -m + t ≤ -F U₀}) := by
        refine measureReal_mono (fun U₀ hU => ?_) (measure_ne_top μ _)
        change t ≤ |F U₀ - m| at hU
        rcases le_abs.mp hU with h1 | h2
        · left; change m + t ≤ F U₀; linarith
        · right; change -m + t ≤ -F U₀; linarith
    _ ≤ μ.real {U₀ | m + t ≤ F U₀} + μ.real {U₀ | -m + t ≤ -F U₀} := measureReal_union_le _ _
    _ ≤ 2 * Real.exp (-((D / J₀ : ℕ) : ℝ) * t ^ 2 / (12 * L ^ 2)) := by linarith

/-- Two-sided complex concentration on `coarseHaarMeasure D J₀` (factor `4`, denominator `24 * L²`). -/
theorem coarseHaar_complex_tail (published : MeckesMeckesCor17) {D J₀ : ℕ}
    (hJ₀ : 0 < J₀) (hn₀ : 0 < D / J₀)
    (F : (Fin J₀ → Matrix.unitaryGroup (Fin (D / J₀)) ℂ) → ℂ) {L : ℝ} (hL : 0 < L)
    (hLip : ∀ U V, ‖F V - F U‖ ≤ L * Real.sqrt (∑ α : Fin J₀, hsNorm ((V α).val - (U α).val) ^ 2))
    (hInt : Integrable F (coarseHaarMeasure D J₀))
    {t : ℝ} (ht : 0 < t) :
    (coarseHaarMeasure D J₀).real {U₀ | t ≤ ‖F U₀ - ∫ x, F x ∂coarseHaarMeasure D J₀‖} ≤
      4 * Real.exp (-((D / J₀ : ℕ) : ℝ) * t ^ 2 / (24 * L ^ 2)) := by
  let μ := coarseHaarMeasure D J₀
  let m := ∫ x, F x ∂μ
  have hre_m : m.re = ∫ x, (F x).re ∂μ := (Complex.reCLM.integral_comp_comm hInt).symm
  have him_m : m.im = ∫ x, (F x).im ∂μ := (Complex.imCLM.integral_comp_comm hInt).symm
  have hLip_re : ∀ U V, |(F V).re - (F U).re| ≤
      L * Real.sqrt (∑ α : Fin J₀, hsNorm ((V α).val - (U α).val) ^ 2) := fun U V => by
    have h := (Complex.abs_re_le_norm (F V - F U)).trans (hLip U V)
    simpa [Complex.sub_re] using h
  have hLip_im : ∀ U V, |(F V).im - (F U).im| ≤
      L * Real.sqrt (∑ α : Fin J₀, hsNorm ((V α).val - (U α).val) ^ 2) := fun U V => by
    have h := (Complex.abs_im_le_norm (F V - F U)).trans (hLip U V)
    simpa [Complex.sub_im] using h
  have ht' : 0 < t / Real.sqrt 2 := div_pos ht (Real.sqrt_pos.mpr (by norm_num))
  have hre := coarseHaar_two_sided_tail published hJ₀ hn₀ (fun x => (F x).re) hL hLip_re ht'
  have him := coarseHaar_two_sided_tail published hJ₀ hn₀ (fun x => (F x).im) hL hLip_im ht'
  have hexp_eq : -((D / J₀ : ℕ) : ℝ) * (t / Real.sqrt 2) ^ 2 / (12 * L ^ 2) =
      -((D / J₀ : ℕ) : ℝ) * t ^ 2 / (24 * L ^ 2) := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
  rw [hexp_eq] at hre him
  have hsub : {U₀ | t ≤ ‖F U₀ - m‖} ⊆
      {U₀ | t / Real.sqrt 2 ≤ |(F U₀).re - ∫ x, (F x).re ∂μ|} ∪
      {U₀ | t / Real.sqrt 2 ≤ |(F U₀).im - ∫ x, (F x).im ∂μ|} := by
    intro U₀ hU
    change t ≤ ‖F U₀ - m‖ at hU
    rw [← hre_m, ← him_m]
    by_contra hnot
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_le] at hnot
    have h1 : ((F U₀ - m).re) ^ 2 < (t / Real.sqrt 2) ^ 2 := by
      have : |(F U₀ - m).re| < t / Real.sqrt 2 := by simpa [Complex.sub_re] using hnot.1
      have hsq := (sq_lt_sq₀ (abs_nonneg _) ht'.le).mpr this
      simpa [sq_abs] using hsq
    have h2 : ((F U₀ - m).im) ^ 2 < (t / Real.sqrt 2) ^ 2 := by
      have : |(F U₀ - m).im| < t / Real.sqrt 2 := by simpa [Complex.sub_im] using hnot.2
      have hsq := (sq_lt_sq₀ (abs_nonneg _) ht'.le).mpr this
      simpa [sq_abs] using hsq
    have hnorm_sq : ‖F U₀ - m‖ ^ 2 = (F U₀ - m).re ^ 2 + (F U₀ - m).im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have hsum_lt : ‖F U₀ - m‖ ^ 2 < t ^ 2 := by
      rw [hnorm_sq]
      have hdiv : (t / Real.sqrt 2) ^ 2 = t ^ 2 / 2 := by
        rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      linarith
    have hge : t ^ 2 ≤ ‖F U₀ - m‖ ^ 2 := pow_le_pow_left₀ ht.le hU 2
    linarith
  calc μ.real {U₀ | t ≤ ‖F U₀ - m‖}
      ≤ μ.real ({U₀ | t / Real.sqrt 2 ≤ |(F U₀).re - ∫ x, (F x).re ∂μ|} ∪
          {U₀ | t / Real.sqrt 2 ≤ |(F U₀).im - ∫ x, (F x).im ∂μ|}) :=
        measureReal_mono hsub (measure_ne_top μ _)
    _ ≤ μ.real {U₀ | t / Real.sqrt 2 ≤ |(F U₀).re - ∫ x, (F x).re ∂μ|} +
        μ.real {U₀ | t / Real.sqrt 2 ≤ |(F U₀).im - ∫ x, (F x).im ∂μ|} := measureReal_union_le _ _
    _ ≤ 4 * Real.exp (-((D / J₀ : ℕ) : ℝ) * t ^ 2 / (24 * L ^ 2)) := by linarith

theorem wordProd_continuous {I : Type} [Fintype I] [DecidableEq I]
    {X : Type*} [TopologicalSpace X] :
    ∀ (k : ℕ) (B : Fin k → CMatrix I I) (Y : X → CMatrix I I),
      Continuous Y → Continuous (fun x => wordProd k B (Y x))
  | 0, _, _, _ => continuous_const
  | k + 1, B, Y, hY =>
      (wordProd_continuous k (fun r => B r.castSucc) Y hY).mul (continuous_const.mul hY)

theorem coarseBlockMatrix_continuous {D J₀ : ℕ} (hJ₀D : J₀ ∣ D) :
    Continuous (coarseBlockMatrix (D := D) (J₀ := J₀) hJ₀D) := by
  rw [continuous_pi_iff]; intro i
  rw [continuous_pi_iff]; intro j
  simp only [coarseBlockMatrix, Matrix.submatrix_apply, Matrix.of_apply]
  split_ifs
  · exact (continuous_subtype_val.comp (continuous_apply _)).matrix_elem _ _
  · exact continuous_const

theorem conjugateSample_continuous {D J₀ : ℕ} (hJ₀D : J₀ ∣ D) (perm : Equiv.Perm (Fin D))
    (Q₀ : CMatrix (Fin D) (Fin D)) :
    Continuous (fun U₀ => conjugateSample hJ₀D perm U₀ Q₀) := by
  have hU := coarseBlockMatrix_continuous hJ₀D
  have hprod : Continuous (fun U₀ => coarseBlockMatrix hJ₀D U₀ * Q₀ * (coarseBlockMatrix hJ₀D U₀)ᴴ) :=
    (hU.mul continuous_const).mul (by
      rw [continuous_pi_iff]; intro i; rw [continuous_pi_iff]; intro j
      exact continuous_star.comp (hU.matrix_elem j i))
  rw [continuous_pi_iff]; intro i; rw [continuous_pi_iff]; intro j
  exact hprod.matrix_elem (perm.symm i) (perm.symm j)

theorem traceWord_continuous {D J₀ : ℕ} (hJ₀D : J₀ ∣ D) (perm : Equiv.Perm (Fin D))
    (Q₀ : CMatrix (Fin D) (Fin D)) {k : ℕ} (B : Fin k → CMatrix (Fin D) (Fin D)) :
    Continuous (traceWord hJ₀D perm Q₀ B) := by
  unfold traceWord
  refine continuous_const.mul ?_
  have hwp := wordProd_continuous k B (fun U₀ => conjugateSample hJ₀D perm U₀ Q₀)
    (conjugateSample_continuous hJ₀D perm Q₀)
  exact continuous_finset_sum _ fun i _ => hwp.matrix_elem i i

/-- Universal conditional trace-word concentration on the literal M3 product-Haar law:
`P(|W - E W| ≥ t) ≤ 4 exp(-(D * (D / J₀) * t²) / (96 * k² * M^{2k}))`. -/
theorem traceWord_concentration (published : MeckesMeckesCor17) {D J₀ : ℕ}
    (hD : 0 < D) (hJ₀ : 0 < J₀) (hn₀ : 0 < D / J₀) (hJ₀D : J₀ ∣ D)
    (perm : Equiv.Perm (Fin D)) {Q₀ : CMatrix (Fin D) (Fin D)} {M : ℝ} (hM : 0 < M)
    (hQ : ‖Q₀‖ ≤ M) {k : ℕ} (hk : 1 ≤ k) (B : Fin k → CMatrix (Fin D) (Fin D))
    (hB : ∀ r, ‖B r‖ ≤ 1) {t : ℝ} (ht : 0 < t) :
    (coarseHaarMeasure D J₀).real
        {U₀ | t ≤ ‖traceWord hJ₀D perm Q₀ B U₀ -
          ∫ x, traceWord hJ₀D perm Q₀ B x ∂coarseHaarMeasure D J₀‖} ≤
      4 * Real.exp (-((D : ℝ) * ((D / J₀ : ℕ) : ℝ) * t ^ 2) /
        (96 * (k : ℝ) ^ 2 * M ^ (2 * k))) := by
  let L : ℝ := 2 * (k : ℝ) * M ^ k / Real.sqrt (D : ℝ)
  have hDpos : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hL : 0 < L := by dsimp [L]; positivity
  have hInt : Integrable (traceWord hJ₀D perm Q₀ B) (coarseHaarMeasure D J₀) :=
    (traceWord_continuous hJ₀D perm Q₀ B).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h := coarseHaar_complex_tail published hJ₀ hn₀ (traceWord hJ₀D perm Q₀ B) hL
    (traceWord_lipschitz hD hJ₀D perm hM.le hQ hk B hB) hInt ht
  refine h.trans_eq ?_
  congr 2
  dsimp only [L]
  rw [div_pow, Real.sq_sqrt hDpos.le, mul_pow, mul_pow, ← pow_mul, mul_comm k 2]
  field_simp [hDpos.ne', hkpos.ne', hM.ne']
  ring

/-- Second-moment integration of a sub-Gaussian two-sided tail via Mathlib's layercake theorem. -/
theorem integral_sq_le_of_subgaussian_tail {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (Y : Ω → ℝ) (hY : ∀ u, 0 ≤ Y u) {K C : ℝ} (hK : 0 < K) (_hC : 0 ≤ C)
    (hi : Integrable (fun u => Y u ^ 2) μ)
    (htail : ∀ t > 0, μ.real {u | t ≤ Y u} ≤ C * Real.exp (-K * t ^ 2)) :
    ∫ u, Y u ^ 2 ∂μ ≤ C / K := by
  have heval : (∫ t in Ioi (0 : ℝ), Real.exp (-K * t)) = 1 / K := by
    have h := integral_exp_neg_mul_rpow (p := (1 : ℝ)) zero_lt_one hK
    have hG : Real.Gamma ((1 : ℝ) + 1) = 1 := by
      rw [Real.Gamma_add_one one_ne_zero, Real.Gamma_one, one_mul]
    simp only [div_one, Real.rpow_one, Real.rpow_neg hK.le, hG, mul_one, neg_mul] at h
    simpa [one_div] using h
  have hiG : IntegrableOn (fun t : ℝ => Real.exp (-K * t)) (Ioi 0) := by
    by_contra hn
    rw [integral_undef hn] at heval
    have : 0 < 1 / K := one_div_pos.mpr hK
    linarith
  rw [hi.integral_eq_integral_meas_le (ae_of_all _ (fun u => sq_nonneg (Y u)))]
  calc ∫ t in Ioi (0 : ℝ), μ.real {u | t ≤ Y u ^ 2}
      ≤ ∫ t in Ioi (0 : ℝ), C * Real.exp (-K * t) := by
        apply integral_mono_of_nonneg (ae_of_all _ (fun _ => measureReal_nonneg)) (hiG.const_mul C)
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht' : 0 < t := ht
        have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht'.le
        have hinc : {u | t ≤ Y u ^ 2} ⊆ {u | Real.sqrt t ≤ Y u} := fun u hu => by
          change t ≤ Y u ^ 2 at hu
          rw [← hsq] at hu
          exact (sq_le_sq₀ (Real.sqrt_nonneg _) (hY u)).mp hu
        simpa [hsq] using (measureReal_mono hinc (measure_ne_top μ _)).trans
          (htail (Real.sqrt t) (Real.sqrt_pos.mpr ht'))
    _ = C / K := by rw [integral_const_mul, heval]; ring

/-- Variance bound `∫ ‖W - E W‖² ≤ 384 k² M^{2k} / (D n₀)` for any normalized trace word. -/
theorem traceWord_variance_le (published : MeckesMeckesCor17) {D J₀ : ℕ}
    (hD : 0 < D) (hJ₀ : 0 < J₀) (hn₀ : 0 < D / J₀) (hJ₀D : J₀ ∣ D)
    (perm : Equiv.Perm (Fin D)) {Q₀ : CMatrix (Fin D) (Fin D)} {M : ℝ} (hM : 0 < M)
    (hQ : ‖Q₀‖ ≤ M) {k : ℕ} (hk : 1 ≤ k) (B : Fin k → CMatrix (Fin D) (Fin D))
    (hB : ∀ r, ‖B r‖ ≤ 1) :
    (∫ U₀, ‖traceWord hJ₀D perm Q₀ B U₀ -
        ∫ x, traceWord hJ₀D perm Q₀ B x ∂coarseHaarMeasure D J₀‖ ^ 2 ∂coarseHaarMeasure D J₀) ≤
      384 * (k : ℝ) ^ 2 * M ^ (2 * k) / ((D : ℝ) * ((D / J₀ : ℕ) : ℝ)) := by
  let μ := coarseHaarMeasure D J₀
  let W := traceWord hJ₀D perm Q₀ B
  let m := ∫ x, W x ∂μ
  let K : ℝ := (D : ℝ) * ((D / J₀ : ℕ) : ℝ) / (96 * (k : ℝ) ^ 2 * M ^ (2 * k))
  have hDpos : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  have hn₀pos : (0 : ℝ) < (D / J₀ : ℕ) := Nat.cast_pos.mpr hn₀
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hK : 0 < K := by dsimp [K]; positivity
  have hi : Integrable (fun U₀ => ‖W U₀ - m‖ ^ 2) μ :=
    (((traceWord_continuous hJ₀D perm Q₀ B).sub continuous_const).norm.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h := integral_sq_le_of_subgaussian_tail μ (fun U₀ => ‖W U₀ - m‖)
    (fun _ => norm_nonneg _) hK (by norm_num : (0 : ℝ) ≤ 4) hi fun t ht => by
      have ht' := traceWord_concentration published hD hJ₀ hn₀ hJ₀D perm hM hQ hk B hB ht
      refine ht'.trans_eq ?_
      congr 2; dsimp [K]; ring
  refine h.trans_eq ?_
  dsimp [K]; field_simp [hDpos.ne', hn₀pos.ne', hkpos.ne', hM.ne']; ring

/-- Covariance factorization bound for two normalized trace words (used to factorize
spectator traces in the conditional Haar recursion):
`‖E[W₁ W₂] - E[W₁] E[W₂]‖ ≤ 384 k₁ k₂ M^{k₁ + k₂} / (D n₀)`. -/
theorem traceWord_cov_le (published : MeckesMeckesCor17) {D J₀ : ℕ}
    (hD : 0 < D) (hJ₀ : 0 < J₀) (hn₀ : 0 < D / J₀) (hJ₀D : J₀ ∣ D)
    (perm : Equiv.Perm (Fin D)) {Q₀ : CMatrix (Fin D) (Fin D)} {M : ℝ} (hM : 0 < M)
    (hQ : ‖Q₀‖ ≤ M) {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂)
    (B₁ : Fin k₁ → CMatrix (Fin D) (Fin D)) (hB₁ : ∀ r, ‖B₁ r‖ ≤ 1)
    (B₂ : Fin k₂ → CMatrix (Fin D) (Fin D)) (hB₂ : ∀ r, ‖B₂ r‖ ≤ 1) :
    ‖(∫ U₀, traceWord hJ₀D perm Q₀ B₁ U₀ * traceWord hJ₀D perm Q₀ B₂ U₀ ∂coarseHaarMeasure D J₀) -
      (∫ U₀, traceWord hJ₀D perm Q₀ B₁ U₀ ∂coarseHaarMeasure D J₀) *
      (∫ U₀, traceWord hJ₀D perm Q₀ B₂ U₀ ∂coarseHaarMeasure D J₀)‖ ≤
      384 * (k₁ : ℝ) * (k₂ : ℝ) * M ^ (k₁ + k₂) / ((D : ℝ) * ((D / J₀ : ℕ) : ℝ)) := by
  let μ := coarseHaarMeasure D J₀
  let W₁ := traceWord hJ₀D perm Q₀ B₁
  let W₂ := traceWord hJ₀D perm Q₀ B₂
  let m₁ := ∫ x, W₁ x ∂μ
  let m₂ := ∫ x, W₂ x ∂μ
  have hW₁_cont : Continuous W₁ := traceWord_continuous hJ₀D perm Q₀ B₁
  have hW₂_cont : Continuous W₂ := traceWord_continuous hJ₀D perm Q₀ B₂
  have hW₁_int : Integrable W₁ μ := hW₁_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hW₂_int : Integrable W₂ μ := hW₂_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hprod_int : Integrable (fun x => W₁ x * W₂ x) μ :=
    (hW₁_cont.mul hW₂_cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hcov_eq : (∫ x, W₁ x * W₂ x ∂μ) - m₁ * m₂ = ∫ x, (W₁ x - m₁) * (W₂ x - m₂) ∂μ := by
    have h1 : (fun x => (W₁ x - m₁) * (W₂ x - m₂)) =
        fun x => (W₁ x * W₂ x - W₁ x * m₂) - (m₁ * W₂ x - m₁ * m₂) := by funext x; ring
    have hrhs : (∫ x, (W₁ x - m₁) * (W₂ x - m₂) ∂μ) = (∫ x, W₁ x * W₂ x ∂μ) - m₁ * m₂ := by
      rw [h1,
        integral_sub (f := fun x => W₁ x * W₂ x - W₁ x * m₂) (g := fun x => m₁ * W₂ x - m₁ * m₂)
          (hprod_int.sub (hW₁_int.mul_const m₂)) ((hW₂_int.const_mul m₁).sub (integrable_const _)),
        integral_sub (f := fun x => W₁ x * W₂ x) (g := fun x => W₁ x * m₂)
          hprod_int (hW₁_int.mul_const m₂),
        integral_sub (f := fun x => m₁ * W₂ x) (g := fun _ => m₁ * m₂)
          (hW₂_int.const_mul m₁) (integrable_const _),
        integral_mul_const, integral_const_mul, integral_const]
      simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
      dsimp only [m₁, m₂]; ring
    exact hrhs.symm
  rw [hcov_eq]
  have h1sq : Integrable (fun x => ‖W₁ x - m₁‖ ^ 2) μ :=
    ((hW₁_cont.sub continuous_const).norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h2sq : Integrable (fun x => ‖W₂ x - m₂‖ ^ 2) μ :=
    ((hW₂_cont.sub continuous_const).norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hnorm_prod : Integrable (fun x => ‖W₁ x - m₁‖ * ‖W₂ x - m₂‖) μ :=
    (((hW₁_cont.sub continuous_const).norm).mul ((hW₂_cont.sub continuous_const).norm)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  -- AM-GM with optimal weights `α = √(V₂ / V₁)` avoids Lp Cauchy-Schwarz API!
  let V₁ : ℝ := 384 * (k₁ : ℝ) ^ 2 * M ^ (2 * k₁) / ((D : ℝ) * ((D / J₀ : ℕ) : ℝ))
  let V₂ : ℝ := 384 * (k₂ : ℝ) ^ 2 * M ^ (2 * k₂) / ((D : ℝ) * ((D / J₀ : ℕ) : ℝ))
  have hV₁_le : (∫ x, ‖W₁ x - m₁‖ ^ 2 ∂μ) ≤ V₁ :=
    traceWord_variance_le published hD hJ₀ hn₀ hJ₀D perm hM hQ hk₁ B₁ hB₁
  have hV₂_le : (∫ x, ‖W₂ x - m₂‖ ^ 2 ∂μ) ≤ V₂ :=
    traceWord_variance_le published hD hJ₀ hn₀ hJ₀D perm hM hQ hk₂ B₂ hB₂
  have hDpos : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  have hn₀pos : (0 : ℝ) < (D / J₀ : ℕ) := Nat.cast_pos.mpr hn₀
  have hk₁pos : (0 : ℝ) < k₁ := Nat.cast_pos.mpr (by omega)
  have hk₂pos : (0 : ℝ) < k₂ := Nat.cast_pos.mpr (by omega)
  have hV₁_pos : 0 < V₁ := by dsimp [V₁]; positivity
  have hV₂_pos : 0 < V₂ := by dsimp [V₂]; positivity
  let a : ℝ := Real.sqrt (V₂ / V₁)
  have ha : 0 < a := Real.sqrt_pos.mpr (div_pos hV₂_pos hV₁_pos)
  have hpt (x : Fin J₀ → Matrix.unitaryGroup (Fin (D / J₀)) ℂ) :
      ‖W₁ x - m₁‖ * ‖W₂ x - m₂‖ ≤ (a / 2) * ‖W₁ x - m₁‖ ^ 2 + (1 / (2 * a)) * ‖W₂ x - m₂‖ ^ 2 := by
    have hsq : 0 ≤ (Real.sqrt a * ‖W₁ x - m₁‖ - (1 / Real.sqrt a) * ‖W₂ x - m₂‖) ^ 2 := sq_nonneg _
    have h1 : Real.sqrt a * (1 / Real.sqrt a) = 1 := by
      have hs : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
      field_simp [hs]
    have h2 : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha.le
    have h3 : (1 / Real.sqrt a) ^ 2 = 1 / a := by rw [div_pow, one_pow, h2]
    have hexp : (Real.sqrt a * ‖W₁ x - m₁‖ - (1 / Real.sqrt a) * ‖W₂ x - m₂‖) ^ 2 =
        a * ‖W₁ x - m₁‖ ^ 2 + (1 / a) * ‖W₂ x - m₂‖ ^ 2 - 2 * (‖W₁ x - m₁‖ * ‖W₂ x - m₂‖) := by
      calc (Real.sqrt a * ‖W₁ x - m₁‖ - (1 / Real.sqrt a) * ‖W₂ x - m₂‖) ^ 2
          = Real.sqrt a ^ 2 * ‖W₁ x - m₁‖ ^ 2 + (1 / Real.sqrt a) ^ 2 * ‖W₂ x - m₂‖ ^ 2 -
              2 * (Real.sqrt a * (1 / Real.sqrt a)) * (‖W₁ x - m₁‖ * ‖W₂ x - m₂‖) := by ring
        _ = a * ‖W₁ x - m₁‖ ^ 2 + (1 / a) * ‖W₂ x - m₂‖ ^ 2 - 2 * (‖W₁ x - m₁‖ * ‖W₂ x - m₂‖) := by
            rw [h1, h2, h3]; ring
    have hdiv2 : 1 / (2 * a) * ‖W₂ x - m₂‖ ^ 2 = (1 / a * ‖W₂ x - m₂‖ ^ 2) / 2 := by ring
    linarith
  have hint_le : (∫ x, ‖W₁ x - m₁‖ * ‖W₂ x - m₂‖ ∂μ) ≤
      (a / 2) * (∫ x, ‖W₁ x - m₁‖ ^ 2 ∂μ) + (1 / (2 * a)) * (∫ x, ‖W₂ x - m₂‖ ^ 2 ∂μ) := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (h1sq.const_mul _) (h2sq.const_mul _)]
    exact integral_mono hnorm_prod ((h1sq.const_mul _).add (h2sq.const_mul _)) hpt
  have hval : (a / 2) * V₁ + (1 / (2 * a)) * V₂ =
      384 * (k₁ : ℝ) * (k₂ : ℝ) * M ^ (k₁ + k₂) / ((D : ℝ) * ((D / J₀ : ℕ) : ℝ)) := by
    have ha_eq : a = ((k₂ : ℝ) * M ^ k₂) / ((k₁ : ℝ) * M ^ k₁) := by
      dsimp only [a, V₁, V₂]
      have hdiv : (384 * (k₂ : ℝ) ^ 2 * M ^ (2 * k₂) / ((D : ℝ) * ((D / J₀ : ℕ) : ℝ))) /
          (384 * (k₁ : ℝ) ^ 2 * M ^ (2 * k₁) / ((D : ℝ) * ((D / J₀ : ℕ) : ℝ))) =
          (((k₂ : ℝ) * M ^ k₂) / ((k₁ : ℝ) * M ^ k₁)) ^ 2 := by
        rw [div_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm k₁ 2, mul_comm k₂ 2]
        field_simp [hDpos.ne', hn₀pos.ne', hk₁pos.ne', hM.ne']
      rw [hdiv, Real.sqrt_sq (by positivity)]
    rw [ha_eq]
    dsimp only [V₁, V₂]
    rw [pow_add, show 2 * k₁ = k₁ + k₁ by omega, show 2 * k₂ = k₂ + k₂ by omega, pow_add, pow_add]
    field_simp [hDpos.ne', hn₀pos.ne', hk₁pos.ne', hk₂pos.ne', hM.ne']
    ring
  calc ‖∫ x, (W₁ x - m₁) * (W₂ x - m₂) ∂μ‖
      ≤ ∫ x, ‖(W₁ x - m₁) * (W₂ x - m₂)‖ ∂μ := norm_integral_le_integral_norm _
    _ = ∫ x, ‖W₁ x - m₁‖ * ‖W₂ x - m₂‖ ∂μ := by simp_rw [norm_mul]
    _ ≤ (a / 2) * (∫ x, ‖W₁ x - m₁‖ ^ 2 ∂μ) + (1 / (2 * a)) * (∫ x, ‖W₂ x - m₂‖ ^ 2 ∂μ) := hint_le
    _ ≤ (a / 2) * V₁ + (1 / (2 * a)) * V₂ :=
        add_le_add (mul_le_mul_of_nonneg_left hV₁_le (by positivity))
          (mul_le_mul_of_nonneg_left hV₂_le (by positivity))
    _ = 384 * (k₁ : ℝ) * (k₂ : ℝ) * M ^ (k₁ + k₂) / ((D : ℝ) * ((D / J₀ : ℕ) : ℝ)) := hval

/-! ### Section 3: Exact conjugation first and second moments on pulled-back joint fibres -/

/-- Coarse `(α, β)` block of `Q₀ : Matrix (Fin D) (Fin D) ℂ` under `coarseEquiv hJ₀D`. -/
def coarseBlock {D J₀ : ℕ} (hJ₀D : J₀ ∣ D) (Q₀ : CMatrix (Fin D) (Fin D))
    (α β : Fin J₀) : CMatrix (Fin (D / J₀)) (Fin (D / J₀)) :=
  Matrix.of fun i j => Q₀ (coarseEquiv hJ₀D (α, i)) (coarseEquiv hJ₀D (β, j))

/-- Exact coarse-block calibration hypotheses on `Q₀` (trace-zero diagonal blocks and exact
Frobenius masses `((D / J₀)² - δ_{αβ}) / D`). -/
def CoarseBlockCalibrated {D J₀ : ℕ} (hJ₀D : J₀ ∣ D) (Q₀ : CMatrix (Fin D) (Fin D)) : Prop :=
  Q₀.IsHermitian ∧
  (∀ α : Fin J₀, (coarseBlock hJ₀D Q₀ α α).trace = 0) ∧
  (∀ α β : Fin J₀,
    mass (coarseBlock hJ₀D Q₀ α β) =
      (((D / J₀ : ℕ) : ℝ) ^ 2 - (if α = β then 1 else 0)) / (D : ℝ))

private theorem frameHaar_left_invariant {I : Type*} [Fintype I] [DecidableEq I]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (V : Matrix.unitaryGroup I ℂ) (f : Matrix.unitaryGroup I ℂ → F) :
    (∫ U, f (V * U) ∂(frameHaar (I := I))) = ∫ U, f U ∂(frameHaar (I := I)) :=
  MeasureTheory.integral_mul_left_eq_self f V

private theorem frameHaar_right_invariant {I : Type*} [Fintype I] [DecidableEq I]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (V : Matrix.unitaryGroup I ℂ) (f : Matrix.unitaryGroup I ℂ → F) :
    (∫ U, f (U * V) ∂(frameHaar (I := I))) = ∫ U, f U ∂(frameHaar (I := I)) := by
  let μ := frameHaar (I := I)
  let ν := μ.map (fun U : Matrix.unitaryGroup I ℂ => U * V)
  haveI : IsHaarMeasure ν := isHaarMeasure_map_mul_right μ V
  haveI : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map (measurable_mul_const V).aemeasurable
  have hm : ν = μ := isHaarMeasure_eq_of_isProbabilityMeasure ν μ
  exact (MeasurePreserving.mk (MeasurableEquiv.mulRight V).measurable hm).integral_comp' f

private def diagSignUnitary {I : Type*} [Fintype I] [DecidableEq I] (s : I → ℂ)
    (hs : ∀ i, s i * star (s i) = 1) : Matrix.unitaryGroup I ℂ :=
  ⟨Matrix.diagonal s, by
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.diagonal_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl, Finset.sum_eq_single i]
      · simp only [↓reduceIte]
        simpa [Complex.star_def] using hs i
      · intro k _ hk; simp [hk.symm]
      · intro hi; exact (hi (Finset.mem_univ _)).elim
    · rw [if_neg hij]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hik : i = k
      · subst hik; simp [Ne.symm hij]
      · simp [hik]⟩

private def permUnitary {I : Type*} [Fintype I] [DecidableEq I] (σ : Equiv.Perm I) :
    Matrix.unitaryGroup I ℂ :=
  ⟨Matrix.of fun i j => if σ i = j then 1 else 0, by
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (σ i)]
    · by_cases hij : i = j
      · subst hij; simp
      · have : σ j ≠ σ i := fun h => hij (σ.injective h.symm)
        simp [hij, this]
    · intro k _ hk; simp [hk.symm]
    · intro hi; exact (hi (Finset.mem_univ _)).elim⟩

private theorem permUnitary_conj_apply {I : Type*} [Fintype I] [DecidableEq I]
    (σ : Equiv.Perm I) (A : Matrix I I ℂ) (i j : I) :
    ((permUnitary σ).val * A * (permUnitary σ).valᴴ) i j = A (σ i) (σ j) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, permUnitary, Matrix.of_apply]
  rw [Finset.sum_eq_single (σ j)]
  · rw [Finset.sum_eq_single (σ i)]
    · simp
    · intro k _ hk; simp [hk.symm]
    · intro hi; exact (hi (Finset.mem_univ _)).elim
  · intro l _ hl; simp [hl.symm]
  · intro hj; exact (hj (Finset.mem_univ _)).elim

private theorem diagSignUnitary_conj_apply {I : Type*} [Fintype I] [DecidableEq I]
    (s : I → ℂ) (hs : ∀ i, s i * star (s i) = 1) (A : Matrix I I ℂ) (i j : I) :
    ((diagSignUnitary s hs).val * A * (diagSignUnitary s hs).valᴴ) i j = s i * star (s j) * A i j := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, diagSignUnitary, Matrix.diagonal_apply]
  rw [Finset.sum_eq_single j]
  · rw [Finset.sum_eq_single i]
    · simp [mul_assoc, mul_left_comm, mul_comm]
    · intro k _ hk; simp [hk.symm]
    · intro hi; exact (hi (Finset.mem_univ _)).elim
  · intro l _ hl; simp [hl.symm]
  · intro hj; exact (hj (Finset.mem_univ _)).elim

/-- Exact first moment of a Haar-conjugated matrix: `E[(U A U*)_{ij}] = δ_{ij} Tr(A) / n`. -/
theorem frameHaar_conj_mean {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℂ) (i j : I) :
    (∫ U, (U.val * A * U.valᴴ) i j ∂(frameHaar (I := I))) =
      if i = j then A.trace / (Fintype.card I : ℂ) else 0 := by
  by_cases hij : i = j
  · subst hij; simp [frameHaar_row_quadratic]
  · simp only [hij, ↓reduceIte]
    let s : I → ℂ := fun k => if k = i then -1 else 1
    have hs : ∀ k, s k * star (s k) = 1 := fun k => by dsimp [s]; split_ifs <;> simp
    let V := diagSignUnitary s hs
    have hinv := frameHaar_left_invariant V (fun U => (U.val * A * U.valᴴ) i j)
    have hpt (U : Matrix.unitaryGroup I ℂ) :
        ((V * U).val * A * (V * U).valᴴ) i j = -((U.val * A * U.valᴴ) i j) := by
      have hmul : (V * U).val * A * (V * U).valᴴ = V.val * (U.val * A * U.valᴴ) * V.valᴴ := by
        change (V.val * U.val) * A * (V.val * U.val)ᴴ = _
        rw [Matrix.conjTranspose_mul]; noncomm_ring
      rw [hmul, diagSignUnitary_conj_apply]
      have hji : j ≠ i := fun h => hij h.symm
      simp [s, hji]
    simp_rw [hpt, integral_neg] at hinv
    have h2 : (2 : ℂ) * (∫ U, (U.val * A * U.valᴴ) i j ∂(frameHaar (I := I))) = 0 := by
      linear_combination -hinv
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

/-- Exact second-moment covariance of a Haar-conjugated Hermitian trace-zero matrix on `I`
with `2 ≤ Fintype.card I`:
`E[(U A U*)_{ij} (U A U*)_{kl}] = (mass A / (n² - 1)) * (δ_{il} δ_{jk} - (1 / n) δ_{ij} δ_{kl})`. -/
theorem frameHaar_conj_traceZero_cov {I : Type*} [Fintype I] [DecidableEq I]
    (hcard : 2 ≤ Fintype.card I) {A : Matrix I I ℂ} (hA : A.IsHermitian) (htr : A.trace = 0)
    (i j k l : I) :
    (∫ U, (U.val * A * U.valᴴ) i j * (U.val * A * U.valᴴ) k l ∂(frameHaar (I := I))) =
      ((mass A : ℂ) / ((Fintype.card I : ℂ) ^ 2 - 1)) *
        ((if i = l ∧ j = k then (1 : ℂ) else 0) -
          (if i = j ∧ k = l then ((Fintype.card I : ℂ))⁻¹ else 0)) := by
  let μ := frameHaar (I := I)
  let n : ℂ := (Fintype.card I : ℂ)
  have hn0 : n ≠ 0 := by dsimp [n]; exact_mod_cast (by omega : Fintype.card I ≠ 0)
  have hn1 : n - 1 ≠ 0 := by
    dsimp [n]
    have : (1 : ℂ) ≠ (Fintype.card I : ℂ) := by exact_mod_cast (by omega : 1 ≠ Fintype.card I)
    exact sub_ne_zero.mpr this.symm
  have hn1p : n + 1 ≠ 0 := by dsimp [n]; exact_mod_cast Nat.succ_ne_zero (Fintype.card I)
  have hnsq : n ^ 2 - 1 ≠ 0 := by
    rw [show n ^ 2 - 1 = (n - 1) * (n + 1) by ring]; exact mul_ne_zero hn1 hn1p
  have hA2 : (A * A).trace = (mass A : ℂ) := by
    have hAA : A * A = A * Aᴴ := by rw [hA.eq]
    have hre : (A * Aᴴ).trace.re = mass A := rfl
    have him : (A * Aᴴ).trace.im = 0 := by
      have hH : (A * Aᴴ).IsHermitian := by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      have hconj : star (A * Aᴴ).trace = (A * Aᴴ).trace := by
        rw [← Matrix.trace_conjTranspose, hH.eq]
      simpa [Complex.star_def, Complex.conj_eq_iff_im] using hconj
    rw [hAA]; apply Complex.ext <;> simp [hre, him]
  have hint_entry (a b c d : I) :
      Integrable (fun U : Matrix.unitaryGroup I ℂ => (U.val * A * U.valᴴ) a b * (U.val * A * U.valᴴ) c d) μ := by
    have hc : Continuous (fun U : Matrix.unitaryGroup I ℂ => U.val * A * U.valᴴ) :=
      (continuous_subtype_val.mul continuous_const).mul (by
        rw [continuous_pi_iff]; intro p; rw [continuous_pi_iff]; intro q
        exact continuous_star.comp (continuous_subtype_val.matrix_elem q p))
    exact ((hc.matrix_elem a b).mul (hc.matrix_elem c d)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  -- Helper: diagonal-phase invariance kills any index tuple where some index occurs with nonzero net parity
  have hphase_zero (p : I) (hne : ((if i = p then (1 : ℤ) else 0) - (if j = p then 1 else 0) +
      (if k = p then 1 else 0) - (if l = p then 1 else 0)) ≠ 0) :
      (∫ U, (U.val * A * U.valᴴ) i j * (U.val * A * U.valᴴ) k l ∂μ) = 0 := by
    -- Choose phase `z = exp(I * π / 4)` so `z^m ≠ 1` for `m ∈ {-2, -1, 1, 2}`
    let z : ℂ := Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ))
    have hz_unit : z * star z = 1 := by
      dsimp [z]
      change Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) *
        starRingEnd ℂ (Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ))) = 1
      rw [← Complex.exp_conj, ← Complex.exp_add]
      have harg : Complex.I * ((Real.pi / 4 : ℝ) : ℂ) +
          starRingEnd ℂ (Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) = 0 := by
        rw [map_mul, Complex.conj_I, Complex.conj_ofReal]; ring
      rw [harg, Complex.exp_zero]
    let s : I → ℂ := fun q => if q = p then z else 1
    have hs : ∀ q, s q * star (s q) = 1 := fun q => by
      dsimp [s]; split_ifs
      · exact hz_unit
      · simp
    let V := diagSignUnitary s hs
    have hinv := frameHaar_left_invariant V (fun U => (U.val * A * U.valᴴ) i j * (U.val * A * U.valᴴ) k l)
    let c : ℂ := s i * star (s j) * (s k * star (s l))
    have hpt (U : Matrix.unitaryGroup I ℂ) :
        ((V * U).val * A * (V * U).valᴴ) i j * ((V * U).val * A * (V * U).valᴴ) k l =
        c * ((U.val * A * U.valᴴ) i j * (U.val * A * U.valᴴ) k l) := by
      have hmul : (V * U).val * A * (V * U).valᴴ = V.val * (U.val * A * U.valᴴ) * V.valᴴ := by
        change (V.val * U.val) * A * (V.val * U.val)ᴴ = _
        rw [Matrix.conjTranspose_mul]; noncomm_ring
      rw [hmul, diagSignUnitary_conj_apply, diagSignUnitary_conj_apply]
      dsimp only [c]; ring
    simp_rw [hpt, integral_const_mul] at hinv
    have hc_ne_one : c ≠ 1 := by
      have hcz : c = z ^ ((if i = p then (1 : ℤ) else 0) - (if j = p then 1 else 0) +
          (if k = p then 1 else 0) - (if l = p then 1 else 0)) := by
        have hzs : star z = z⁻¹ := by
          have := hz_unit
          have hz0 : z ≠ 0 := Complex.exp_ne_zero _
          rw [mul_comm] at this
          exact eq_inv_of_mul_eq_one_left this
        dsimp only [c, s]
        have hz0 : z ≠ 0 := Complex.exp_ne_zero _
        by_cases hi : i = p <;> by_cases hj : j = p <;> by_cases hk : k = p <;> by_cases hl : l = p <;>
          simp [hi, hj, hk, hl, hzs, _root_.zpow_neg, zpow_one, zpow_two] <;>
          field_simp [hz0]
      rw [hcz]
      have hexp_ne : ∀ m : ℤ, m ≠ 0 → -2 ≤ m → m ≤ 2 → z ^ m ≠ 1 := by
        intro m hm hlo hhi h1
        have hzm : z ^ m = Complex.exp (Complex.I * (((m : ℝ) * (Real.pi / 4) : ℝ) : ℂ)) := by
          dsimp [z]
          rw [← Complex.exp_int_mul]; congr 1; push_cast; ring
        rw [hzm, Complex.exp_eq_one_iff] at h1
        obtain ⟨q, hq⟩ := h1
        have hre : (m : ℝ) * (Real.pi / 4) = (q : ℝ) * (2 * Real.pi) := by
          have him := congrArg Complex.im hq
          simp [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] at him
          linarith
        have hpi0 : Real.pi ≠ 0 := Real.pi_ne_zero
        have hm8 : (m : ℝ) = 8 * (q : ℝ) := by
          have : (m : ℝ) * Real.pi = 8 * (q : ℝ) * Real.pi := by linarith
          exact mul_right_cancel₀ hpi0 this
        have hmint : m = 8 * q := by exact_mod_cast hm8
        omega
      refine hexp_ne _ hne ?_ ?_
      · by_cases hi : i = p <;> by_cases hj : j = p <;> by_cases hk : k = p <;> by_cases hl : l = p <;>
          simp [hi, hj, hk, hl]
      · by_cases hi : i = p <;> by_cases hj : j = p <;> by_cases hk : k = p <;> by_cases hl : l = p <;>
          simp [hi, hj, hk, hl]
    have hfac : (c - 1) * (∫ U, (U.val * A * U.valᴴ) i j * (U.val * A * U.valᴴ) k l ∂μ) = 0 := by
      linear_combination hinv
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hc_ne_one)
  -- Helper: diagonal case `i = j = k = l` directly from `frameHaar_row_quadratic_product`
  have hdiag (a : I) :
      (∫ U, (U.val * A * U.valᴴ) a a * (U.val * A * U.valᴴ) a a ∂μ) =
        ((mass A : ℂ) / (n ^ 2 - 1)) * (1 - n⁻¹) := by
    have h := frameHaar_row_quadratic_product a A A
    change (∫ U, (U.val * A * U.valᴴ) a a * (U.val * A * U.valᴴ) a a ∂μ) = _ at h
    rw [h, htr, zero_mul, zero_add, hA2]
    change (mass A : ℂ) / (n * (n + 1)) = _
    field_simp [hn0, hn1, hn1p, hnsq]
    ring
  -- Helper: permutation invariance for pairs of distinct indices
  have hperm_pair {a b c d : I} (hab : a ≠ b) (hcd : c ≠ d) :
      (∫ U, (U.val * A * U.valᴴ) a a * (U.val * A * U.valᴴ) b b ∂μ) =
        (∫ U, (U.val * A * U.valᴴ) c c * (U.val * A * U.valᴴ) d d ∂μ) ∧
      (∫ U, (U.val * A * U.valᴴ) a b * (U.val * A * U.valᴴ) b a ∂μ) =
        (∫ U, (U.val * A * U.valᴴ) c d * (U.val * A * U.valᴴ) d c ∂μ) := by
    -- Build a permutation `σ` sending `a ↦ c` and `b ↦ d`
    let σ₁ : Equiv.Perm I := Equiv.swap a c
    let σ₂ : Equiv.Perm I := Equiv.swap (σ₁ b) d
    let σ : Equiv.Perm I := σ₁.trans σ₂
    have hσa : σ a = c := by
      simp only [σ, Equiv.trans_apply, σ₁, σ₂, Equiv.swap_apply_left]
      have h1 : σ₁ b ≠ c := by
        intro h; exact hab (σ₁.injective (h.trans (Equiv.swap_apply_left a c).symm).symm)
      rw [Equiv.swap_apply_of_ne_of_ne h1.symm hcd]
    have hσb : σ b = d := by
      simp only [σ, Equiv.trans_apply, σ₂, Equiv.swap_apply_left]
    let V := permUnitary σ
    have hpt (U : Matrix.unitaryGroup I ℂ) (x y : I) :
        ((V * U).val * A * (V * U).valᴴ) x y = (U.val * A * U.valᴴ) (σ x) (σ y) := by
      have hmul : (V * U).val * A * (V * U).valᴴ = V.val * (U.val * A * U.valᴴ) * V.valᴴ := by
        change (V.val * U.val) * A * (V.val * U.val)ᴴ = _
        rw [Matrix.conjTranspose_mul]; noncomm_ring
      rw [hmul, permUnitary_conj_apply]
    constructor
    · have hinv := frameHaar_left_invariant V (fun U => (U.val * A * U.valᴴ) a a * (U.val * A * U.valᴴ) b b)
      simp_rw [hpt, hσa, hσb] at hinv
      exact hinv.symm
    · have hinv := frameHaar_left_invariant V (fun U => (U.val * A * U.valᴴ) a b * (U.val * A * U.valᴴ) b a)
      simp_rw [hpt, hσa, hσb] at hinv
      exact hinv.symm
  -- Split into the 4 disjoint structural cases!
  by_cases hij : i = j
  · subst hij
    by_cases hkl : k = l
    · subst hkl
      by_cases hik : i = k
      · subst hik
        simpa [n] using hdiag i
      · -- Case 2: `i = j, k = l, i ≠ k`
        simp only [hik, and_self, ↓reduceIte, _root_.zero_sub]
        have hsum_zero : ∑ b : I, ∫ U, (U.val * A * U.valᴴ) i i * (U.val * A * U.valᴴ) b b ∂μ = 0 := by
          rw [← integral_finset_sum _ (fun b _ => hint_entry i i b b)]
          have hpt (U : Matrix.unitaryGroup I ℂ) :
              ∑ b : I, (U.val * A * U.valᴴ) i i * (U.val * A * U.valᴴ) b b = 0 := by
            rw [← Finset.mul_sum]
            have htrU : (U.val * A * U.valᴴ).trace = 0 := by
              rw [Matrix.trace_mul_cycle]
              have hUU : U.valᴴ * U.val = 1 := Matrix.mem_unitaryGroup_iff'.mp U.property
              rw [hUU, Matrix.one_mul, htr]
            change _ * (U.val * A * U.valᴴ).trace = 0
            rw [htrU, mul_zero]
          simp [hpt]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hsum_zero
        have hconst : ∑ b ∈ Finset.univ.erase i,
            ∫ U, (U.val * A * U.valᴴ) i i * (U.val * A * U.valᴴ) b b ∂μ =
            (n - 1) * (∫ U, (U.val * A * U.valᴴ) i i * (U.val * A * U.valᴴ) k k ∂μ) := by
          have heq : ∀ b ∈ Finset.univ.erase i,
              (∫ U, (U.val * A * U.valᴴ) i i * (U.val * A * U.valᴴ) b b ∂μ) =
              ∫ U, (U.val * A * U.valᴴ) i i * (U.val * A * U.valᴴ) k k ∂μ := fun b hb =>
            (hperm_pair (Finset.ne_of_mem_erase hb).symm hik).1
          rw [Finset.sum_congr rfl heq, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
            Finset.card_univ, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ Fintype.card I)]
          simp [n]
        rw [hconst, hdiag i] at hsum_zero
        have hsolve : (n - 1) * (∫ U, (U.val * A * U.valᴴ) i i * (U.val * A * U.valᴴ) k k ∂μ) =
            (n - 1) * (((mass A : ℂ) / (n ^ 2 - 1)) * -n⁻¹) := by
          have : ((mass A : ℂ) / (n ^ 2 - 1)) * (1 - n⁻¹) +
              (n - 1) * (((mass A : ℂ) / (n ^ 2 - 1)) * -n⁻¹) = 0 := by
            field_simp [hn0, hnsq]; ring
          linear_combination hsum_zero - this
        simpa [n] using mul_left_cancel₀ hn1 hsolve
    · -- `i = j, k ≠ l`: index `k` has net parity `+1 ≠ 0`
      simp only [hkl, and_false, ↓reduceIte, sub_zero]
      have hil : ¬ (i = l ∧ i = k) := fun h => hkl (h.2.symm.trans h.1)
      simp only [hil, ↓reduceIte, mul_zero]
      exact hphase_zero k (by simp [Ne.symm hkl])
  · -- `i ≠ j`
    simp only [hij, false_and, ↓reduceIte, sub_zero]
    by_cases hpair : i = l ∧ j = k
    · rcases hpair with ⟨rfl, rfl⟩
      -- Case 3: `i = l, j = k, i ≠ j`
      simp only [and_self, ↓reduceIte, mul_one]
      have hsum_A2 : ∑ b : I, ∫ U, (U.val * A * U.valᴴ) i b * (U.val * A * U.valᴴ) b i ∂μ =
          (mass A : ℂ) / n := by
        rw [← integral_finset_sum _ (fun b _ => hint_entry i b b i)]
        have hpt (U : Matrix.unitaryGroup I ℂ) :
            ∑ b : I, (U.val * A * U.valᴴ) i b * (U.val * A * U.valᴴ) b i =
              (U.val * (A * A) * U.valᴴ) i i := by
          have hmul : (U.val * A * U.valᴴ) * (U.val * A * U.valᴴ) = U.val * (A * A) * U.valᴴ := by
            have hUU : U.valᴴ * U.val = 1 := Matrix.mem_unitaryGroup_iff'.mp U.property
            calc (U.val * A * U.valᴴ) * (U.val * A * U.valᴴ)
                = U.val * A * (U.valᴴ * U.val) * A * U.valᴴ := by noncomm_ring
              _ = U.val * (A * A) * U.valᴴ := by rw [hUU]; noncomm_ring
          simpa [Matrix.mul_apply] using congrArg (fun M => M i i) hmul
        simp_rw [hpt]
        rw [frameHaar_row_quadratic, hA2]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hsum_A2
      have hconst : ∑ b ∈ Finset.univ.erase i,
          ∫ U, (U.val * A * U.valᴴ) i b * (U.val * A * U.valᴴ) b i ∂μ =
          (n - 1) * (∫ U, (U.val * A * U.valᴴ) i j * (U.val * A * U.valᴴ) j i ∂μ) := by
        have heq : ∀ b ∈ Finset.univ.erase i,
            (∫ U, (U.val * A * U.valᴴ) i b * (U.val * A * U.valᴴ) b i ∂μ) =
            ∫ U, (U.val * A * U.valᴴ) i j * (U.val * A * U.valᴴ) j i ∂μ := fun b hb =>
          (hperm_pair (Finset.ne_of_mem_erase hb).symm hij).2
        rw [Finset.sum_congr rfl heq, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
          Finset.card_univ, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ Fintype.card I)]
        simp [n]
      rw [hconst, hdiag i] at hsum_A2
      have hsolve : (n - 1) * (∫ U, (U.val * A * U.valᴴ) i j * (U.val * A * U.valᴴ) j i ∂μ) =
          (n - 1) * ((mass A : ℂ) / (n ^ 2 - 1)) := by
        have hdiff : (mass A : ℂ) / n - ((mass A : ℂ) / (n ^ 2 - 1)) * (1 - n⁻¹) =
            (n - 1) * ((mass A : ℂ) / (n ^ 2 - 1)) := by
          field_simp [hn0, hn1, hnsq]; ring
        linear_combination hsum_A2 + hdiff
      exact mul_left_cancel₀ hn1 hsolve
    · -- Case 4: `i ≠ j` and `¬ (i = l ∧ j = k)` → either `i` or `j` has nonzero net parity!
      simp only [hpair, ↓reduceIte, mul_zero]
      by_cases hil : i = l
      · have hjk : j ≠ k := fun h => hpair ⟨hil, h⟩
        exact hphase_zero j (by
          have hji : j ≠ i := fun h => hij h.symm
          have hjl : j ≠ l := by rw [← hil]; exact hji
          simp [hij, hjk.symm, hjl.symm])
      · by_cases hik : i = k
        · exact hphase_zero i (by simp [Ne.symm hij, hik.symm, Ne.symm hil])
        · exact hphase_zero i (by simp [Ne.symm hij, Ne.symm hik, Ne.symm hil])

/-- Exact second moment for distinct independent Haar unitaries acting on an off-diagonal coarse block:
`∫ U_α, ∫ U_β, normSq ((U_α * B * U_β*) i j) = mass B / n₀²`. -/
theorem frameHaar_offBlock_normSq_mean {I : Type*} [Fintype I] [DecidableEq I]
    (_hcard : 0 < Fintype.card I) (B : Matrix I I ℂ) (i j : I) :
    (∫ U : Matrix.unitaryGroup I ℂ,
      ∫ V : Matrix.unitaryGroup I ℂ,
        Complex.normSq ((U.val * B * V.valᴴ) i j) ∂(frameHaar (I := I)) ∂(frameHaar (I := I))) =
      mass B / ((Fintype.card I : ℝ) ^ 2) := by
  let μ := frameHaar (I := I)
  have hinner (U : Matrix.unitaryGroup I ℂ) :
      (∫ V : Matrix.unitaryGroup I ℂ,
        Complex.normSq ((U.val * B * V.valᴴ) i j) ∂μ) =
        ((U.val * (B * Bᴴ) * U.valᴴ) i i).re / (Fintype.card I : ℝ) := by
    have hpt (V : Matrix.unitaryGroup I ℂ) :
        (Complex.normSq ((U.val * B * V.valᴴ) i j) : ℂ) =
          (Complex.normSq ((V.val * (U.val * B)ᴴ) j i) : ℂ) := by
      have hconj : ((U.val * B * V.valᴴ) i j) = star ((V.val * (U.val * B)ᴴ) j i) := by
        have := congrArg (fun M : Matrix I I ℂ => M i j)
          (show (U.val * B * V.valᴴ) = (V.val * (U.val * B)ᴴ)ᴴ by
            rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose])
        simpa [Matrix.conjTranspose_apply] using this
      rw [hconj, Complex.star_def, Complex.normSq_conj]
    have hC := frameHaar_row_rectangular_rate j i (U.val * B)ᴴ
    simp_rw [← hpt] at hC
    have hInt : Integrable (fun V : Matrix.unitaryGroup I ℂ =>
        Complex.normSq ((U.val * B * V.valᴴ) i j)) μ := by
      have hc : Continuous (fun V : Matrix.unitaryGroup I ℂ => U.val * B * V.valᴴ) :=
        continuous_const.mul (by
          rw [continuous_pi_iff]; intro p; rw [continuous_pi_iff]; intro q
          exact continuous_star.comp (continuous_subtype_val.matrix_elem q p))
      exact (Complex.continuous_normSq.comp (hc.matrix_elem i j)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hre := congrArg Complex.re hC
    have hcomm := Complex.ofRealCLM.integral_comp_comm hInt
    change (∫ V, (Complex.normSq ((U.val * B * V.valᴴ) i j) : ℂ) ∂μ) =
        ((∫ V, Complex.normSq ((U.val * B * V.valᴴ) i j) ∂μ : ℝ) : ℂ) at hcomm
    change (∫ V, (Complex.normSq ((U.val * B * V.valᴴ) i j) : ℂ) ∂μ).re = _ at hre
    rw [hcomm, Complex.ofReal_re, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_mul, Matrix.mul_assoc] at hre
    rw [hre, Complex.div_natCast_re]
    congr 2; noncomm_ring
  change (∫ U : Matrix.unitaryGroup I ℂ,
      ∫ V : Matrix.unitaryGroup I ℂ, Complex.normSq ((U.val * B * V.valᴴ) i j) ∂μ ∂μ) = _
  simp_rw [hinner]
  rw [integral_div]
  have houter_C := frameHaar_row_quadratic i (B * Bᴴ)
  have hIntU : Integrable (fun U : Matrix.unitaryGroup I ℂ => (U.val * (B * Bᴴ) * U.valᴴ) i i) μ := by
    have hc : Continuous (fun U : Matrix.unitaryGroup I ℂ => U.val * (B * Bᴴ) * U.valᴴ) :=
      (continuous_subtype_val.mul continuous_const).mul (by
        rw [continuous_pi_iff]; intro p; rw [continuous_pi_iff]; intro q
        exact continuous_star.comp (continuous_subtype_val.matrix_elem q p))
    exact (hc.matrix_elem i i).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hreU := congrArg Complex.re houter_C
  have hcommU := Complex.reCLM.integral_comp_comm hIntU
  change (∫ U : Matrix.unitaryGroup I ℂ, ((U.val * (B * Bᴴ) * U.valᴴ) i i).re ∂μ) =
      (∫ U : Matrix.unitaryGroup I ℂ, (U.val * (B * Bᴴ) * U.valᴴ) i i ∂μ).re at hcommU
  change (∫ U : Matrix.unitaryGroup I ℂ, (U.val * (B * Bᴴ) * U.valᴴ) i i ∂μ).re = _ at hreU
  rw [hcommU, hreU, Complex.div_natCast_re]
  change (mass B / (Fintype.card I : ℝ)) / (Fintype.card I : ℝ) = _
  rw [div_div, sq]

private theorem conjugateSample_coarseEquiv_apply {D J₀ : ℕ} (hJ₀D : J₀ ∣ D)
    (perm : Equiv.Perm (Fin D))
    (U₀ : Fin J₀ → Matrix.unitaryGroup (Fin (D / J₀)) ℂ) (Q₀ : CMatrix (Fin D) (Fin D))
    (p q : Fin D) :
    let ep := (coarseEquiv hJ₀D).symm (perm.symm p)
    let eq := (coarseEquiv hJ₀D).symm (perm.symm q)
    conjugateSample hJ₀D perm U₀ Q₀ p q =
      ((U₀ ep.1).val * coarseBlock hJ₀D Q₀ ep.1 eq.1 * (U₀ eq.1).valᴴ) ep.2 eq.2 := by
  intro ep eq
  simp only [conjugateSample, Matrix.submatrix_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, coarseBlockMatrix, coarseBlock, Matrix.of_apply]
  have h1 (r : Fin D) : (∑ s : Fin D,
      (if ((coarseEquiv hJ₀D).symm (perm.symm p)).1 = ((coarseEquiv hJ₀D).symm s).1 then
        (U₀ ((coarseEquiv hJ₀D).symm (perm.symm p)).1).val
          ((coarseEquiv hJ₀D).symm (perm.symm p)).2 ((coarseEquiv hJ₀D).symm s).2 else 0) * Q₀ s r) =
      ∑ a : Fin (D / J₀), (U₀ ep.1).val ep.2 a * Q₀ (coarseEquiv hJ₀D (ep.1, a)) r := by
    rw [← (coarseEquiv hJ₀D).sum_comp (fun s =>
      (if ((coarseEquiv hJ₀D).symm (perm.symm p)).1 = ((coarseEquiv hJ₀D).symm s).1 then
        (U₀ ((coarseEquiv hJ₀D).symm (perm.symm p)).1).val
          ((coarseEquiv hJ₀D).symm (perm.symm p)).2 ((coarseEquiv hJ₀D).symm s).2 else 0) * Q₀ s r)]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single_of_mem ep.1 (Finset.mem_univ _)]
    · refine Finset.sum_congr rfl fun a _ => by simp [ep]
    · intro α _ hα; refine Finset.sum_eq_zero fun a _ => by simp [ep, hα.symm]
  simp_rw [h1]
  rw [← (coarseEquiv hJ₀D).sum_comp (fun r =>
    (∑ a : Fin (D / J₀), (U₀ ep.1).val ep.2 a * Q₀ (coarseEquiv hJ₀D (ep.1, a)) r) *
    star (if ((coarseEquiv hJ₀D).symm (perm.symm q)).1 = ((coarseEquiv hJ₀D).symm r).1 then
      (U₀ ((coarseEquiv hJ₀D).symm (perm.symm q)).1).val
        ((coarseEquiv hJ₀D).symm (perm.symm q)).2 ((coarseEquiv hJ₀D).symm r).2 else 0))]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single_of_mem eq.1 (Finset.mem_univ _)]
  · refine Finset.sum_congr rfl fun b _ => ?_
    simp [eq]
  · intro β _ hβ
    refine Finset.sum_eq_zero fun b _ => by simp [eq, hβ.symm]

private theorem coarseEquiv_symm_fst_eq_jointSlot_fst {D J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J)
    (hJ₀D : J₀ ∣ D) (hJD : J ∣ D) (perm : Equiv.Perm (Fin D)) (p : Fin D) :
    ((coarseEquiv hJ₀D).symm (perm.symm p)).1 = (jointSlot D J₀ J hJ₀ hJ perm p).1 := by
  have hD_pos : 0 < D := lt_of_le_of_lt (Nat.zero_le _) p.isLt
  ext
  rw [jointSlot, dif_pos ⟨hD_pos, hJ₀D, hJD⟩]
  simp only [coarseEquiv, Equiv.symm_trans_apply, finCongr_symm, finProdFinEquiv_symm_apply]
  rfl

private theorem coarseEquiv_symm_snd_inj_on_fibre {D J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J)
    (hJ₀D : J₀ ∣ D) (hJD : J ∣ D) (perm : Equiv.Perm (Fin D)) (u : Fin J₀ × Fin J)
    {p q : FibreOf (jointSlot D J₀ J hJ₀ hJ perm) u}
    (h : ((coarseEquiv hJ₀D).symm (perm.symm p.val)).2 =
         ((coarseEquiv hJ₀D).symm (perm.symm q.val)).2) : p = q := by
  apply Subtype.ext
  apply perm.symm.injective
  apply (coarseEquiv hJ₀D).symm.injective
  apply Prod.ext
  · rw [coarseEquiv_symm_fst_eq_jointSlot_fst hJ₀ hJ hJ₀D hJD perm p.val,
      coarseEquiv_symm_fst_eq_jointSlot_fst hJ₀ hJ hJ₀D hJD perm q.val, p.property, q.property]
  · exact h

/-- Exact algebraic centering identity for joint-block masses:
`mass (rows (centerBlocks Y) u v) = mass (rows Y u v) - (if v = u then normSq (Tr Y_uu) / n_u else 0)`. -/
theorem mass_centerBlocks_eq {C : Type*} [Fintype C] [DecidableEq C]
    {E : C → Type*} [∀ u, Fintype (E u)] [∀ u, DecidableEq (E u)]
    {Y : Matrix (Σ u, E u) (Σ u, E u) ℂ} (hY : Y.IsHermitian) (u v : C) :
    mass (rows (centerBlocks Y) u v) =
      mass (rows Y u v) -
        if v = u then Complex.normSq (rows Y u u).trace / size (E u) else 0 := by
  by_cases huv : v = u
  · subst huv
    by_cases hn : Fintype.card (E v) = 0
    · haveI : IsEmpty (E v) := Fintype.card_eq_zero_iff.mp hn
      simp [mass, Joint.gram, Matrix.trace]
    · have hsz : (0 : ℝ) < size (E v) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have hYv : (rows Y v v).IsHermitian := by
        ext i j; simpa [rows] using congrArg (fun M => M ⟨v, i⟩ ⟨v, j⟩) hY.eq
      have him : (rows Y v v).trace.im = 0 := by
        have hconj : star (rows Y v v).trace = (rows Y v v).trace := by
          rw [← Matrix.trace_conjTranspose, hYv.eq]
        simpa [Complex.star_def, Complex.conj_eq_iff_im] using hconj
      have hrows : rows (centerBlocks Y) v v =
          rows Y v v - ((blockMean Y v : ℝ) : ℂ) • (1 : Matrix (E v) (E v) ℂ) := by
        ext i j
        simp only [centerBlocks, rows, diagBlocks, Matrix.submatrix_apply, Matrix.sub_apply,
          Matrix.of_apply, ↓reduceDIte, cast_eq, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
      have hM : rows (centerBlocks Y) v v * (rows (centerBlocks Y) v v)ᴴ =
          rows Y v v * (rows Y v v)ᴴ -
            ((2 * blockMean Y v : ℝ) : ℂ) • rows Y v v +
            (((blockMean Y v) ^ 2 : ℝ) : ℂ) • (1 : Matrix (E v) (E v) ℂ) := by
        rw [hrows, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
          hYv.eq, Complex.star_def, Complex.conj_ofReal]
        ext i j
        simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply,
          smul_eq_mul, Matrix.one_apply, mul_sub, sub_mul, Finset.sum_sub_distrib]
        simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        by_cases hij : i = j <;> simp [hij] <;> ring
      have htrM : mass (rows (centerBlocks Y) v v) =
          mass (rows Y v v) - 2 * blockMean Y v * (rows Y v v).trace.re +
            (blockMean Y v) ^ 2 * size (E v) := by
        unfold mass Joint.gram
        rw [hM, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul,
          Matrix.trace_one, Complex.add_re, Complex.sub_re]
        simp only [smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero, Complex.natCast_re, Complex.natCast_im]
        rfl
      rw [htrM, if_pos rfl]
      unfold blockMean
      rw [Complex.normSq_apply, him]
      field_simp [hsz.ne']
      ring
  · have hrows : rows (centerBlocks Y) u v = rows Y u v := by
      ext i j
      simp only [centerBlocks, rows, diagBlocks, Matrix.submatrix_apply, Matrix.sub_apply,
        Matrix.of_apply, Ne.symm huv, ↓reduceDIte, sub_zero]
    rw [hrows, if_neg huv, sub_zero]

/-- Exact mean of a diagonal joint-block trace under `coarseHaarMeasure`: `E[Tr Y_uu] = 0`. -/
theorem coarseHaar_block_trace_mean {D J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J)
    (hJ₀D : J₀ ∣ D) (hJD : J ∣ D)
    (perm : Equiv.Perm (Fin D)) {Q₀ : CMatrix (Fin D) (Fin D)}
    (hcal : CoarseBlockCalibrated hJ₀D Q₀) (u : Fin J₀ × Fin J) :
    (∫ U₀, (rows (asBlocks (jointSlot D J₀ J hJ₀ hJ perm)
        (conjugateSample hJ₀D perm U₀ Q₀)) u u).trace ∂coarseHaarMeasure D J₀) = 0 := by
  let s := jointSlot D J₀ J hJ₀ hJ perm
  let μ := coarseHaarMeasure D J₀
  have htr (U₀ : Fin J₀ → Matrix.unitaryGroup (Fin (D / J₀)) ℂ) :
      (rows (asBlocks s (conjugateSample hJ₀D perm U₀ Q₀)) u u).trace =
        ∑ p : FibreOf s u,
          ((U₀ u.1).val * coarseBlock hJ₀D Q₀ u.1 u.1 * (U₀ u.1).valᴴ)
            ((coarseEquiv hJ₀D).symm (perm.symm p.val)).2
            ((coarseEquiv hJ₀D).symm (perm.symm p.val)).2 := by
    change (∑ p : FibreOf s u, conjugateSample hJ₀D perm U₀ Q₀ p.val p.val) = _
    refine Finset.sum_congr rfl fun p _ => ?_
    have hp : jointSlot D J₀ J hJ₀ hJ perm p.val = u := p.property
    have hfst : ((coarseEquiv hJ₀D).symm (perm.symm p.val)).1 = u.1 := by
      rw [coarseEquiv_symm_fst_eq_jointSlot_fst hJ₀ hJ hJ₀D hJD perm p.val, hp]
    simpa [hfst] using conjugateSample_coarseEquiv_apply hJ₀D perm U₀ Q₀ p.val p.val
  change (∫ U₀, (rows (asBlocks s (conjugateSample hJ₀D perm U₀ Q₀)) u u).trace ∂μ) = 0
  simp_rw [htr]
  rw [integral_finset_sum]
  · refine Finset.sum_eq_zero fun p _ => ?_
    have hmp := MeasureTheory.measurePreserving_eval
      (fun _ : Fin J₀ => frameHaar (I := Fin (D / J₀))) u.1
    let idx := ((coarseEquiv hJ₀D).symm (perm.symm p.val)).2
    let g_fn : Matrix.unitaryGroup (Fin (D / J₀)) ℂ → ℂ := fun U =>
      (U.val * coarseBlock hJ₀D Q₀ u.1 u.1 * U.valᴴ) idx idx
    have hg_cont : Continuous g_fn := by
      have hU : Continuous (fun U : Matrix.unitaryGroup (Fin (D / J₀)) ℂ =>
          U.val * coarseBlock hJ₀D Q₀ u.1 u.1 * U.valᴴ) :=
        (continuous_subtype_val.mul continuous_const).mul (by
          rw [continuous_pi_iff]; intro a; rw [continuous_pi_iff]; intro b
          exact continuous_star.comp (continuous_subtype_val.matrix_elem b a))
      exact hU.matrix_elem idx idx
    have h1 : (∫ U₀, g_fn (U₀ u.1) ∂μ) = ∫ U, g_fn U ∂frameHaar := by
      rw [← hmp.map_eq, integral_map (measurable_pi_apply u.1).aemeasurable hg_cont.aestronglyMeasurable]
      rfl
    change (∫ U₀, g_fn (U₀ u.1) ∂μ) = _
    rw [h1, frameHaar_conj_mean, if_pos rfl, hcal.2.1 u.1, zero_div]
  · intro p _
    have hc := conjugateSample_continuous hJ₀D perm Q₀
    have hp : jointSlot D J₀ J hJ₀ hJ perm p.val = u := p.property
    have hfst : ((coarseEquiv hJ₀D).symm (perm.symm p.val)).1 = u.1 := by
      rw [coarseEquiv_symm_fst_eq_jointSlot_fst hJ₀ hJ hJ₀D hJD perm p.val, hp]
    have hcont : Continuous (fun U₀ : Fin J₀ → Matrix.unitaryGroup (Fin (D / J₀)) ℂ =>
        ((U₀ u.1).val * coarseBlock hJ₀D Q₀ u.1 u.1 * (U₀ u.1).valᴴ)
          ((coarseEquiv hJ₀D).symm (perm.symm p.val)).2
          ((coarseEquiv hJ₀D).symm (perm.symm p.val)).2) := by
      have : (fun U₀ => ((U₀ u.1).val * coarseBlock hJ₀D Q₀ u.1 u.1 * (U₀ u.1).valᴴ)
          ((coarseEquiv hJ₀D).symm (perm.symm p.val)).2
          ((coarseEquiv hJ₀D).symm (perm.symm p.val)).2) =
          fun U₀ => conjugateSample hJ₀D perm U₀ Q₀ p.val p.val := by
        funext U₀; simpa [hfst] using (conjugateSample_coarseEquiv_apply hJ₀D perm U₀ Q₀ p.val p.val).symm
      rw [this]; exact hc.matrix_elem p.val p.val
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Exact mean of raw joint-block mass `E[mass Y_uv]` under `coarseHaarMeasure` (Source Eq. (3)). -/
theorem coarseHaar_block_mass_mean {D J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J)
    (hJ₀D : J₀ ∣ D) (hJD : J ∣ D)
    (hn₀ : 2 ≤ D / J₀) (perm : Equiv.Perm (Fin D)) {Q₀ : CMatrix (Fin D) (Fin D)}
    (hcal : CoarseBlockCalibrated hJ₀D Q₀) (u v : Fin J₀ × Fin J) :
    (∫ U₀, mass (rows (asBlocks (jointSlot D J₀ J hJ₀ hJ perm)
        (conjugateSample hJ₀D perm U₀ Q₀)) u v) ∂coarseHaarMeasure D J₀) =
      if v = u then
        (size (FibreOf (jointSlot D J₀ J hJ₀ hJ perm) u) ^ 2 -
          size (FibreOf (jointSlot D J₀ J hJ₀ hJ perm) u) / ((D / J₀ : ℕ) : ℝ)) / (D : ℝ)
      else
        size (FibreOf (jointSlot D J₀ J hJ₀ hJ perm) u) *
          size (FibreOf (jointSlot D J₀ J hJ₀ hJ perm) v) / (D : ℝ) := by
  let s := jointSlot D J₀ J hJ₀ hJ perm
  let μ := coarseHaarMeasure D J₀
  have hDpos : (0 : ℝ) < D := by
    have hD_ge : 2 * J₀ ≤ D := by
      calc 2 * J₀ ≤ (D / J₀) * J₀ := Nat.mul_le_mul_right J₀ hn₀
        _ = D := Nat.div_mul_cancel hJ₀D
    exact_mod_cast (by omega : 0 < D)
  have hn₀_pos : (0 : ℝ) < (D / J₀ : ℕ) := by exact_mod_cast (by omega : 0 < D / J₀)
  have hmass_sum (U₀ : Fin J₀ → Matrix.unitaryGroup (Fin (D / J₀)) ℂ) :
      mass (rows (asBlocks s (conjugateSample hJ₀D perm U₀ Q₀)) u v) =
        ∑ p : FibreOf s u, ∑ q : FibreOf s v,
          Complex.normSq (conjugateSample hJ₀D perm U₀ Q₀ p.val q.val) := by
    rw [← hsNorm_sq_eq_mass, hsNorm_sq_eq_sum]
    rfl
  have hint_pq (p : FibreOf s u) (q : FibreOf s v) :
      Integrable (fun U₀ => Complex.normSq (conjugateSample hJ₀D perm U₀ Q₀ p.val q.val)) μ :=
    (Complex.continuous_normSq.comp
      ((conjugateSample_continuous hJ₀D perm Q₀).matrix_elem p.val q.val)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  change (∫ U₀, mass (rows (asBlocks s (conjugateSample hJ₀D perm U₀ Q₀)) u v) ∂μ) = _
  simp_rw [hmass_sum]
  rw [integral_finset_sum _ (fun p _ => integrable_finset_sum _ (fun q _ => hint_pq p q))]
  have hsum_in : ∀ p : FibreOf s u,
      (∫ U₀, ∑ q : FibreOf s v, Complex.normSq (conjugateSample hJ₀D perm U₀ Q₀ p.val q.val) ∂μ) =
        ∑ q : FibreOf s v, ∫ U₀, Complex.normSq (conjugateSample hJ₀D perm U₀ Q₀ p.val q.val) ∂μ :=
    fun p => integral_finset_sum _ (fun q _ => hint_pq p q)
  simp_rw [hsum_in]
  -- Evaluate each entrywise expectation `∫ normSq (Y p q)`
  have hentry (p : FibreOf s u) (q : FibreOf s v) :
      (∫ U₀, Complex.normSq (conjugateSample hJ₀D perm U₀ Q₀ p.val q.val) ∂μ) =
        if p.val = q.val then (1 - ((D / J₀ : ℕ) : ℝ)⁻¹) / (D : ℝ) else 1 / (D : ℝ) := by
    have hp_s : jointSlot D J₀ J hJ₀ hJ perm p.val = u := p.property
    have hq_s : jointSlot D J₀ J hJ₀ hJ perm q.val = v := q.property
    have hfp : ((coarseEquiv hJ₀D).symm (perm.symm p.val)).1 = u.1 := by
      rw [coarseEquiv_symm_fst_eq_jointSlot_fst hJ₀ hJ hJ₀D hJD perm p.val, hp_s]
    have hfq : ((coarseEquiv hJ₀D).symm (perm.symm q.val)).1 = v.1 := by
      rw [coarseEquiv_symm_fst_eq_jointSlot_fst hJ₀ hJ hJ₀D hJD perm q.val, hq_s]
    let ip := ((coarseEquiv hJ₀D).symm (perm.symm p.val)).2
    let iq := ((coarseEquiv hJ₀D).symm (perm.symm q.val)).2
    by_cases huv1 : u.1 = v.1
    · -- Same old block `u.1 = v.1`: use `frameHaar_conj_traceZero_cov`
      have hH_blk : (coarseBlock hJ₀D Q₀ u.1 u.1).IsHermitian := by
        ext a b
        simpa [coarseBlock] using congrArg (fun M : CMatrix (Fin D) (Fin D) =>
          M (coarseEquiv hJ₀D (u.1, a)) (coarseEquiv hJ₀D (u.1, b))) hcal.1
      have hpt (U₀ : Fin J₀ → Matrix.unitaryGroup (Fin (D / J₀)) ℂ) :
          (Complex.normSq (conjugateSample hJ₀D perm U₀ Q₀ p.val q.val) : ℂ) =
            ((U₀ u.1).val * coarseBlock hJ₀D Q₀ u.1 u.1 * (U₀ u.1).valᴴ) ip iq *
            ((U₀ u.1).val * coarseBlock hJ₀D Q₀ u.1 u.1 * (U₀ u.1).valᴴ) iq ip := by
        have hY := conjugateSample_coarseEquiv_apply hJ₀D perm U₀ Q₀ p.val q.val
        simp only [hfp, hfq, ← huv1] at hY
        change conjugateSample hJ₀D perm U₀ Q₀ p.val q.val =
          ((U₀ u.1).val * coarseBlock hJ₀D Q₀ u.1 u.1 * (U₀ u.1).valᴴ) ip iq at hY
        rw [hY, Complex.normSq_eq_conj_mul_self, mul_comm]
        congr 1
        have hHU : ((U₀ u.1).val * coarseBlock hJ₀D Q₀ u.1 u.1 * (U₀ u.1).valᴴ).IsHermitian := by
          rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
            Matrix.conjTranspose_conjTranspose, hH_blk.eq, Matrix.mul_assoc]
        have heq := congrArg (fun M => M iq ip) hHU.eq
        simpa [Matrix.conjTranspose_apply, Complex.star_def] using heq
      have hmp := MeasureTheory.measurePreserving_eval
        (fun _ : Fin J₀ => frameHaar (I := Fin (D / J₀))) u.1
      let g_fn : Matrix.unitaryGroup (Fin (D / J₀)) ℂ → ℂ := fun U =>
        (U.val * coarseBlock hJ₀D Q₀ u.1 u.1 * U.valᴴ) ip iq *
        (U.val * coarseBlock hJ₀D Q₀ u.1 u.1 * U.valᴴ) iq ip
      have hg_cont : Continuous g_fn := by
        have hU : Continuous (fun U : Matrix.unitaryGroup (Fin (D / J₀)) ℂ =>
            U.val * coarseBlock hJ₀D Q₀ u.1 u.1 * U.valᴴ) :=
          (continuous_subtype_val.mul continuous_const).mul (by
            rw [continuous_pi_iff]; intro a; rw [continuous_pi_iff]; intro b
            exact continuous_star.comp (continuous_subtype_val.matrix_elem b a))
        exact (hU.matrix_elem ip iq).mul (hU.matrix_elem iq ip)
      have hC_int : (∫ U₀, (Complex.normSq (conjugateSample hJ₀D perm U₀ Q₀ p.val q.val) : ℂ) ∂μ) =
          ∫ U : Matrix.unitaryGroup (Fin (D / J₀)) ℂ, g_fn U ∂frameHaar := by
        simp_rw [hpt]
        change (∫ U₀, g_fn (U₀ u.1) ∂μ) = _
        rw [← hmp.map_eq, integral_map (measurable_pi_apply u.1).aemeasurable hg_cont.aestronglyMeasurable]
        rfl
      rw [frameHaar_conj_traceZero_cov (by simpa using hn₀) hH_blk (hcal.2.1 u.1) ip iq iq ip,
        hcal.2.2 u.1 u.1, if_pos rfl] at hC_int
      have hre := congrArg Complex.re hC_int
      have hcomm := Complex.ofRealCLM.integral_comp_comm (hint_pq p q)
      change (∫ U₀, (Complex.normSq (conjugateSample hJ₀D perm U₀ Q₀ p.val q.val) : ℂ) ∂μ) =
          ((∫ U₀, Complex.normSq (conjugateSample hJ₀D perm U₀ Q₀ p.val q.val) ∂μ : ℝ) : ℂ) at hcomm
      rw [hcomm, Complex.ofReal_re, Fintype.card_fin] at hre
      rw [hre]
      have hmass_ratio : ((((((D / J₀ : ℕ) : ℝ) ^ 2 - 1) / (D : ℝ) : ℝ) : ℂ) /
          (((D / J₀ : ℕ) : ℂ) ^ 2 - 1)) = ((D : ℂ))⁻¹ := by
        have hne : (((D / J₀ : ℕ) : ℂ) ^ 2 - 1) ≠ 0 := by
          have : (4 : ℝ) ≤ ((D / J₀ : ℕ) : ℝ) ^ 2 := by
            have : (2 : ℝ) ≤ (D / J₀ : ℕ) := by exact_mod_cast hn₀
            nlinarith
          have hreal : ((D / J₀ : ℕ) : ℝ) ^ 2 - 1 ≠ 0 := by linarith
          exact_mod_cast hreal
        push_cast; field_simp [hne, hDpos.ne']
      rw [hmass_ratio]
      have hip_iff : ip = iq ↔ p.val = q.val := by
        constructor
        · intro h
          apply perm.symm.injective
          apply (coarseEquiv hJ₀D).symm.injective
          exact Prod.ext (by rw [hfp, hfq, huv1]) h
        · intro h; simp [ip, iq, h]
      by_cases hpq : p.val = q.val
      · have hip : ip = iq := hip_iff.mpr hpq
        simp only [hpq, hip, and_self, ↓reduceIte]
        have : (((D : ℂ))⁻¹ * (1 - (((D / J₀ : ℕ) : ℂ))⁻¹)).re =
            (1 - ((D / J₀ : ℕ) : ℝ)⁻¹) / (D : ℝ) := by
          have : ((D : ℂ))⁻¹ * (1 - (((D / J₀ : ℕ) : ℂ))⁻¹) =
              (((1 - ((D / J₀ : ℕ) : ℝ)⁻¹) / (D : ℝ) : ℝ) : ℂ) := by
            push_cast; ring
          rw [this, Complex.ofReal_re]
        exact this
      · have hip : ip ≠ iq := fun h => hpq (hip_iff.mp h)
        have hiq : iq ≠ ip := fun h => hip h.symm
        simp only [hpq, hip, hiq, and_self, ↓reduceIte, sub_zero, mul_one]
        have : (((D : ℂ))⁻¹).re = 1 / (D : ℝ) := by
          have : ((D : ℂ))⁻¹ = ((1 / (D : ℝ) : ℝ) : ℂ) := by push_cast; ring
          rw [this, Complex.ofReal_re]
        exact this
    · -- Distinct old blocks `u.1 ≠ v.1`: `p.val ≠ q.val`, use `frameHaar_offBlock_normSq_mean`
      have hpq : p.val ≠ q.val := fun h => huv1 (by rw [← hfp, ← hfq, h])
      rw [if_neg hpq]
      have hpair_mp : MeasurePreserving
          (fun U₀ : Fin J₀ → Matrix.unitaryGroup (Fin (D / J₀)) ℂ => (U₀ u.1, U₀ v.1))
          μ ((frameHaar (I := Fin (D / J₀))).prod (frameHaar (I := Fin (D / J₀)))) := by
        have hind : IndepFun (fun U₀ : Fin J₀ → Matrix.unitaryGroup (Fin (D / J₀)) ℂ => U₀ u.1)
            (fun U₀ => U₀ v.1) μ :=
          (ProbabilityTheory.iIndepFun_pi (fun _ => aemeasurable_id)).indepFun huv1
        have hmap := (ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map
          (measurable_pi_apply u.1).aemeasurable (measurable_pi_apply v.1).aemeasurable).mp hind
        have h1 : Measure.map (fun U₀ : Fin J₀ → Matrix.unitaryGroup (Fin (D / J₀)) ℂ => U₀ u.1) μ =
            frameHaar := (MeasureTheory.measurePreserving_eval
              (fun _ : Fin J₀ => frameHaar (I := Fin (D / J₀))) u.1).map_eq
        have h2 : Measure.map (fun U₀ : Fin J₀ → Matrix.unitaryGroup (Fin (D / J₀)) ℂ => U₀ v.1) μ =
            frameHaar := (MeasureTheory.measurePreserving_eval
              (fun _ : Fin J₀ => frameHaar (I := Fin (D / J₀))) v.1).map_eq
        rw [h1, h2] at hmap
        exact ⟨(measurable_pi_apply u.1).prodMk (measurable_pi_apply v.1), hmap⟩
      let g : Matrix.unitaryGroup (Fin (D / J₀)) ℂ × Matrix.unitaryGroup (Fin (D / J₀)) ℂ → ℝ :=
        fun UV => Complex.normSq ((UV.1.val * coarseBlock hJ₀D Q₀ u.1 v.1 * UV.2.valᴴ) ip iq)
      have hpt (U₀ : Fin J₀ → Matrix.unitaryGroup (Fin (D / J₀)) ℂ) :
          Complex.normSq (conjugateSample hJ₀D perm U₀ Q₀ p.val q.val) = g (U₀ u.1, U₀ v.1) := by
        have hY := conjugateSample_coarseEquiv_apply hJ₀D perm U₀ Q₀ p.val q.val
        simp only [hfp, hfq] at hY
        change Complex.normSq (conjugateSample hJ₀D perm U₀ Q₀ p.val q.val) = _
        rw [hY]
      have hg_cont : Continuous g := by
        have h1 : Continuous (fun UV : Matrix.unitaryGroup (Fin (D / J₀)) ℂ × Matrix.unitaryGroup (Fin (D / J₀)) ℂ =>
            UV.1.val * coarseBlock hJ₀D Q₀ u.1 v.1 * UV.2.valᴴ) :=
          ((continuous_subtype_val.comp continuous_fst).mul continuous_const).mul (by
            rw [continuous_pi_iff]; intro a; rw [continuous_pi_iff]; intro b
            exact continuous_star.comp ((continuous_subtype_val.comp continuous_snd).matrix_elem b a))
        exact Complex.continuous_normSq.comp (h1.matrix_elem ip iq)
      have hg_int : Integrable g ((frameHaar (I := Fin (D / J₀))).prod (frameHaar (I := Fin (D / J₀)))) :=
        hg_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      simp_rw [hpt]
      have hcomp : (∫ U₀, g (U₀ u.1, U₀ v.1) ∂μ) =
          ∫ UV, g UV ∂((frameHaar (I := Fin (D / J₀))).prod (frameHaar (I := Fin (D / J₀)))) := by
        rw [← hpair_mp.map_eq, integral_map hpair_mp.measurable.aemeasurable hg_cont.aestronglyMeasurable]
      rw [hcomp, integral_prod g hg_int]
      have hmean := frameHaar_offBlock_normSq_mean (by simpa using (by omega : 0 < D / J₀))
        (coarseBlock hJ₀D Q₀ u.1 v.1) ip iq
      rw [Fintype.card_fin, hcal.2.2 u.1 v.1, if_neg huv1, sub_zero] at hmean
      rw [hmean]
      field_simp [hn₀_pos.ne', hDpos.ne']
  simp_rw [hentry]
  by_cases huv : v = u
  · subst huv
    rw [if_pos rfl]
    have hrow (p : FibreOf s v) :
        (∑ q : FibreOf s v, if p.val = q.val then (1 - ((D / J₀ : ℕ) : ℝ)⁻¹) / (D : ℝ) else 1 / (D : ℝ)) =
        (size (FibreOf s v) - ((D / J₀ : ℕ) : ℝ)⁻¹) / (D : ℝ) := by
      have hsplit : ∀ q : FibreOf s v,
          (if p.val = q.val then (1 - ((D / J₀ : ℕ) : ℝ)⁻¹) / (D : ℝ) else 1 / (D : ℝ)) =
          1 / (D : ℝ) - (if p = q then ((D / J₀ : ℕ) : ℝ)⁻¹ / (D : ℝ) else 0) := fun q => by
        by_cases hpq : p = q
        · subst hpq; simp [sub_div]
        · have hne : p.val ≠ q.val := fun h => hpq (Subtype.ext h)
          simp [hpq, hne]
      simp only [hsplit, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      change size (FibreOf s v) * (1 / (D : ℝ)) - _ = _
      ring
    simp_rw [hrow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    change size (FibreOf s v) * ((size (FibreOf s v) - ((D / J₀ : ℕ) : ℝ)⁻¹) / (D : ℝ)) = _
    field_simp [hn₀_pos.ne', hDpos.ne']
    ring
  · rw [if_neg huv]
    have hdisj (p : FibreOf s u) (q : FibreOf s v) : p.val ≠ q.val := by
      intro h
      have hp := p.property; have hq := q.property
      rw [h] at hp; exact huv (hq.symm.trans hp)
    have hsum_eq : (∑ p : FibreOf s u, ∑ q : FibreOf s v,
        if p.val = q.val then (1 - ((D / J₀ : ℕ) : ℝ)⁻¹) / (D : ℝ) else 1 / (D : ℝ)) =
        ∑ _p : FibreOf s u, ∑ _q : FibreOf s v, 1 / (D : ℝ) :=
      Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => if_neg (hdisj p q)
    rw [hsum_eq]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    change size (FibreOf s u) * (size (FibreOf s v) * (1 / (D : ℝ))) = _
    ring

/-- Exact mean of squared diagonal joint-block trace `E[normSq (Tr Y_uu)] = (n_u - n_u² / n₀) / D`
(Source Eq. (3)). -/
theorem coarseHaar_block_trace_normSq_mean {D J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J)
    (hJ₀D : J₀ ∣ D) (hJD : J ∣ D)
    (hn₀ : 2 ≤ D / J₀) (perm : Equiv.Perm (Fin D)) {Q₀ : CMatrix (Fin D) (Fin D)}
    (hcal : CoarseBlockCalibrated hJ₀D Q₀) (u : Fin J₀ × Fin J) :
    (∫ U₀, Complex.normSq ((rows (asBlocks (jointSlot D J₀ J hJ₀ hJ perm)
        (conjugateSample hJ₀D perm U₀ Q₀)) u u).trace) ∂coarseHaarMeasure D J₀) =
      (size (FibreOf (jointSlot D J₀ J hJ₀ hJ perm) u) -
        size (FibreOf (jointSlot D J₀ J hJ₀ hJ perm) u) ^ 2 / ((D / J₀ : ℕ) : ℝ)) / (D : ℝ) := by
  let s := jointSlot D J₀ J hJ₀ hJ perm
  let μ := coarseHaarMeasure D J₀
  have hDpos : (0 : ℝ) < D := by
    have hD_ge : 2 * J₀ ≤ D := calc 2 * J₀ ≤ (D / J₀) * J₀ := Nat.mul_le_mul_right J₀ hn₀
      _ = D := Nat.div_mul_cancel hJ₀D
    exact_mod_cast (by omega : 0 < D)
  have hn₀_pos : (0 : ℝ) < (D / J₀ : ℕ) := by exact_mod_cast (by omega : 0 < D / J₀)
  have hH_blk : (coarseBlock hJ₀D Q₀ u.1 u.1).IsHermitian := by
    ext a b
    simpa [coarseBlock] using congrArg (fun M : CMatrix (Fin D) (Fin D) =>
      M (coarseEquiv hJ₀D (u.1, a)) (coarseEquiv hJ₀D (u.1, b))) hcal.1
  have hnormSq_eq (U₀ : Fin J₀ → Matrix.unitaryGroup (Fin (D / J₀)) ℂ) :
      (Complex.normSq ((rows (asBlocks s (conjugateSample hJ₀D perm U₀ Q₀)) u u).trace) : ℂ) =
        ∑ p : FibreOf s u, ∑ q : FibreOf s u,
          conjugateSample hJ₀D perm U₀ Q₀ p.val p.val *
            conjugateSample hJ₀D perm U₀ Q₀ q.val q.val := by
    have hHY : (rows (asBlocks s (conjugateSample hJ₀D perm U₀ Q₀)) u u).IsHermitian := by
      have h1 := isHermitian_asBlocks s (conjugateSample_isHermitian hJ₀D perm U₀ hcal.1)
      ext a b; simpa [rows] using congrArg (fun M => M ⟨u, a⟩ ⟨u, b⟩) h1.eq
    have him : (rows (asBlocks s (conjugateSample hJ₀D perm U₀ Q₀)) u u).trace.im = 0 := by
      have hconj : star (rows (asBlocks s (conjugateSample hJ₀D perm U₀ Q₀)) u u).trace =
          (rows (asBlocks s (conjugateSample hJ₀D perm U₀ Q₀)) u u).trace := by
        rw [← Matrix.trace_conjTranspose, hHY.eq]
      simpa [Complex.star_def, Complex.conj_eq_iff_im] using hconj
    rw [Complex.normSq_eq_conj_mul_self, Complex.conj_eq_iff_im.mpr him]
    change (∑ p : FibreOf s u, conjugateSample hJ₀D perm U₀ Q₀ p.val p.val) *
        (∑ q : FibreOf s u, conjugateSample hJ₀D perm U₀ Q₀ q.val q.val) = _
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
  have hint_normSq : Integrable (fun U₀ =>
      Complex.normSq ((rows (asBlocks s (conjugateSample hJ₀D perm U₀ Q₀)) u u).trace)) μ := by
    have htr_cont : Continuous (fun U₀ =>
        (rows (asBlocks s (conjugateSample hJ₀D perm U₀ Q₀)) u u).trace) :=
      continuous_finset_sum _ fun p _ =>
        (conjugateSample_continuous hJ₀D perm Q₀).matrix_elem p.val p.val
    exact (Complex.continuous_normSq.comp htr_cont).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_pq (p q : FibreOf s u) :
      Integrable (fun U₀ => conjugateSample hJ₀D perm U₀ Q₀ p.val p.val *
        conjugateSample hJ₀D perm U₀ Q₀ q.val q.val) μ :=
    (((conjugateSample_continuous hJ₀D perm Q₀).matrix_elem p.val p.val).mul
      ((conjugateSample_continuous hJ₀D perm Q₀).matrix_elem q.val q.val)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hC : (∫ U₀, (Complex.normSq ((rows (asBlocks s (conjugateSample hJ₀D perm U₀ Q₀)) u u).trace) : ℂ) ∂μ) =
      ∑ p : FibreOf s u, ∑ q : FibreOf s u,
        ((if p = q then (1 : ℂ) else 0) - (((D / J₀ : ℕ) : ℂ))⁻¹) / (D : ℂ) := by
    simp_rw [hnormSq_eq]
    rw [integral_finset_sum _ (fun p _ => integrable_finset_sum _ (fun q _ => hint_pq p q))]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [integral_finset_sum _ (fun q _ => hint_pq p q)]
    refine Finset.sum_congr rfl fun q _ => ?_
    have hp_s : jointSlot D J₀ J hJ₀ hJ perm p.val = u := p.property
    have hq_s : jointSlot D J₀ J hJ₀ hJ perm q.val = u := q.property
    have hfp : ((coarseEquiv hJ₀D).symm (perm.symm p.val)).1 = u.1 := by
      rw [coarseEquiv_symm_fst_eq_jointSlot_fst hJ₀ hJ hJ₀D hJD perm p.val, hp_s]
    have hfq : ((coarseEquiv hJ₀D).symm (perm.symm q.val)).1 = u.1 := by
      rw [coarseEquiv_symm_fst_eq_jointSlot_fst hJ₀ hJ hJ₀D hJD perm q.val, hq_s]
    let ip := ((coarseEquiv hJ₀D).symm (perm.symm p.val)).2
    let iq := ((coarseEquiv hJ₀D).symm (perm.symm q.val)).2
    have hpt (U₀ : Fin J₀ → Matrix.unitaryGroup (Fin (D / J₀)) ℂ) :
        conjugateSample hJ₀D perm U₀ Q₀ p.val p.val * conjugateSample hJ₀D perm U₀ Q₀ q.val q.val =
          ((U₀ u.1).val * coarseBlock hJ₀D Q₀ u.1 u.1 * (U₀ u.1).valᴴ) ip ip *
          ((U₀ u.1).val * coarseBlock hJ₀D Q₀ u.1 u.1 * (U₀ u.1).valᴴ) iq iq := by
      have hp := conjugateSample_coarseEquiv_apply hJ₀D perm U₀ Q₀ p.val p.val
      have hq := conjugateSample_coarseEquiv_apply hJ₀D perm U₀ Q₀ q.val q.val
      simp only [hfp, hfq] at hp hq
      rw [hp, hq]
    simp_rw [hpt]
    have hmp := MeasureTheory.measurePreserving_eval
      (fun _ : Fin J₀ => frameHaar (I := Fin (D / J₀))) u.1
    let g_fn : Matrix.unitaryGroup (Fin (D / J₀)) ℂ → ℂ := fun U =>
      (U.val * coarseBlock hJ₀D Q₀ u.1 u.1 * U.valᴴ) ip ip *
      (U.val * coarseBlock hJ₀D Q₀ u.1 u.1 * U.valᴴ) iq iq
    have hg_cont : Continuous g_fn := by
      have hU : Continuous (fun U : Matrix.unitaryGroup (Fin (D / J₀)) ℂ =>
          U.val * coarseBlock hJ₀D Q₀ u.1 u.1 * U.valᴴ) :=
        (continuous_subtype_val.mul continuous_const).mul (by
          rw [continuous_pi_iff]; intro a; rw [continuous_pi_iff]; intro b
          exact continuous_star.comp (continuous_subtype_val.matrix_elem b a))
      exact (hU.matrix_elem ip ip).mul (hU.matrix_elem iq iq)
    have hcomp : (∫ U₀, g_fn (U₀ u.1) ∂μ) = ∫ U, g_fn U ∂frameHaar := by
      rw [← hmp.map_eq, integral_map (measurable_pi_apply u.1).aemeasurable hg_cont.aestronglyMeasurable]
      rfl
    change (∫ U₀, g_fn (U₀ u.1) ∂μ) = _
    rw [hcomp,
      frameHaar_conj_traceZero_cov (by simpa using hn₀) hH_blk (hcal.2.1 u.1) ip ip iq iq,
      hcal.2.2 u.1 u.1, if_pos rfl, Fintype.card_fin]
    have hmass_ratio : ((((((D / J₀ : ℕ) : ℝ) ^ 2 - 1) / (D : ℝ) : ℝ) : ℂ) /
        (((D / J₀ : ℕ) : ℂ) ^ 2 - 1)) = ((D : ℂ))⁻¹ := by
      have hne : (((D / J₀ : ℕ) : ℂ) ^ 2 - 1) ≠ 0 := by
        have : (4 : ℝ) ≤ ((D / J₀ : ℕ) : ℝ) ^ 2 := by
          have : (2 : ℝ) ≤ (D / J₀ : ℕ) := by exact_mod_cast hn₀
          nlinarith
        have hreal : ((D / J₀ : ℕ) : ℝ) ^ 2 - 1 ≠ 0 := by linarith
        exact_mod_cast hreal
      push_cast; field_simp [hne, hDpos.ne']
    rw [hmass_ratio]
    have hip_iff : ip = iq ↔ p = q := ⟨coarseEquiv_symm_snd_inj_on_fibre hJ₀ hJ hJ₀D hJD perm u,
      fun h => by subst h; rfl⟩
    by_cases hpq : p = q
    · subst hpq; simp [hip_iff.mpr rfl, div_eq_inv_mul]
    · have hip : ip ≠ iq := fun h => hpq (hip_iff.mp h)
      simp [hpq, hip, div_eq_inv_mul]
  have hre := congrArg Complex.re hC
  have hcomm := Complex.ofRealCLM.integral_comp_comm hint_normSq
  change (∫ U₀, (Complex.normSq ((rows (asBlocks s (conjugateSample hJ₀D perm U₀ Q₀)) u u).trace) : ℂ) ∂μ) =
      ((∫ U₀, Complex.normSq ((rows (asBlocks s (conjugateSample hJ₀D perm U₀ Q₀)) u u).trace) ∂μ : ℝ) : ℂ) at hcomm
  rw [hcomm, Complex.ofReal_re] at hre
  change (∫ U₀, Complex.normSq ((rows (asBlocks s (conjugateSample hJ₀D perm U₀ Q₀)) u u).trace) ∂μ) = _
  rw [hre]
  have hsum_val : (∑ p : FibreOf s u, ∑ q : FibreOf s u,
      ((if p = q then (1 : ℂ) else 0) - (((D / J₀ : ℕ) : ℂ))⁻¹) / (D : ℂ)) =
      (((size (FibreOf s u) - size (FibreOf s u) ^ 2 / ((D / J₀ : ℕ) : ℝ)) / (D : ℝ) : ℝ) : ℂ) := by
    simp only [sub_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hdiag_sum : (∑ p : FibreOf s u, ∑ q : FibreOf s u,
        (if p = q then (1 : ℂ) else 0) / (D : ℂ)) = (size (FibreOf s u) : ℂ) / (D : ℂ) := by
      have hinner (p : FibreOf s u) : (∑ q : FibreOf s u, (if p = q then (1 : ℂ) else 0) / (D : ℂ)) =
          1 / (D : ℂ) := by
        rw [Finset.sum_eq_single p]
        · simp
        · intro q _ hqp; simp [hqp.symm]
        · intro hp; exact (hp (Finset.mem_univ _)).elim
      simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      change (size (FibreOf s u) : ℂ) * (1 / (D : ℂ)) = _
      ring
    rw [hdiag_sum]
    change (size (FibreOf s u) : ℂ) / (D : ℂ) -
      (size (FibreOf s u) : ℂ) * ((size (FibreOf s u) : ℂ) * ((((D / J₀ : ℕ) : ℂ))⁻¹ / (D : ℂ))) = _
    push_cast
    field_simp [hn₀_pos.ne', hDpos.ne']
  rw [hsum_val, Complex.ofReal_re]

/-- Exact mean of centered joint-block mass equals `prescribedMass` identically (Source Eq. (3)). -/
theorem coarseHaar_centered_mass_mean {D J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J)
    (hJ₀D : J₀ ∣ D) (hJD : J ∣ D)
    (hn₀ : 2 ≤ D / J₀) (perm : Equiv.Perm (Fin D)) {Q₀ : CMatrix (Fin D) (Fin D)}
    (hcal : CoarseBlockCalibrated hJ₀D Q₀) (u v : Fin J₀ × Fin J)
    (hocc : v = u → 0 < Fintype.card (FibreOf (jointSlot D J₀ J hJ₀ hJ perm) u)) :
    (∫ U₀, mass (rows (centerBlocks (asBlocks (jointSlot D J₀ J hJ₀ hJ perm)
        (conjugateSample hJ₀D perm U₀ Q₀))) u v) ∂coarseHaarMeasure D J₀) =
      prescribedMass (FibreOf (jointSlot D J₀ J hJ₀ hJ perm)) (D : ℝ) u v := by
  let s := jointSlot D J₀ J hJ₀ hJ perm
  let μ := coarseHaarMeasure D J₀
  have hpt (U₀ : Fin J₀ → Matrix.unitaryGroup (Fin (D / J₀)) ℂ) :
      mass (rows (centerBlocks (asBlocks s (conjugateSample hJ₀D perm U₀ Q₀))) u v) =
      mass (rows (asBlocks s (conjugateSample hJ₀D perm U₀ Q₀)) u v) -
        if v = u then Complex.normSq ((rows (asBlocks s (conjugateSample hJ₀D perm U₀ Q₀)) u u).trace) /
          size (FibreOf s u) else 0 :=
    mass_centerBlocks_eq (isHermitian_asBlocks s (conjugateSample_isHermitian hJ₀D perm U₀ hcal.1)) u v
  change (∫ U₀, mass (rows (centerBlocks (asBlocks s (conjugateSample hJ₀D perm U₀ Q₀))) u v) ∂μ) = _
  simp_rw [hpt]
  have hint1 : Integrable (fun U₀ => mass (rows (asBlocks s (conjugateSample hJ₀D perm U₀ Q₀)) u v)) μ := by
    have hcont : Continuous (fun U₀ =>
        ∑ p : FibreOf s u, ∑ q : FibreOf s v,
          Complex.normSq (conjugateSample hJ₀D perm U₀ Q₀ p.val q.val)) :=
      continuous_finset_sum _ fun p _ => continuous_finset_sum _ fun q _ =>
        Complex.continuous_normSq.comp ((conjugateSample_continuous hJ₀D perm Q₀).matrix_elem p.val q.val)
    have heq : (fun U₀ => mass (rows (asBlocks s (conjugateSample hJ₀D perm U₀ Q₀)) u v)) =
        fun U₀ => ∑ p : FibreOf s u, ∑ q : FibreOf s v,
          Complex.normSq (conjugateSample hJ₀D perm U₀ Q₀ p.val q.val) := by
      funext U₀
      rw [← hsNorm_sq_eq_mass, hsNorm_sq_eq_sum]
      rfl
    rw [heq]; exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint2 : Integrable (fun U₀ =>
      if v = u then Complex.normSq ((rows (asBlocks s (conjugateSample hJ₀D perm U₀ Q₀)) u u).trace) /
        size (FibreOf s u) else 0) μ := by
    by_cases huv : v = u
    · simp only [huv, ↓reduceIte]
      have htr_cont : Continuous (fun U₀ =>
          (rows (asBlocks s (conjugateSample hJ₀D perm U₀ Q₀)) u u).trace) :=
        continuous_finset_sum _ fun p _ =>
          (conjugateSample_continuous hJ₀D perm Q₀).matrix_elem p.val p.val
      exact ((Complex.continuous_normSq.comp htr_cont).div_const _).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    · simp [huv]
  rw [integral_sub hint1 hint2, coarseHaar_block_mass_mean hJ₀ hJ hJ₀D hJD hn₀ perm hcal u v]
  unfold prescribedMass
  by_cases huv : v = u
  · subst huv
    simp only [↓reduceIte, integral_div]
    rw [coarseHaar_block_trace_normSq_mean hJ₀ hJ hJ₀D hJD hn₀ perm hcal v]
    have hsz_pos : (0 : ℝ) < size (FibreOf (jointSlot D J₀ J hJ₀ hJ perm) v) := Nat.cast_pos.mpr (hocc rfl)
    have hn₀_pos : (0 : ℝ) < (D / J₀ : ℕ) := by exact_mod_cast (by omega : 0 < D / J₀)
    have hDpos : (0 : ℝ) < D := by
      have hD_ge : 2 * J₀ ≤ D := calc 2 * J₀ ≤ (D / J₀) * J₀ := Nat.mul_le_mul_right J₀ hn₀
        _ = D := Nat.div_mul_cancel hJ₀D
      exact_mod_cast (by omega : 0 < D)
    dsimp only [s]
    field_simp [hsz_pos.ne', hn₀_pos.ne', hDpos.ne']
    ring
  · simp [huv]

/-! ### Section 4: Literal `haarAdmitted` concentration at `D^{-1/4}` without square-root concentration -/

theorem abs_sqrt_sub_one_le {x : ℝ} (hx : 0 ≤ x) : |Real.sqrt x - 1| ≤ |x - 1| := by
  have hge : 1 ≤ Real.sqrt x + 1 := by linarith [Real.sqrt_nonneg x]
  have hfac : (Real.sqrt x - 1) * (Real.sqrt x + 1) = x - 1 := by
    nlinarith [Real.sq_sqrt hx]
  have habs : |Real.sqrt x - 1| * |Real.sqrt x + 1| = |x - 1| := by
    rw [← abs_mul, hfac]
  rw [abs_of_nonneg (show 0 ≤ Real.sqrt x + 1 by linarith)] at habs
  nlinarith [abs_nonneg (Real.sqrt x - 1)]

/-- Diagonal indicator projection onto a joint cell `u : Fin J₀ × Fin J`. -/
def cellProj {D J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J) (perm : Equiv.Perm (Fin D))
    (u : Fin J₀ × Fin J) : CMatrix (Fin D) (Fin D) :=
  Matrix.diagonal (fun p : Fin D => if jointSlot D J₀ J hJ₀ hJ perm p = u then (1 : ℂ) else 0)

theorem cellProj_opNorm_le {D J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J) (perm : Equiv.Perm (Fin D))
    (u : Fin J₀ × Fin J) : ‖cellProj hJ₀ hJ perm u‖ ≤ 1 := by
  unfold cellProj
  rw [Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
  intro p; split_ifs <;> simp

theorem traceWord_one_cellProj {D J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J) (hJ₀D : J₀ ∣ D)
    (perm : Equiv.Perm (Fin D)) (Q₀ : CMatrix (Fin D) (Fin D)) (u : Fin J₀ × Fin J)
    (U₀ : Fin J₀ → Matrix.unitaryGroup (Fin (D / J₀)) ℂ) :
    traceWord hJ₀D perm Q₀ (fun _ : Fin 1 => cellProj hJ₀ hJ perm u) U₀ =
      ((D : ℂ))⁻¹ * (rows (asBlocks (jointSlot D J₀ J hJ₀ hJ perm)
        (conjugateSample hJ₀D perm U₀ Q₀)) u u).trace := by
  unfold traceWord wordProd wordProd
  simp only [Matrix.one_mul]
  congr 1
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, cellProj, Matrix.diagonal_apply,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  symm
  change (∑ p : {x : Fin D // jointSlot D J₀ J hJ₀ hJ perm x = u},
      (fun x => conjugateSample hJ₀D perm U₀ Q₀ x x) p.val) = _
  rw [← Finset.sum_subtype (Finset.univ.filter fun p : Fin D => jointSlot D J₀ J hJ₀ hJ perm p = u)
    (fun p => Finset.mem_filter.trans ⟨fun h => h.2, fun h => ⟨Finset.mem_univ p, h⟩⟩)
    (fun x => conjugateSample hJ₀D perm U₀ Q₀ x x)]
  rw [Finset.sum_filter]

theorem traceWord_two_cellProj {D J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J) (hJ₀D : J₀ ∣ D)
    (perm : Equiv.Perm (Fin D)) {Q₀ : CMatrix (Fin D) (Fin D)} (hQ₀ : Q₀.IsHermitian)
    (u v : Fin J₀ × Fin J) (U₀ : Fin J₀ → Matrix.unitaryGroup (Fin (D / J₀)) ℂ) :
    traceWord hJ₀D perm Q₀ (fun r : Fin 2 => if r.val = 0 then cellProj hJ₀ hJ perm u else cellProj hJ₀ hJ perm v) U₀ =
      ((D : ℂ))⁻¹ * (mass (rows (asBlocks (jointSlot D J₀ J hJ₀ hJ perm)
        (conjugateSample hJ₀D perm U₀ Q₀)) u v) : ℂ) := by
  let Y := conjugateSample hJ₀D perm U₀ Q₀
  have hYH : Y.IsHermitian := conjugateSample_isHermitian hJ₀D perm U₀ hQ₀
  unfold traceWord wordProd wordProd wordProd
  have h1 : (Fin.last 1 : Fin 2).val = 1 := rfl
  simp only [Matrix.one_mul, h1, ↓reduceIte, one_ne_zero]
  congr 1
  have htr : (cellProj hJ₀ hJ perm u * Y * (cellProj hJ₀ hJ perm v * Y)).trace =
      ∑ p : Fin D, ∑ q : Fin D,
        if jointSlot D J₀ J hJ₀ hJ perm p = u ∧ jointSlot D J₀ J hJ₀ hJ perm q = v
        then (Complex.normSq (Y p q) : ℂ) else 0 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, cellProj, Matrix.diagonal_apply,
      ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hp : jointSlot D J₀ J hJ₀ hJ perm p = u
    · simp only [hp, ↓reduceIte, true_and]
      refine Finset.sum_congr rfl fun q _ => ?_
      by_cases hq : jointSlot D J₀ J hJ₀ hJ perm q = v
      · simp only [hq, ↓reduceIte]
        have hqp : Y q p = star (Y p q) := by
          simpa [Matrix.conjTranspose_apply] using congrArg (fun M => M q p) hYH.eq.symm
        rw [hqp, Complex.star_def, Complex.normSq_eq_conj_mul_self, mul_comm]
      · simp [hq]
    · simp [hp]
  change (cellProj hJ₀ hJ perm u * Y * (cellProj hJ₀ hJ perm v * Y)).trace = _
  rw [htr, ← hsNorm_sq_eq_mass, hsNorm_sq_eq_sum]
  push_cast
  symm
  change (∑ p : {x : Fin D // jointSlot D J₀ J hJ₀ hJ perm x = u},
      (fun x => ∑ q : {y : Fin D // jointSlot D J₀ J hJ₀ hJ perm y = v},
        (fun y => (Complex.normSq (Y x y) : ℂ)) q.val) p.val) = _
  rw [← Finset.sum_subtype (Finset.univ.filter fun p : Fin D => jointSlot D J₀ J hJ₀ hJ perm p = u)
    (fun p => Finset.mem_filter.trans ⟨fun h => h.2, fun h => ⟨Finset.mem_univ p, h⟩⟩)
    (fun x => ∑ q : {y : Fin D // jointSlot D J₀ J hJ₀ hJ perm y = v},
      (fun y => (Complex.normSq (Y x y) : ℂ)) q.val)]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hp : jointSlot D J₀ J hJ₀ hJ perm p = u
  · simp only [hp, ↓reduceIte, true_and]
    rw [← Finset.sum_subtype (Finset.univ.filter fun q : Fin D => jointSlot D J₀ J hJ₀ hJ perm q = v)
      (fun q => Finset.mem_filter.trans ⟨fun h => h.2, fun h => ⟨Finset.mem_univ q, h⟩⟩)
      (fun y => (Complex.normSq (Y p y) : ℂ))]
    rw [Finset.sum_filter]
  · simp [hp]

/-- Finite-`D` conditional probability bound for `¬ haarAdmitted` under `MeckesMeckesCor17`:
using `t = D^{-1/2}` on the `K` degree-1 block-trace words and `K²` degree-2 block-mass words
and avoiding square-root concentration via `|√x - 1| ≤ |x - 1|`. -/
theorem haarAdmitted_compl_prob_le (published : MeckesMeckesCor17) {D J₀ J : ℕ}
    (hD : 0 < D) (hJ₀ : 0 < J₀) (hJ : 0 < J) (hJ₀D : J₀ ∣ D) (hJD : J ∣ D) (hn₀ : 2 ≤ D / J₀)
    (perm : Equiv.Perm (Fin D)) {Q₀ : CMatrix (Fin D) (Fin D)} {M nStar εH : ℝ}
    (hM : 1 ≤ M) (hQ : ‖Q₀‖ ≤ M) (hcal : CoarseBlockCalibrated hJ₀D Q₀)
    (hnStar : 2 ≤ nStar)
    (hocc : ∀ u : Fin J₀ × Fin J, nStar ≤ size (FibreOf (jointSlot D J₀ J hJ₀ hJ perm) u))
    (hε1 : Real.sqrt (D : ℝ) / nStar ≤ εH)
    (hε2 : (4 / 3 : ℝ) * ((D : ℝ) ^ (3 / 2 : ℝ) + (D : ℝ) ^ 2 / nStar) / nStar ^ 2 ≤ εH) :
    (coarseHaarMeasure D J₀).real
        {U₀ | ¬ haarAdmitted hJ₀ hJ hJ₀D εH perm U₀ Q₀} ≤
      (4 * (Fintype.card (Fin J₀ × Fin J) : ℝ) +
        4 * (Fintype.card (Fin J₀ × Fin J) : ℝ) ^ 2) *
        Real.exp (-((D / J₀ : ℕ) : ℝ) / (384 * M ^ 4)) := by
  let s := jointSlot D J₀ J hJ₀ hJ perm
  let μ := coarseHaarMeasure D J₀
  have hDpos : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one hM
  have hnStar_pos : 0 < nStar := by linarith
  have hn₀_pos : 0 < D / J₀ := by omega
  let t : ℝ := (Real.sqrt (D : ℝ))⁻¹
  have ht : 0 < t := inv_pos.mpr (Real.sqrt_pos.mpr hDpos)
  let B1 (u : Fin J₀ × Fin J) : Fin 1 → CMatrix (Fin D) (Fin D) := fun _ => cellProj hJ₀ hJ perm u
  let B2 (u v : Fin J₀ × Fin J) : Fin 2 → CMatrix (Fin D) (Fin D) :=
    fun r => if r.val = 0 then cellProj hJ₀ hJ perm u else cellProj hJ₀ hJ perm v
  let E1 (u : Fin J₀ × Fin J) : Set (Fin J₀ → Matrix.unitaryGroup (Fin (D / J₀)) ℂ) :=
    {U₀ | t ≤ ‖traceWord hJ₀D perm Q₀ (B1 u) U₀ - ∫ x, traceWord hJ₀D perm Q₀ (B1 u) x ∂μ‖}
  let E2 (uv : (Fin J₀ × Fin J) × (Fin J₀ × Fin J)) :
      Set (Fin J₀ → Matrix.unitaryGroup (Fin (D / J₀)) ℂ) :=
    {U₀ | t ≤ ‖traceWord hJ₀D perm Q₀ (B2 uv.1 uv.2) U₀ -
      ∫ x, traceWord hJ₀D perm Q₀ (B2 uv.1 uv.2) x ∂μ‖}
  -- Show `{¬ haarAdmitted} ⊆ (⋃ u, E1 u) ∪ (⋃ uv, E2 uv)`
  have hsub : {U₀ | ¬ haarAdmitted hJ₀ hJ hJ₀D εH perm U₀ Q₀} ⊆
      (⋃ u : Fin J₀ × Fin J, E1 u) ∪ (⋃ uv : (Fin J₀ × Fin J) × (Fin J₀ × Fin J), E2 uv) := by
    intro U₀ hnot
    by_contra hmem
    simp only [Set.mem_union, Set.mem_iUnion, not_or, not_exists] at hmem
    rcases hmem with ⟨h1, h2⟩
    apply hnot
    unfold haarAdmitted
    let Y := asBlocks s (conjugateSample hJ₀D perm U₀ Q₀)
    have hYH : Y.IsHermitian := isHermitian_asBlocks s (conjugateSample_isHermitian hJ₀D perm U₀ hcal.1)
    have hmean1 (u : Fin J₀ × Fin J) : (∫ x, traceWord hJ₀D perm Q₀ (B1 u) x ∂μ) = 0 := by
      dsimp only [B1, μ]
      simp_rw [traceWord_one_cellProj hJ₀ hJ hJ₀D perm Q₀ u]
      rw [integral_const_mul, coarseHaar_block_trace_mean hJ₀ hJ hJ₀D hJD perm hcal u, mul_zero]
    have htr_bound (u : Fin J₀ × Fin J) : ‖(rows Y u u).trace‖ ≤ Real.sqrt (D : ℝ) := by
      have h1u : ‖traceWord hJ₀D perm Q₀ (B1 u) U₀ - ∫ x, traceWord hJ₀D perm Q₀ (B1 u) x ∂μ‖ < t :=
        lt_of_not_ge (h1 u)
      rw [hmean1 u, sub_zero, traceWord_one_cellProj hJ₀ hJ hJ₀D perm Q₀ u,
        norm_mul, norm_inv, Complex.norm_natCast] at h1u
      have hmul := mul_le_mul_of_nonneg_left h1u.le hDpos.le
      rw [← mul_assoc, mul_inv_cancel₀ hDpos.ne', one_mul] at hmul
      refine hmul.trans_eq ?_
      dsimp only [t]
      have hspos : 0 < Real.sqrt (D : ℝ) := Real.sqrt_pos.mpr hDpos
      rw [mul_inv_eq_iff_eq_mul₀ hspos.ne', Real.mul_self_sqrt hDpos.le]
    refine ⟨fun u => ?_, fun u v hpm => ?_⟩
    · -- `|blockMean Y u| ≤ εH`
      unfold blockMean
      have hnu : nStar ≤ size (FibreOf s u) := hocc u
      have hnu_pos : 0 < size (FibreOf s u) := lt_of_lt_of_le hnStar_pos hnu
      rw [abs_div, abs_of_pos hnu_pos]
      calc |(rows Y u u).trace.re| / size (FibreOf s u)
          ≤ ‖(rows Y u u).trace‖ / size (FibreOf s u) :=
            div_le_div_of_nonneg_right (Complex.abs_re_le_norm _) hnu_pos.le
        _ ≤ Real.sqrt (D : ℝ) / nStar := by
            exact (div_le_div_of_nonneg_right (htr_bound u) hnu_pos.le).trans
              (div_le_div_of_nonneg_left (Real.sqrt_nonneg _) hnStar_pos hnu)
        _ ≤ εH := hε1
    · -- `|calibFactor ... u v - 1| ≤ εH`
      unfold calibFactor
      rw [if_pos hpm]
      have hpm' : 0 < prescribedMass (FibreOf s) (D : ℝ) u v := hpm
      have hmass_nn : 0 ≤ mass (rows (centerBlocks Y) u v) := by
        rw [← hsNorm_sq_eq_mass]; positivity
      refine (abs_sqrt_sub_one_le (div_nonneg hmass_nn hpm'.le)).trans ?_
      have hdiv_sub : mass (rows (centerBlocks Y) u v) / prescribedMass (FibreOf s) (D : ℝ) u v - 1 =
          (mass (rows (centerBlocks Y) u v) - prescribedMass (FibreOf s) (D : ℝ) u v) /
            prescribedMass (FibreOf s) (D : ℝ) u v := by
        field_simp [hpm'.ne']
      rw [hdiv_sub, abs_div, abs_of_pos hpm']
      -- Bound `|mass (rows Y u v) - E[mass (rows Y u v)]| ≤ √D`
      have hraw_err : |mass (rows Y u v) -
          ∫ x, mass (rows (asBlocks s (conjugateSample hJ₀D perm x Q₀)) u v) ∂μ| ≤ Real.sqrt (D : ℝ) := by
        have h2uv : ‖traceWord hJ₀D perm Q₀ (B2 u v) U₀ -
            ∫ x, traceWord hJ₀D perm Q₀ (B2 u v) x ∂μ‖ < t := lt_of_not_ge (h2 (u, v))
        have hInt_m : Integrable (fun x =>
            mass (rows (asBlocks s (conjugateSample hJ₀D perm x Q₀)) u v)) μ := by
          have hcont : Continuous (fun x =>
              ∑ p : FibreOf s u, ∑ q : FibreOf s v,
                Complex.normSq (conjugateSample hJ₀D perm x Q₀ p.val q.val)) :=
            continuous_finset_sum _ fun p _ => continuous_finset_sum _ fun q _ =>
              Complex.continuous_normSq.comp ((conjugateSample_continuous hJ₀D perm Q₀).matrix_elem p.val q.val)
          have heq : (fun x => mass (rows (asBlocks s (conjugateSample hJ₀D perm x Q₀)) u v)) =
              fun x => ∑ p : FibreOf s u, ∑ q : FibreOf s v,
                Complex.normSq (conjugateSample hJ₀D perm x Q₀ p.val q.val) := by
            funext x; rw [← hsNorm_sq_eq_mass, hsNorm_sq_eq_sum]; rfl
          rw [heq]; exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        have hrew : traceWord hJ₀D perm Q₀ (B2 u v) U₀ -
            ∫ x, traceWord hJ₀D perm Q₀ (B2 u v) x ∂μ =
            (((D : ℝ)⁻¹ * (mass (rows Y u v) -
              ∫ x, mass (rows (asBlocks s (conjugateSample hJ₀D perm x Q₀)) u v) ∂μ) : ℝ) : ℂ) := by
          dsimp only [B2, μ, Y]
          simp_rw [traceWord_two_cellProj hJ₀ hJ hJ₀D perm hcal.1 u v]
          rw [integral_const_mul]
          have hcomm := Complex.ofRealCLM.integral_comp_comm hInt_m
          change (∫ x, (mass (rows (asBlocks (jointSlot D J₀ J hJ₀ hJ perm)
              (conjugateSample hJ₀D perm x Q₀)) u v) : ℂ) ∂coarseHaarMeasure D J₀) =
            ((∫ x, mass (rows (asBlocks s (conjugateSample hJ₀D perm x Q₀)) u v)
              ∂coarseHaarMeasure D J₀ : ℝ) : ℂ) at hcomm
          rw [hcomm]
          dsimp only [s]
          push_cast; ring
        rw [hrew, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hDpos)] at h2uv
        have hmul := mul_le_mul_of_nonneg_left h2uv.le hDpos.le
        rw [← mul_assoc, mul_inv_cancel₀ hDpos.ne', one_mul] at hmul
        refine hmul.trans_eq ?_
        dsimp only [t]
        have hspos : 0 < Real.sqrt (D : ℝ) := Real.sqrt_pos.mpr hDpos
        rw [mul_inv_eq_iff_eq_mul₀ hspos.ne', Real.mul_self_sqrt hDpos.le]
      -- Lower bound `prescribedMass u v ≥ (3 / 4) * nStar² / D`
      have hpm_ge : (3 / 4 : ℝ) * nStar ^ 2 / (D : ℝ) ≤ prescribedMass (FibreOf s) (D : ℝ) u v := by
        unfold prescribedMass
        apply div_le_div_of_nonneg_right _ hDpos.le
        have hnu := hocc u; have hnv := hocc v
        have hprod : nStar ^ 2 ≤ size (FibreOf s u) * size (FibreOf s v) := by nlinarith
        have h4 : (4 : ℝ) ≤ nStar ^ 2 := by nlinarith
        split_ifs <;> linarith
      -- Bound `|mass (centerBlocks Y) u v - prescribedMass u v| ≤ √D + D / nStar`
      have hcent_err : |mass (rows (centerBlocks Y) u v) - prescribedMass (FibreOf s) (D : ℝ) u v| ≤
          Real.sqrt (D : ℝ) + (D : ℝ) / nStar := by
        rw [mass_centerBlocks_eq hYH u v]
        rw [coarseHaar_block_mass_mean hJ₀ hJ hJ₀D hJD hn₀ perm hcal u v] at hraw_err
        unfold prescribedMass
        by_cases huv : v = u
        · subst huv
          simp only [↓reduceIte] at hraw_err ⊢
          have hnu : nStar ≤ size (FibreOf s v) := hocc v
          have hnu_pos : 0 < size (FibreOf s v) := lt_of_lt_of_le hnStar_pos hnu
          have htr_sq : Complex.normSq (rows Y v v).trace ≤ (D : ℝ) := by
            rw [Complex.normSq_eq_norm_sq]
            exact (pow_le_pow_left₀ (norm_nonneg _) (htr_bound v) 2).trans_eq (Real.sq_sqrt hDpos.le)
          have hcorr_le : Complex.normSq (rows Y v v).trace / size (FibreOf s v) ≤ (D : ℝ) / nStar :=
            (div_le_div_of_nonneg_right htr_sq hnu_pos.le).trans
              (div_le_div_of_nonneg_left hDpos.le hnStar_pos hnu)
          have hsmall : |(1 - size (FibreOf s v) / ((D / J₀ : ℕ) : ℝ)) / (D : ℝ)| ≤ 1 / (D : ℝ) := by
            have hn_le_n0 : size (FibreOf s v) ≤ ((D / J₀ : ℕ) : ℝ) := by
              have hcard_le : Fintype.card (FibreOf s v) ≤ D / J₀ := by
                have hinj : Function.Injective (fun p : FibreOf s v =>
                    ((coarseEquiv hJ₀D).symm (perm.symm p.val)).2) := fun a b h =>
                  coarseEquiv_symm_snd_inj_on_fibre hJ₀ hJ hJ₀D hJD perm v h
                simpa using Fintype.card_le_of_injective _ hinj
              change (Fintype.card (FibreOf s v) : ℝ) ≤ ((D / J₀ : ℕ) : ℝ)
              exact_mod_cast hcard_le
            have hn0_pos : (0 : ℝ) < (D / J₀ : ℕ) := by exact_mod_cast hn₀_pos
            have hfrac_le : size (FibreOf s v) / ((D / J₀ : ℕ) : ℝ) ≤ 1 :=
              (div_le_one hn0_pos).mpr hn_le_n0
            have hfrac_nn : 0 ≤ size (FibreOf s v) / ((D / J₀ : ℕ) : ℝ) := by positivity
            rw [abs_div, abs_of_pos hDpos, abs_of_nonneg (by linarith)]
            exact div_le_div_of_nonneg_right (by linarith) hDpos.le
          -- Notice `mass Y - normSq(Tr)/n_u - (n_u² - 1)/D = (mass Y - (n_u² - n_u/n₀)/D) + (1 - n_u/n₀)/D - normSq(Tr)/n_u`
          -- and `0 ≤ (1 - n_u/n₀)/D ≤ 1/D` and `0 ≤ normSq(Tr)/n_u ≤ D/nStar`, while `1/D ≤ D/nStar` (since `nStar ≤ D`!)
          have hnStar_le_D : nStar ≤ (D : ℝ) := by
            have hcard_le : Fintype.card (FibreOf s v) ≤ D := by
              simpa using Fintype.card_le_of_injective (fun p : FibreOf s v => p.val) Subtype.val_injective
            have hsz_le : size (FibreOf s v) ≤ (D : ℝ) := by
              change (Fintype.card (FibreOf s v) : ℝ) ≤ (D : ℝ)
              exact_mod_cast hcard_le
            exact hnu.trans hsz_le
          have h1D_le : 1 / (D : ℝ) ≤ (D : ℝ) / nStar := by
            rw [div_le_div_iff₀ hDpos hnStar_pos]
            have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
            nlinarith
          have hnn1 : 0 ≤ (1 - size (FibreOf s v) / ((D / J₀ : ℕ) : ℝ)) / (D : ℝ) := by
            have hcard_le : Fintype.card (FibreOf s v) ≤ D / J₀ := by
              have hinj : Function.Injective (fun p : FibreOf s v =>
                  ((coarseEquiv hJ₀D).symm (perm.symm p.val)).2) := fun a b h =>
                coarseEquiv_symm_snd_inj_on_fibre hJ₀ hJ hJ₀D hJD perm v h
              simpa using Fintype.card_le_of_injective _ hinj
            have hn0_pos : (0 : ℝ) < (D / J₀ : ℕ) := by exact_mod_cast hn₀_pos
            have hsz_le : size (FibreOf s v) ≤ ((D / J₀ : ℕ) : ℝ) := by
              change (Fintype.card (FibreOf s v) : ℝ) ≤ ((D / J₀ : ℕ) : ℝ)
              exact_mod_cast hcard_le
            have hfrac_le : size (FibreOf s v) / ((D / J₀ : ℕ) : ℝ) ≤ 1 :=
              (div_le_one hn0_pos).mpr hsz_le
            exact div_nonneg (by linarith) hDpos.le
          have hnn2 : 0 ≤ Complex.normSq (rows Y v v).trace / size (FibreOf s v) :=
            div_nonneg (Complex.normSq_nonneg _) hnu_pos.le
          have hdiff_bound : |(1 - size (FibreOf s v) / ((D / J₀ : ℕ) : ℝ)) / (D : ℝ) -
              Complex.normSq (rows Y v v).trace / size (FibreOf s v)| ≤ (D : ℝ) / nStar := by
            rw [abs_le]
            constructor
            · linarith
            · have hle1 : (1 - size (FibreOf s v) / ((D / J₀ : ℕ) : ℝ)) / (D : ℝ) ≤ 1 / (D : ℝ) := by
                rwa [abs_of_nonneg hnn1] at hsmall
              linarith
          have hident : mass (rows Y v v) - Complex.normSq (rows Y v v).trace / size (FibreOf s v) -
              (size (FibreOf s v) * size (FibreOf s v) - 1) / (D : ℝ) =
              (mass (rows Y v v) - (size (FibreOf s v) ^ 2 -
                size (FibreOf s v) / ((D / J₀ : ℕ) : ℝ)) / (D : ℝ)) +
              ((1 - size (FibreOf s v) / ((D / J₀ : ℕ) : ℝ)) / (D : ℝ) -
                Complex.normSq (rows Y v v).trace / size (FibreOf s v)) := by ring
          rw [hident]
          exact (abs_add_le _ _).trans (add_le_add hraw_err hdiff_bound)
        · simp only [huv, ↓reduceIte, sub_zero] at hraw_err ⊢
          linarith [show (0 : ℝ) ≤ (D : ℝ) / nStar by positivity]
      calc |mass (rows (centerBlocks Y) u v) - prescribedMass (FibreOf s) (D : ℝ) u v| /
            prescribedMass (FibreOf s) (D : ℝ) u v
          ≤ (Real.sqrt (D : ℝ) + (D : ℝ) / nStar) / ((3 / 4 : ℝ) * nStar ^ 2 / (D : ℝ)) :=
            div_le_div₀ (by positivity) hcent_err (by positivity) hpm_ge
        _ = (4 / 3 : ℝ) * ((D : ℝ) ^ (3 / 2 : ℝ) + (D : ℝ) ^ 2 / nStar) / nStar ^ 2 := by
            have hD32 : (D : ℝ) * Real.sqrt (D : ℝ) = (D : ℝ) ^ (3 / 2 : ℝ) := by
              rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hDpos.le (by norm_num)]
              norm_num
            rw [div_div_eq_mul_div, mul_comm _ (D : ℝ), mul_add, hD32]
            field_simp [hDpos.ne', hnStar_pos.ne']
        _ ≤ εH := hε2
  -- Union bound using `traceWord_concentration` at `k = 1` and `k = 2`!
  have hE1 (u : Fin J₀ × Fin J) : μ.real (E1 u) ≤
      4 * Real.exp (-((D / J₀ : ℕ) : ℝ) / (384 * M ^ 4)) := by
    have h := traceWord_concentration published hD hJ₀ hn₀_pos hJ₀D perm hMpos hQ (by norm_num)
      (B1 u) (fun _ => cellProj_opNorm_le hJ₀ hJ perm u) ht
    refine h.trans ?_
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
    have hDt2 : (D : ℝ) * ((D / J₀ : ℕ) : ℝ) * t ^ 2 = ((D / J₀ : ℕ) : ℝ) := by
      dsimp only [t]; rw [inv_pow, Real.sq_sqrt hDpos.le]; field_simp [hDpos.ne']
    rw [hDt2, neg_div, neg_div]
    apply neg_le_neg
    apply div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
    have hM2 : M ^ 2 ≤ M ^ 4 := by
      have : M ^ 2 * 1 ≤ M ^ 2 * M ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
      linarith [show M ^ 2 * M ^ 2 = M ^ 4 by ring]
    norm_num; nlinarith [hM2, sq_nonneg M]
  have hE2 (uv : (Fin J₀ × Fin J) × (Fin J₀ × Fin J)) : μ.real (E2 uv) ≤
      4 * Real.exp (-((D / J₀ : ℕ) : ℝ) / (384 * M ^ 4)) := by
    have h := traceWord_concentration published hD hJ₀ hn₀_pos hJ₀D perm hMpos hQ (by norm_num)
      (B2 uv.1 uv.2) (fun r => by dsimp [B2]; split_ifs <;> exact cellProj_opNorm_le hJ₀ hJ perm _) ht
    refine h.trans_eq ?_
    congr 2
    have hDt2 : (D : ℝ) * ((D / J₀ : ℕ) : ℝ) * t ^ 2 = ((D / J₀ : ℕ) : ℝ) := by
      dsimp only [t]; rw [inv_pow, Real.sq_sqrt hDpos.le]; field_simp [hDpos.ne']
    rw [hDt2]; ring
  calc μ.real {U₀ | ¬ haarAdmitted hJ₀ hJ hJ₀D εH perm U₀ Q₀}
      ≤ μ.real ((⋃ u : Fin J₀ × Fin J, E1 u) ∪ (⋃ uv, E2 uv)) :=
        measureReal_mono hsub (measure_ne_top μ _)
    _ ≤ μ.real (⋃ u : Fin J₀ × Fin J, E1 u) + μ.real (⋃ uv, E2 uv) := measureReal_union_le _ _
    _ ≤ (∑ u : Fin J₀ × Fin J, μ.real (E1 u)) +
        (∑ uv : (Fin J₀ × Fin J) × (Fin J₀ × Fin J), μ.real (E2 uv)) := by
        refine add_le_add ?_ ?_
        · simpa using measureReal_biUnion_finset_le (s := (Finset.univ : Finset (Fin J₀ × Fin J))) E1
        · simpa using measureReal_biUnion_finset_le
            (s := (Finset.univ : Finset ((Fin J₀ × Fin J) × (Fin J₀ × Fin J)))) E2
    _ ≤ (∑ _u : Fin J₀ × Fin J, 4 * Real.exp (-((D / J₀ : ℕ) : ℝ) / (384 * M ^ 4))) +
        (∑ _uv : (Fin J₀ × Fin J) × (Fin J₀ × Fin J),
          4 * Real.exp (-((D / J₀ : ℕ) : ℝ) / (384 * M ^ 4))) :=
        add_le_add (Finset.sum_le_sum fun u _ => hE1 u) (Finset.sum_le_sum fun uv _ => hE2 uv)
    _ = (4 * (Fintype.card (Fin J₀ × Fin J) : ℝ) +
        4 * (Fintype.card (Fin J₀ × Fin J) : ℝ) ^ 2) *
        Real.exp (-((D / J₀ : ℕ) : ℝ) / (384 * M ^ 4)) := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod,
          Nat.cast_mul]; ring

/-- Superpolynomial conditional Haar failure decay on every `occAdmitted` permutation at
literal tolerance `factoryHaarTol d i = D_i^{-1/4}` and slow schedule `θ_i ≥ (log log(D_i + e^{e²}))⁻¹`. -/
theorem haarAdmitted_compl_superpoly (published : MeckesMeckesCor17) {lam c M : ℝ}
    (hl : 0 < lam) (hc : 0 < c) (hM : 1 ≤ M)
    (b τ : ℕ → ℝ) (d k : ℕ → ℕ)
    (Q₀ : ∀ i, CMatrix (Fin (2 ^ d i)) (Fin (2 ^ d i)))
    (hd : Tendsto (fun i => (2 ^ d i : ℕ)) atTop atTop)
    (hk : ∀ᶠ i in atTop, (1 : ℝ) ≤ (2 ^ k i : ℕ) ∧ ((2 ^ k i : ℕ) : ℝ) ≤ Real.log (2 ^ d i))
    (hJ₀D : ∀ᶠ i in atTop, 2 ^ k i ∣ 2 ^ d i)
    (hJD : ∀ᶠ i in atTop, slotsAt c (2 ^ d i) (2 ^ k i) ∣ 2 ^ d i)
    (hb0 : ∀ᶠ i in atTop, 0 < b i)
    (hb1 : ∀ᶠ i in atTop, b i ≤ 1)
    (hτ0 : ∀ᶠ i in atTop, 0 < τ i)
    (hθ_hi : ∀ᶠ i in atTop, τ i * b i ≤ 1)
    (hθ_lo : ∀ᶠ i in atTop,
      (Real.log (Real.log ((2 ^ d i : ℕ) + Real.exp (Real.exp 2))))⁻¹ ≤ τ i * b i)
    (hQ_norm : ∀ᶠ i in atTop, ‖Q₀ i‖ ≤ M)
    (hQ_cal : ∀ᶠ i in atTop, ∃ h : 2 ^ k i ∣ 2 ^ d i, CoarseBlockCalibrated h (Q₀ i))
    (r : ℕ) :
    ∀ ε > 0, ∀ᶠ i in atTop,
      ∀ (hdiv : 2 ^ k i ∣ 2 ^ d i) (perm : Equiv.Perm (Fin (2 ^ d i))),
        occAdmitted (Nat.pow_pos (by norm_num) : 0 < 2 ^ k i)
          (slotsAt_pos (c := c) (D := 2 ^ d i) (J₀ := 2 ^ k i) (Nat.pow_pos (by norm_num)))
          (factoryOccTol d i) (factoryMeanCount lam b τ d k i) perm →
        ((2 ^ d i : ℕ) : ℝ) ^ r *
          (coarseHaarMeasure (2 ^ d i) (2 ^ k i)).real
            {U₀ | ¬ haarAdmitted (Nat.pow_pos (by norm_num) : 0 < 2 ^ k i)
              (slotsAt_pos (c := c) (D := 2 ^ d i) (J₀ := 2 ^ k i) (Nat.pow_pos (by norm_num)))
              hdiv (factoryHaarTol d i) perm U₀ (Q₀ i)} < ε := by
  intro ε hε
  have hD_real : Tendsto (fun i => ((2 ^ d i : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hd
  have hlogD : Tendsto (fun i => Real.log ((2 ^ d i : ℕ) : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp hD_real
  have hK_sub := cell_count_subpower hc (by norm_num : (0 : ℝ) < 1 / 64) hd hk
  have hocc_half : ∀ᶠ i in atTop, factoryOccTol d i ≤ 1 / 2 := by
    have hpow : Tendsto (fun i => ((2 ^ d i : ℕ) : ℝ) ^ (1 / 8 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp hD_real
    have hinv := hpow.inv_tendsto_atTop.congr (fun i => (Real.rpow_neg (Nat.cast_nonneg _) (1 / 8 : ℝ)).symm)
    exact hinv.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  let c₀ : ℝ := 1 - Real.exp (-mehlerLowerConst lam)
  have hc₀ : 0 < c₀ := by
    dsimp [c₀]; linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mehlerLowerConst_pos hl))]
  -- Show `(D / J₀) / (384 M⁴) ≥ D^{1/2}` eventually and `n_* = D^{61/64}` eventually!
  have hlog_sub : ∀ᶠ i in atTop, Real.log ((2 ^ d i : ℕ) : ℝ) ≤ ((2 ^ d i : ℕ) : ℝ) ^ (1 / 4 : ℝ) := by
    have h := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).tendsto_div_nhds_zero.comp hD_real
    filter_upwards [h.eventually (Iio_mem_nhds one_pos), hD_real.eventually (eventually_gt_atTop 1)] with i hi hD1
    simp only [Function.comp_apply] at hi
    exact ((div_lt_one (by positivity)).mp hi).le
  have hloglog_sub : ∀ᶠ i in atTop,
      Real.log (Real.log ((2 ^ d i : ℕ) + Real.exp (Real.exp 2))) ≤ ((2 ^ d i : ℕ) : ℝ) ^ (1 / 64 : ℝ) := by
    have hD_add : Tendsto (fun i => ((2 ^ d i : ℕ) : ℝ) + Real.exp (Real.exp 2)) atTop atTop :=
      hD_real.atTop_add tendsto_const_nhds
    have hll := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 64)).tendsto_div_nhds_zero.comp
      (Real.tendsto_log_atTop.comp hD_add)
    have hlog_add : ∀ᶠ i in atTop,
        Real.log ((2 ^ d i : ℕ) + Real.exp (Real.exp 2)) ≤ ((2 ^ d i : ℕ) : ℝ) := by
      filter_upwards [hD_real.eventually (eventually_ge_atTop (Real.exp (Real.exp 2) + 2))] with i hD_big
      have h4 : Real.log ((((2 ^ d i : ℕ) : ℝ) + Real.exp (Real.exp 2)) / 2) ≤
          (((2 ^ d i : ℕ) : ℝ) + Real.exp (Real.exp 2)) / 2 - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      rw [Real.log_div (by positivity) (by norm_num)] at h4
      have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    filter_upwards [hll.eventually (Iio_mem_nhds one_pos), hlog_add,
      hD_real.eventually (eventually_gt_atTop 1)] with i hi hle hD1
    simp only [Function.comp_apply] at hi
    have hlog_pos : 0 < Real.log ((2 ^ d i : ℕ) + Real.exp (Real.exp 2)) :=
      Real.log_pos (by linarith [Real.exp_pos (Real.exp 2)])
    have h1 := ((div_lt_one (by positivity)).mp hi).le
    exact h1.trans (Real.rpow_le_rpow hlog_pos.le hle (by norm_num))
  -- Eventually `D^{1/64} ≥ 4 / c₀`, `D^{1/4} ≥ 384 M⁴`, `D^{5/32} ≥ 8 / 3`, and `8 D^{r+1/8} exp(-D^{1/2}) < ε`
  have hD_big1 : ∀ᶠ i in atTop, (4 / c₀) ≤ ((2 ^ d i : ℕ) : ℝ) ^ (1 / 64 : ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 64)).comp hD_real).eventually (eventually_ge_atTop _)
  have hD_big2 : ∀ᶠ i in atTop, (384 * M ^ 4) ≤ ((2 ^ d i : ℕ) : ℝ) ^ (1 / 4 : ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp hD_real).eventually (eventually_ge_atTop _)
  have hD_big3 : ∀ᶠ i in atTop, (16 : ℝ) ≤ ((2 ^ d i : ℕ) : ℝ) ^ (5 / 32 : ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 5 / 32)).comp hD_real).eventually (eventually_ge_atTop 16)
  have hexp_small : ∀ᶠ i in atTop,
      ((2 ^ d i : ℕ) : ℝ) ^ r *
        (8 * ((2 ^ d i : ℕ) : ℝ) ^ (1 / 8 : ℝ) * Real.exp (-((2 ^ d i : ℕ) : ℝ) ^ (1 / 2 : ℝ))) < ε := by
    have hsqrt : Tendsto (fun i => ((2 ^ d i : ℕ) : ℝ) ^ (1 / 2 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hD_real
    have hdec := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (2 * r + 1)).comp hsqrt
    have hdec8 := (hdec.const_mul 8)
    rw [mul_zero] at hdec8
    filter_upwards [hdec8.eventually (Iio_mem_nhds hε), hD_real.eventually (eventually_ge_atTop 1)] with i hi hD1
    simp only [Function.comp_apply] at hi
    have hDpos : (0 : ℝ) < (2 ^ d i : ℕ) := by positivity
    have hpow_le : ((2 ^ d i : ℕ) : ℝ) ^ r * ((2 ^ d i : ℕ) : ℝ) ^ (1 / 8 : ℝ) ≤
        (((2 ^ d i : ℕ) : ℝ) ^ (1 / 2 : ℝ)) ^ (2 * r + 1) := by
      rw [← Real.rpow_natCast ((2 ^ d i : ℕ) : ℝ) r, ← Real.rpow_add hDpos,
        ← Real.rpow_natCast _ (2 * r + 1), ← Real.rpow_mul hDpos.le]
      apply Real.rpow_le_rpow_of_exponent_le hD1
      push_cast; linarith
    have hle : ((2 ^ d i : ℕ) : ℝ) ^ r *
        (8 * ((2 ^ d i : ℕ) : ℝ) ^ (1 / 8 : ℝ) * Real.exp (-((2 ^ d i : ℕ) : ℝ) ^ (1 / 2 : ℝ))) ≤
        8 * ((((2 ^ d i : ℕ) : ℝ) ^ (1 / 2 : ℝ)) ^ (2 * r + 1) *
          Real.exp (-((2 ^ d i : ℕ) : ℝ) ^ (1 / 2 : ℝ))) := by
      have : ((2 ^ d i : ℕ) : ℝ) ^ r * (8 * ((2 ^ d i : ℕ) : ℝ) ^ (1 / 8 : ℝ) *
          Real.exp (-((2 ^ d i : ℕ) : ℝ) ^ (1 / 2 : ℝ))) =
          8 * ((((2 ^ d i : ℕ) : ℝ) ^ r * ((2 ^ d i : ℕ) : ℝ) ^ (1 / 8 : ℝ)) *
            Real.exp (-((2 ^ d i : ℕ) : ℝ) ^ (1 / 2 : ℝ))) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow_le (Real.exp_pos _).le) (by norm_num)
    exact hle.trans_lt hi
  filter_upwards [hk, hJ₀D, hJD, hb0, hb1, hτ0, hθ_hi, hθ_lo, hQ_norm, hQ_cal,
    hK_sub, hocc_half, hlog_sub, hloglog_sub, hD_big1, hD_big2, hD_big3, hexp_small,
    hD_real.eventually (eventually_ge_atTop 16)] with
    i hki hJ₀Di hJDi hb0i hb1i hτ0i hθhi hθlo hQni hQci hKi hoh hls hlls hDb1 hDb2 hDb3 hexps hD16
  intro hdiv perm hocc_adm
  obtain ⟨_, hcal⟩ := hQci
  let D : ℝ := (2 ^ d i : ℕ)
  let K : ℝ := (Fintype.card (Fin (2 ^ k i) × Fin (slotsAt c (2 ^ d i) (2 ^ k i))) : ℝ)
  have hDpos : 0 < D := by positivity
  have hD_nat : 0 < 2 ^ d i := Nat.pow_pos (by norm_num)
  have hJ₀_pos : 0 < 2 ^ k i := Nat.pow_pos (by norm_num)
  have hJ_pos : 0 < slotsAt c (2 ^ d i) (2 ^ k i) := slotsAt_pos hJ₀_pos
  have hK_ge_one : 1 ≤ K := by
    dsimp [K]; rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    have : 1 ≤ 2 ^ k i * slotsAt c (2 ^ d i) (2 ^ k i) := Nat.mul_pos hJ₀_pos hJ_pos
    exact_mod_cast this
  -- Lower bound `n₀ = D / J₀ ≥ D^{3/4}`
  have hn0_real : ((2 ^ d i / 2 ^ k i : ℕ) : ℝ) = D / ((2 ^ k i : ℕ) : ℝ) := by
    rw [Nat.cast_div hdiv (by positivity)]
  have hn0_ge : D ^ (3 / 4 : ℝ) ≤ ((2 ^ d i / 2 ^ k i : ℕ) : ℝ) := by
    rw [hn0_real]
    have hD_cast : D = (2 : ℝ) ^ d i := by dsimp [D]; push_cast; rfl
    have hki2 : ((2 ^ k i : ℕ) : ℝ) ≤ Real.log D := by rw [hD_cast]; exact hki.2
    have hJ0_le : ((2 ^ k i : ℕ) : ℝ) ≤ D ^ (1 / 4 : ℝ) := hki2.trans hls
    have hJ0_pos_r : (0 : ℝ) < (2 ^ k i : ℕ) := by positivity
    calc D ^ (3 / 4 : ℝ) = D / D ^ (1 / 4 : ℝ) := by
          rw [eq_div_iff (by positivity), ← Real.rpow_add hDpos]; norm_num
      _ ≤ D / ((2 ^ k i : ℕ) : ℝ) := div_le_div_of_nonneg_left hDpos.le hJ0_pos_r hJ0_le
  have hn0_ge2 : 2 ≤ 2 ^ d i / 2 ^ k i := by
    have h2 : (2 : ℝ) ≤ D ^ (3 / 4 : ℝ) := by
      have : (2 : ℝ) ≤ D ^ (5 / 32 : ℝ) := by linarith
      calc (2 : ℝ) ≤ D ^ (5 / 32 : ℝ) := this
        _ ≤ D ^ (3 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    exact_mod_cast (h2.trans hn0_ge)
  -- Lower bound `n_u ≥ nStar := D^{61/64}` on `occAdmitted`!
  let nStar : ℝ := D ^ (61 / 64 : ℝ)
  have hnStar_ge2 : 2 ≤ nStar := by
    dsimp [nStar]
    have : (2 : ℝ) ≤ D ^ (5 / 32 : ℝ) := by linarith
    exact this.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
  have hocc_lower : ∀ u, nStar ≤ size (FibreOf (jointSlot (2 ^ d i) (2 ^ k i)
      (slotsAt c (2 ^ d i) (2 ^ k i)) hJ₀_pos hJ_pos perm) u) := by
    intro u
    rcases u with ⟨α, a⟩
    have hhalf := physical_card_fibreOf_ge_half hl b τ d k i hb0i hb1i hτ0i hθhi hdiv hJDi hoh hocc_adm α a
    have hll_pos : 0 < Real.log (Real.log (D + Real.exp (Real.exp 2))) := by
      have h1 : Real.exp 2 < D + Real.exp (Real.exp 2) := by
        have := Real.add_one_le_exp (Real.exp 2)
        have := Real.exp_pos 2
        linarith
      have h2 : (2 : ℝ) < Real.log (D + Real.exp (Real.exp 2)) := by
        nth_rw 1 [← Real.log_exp 2]
        exact Real.log_lt_log (Real.exp_pos 2) h1
      exact Real.log_pos (by linarith)
    have hθ_ge : (D ^ (1 / 64 : ℝ))⁻¹ ≤ τ i * b i :=
      (inv_anti₀ hll_pos hlls).trans hθlo
    have hmul_c0 : c₀ * (D ^ (1 / 64 : ℝ))⁻¹ * D / K ≥ 2 * nStar := by
      have hK_le : K ≤ D ^ (1 / 64 : ℝ) := hKi
      have hK_pos : 0 < K := by positivity
      have h4 : 2 * D ^ (61 / 64 : ℝ) ≤ (c₀ / 2) * D ^ (62 / 64 : ℝ) := by
        have h1 : 4 ≤ c₀ * D ^ (1 / 64 : ℝ) := by
          have := (div_le_iff₀ hc₀).mp hDb1
          dsimp [D]; linarith
        have h2 : D ^ (62 / 64 : ℝ) = D ^ (61 / 64 : ℝ) * D ^ (1 / 64 : ℝ) := by
          rw [← Real.rpow_add hDpos]; norm_num
        rw [h2]; nlinarith [Real.rpow_nonneg hDpos.le (61 / 64 : ℝ)]
      have h5 : (c₀ / 2) * D ^ (62 / 64 : ℝ) ≤ c₀ * (D ^ (1 / 64 : ℝ))⁻¹ * D / K := by
        have hD62 : D ^ (62 / 64 : ℝ) = (D ^ (1 / 64 : ℝ))⁻¹ * D / D ^ (1 / 64 : ℝ) := by
          rw [eq_div_iff (by positivity), ← Real.rpow_add hDpos]
          norm_num
          rw [eq_comm, inv_mul_eq_iff_eq_mul₀ (by positivity), ← Real.rpow_add hDpos]
          norm_num
        rw [hD62]
        calc (c₀ / 2) * ((D ^ (1 / 64 : ℝ))⁻¹ * D / D ^ (1 / 64 : ℝ))
            ≤ c₀ * ((D ^ (1 / 64 : ℝ))⁻¹ * D / D ^ (1 / 64 : ℝ)) :=
              mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ ≤ c₀ * ((D ^ (1 / 64 : ℝ))⁻¹ * D / K) :=
              mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity) hK_pos hK_le) hc₀.le
          _ = c₀ * (D ^ (1 / 64 : ℝ))⁻¹ * D / K := by ring
      dsimp only [nStar]; linarith
    have hK_eq : ((2 ^ k i : ℕ) : ℝ) * (slotsAt c (2 ^ d i) (2 ^ k i) : ℝ) = K := by
      dsimp [K]; rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.cast_mul]
    have hfloor_ge : 2 * nStar ≤ c₀ * D * (τ i * b i) / K := by
      have h1 : c₀ * (D ^ (1 / 64 : ℝ))⁻¹ * D / K ≤ c₀ * D * (τ i * b i) / K := by
        have hK_pos : 0 < K := by positivity
        apply div_le_div_of_nonneg_right _ hK_pos.le
        have := mul_le_mul_of_nonneg_left hθ_ge (mul_nonneg hc₀.le hDpos.le)
        linarith
      linarith
    rw [hK_eq] at hhalf
    have hcard_eq : size (FibreOf (jointSlot (2 ^ d i) (2 ^ k i)
        (slotsAt c (2 ^ d i) (2 ^ k i)) hJ₀_pos hJ_pos perm) (α, a)) =
        (Fintype.card (FibreOf (jointSlot (2 ^ d i) (2 ^ k i)
          (slotsAt c (2 ^ d i) (2 ^ k i)) hJ₀_pos hJ_pos perm) (α, a)) : ℝ) := rfl
    rw [hcard_eq]
    have hhalf' : c₀ * D * (τ i * b i) / K / 2 ≤
        (Fintype.card (FibreOf (jointSlot (2 ^ d i) (2 ^ k i)
          (slotsAt c (2 ^ d i) (2 ^ k i)) hJ₀_pos hJ_pos perm) (α, a)) : ℝ) := hhalf
    linarith
  -- Verify `hε1` and `hε2` for `εH = D^{-1/4}` and `nStar = D^{61/64}`!
  have hε1 : Real.sqrt D / nStar ≤ factoryHaarTol d i := by
    unfold factoryHaarTol
    dsimp only [D, nStar]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hDpos]
    apply Real.rpow_le_rpow_of_exponent_le (by linarith)
    norm_num
  have hε2 : (4 / 3 : ℝ) * (D ^ (3 / 2 : ℝ) + D ^ 2 / nStar) / nStar ^ 2 ≤ factoryHaarTol d i := by
    unfold factoryHaarTol
    dsimp only [nStar]
    have hD2n : D ^ 2 / D ^ (61 / 64 : ℝ) = D ^ (67 / 64 : ℝ) := by
      rw [← Real.rpow_natCast D 2, ← Real.rpow_sub hDpos]; norm_num
    have h67_le : D ^ (67 / 64 : ℝ) ≤ D ^ (3 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have hnsq : (D ^ (61 / 64 : ℝ)) ^ 2 = D ^ (61 / 32 : ℝ) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hDpos.le]; norm_num
    rw [hD2n, hnsq]
    calc (4 / 3 : ℝ) * (D ^ (3 / 2 : ℝ) + D ^ (67 / 64 : ℝ)) / D ^ (61 / 32 : ℝ)
        ≤ (4 / 3 : ℝ) * (D ^ (3 / 2 : ℝ) + D ^ (3 / 2 : ℝ)) / D ^ (61 / 32 : ℝ) := by gcongr
      _ = (8 / 3 : ℝ) * (D ^ (3 / 2 : ℝ) / D ^ (61 / 32 : ℝ)) := by ring
      _ = (8 / 3 : ℝ) * D ^ (-(13 / 32 : ℝ)) := by rw [← Real.rpow_sub hDpos]; norm_num
      _ = ((8 / 3 : ℝ) / D ^ (5 / 32 : ℝ)) * D ^ (-(1 / 4 : ℝ)) := by
          have h532 : D ^ (-(13 / 32 : ℝ)) = D ^ (-(1 / 4 : ℝ)) / D ^ (5 / 32 : ℝ) := by
            rw [← Real.rpow_sub hDpos]; norm_num
          rw [h532]; ring
      _ ≤ 1 * D ^ (-(1 / 4 : ℝ)) := by
          apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hDpos.le _)
          rw [div_le_one (by positivity)]; linarith [hDb3]
      _ = D ^ (-(1 / 4 : ℝ)) := one_mul _
  -- Apply `haarAdmitted_compl_prob_le` and finish with `hexps`
  have hprob := haarAdmitted_compl_prob_le published hD_nat hJ₀_pos hJ_pos hdiv hJDi hn0_ge2 perm hM hQni
    hcal hnStar_ge2 hocc_lower hε1 hε2
  have hexp_le : Real.exp (-((2 ^ d i / 2 ^ k i : ℕ) : ℝ) / (384 * M ^ 4)) ≤
      Real.exp (-D ^ (1 / 2 : ℝ)) := by
    apply Real.exp_le_exp.mpr
    rw [neg_div]
    apply neg_le_neg
    rw [le_div_iff₀ (by positivity)]
    have hmul := mul_le_mul_of_nonneg_left hDb2 (Real.rpow_nonneg hDpos.le (1 / 2 : ℝ))
    have hadd : D ^ (1 / 2 : ℝ) * D ^ (1 / 4 : ℝ) = D ^ (3 / 4 : ℝ) := by
      rw [← Real.rpow_add hDpos]; norm_num
    rw [hadd] at hmul
    exact hmul.trans hn0_ge
  have hpref : 4 * K + 4 * K ^ 2 ≤ 8 * D ^ (1 / 8 : ℝ) := by
    have hK2 : K ^ 2 ≤ D ^ (1 / 8 : ℝ) := by
      calc K ^ 2 ≤ (D ^ (1 / 64 : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) hKi 2
        _ = D ^ (1 / 32 : ℝ) := by rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hDpos.le]; norm_num
        _ ≤ D ^ (1 / 8 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have hK1 : K ≤ K ^ 2 := by nlinarith
    linarith
  have hle : D ^ r * (coarseHaarMeasure (2 ^ d i) (2 ^ k i)).real
      {U₀ | ¬ haarAdmitted hJ₀_pos hJ_pos hdiv (factoryHaarTol d i) perm U₀ (Q₀ i)} ≤
      D ^ r * (8 * D ^ (1 / 8 : ℝ) * Real.exp (-D ^ (1 / 2 : ℝ))) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact hprob.trans (mul_le_mul hpref hexp_le (Real.exp_pos _).le (by positivity))
  exact hle.trans_lt hexps

end SixBirdsBH.Replica.Gravitational.WallFactory
