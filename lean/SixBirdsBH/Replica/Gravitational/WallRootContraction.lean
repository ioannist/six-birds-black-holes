import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Generic Two-Point Contraction and Augmented `ℓ²`-Product Helpers

Supplies the reusable Banach-space tools for solving the exact simultaneous mean and
covariance root equations without differentiating the joint integral a second time:
- `banach_closed_ball_two_point_root`: existence, uniqueness, and `‖v‖ ≤ 2 ‖A⁻¹ R(0)‖`
  for a residual `R : E → E` with bounded-inverse preconditioner `A : E ≃L[ℝ] E` on
  `Metric.closedBall 0 r`.
- `norm_sub_sub_fderiv_le_of_hess`: fiberwise two-point mean-value linearization bound
  from a second-derivative bound on `Metric.closedBall x₀ r`.
- `blockDiagEquiv`: coordinatewise continuous linear equivalence on `WithLp 2 (Fin n → E)`
  preserving operator norm bounds.
- `norm_sum_smul_le_l2`, `norm_toLp_smul_eq`, `norm_blockOp_le_hs`: elementary finite-sum
  Cauchy–Schwarz inequalities for the augmented whitening operator `S_X v = ∑ Z_a v_a`.
-/

noncomputable section

namespace SixBirdsBH.Replica.Gravitational.WallRoot

open Metric Filter Set Real
open scoped BigOperators NNReal

/-- Generic closed-ball two-point contraction theorem with bounded-inverse preconditioner `A`. -/
theorem banach_closed_ball_two_point_root
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (R : E → E) (A : E ≃L[ℝ] E) {B ε r : ℝ}
    (hB : 0 ≤ B) (hε : 0 ≤ ε) (hr : 0 ≤ r)
    (hinv : ‖A.symm.toContinuousLinearMap‖ ≤ B)
    (hlip : ∀ v ∈ closedBall (0 : E) r, ∀ w ∈ closedBall (0 : E) r,
      ‖R v - R w - A (v - w)‖ ≤ ε * ‖v - w‖)
    (hcon : B * ε ≤ 1 / 2)
    (hr0 : ‖A.symm (R 0)‖ ≤ r / 2) :
    ∃ v ∈ closedBall (0 : E) r,
      R v = 0 ∧ ‖v‖ ≤ 2 * ‖A.symm (R 0)‖ ∧
      ∀ w ∈ closedBall (0 : E) r, R w = 0 → w = v := by
  let K : E → E := fun v => v - A.symm (R v)
  have hK_diff : ∀ v w : E, K v - K w = -A.symm (R v - R w - A (v - w)) := fun v w => by
    simp only [K, map_sub, ContinuousLinearEquiv.symm_apply_apply]
    abel
  let q : ℝ≥0 := ⟨1 / 2, by norm_num⟩
  have hK_lip : ∀ v ∈ closedBall (0 : E) r, ∀ w ∈ closedBall (0 : E) r,
      edist (K v) (K w) ≤ (q : ENNReal) * edist v w := fun v hv w hw => by
    rw [edist_dist, edist_dist, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by norm_num)]
    apply ENNReal.ofReal_le_ofReal
    rw [dist_eq_norm, dist_eq_norm, hK_diff, norm_neg]
    calc ‖A.symm (R v - R w - A (v - w))‖
        ≤ ‖A.symm.toContinuousLinearMap‖ * ‖R v - R w - A (v - w)‖ :=
          A.symm.toContinuousLinearMap.le_opNorm _
      _ ≤ B * (ε * ‖v - w‖) := mul_le_mul hinv (hlip v hv w hw) (norm_nonneg _) hB
      _ = (B * ε) * ‖v - w‖ := by ring
      _ ≤ (1 / 2) * ‖v - w‖ := mul_le_mul_of_nonneg_right hcon (norm_nonneg _)
  have hself : MapsTo K (closedBall (0 : E) r) (closedBall (0 : E) r) := fun v hv => by
    rw [mem_closedBall_zero_iff] at hv ⊢
    have h0 : (0 : E) ∈ closedBall (0 : E) r := mem_closedBall_self hr
    have hd : ‖K v - K 0‖ ≤ (1 / 2) * ‖v‖ := by
      have := hK_lip v (mem_closedBall_zero_iff.mpr hv) 0 h0
      rw [edist_dist, edist_dist, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by norm_num),
        ENNReal.ofReal_le_ofReal_iff (by positivity)] at this
      simpa [q, dist_eq_norm] using this
    have hK0 : ‖K 0‖ = ‖A.symm (R 0)‖ := by simp [K]
    calc ‖K v‖ = ‖(K v - K 0) + K 0‖ := by abel_nf
      _ ≤ ‖K v - K 0‖ + ‖K 0‖ := norm_add_le _ _
      _ ≤ (1 / 2) * r + r / 2 := by rw [hK0]; linarith
      _ = r := by ring
  let s : Set E := closedBall (0 : E) r
  let g : s → s := fun x => ⟨K x.1, hself x.2⟩
  have hgcw : ContractingWith (⟨1 / 2, by norm_num⟩ : ℝ≥0) g :=
    ⟨by exact_mod_cast (by norm_num : (1 / 2 : ℝ) < 1), fun v w => hK_lip v.1 v.2 w.1 w.2⟩
  haveI : CompleteSpace s := isClosed_closedBall.completeSpace_coe
  haveI : Nonempty s := ⟨⟨0, mem_closedBall_self hr⟩⟩
  let vStar : s := hgcw.fixedPoint g
  have hv_fix : K vStar.1 = vStar.1 := congrArg Subtype.val (hgcw.fixedPoint_isFixedPt)
  have hR_iff : ∀ u : E, K u = u ↔ R u = 0 := fun u => by
    constructor
    · intro h
      have : A.symm (R u) = 0 := sub_eq_self.mp h
      exact A.symm.injective (this.trans (map_zero _).symm)
    · intro h; simp [K, h]
  have hvR : R vStar.1 = 0 := (hR_iff vStar.1).mp hv_fix
  have hv_norm : ‖vStar.1‖ ≤ 2 * ‖A.symm (R 0)‖ := by
    have hd : ‖K vStar.1 - K 0‖ ≤ (1 / 2) * ‖vStar.1‖ := by
      have := hK_lip vStar.1 vStar.2 0 (mem_closedBall_self hr)
      rw [edist_dist, edist_dist, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by norm_num),
        ENNReal.ofReal_le_ofReal_iff (by positivity)] at this
      simpa [q, dist_eq_norm] using this
    have hK0 : ‖K 0‖ = ‖A.symm (R 0)‖ := by simp [K]
    have htri := norm_le_insert' (K vStar.1) (K 0)
    rw [hv_fix, hK0] at htri; rw [hv_fix] at hd
    linarith
  refine ⟨vStar.1, vStar.2, hvR, hv_norm, fun w hw hRw => ?_⟩
  have hw_fix : Function.IsFixedPt g ⟨w, hw⟩ := Subtype.ext ((hR_iff w).mpr hRw)
  exact congrArg Subtype.val (hgcw.fixedPoint_unique hw_fix)

/-- Mean-value Lipschitz bound on the first derivative and two-point linearization error on a
closed ball `closedBall x₀ r` from a uniform bound `‖g'' z‖ ≤ C`. -/
theorem fderiv_and_two_point_of_hess_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : E → E) (g' : E → (E →L[ℝ] E)) (g'' : E → (E →L[ℝ] E →L[ℝ] E))
    {x₀ : E} {r C : ℝ} (hC : 0 ≤ C)
    (h1 : ∀ z ∈ closedBall x₀ r, HasFDerivAt g (g' z) z)
    (h2 : ∀ z ∈ closedBall x₀ r, HasFDerivAt g' (g'' z) z)
    (hbd : ∀ z ∈ closedBall x₀ r, ‖g'' z‖ ≤ C) :
    (∀ z ∈ closedBall x₀ r, ‖g' z - g' x₀‖ ≤ C * ‖z - x₀‖) ∧
    (∀ v ∈ closedBall x₀ r, ∀ w ∈ closedBall x₀ r,
      ‖g v - g w - g' x₀ (v - w)‖ ≤ (C * r) * ‖v - w‖) := by
  have hconv : Convex ℝ (closedBall x₀ r) := convex_closedBall x₀ r
  have hdiff : ∀ z ∈ closedBall x₀ r, ‖g' z - g' x₀‖ ≤ C * ‖z - x₀‖ := fun z hz => by
    have hr : 0 ≤ r := le_trans dist_nonneg (mem_closedBall.mp hz)
    have hmv := hconv.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun u hu => (h2 u hu).hasFDerivWithinAt) hbd (mem_closedBall_self hr) hz
    exact hmv
  refine ⟨hdiff, fun v hv w hw => ?_⟩
  let φ : E → E := fun z => g z - g' x₀ z
  have hφ : ∀ z ∈ closedBall x₀ r, HasFDerivWithinAt φ (g' z - g' x₀) (closedBall x₀ r) z :=
    fun z hz => ((h1 z hz).sub (g' x₀).hasFDerivAt).hasFDerivWithinAt
  have hφ_bd : ∀ z ∈ closedBall x₀ r, ‖g' z - g' x₀‖ ≤ C * r := fun z hz =>
    (hdiff z hz).trans (mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using mem_closedBall.mp hz) hC)
  have hmv := hconv.norm_image_sub_le_of_norm_hasFDerivWithin_le hφ hφ_bd hw hv
  have heq : φ v - φ w = g v - g w - g' x₀ (v - w) := by
    simp only [φ, map_sub]; abel
  rwa [heq] at hmv

/-- Coordinatewise continuous linear equivalence `I_n ⊗ e` on `WithLp 2 (Fin n → E)`. -/
def blockDiagEquiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n : ℕ) (e : E ≃L[ℝ] E) :
    WithLp 2 (Fin n → E) ≃L[ℝ] WithLp 2 (Fin n → E) :=
  let fwd : WithLp 2 (Fin n → E) →L[ℝ] WithLp 2 (Fin n → E) :=
    LinearMap.mkContinuous
      { toFun := fun v => WithLp.toLp 2 (fun a => e (v.ofLp a))
        map_add' := fun u v => by ext a; simp
        map_smul' := fun c v => by ext a; simp }
      ‖e.toContinuousLinearMap‖ fun v => by
        rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
        have h : ∑ a : Fin n, ‖e (v.ofLp a)‖ ^ 2 ≤
            ‖e.toContinuousLinearMap‖ ^ 2 * ∑ a : Fin n, ‖v.ofLp a‖ ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun a _ => ?_
          rw [← mul_pow]
          exact pow_le_pow_left₀ (norm_nonneg _) (e.toContinuousLinearMap.le_opNorm _) 2
        calc Real.sqrt (∑ a, ‖e (v.ofLp a)‖ ^ 2)
            ≤ Real.sqrt (‖e.toContinuousLinearMap‖ ^ 2 * ∑ a, ‖v.ofLp a‖ ^ 2) := Real.sqrt_le_sqrt h
          _ = ‖e.toContinuousLinearMap‖ * Real.sqrt (∑ a, ‖v.ofLp a‖ ^ 2) := by
              rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  let bwd : WithLp 2 (Fin n → E) →L[ℝ] WithLp 2 (Fin n → E) :=
    LinearMap.mkContinuous
      { toFun := fun v => WithLp.toLp 2 (fun a => e.symm (v.ofLp a))
        map_add' := fun u v => by ext a; simp
        map_smul' := fun c v => by ext a; simp }
      ‖e.symm.toContinuousLinearMap‖ fun v => by
        rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
        have h : ∑ a : Fin n, ‖e.symm (v.ofLp a)‖ ^ 2 ≤
            ‖e.symm.toContinuousLinearMap‖ ^ 2 * ∑ a : Fin n, ‖v.ofLp a‖ ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun a _ => ?_
          rw [← mul_pow]
          exact pow_le_pow_left₀ (norm_nonneg _) (e.symm.toContinuousLinearMap.le_opNorm _) 2
        calc Real.sqrt (∑ a, ‖e.symm (v.ofLp a)‖ ^ 2)
            ≤ Real.sqrt (‖e.symm.toContinuousLinearMap‖ ^ 2 * ∑ a, ‖v.ofLp a‖ ^ 2) := Real.sqrt_le_sqrt h
          _ = ‖e.symm.toContinuousLinearMap‖ * Real.sqrt (∑ a, ‖v.ofLp a‖ ^ 2) := by
              rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  { toLinearEquiv :=
      { toLinearMap := fwd.toLinearMap
        invFun := bwd
        left_inv := fun v => by ext a; exact e.symm_apply_apply _
        right_inv := fun v => by ext a; exact e.apply_symm_apply _ }
    continuous_toFun := fwd.continuous
    continuous_invFun := bwd.continuous }

theorem blockDiagEquiv_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n : ℕ) (e : E ≃L[ℝ] E) (v : WithLp 2 (Fin n → E)) (a : Fin n) :
    (blockDiagEquiv n e v).ofLp a = e (v.ofLp a) := rfl

theorem blockDiagEquiv_symm_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n : ℕ) (e : E ≃L[ℝ] E) (v : WithLp 2 (Fin n → E)) (a : Fin n) :
    ((blockDiagEquiv n e).symm v).ofLp a = e.symm (v.ofLp a) := rfl

theorem blockDiagEquiv_symm_opNorm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n : ℕ) (e : E ≃L[ℝ] E) :
    ‖(blockDiagEquiv n e).symm.toContinuousLinearMap‖ ≤ ‖e.symm.toContinuousLinearMap‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
  rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
  have h : ∑ a : Fin n, ‖e.symm (v.ofLp a)‖ ^ 2 ≤
      ‖e.symm.toContinuousLinearMap‖ ^ 2 * ∑ a : Fin n, ‖v.ofLp a‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (e.symm.toContinuousLinearMap.le_opNorm _) 2
  calc Real.sqrt (∑ a, ‖e.symm (v.ofLp a)‖ ^ 2)
      ≤ Real.sqrt (‖e.symm.toContinuousLinearMap‖ ^ 2 * ∑ a, ‖v.ofLp a‖ ^ 2) := Real.sqrt_le_sqrt h
    _ = ‖e.symm.toContinuousLinearMap‖ * Real.sqrt (∑ a, ‖v.ofLp a‖ ^ 2) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

/-- Cauchy–Schwarz evaluation bound `‖∑ Z_a • v_a‖ ≤ ‖Z‖₂ ‖v‖`. -/
theorem norm_sum_smul_le_l2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} (Z : Fin n → ℝ) (v : WithLp 2 (Fin n → E)) :
    ‖∑ a : Fin n, Z a • v.ofLp a‖ ≤ Real.sqrt (∑ a : Fin n, (Z a) ^ 2) * ‖v‖ := by
  have h1 : ‖∑ a : Fin n, Z a • v.ofLp a‖ ≤ ∑ a : Fin n, |Z a| * ‖v.ofLp a‖ :=
    (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun a _ => by rw [norm_smul, Real.norm_eq_abs])
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun a : Fin n => |Z a|) (fun a => ‖v.ofLp a‖)
  simp_rw [sq_abs] at hcs
  have h2 : ∑ a : Fin n, |Z a| * ‖v.ofLp a‖ ≤
      Real.sqrt (∑ a, (Z a) ^ 2) * Real.sqrt (∑ a, ‖v.ofLp a‖ ^ 2) := by
    rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    exact Real.le_sqrt_of_sq_le hcs
  rw [PiLp.norm_eq_of_L2]
  exact h1.trans h2

/-- Adjoint-rank-one norm identity `‖(Z_a • u)_a‖₂ = ‖Z‖₂ ‖u‖`. -/
theorem norm_toLp_smul_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} (Z : Fin n → ℝ) (u : E) :
    ‖(WithLp.toLp 2 (fun a : Fin n => Z a • u) : WithLp 2 (Fin n → E))‖ =
      Real.sqrt (∑ a : Fin n, (Z a) ^ 2) * ‖u‖ := by
  rw [PiLp.norm_eq_of_L2]
  have h : ∑ a : Fin n, ‖Z a • u‖ ^ 2 = (∑ a : Fin n, (Z a) ^ 2) * ‖u‖ ^ 2 := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [h, Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

/-- Frobenius-to-operator bound for an `n × n` block operator on `WithLp 2 (Fin n → E)`. -/
theorem norm_blockOp_le_hs {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} (M : Fin n → Fin n → (E →L[ℝ] E)) (v : WithLp 2 (Fin n → E)) :
    ‖(WithLp.toLp 2 (fun a : Fin n => ∑ b : Fin n, M a b (v.ofLp b)) : WithLp 2 (Fin n → E))‖ ≤
      Real.sqrt (∑ a : Fin n, ∑ b : Fin n, ‖M a b‖ ^ 2) * ‖v‖ := by
  rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
  have hrow : ∀ a : Fin n, ‖∑ b : Fin n, M a b (v.ofLp b)‖ ^ 2 ≤
      (∑ b : Fin n, ‖M a b‖ ^ 2) * ∑ b : Fin n, ‖v.ofLp b‖ ^ 2 := fun a => by
    have h1 : ‖∑ b : Fin n, M a b (v.ofLp b)‖ ≤ ∑ b : Fin n, ‖M a b‖ * ‖v.ofLp b‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => (M a b).le_opNorm _)
    exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans
      (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun b => ‖M a b‖) (fun b => ‖v.ofLp b‖))
  have hsum : ∑ a : Fin n, ‖∑ b : Fin n, M a b (v.ofLp b)‖ ^ 2 ≤
      (∑ a : Fin n, ∑ b : Fin n, ‖M a b‖ ^ 2) * ∑ b : Fin n, ‖v.ofLp b‖ ^ 2 :=
    (Finset.sum_le_sum fun a _ => hrow a).trans_eq (Finset.sum_mul _ _ _).symm
  calc Real.sqrt (∑ a, ‖∑ b, M a b (v.ofLp b)‖ ^ 2)
      ≤ Real.sqrt ((∑ a, ∑ b, ‖M a b‖ ^ 2) * ∑ b, ‖v.ofLp b‖ ^ 2) := Real.sqrt_le_sqrt hsum
    _ = Real.sqrt (∑ a, ∑ b, ‖M a b‖ ^ 2) * Real.sqrt (∑ b, ‖v.ofLp b‖ ^ 2) :=
        Real.sqrt_mul (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) _

/-- Continuous coordinate projection on `WithLp 2 (Fin n → E)`. -/
def lpCoordCLM {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n : ℕ) (a : Fin n) : WithLp 2 (Fin n → E) →L[ℝ] E :=
  LinearMap.mkContinuous
    { toFun := fun v => v.ofLp a
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 fun v => by simpa [one_mul] using PiLp.norm_apply_le v a

end SixBirdsBH.Replica.Gravitational.WallRoot
