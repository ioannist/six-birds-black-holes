import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity

/-! Generating continuous rotations with a specified set of finite
pulses. Work in a closed submonoid, so the conclusions approximate
the full finite block simultaneously and require no exact Lie gate. -/
noncomputable section
open scoped Topology
namespace SixBirdsBH.Closure.Smoothness.TangentControls
open Filter NormedSpace
set_option maxHeartbeats 850000
variable {A : Type} [CStarAlgebra A] {S : Submonoid A} {X Y : A}

theorem amplify {U V : A} (hU : U ∈ unitary A) (hV : V ∈ unitary A) (k : ℕ) :
    ‖U^k - V^k‖ ≤ (k:ℝ) * ‖U-V‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,pow_succ,Nat.cast_succ,add_mul,one_mul,
      show U^k*U-V^k*V = (U^k-V^k)*U + V^k*(U-V) by rw [sub_mul,mul_sub];abel]
    refine (norm_add_le _ _).trans ?_
    rw [CStarRing.norm_mul_mem_unitary _ hU,
      CStarRing.norm_mem_unitary_mul _ (pow_mem hV k)]
    exact add_le_add_left ih _

theorem velocity (X : A) :
    HasDerivAt (fun t : ℝ => exp (t • X)) X 0 := by
  simpa using hasDerivAt_exp_smul_const X (0 : ℝ)

theorem infinitesimal (X Y : A) :
    Tendsto (fun n : ℕ => (n:ℝ) *
      ‖exp ((n:ℝ)⁻¹ • X) * exp ((n:ℝ)⁻¹ • Y) - exp ((n:ℝ)⁻¹ • (X+Y))‖)
      atTop (𝓝 0) := by
  have hd := HasDerivAt.tendsto_slope_zero_right (HasDerivAt.sub ((velocity X).mul (velocity Y)) (velocity (X+Y)))
  have hm : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝[>] 0) :=
    tendsto_inv_atTop_nhdsGT_zero.comp tendsto_natCast_atTop_atTop
  simpa [Function.comp_def,norm_smul] using (hd.comp hm).norm

theorem pure {X : A} (hx : star X = -X) (t : ℝ) : exp (t • X) ∈ unitary A := by
  letI : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ _
  apply exp_mem_unitary_of_mem_skewAdjoint
  simp [skewAdjoint.mem_iff,star_smul,hx]

theorem product (hS : IsClosed (S : Set A)) (hx : star X = -X) (hy : star Y = -Y)
    (hX : ∀ t : ℝ, exp (t • X) ∈ S) (hY : ∀ t : ℝ, exp (t • Y) ∈ S) :
    exp (X+Y) ∈ S := by
  letI : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ _
  let f (n : ℕ) := (exp ((n:ℝ)⁻¹ • X) * exp ((n:ℝ)⁻¹ • Y)) ^ n
  have hxy : star (X+Y) = -(X+Y) := by simp [hx,hy,add_comm]
  have h : Tendsto f atTop (𝓝 (exp (X+Y))) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ (infinitesimal X Y)
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hh := amplify (mul_mem (pure hx (n:ℝ)⁻¹) (pure hy (n:ℝ)⁻¹)) (pure hxy (n:ℝ)⁻¹) n
    rw [← exp_nsmul n ((n:ℝ)⁻¹ • (X+Y)), ← Nat.cast_smul_eq_nsmul ℝ,smul_smul,
      mul_inv_cancel₀ (by positivity : (n:ℝ) ≠ 0),one_smul] at hh
    exact hh
  exact hS.mem_of_tendsto h (Eventually.of_forall fun n => pow_mem (mul_mem (hX _) (hY _)) n)

structure Can (S : Submonoid A) (X : A) : Prop where
  skew : star X = -X
  rotations : ∀ t : ℝ, exp (t • X) ∈ S

theorem Can.scale (h : Can S X) (r : ℝ) : Can S (r • X) :=
  ⟨by simp [star_smul,h.skew],fun t => by rw [smul_smul];exact h.rotations _⟩

theorem Can.add (h : Can S X) (g : Can S Y) (hS : IsClosed (S : Set A)) : Can S (X+Y) := by
  refine ⟨by simp [h.skew,g.skew,add_comm],fun t => ?_⟩
  rw [smul_add]
  exact product hS (h.scale t).skew (g.scale t).skew (h.scale t).rotations (g.scale t).rotations

theorem Can.sub (h : Can S X) (g : Can S Y) (hS : IsClosed (S : Set A)) : Can S (X-Y) := by
  simpa [sub_eq_add_neg] using h.add (g.scale (-1)) hS

theorem Can.conjugate (h : Can S X) (g : Can S Y) (t : ℝ) :
    Can S (exp (t • X) * Y * exp (t • -X)) := by
  letI : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ _
  have hn : exp (t • -X) = star (exp (t • X)) := by rw [star_exp,star_smul,h.skew,star_trivial]
  have hu := pure h.skew t
  let U : Aˣ :=
    ⟨exp (t • X),exp (t • -X),by rw [hn]; exact (Unitary.mem_iff.mp hu).2,
      by rw [hn]; exact (Unitary.mem_iff.mp hu).1⟩
  refine ⟨?_,fun a => ?_⟩
  · rw [hn,star_mul,star_star,star_mul,g.skew,neg_mul,mul_neg,mul_assoc]
  · rw [← smul_mul_assoc,← mul_smul_comm]
    change exp (↑U * (a • Y) * (↑U⁻¹:A)) ∈ S
    rw [exp_units_conj]
    have hi : (↑U⁻¹:A) ∈ S := by
      change exp (t • -X) ∈ S
      rw [smul_neg,← neg_smul]
      exact h.rotations _
    exact mul_mem (mul_mem (h.rotations t) (g.rotations a)) hi

theorem Can.bracket (h : Can S X) (g : Can S Y) (hS : IsClosed (S : Set A)) :
    Can S (X*Y - Y*X) := by
  letI : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ _
  refine ⟨by simp [star_sub,star_mul,h.skew,g.skew],fun a => ?_⟩
  have hd : HasDerivAt (fun t : ℝ => exp (t • X) * Y * exp (t • -X)) (X*Y - Y*X) 0 := by
    simpa [sub_eq_add_neg,Pi.mul_def] using (((velocity X).mul_const Y).mul (velocity (-X)))
  have hh : Tendsto (fun t : ℝ => t⁻¹ • (exp (t • X) * Y * exp (t • -X) - Y))
      (𝓝[≠] 0) (𝓝 (X*Y - Y*X)) := by simpa using hd.tendsto_slope_zero
  have hh' := exp_continuous.tendsto (a • (X*Y - Y*X))
  apply hS.mem_of_tendsto (hh'.comp (hh.const_smul a))
  exact Eventually.of_forall fun t => (((h.conjugate g t).sub g hS).scale t⁻¹).rotations a

#print axioms Can.sub
#print axioms Can.conjugate
#print axioms Can.bracket

#print axioms amplify
#print axioms velocity
#print axioms infinitesimal
#print axioms pure
#print axioms product
#print axioms Can.scale
#print axioms Can.add
