import SixBirdsBH.Singularity.FormationHeldGround

noncomputable section
namespace SixBirdsBH.Singularity.Formation
open scoped NNReal Topology
open Filter Set
set_option maxHeartbeats 1300000

namespace Plant
namespace Source
open MeasureTheory
namespace Held
variable {f : FrontData} {μ w a t r : ℝ} (e : Held f μ)

theorem derivative_bound (h : f.legal w μ) (ht : t ∈ Icc (f.S-4) (f.S+9))
    (hr : r ∈ Icc (0:ℝ) 16) :
    ‖e.B (t,r)*(e.ζ*μ*(r*f.s.shape r))‖ ≤ 16 := by
  have hb := e.paid h ht hr
  have hc := f.s.shape_bounds r
  have he := mul_pos e.small.1 h.1
  have hp := mul_nonneg hr.1 hc.1.le
  have hh : e.ζ*μ ≤ 1 :=
    (mul_le_of_le_one_left h.1.le e.small.2).trans (by linarith [h.2.1])
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (low_pos.le.trans hb.1) (mul_nonneg he.le hp))]
  exact (mul_le_of_le_one_left (mul_nonneg he.le hp) hb.2.le).trans
    ((mul_le_of_le_one_left hp hh).trans ((mul_le_of_le_one_right hr.1 hc.2).trans hr.2))

theorem lipschitz (h : f.legal w μ) (ht : t ∈ Icc (f.S-4) (f.S+9))
    {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 16) (hy : y ∈ Icc (0:ℝ) 16) :
    |e.B (t,x)-e.B (t,y)| ≤ 16*|x-y| := by
  have hh := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f:=fun r => e.B (t,r)) (f':=fun r => e.B (t,r)*(e.ζ*μ*(r*f.s.shape r)))
    (fun z _ => (e.derivative_B t z).hasDerivWithinAt)
    (fun _ hz => e.derivative_bound h ht hz) (convex_Icc _ _) hy hx
  simpa only [Real.norm_eq_abs] using hh

end Held

def Stable (u : ℝ → ℝ) (K : ℝ) : Prop :=
  0 ≤ K ∧ ∀ x ∈ Icc (0:ℝ) 16, ∀ y ∈ Icc (0:ℝ) 16, |2*u x/x - 2*u y/y| ≤ K*|x-y|

theorem stable {u : ℝ → ℝ} (h : ContDiff ℝ 1 (fun r => u r / r)) :
    ∃ K, Stable u K := by
  obtain ⟨K,hK⟩ := (h.contDiffOn (s:=Icc 0 16)).exists_lipschitzOnWith
    one_ne_zero (convex_Icc _ _) isCompact_Icc
  refine ⟨2*(K:ℝ),by positivity,?_⟩
  intro x hx y hy
  have hh := hK.dist_le_mul x hx y hy
  rw [Real.dist_eq,Real.dist_eq] at hh
  rw [mul_div_assoc,mul_div_assoc,← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),
    mul_assoc]
  exact mul_le_mul_of_nonneg_left hh (by norm_num)

theorem stock_stable (s : Profile) (μ : ℝ) :
    ∃ U, Stable (fun r => μ*s.mass r) U := by
  apply stable
  simp only [mul_div_assoc]
  exact contDiff_const.mul s.axial_diff

end Source
end Plant

#print axioms Plant.Source.Held.derivative_bound
#print axioms Plant.Source.Held.lipschitz
#print axioms Plant.Source.stable
#print axioms Plant.Source.stock_stable
end SixBirdsBH.Singularity.Formation
