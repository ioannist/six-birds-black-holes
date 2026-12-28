import SixBirdsBH.Replica.Gravitational.TimedCompensatedArc

noncomputable section
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology
namespace SixBirdsBH.Replica.Gravitational.TimedDrops
set_option maxHeartbeats 1300000

namespace Run

variable (A : Run)

def K := 4*a*A.scale
def cost := A.scale*(HawkingRate.C₁ A.Φ A.Ω/A.U)
def pay (B t : ℝ) := (B+A.cost*t)*Real.exp (A.K*t)
def drift (i : ℕ) (w : World) (t : ℝ) := -A.rate*A.m i w + A.scale*(a*A.y t^4)

theorem K_pos : 0 < A.K := mul_pos (mul_pos (by norm_num) a_pos) A.scale_pos

theorem cost_pos : 0 < A.cost :=
  mul_pos A.scale_pos (div_pos (HawkingRate.positive A.hΦ A.hΩ) A.hU)

theorem pay_mono {B t u : ℝ} (hb : 0 ≤ B) (ht : 0 ≤ t) (h : t ≤ u) :
    A.pay B t ≤ A.pay B u := by
  have := A.K_pos
  have := A.cost_pos
  have hu := ht.trans h
  unfold pay
  gcongr

theorem arc_slope (i : ℕ) (w : World) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (A.arc i w) (A.drift i w t) t := by
  have hy := (cooling_height_ode a_pos (mul_nonneg A.scale_pos.le ht)).comp t
    ((hasDerivAt_id' t).const_mul A.scale)
  have he := ((((hasDerivAt_id' t).sub_const (time i w)).const_mul (A.rate*A.m i w)).const_add
    (A.M (time i w) w)).const_sub (A.x i w)
  convert he.sub hy using 1
  unfold drift y
  ring

variable {A} {w : World}

theorem Live.priced (h : A.Live w) {i : ℕ} (hi : A.q ≤ A.x i w) :
    |-A.rate*A.m i w + A.scale*(a*A.x i w^4)| ≤ A.cost := by
  have hu : 1 ≤ A.U*A.x i w :=
    A.hmin.trans (mul_le_mul_of_nonneg_left hi A.hU.le)
  have he := HawkingRate.rates A.hg A.hΦ A.hΩ A.hU
    (show A.x i w ∈ Ioc 0 1 from ⟨A.hq.trans_le hi,(h.height i).2⟩) hu
  have hm := h.price i
  unfold x at hi
  rw [if_pos hi] at hm
  rw [neg_mul,hm,← mul_neg,← mul_add,abs_mul,abs_of_pos A.scale_pos]
  exact mul_le_mul_of_nonneg_left (he.1.trans he.2.1) A.scale_pos.le

theorem Live.slope (h : A.Live w) {i : ℕ} (hi : A.q ≤ A.x i w)
    {t H : ℝ} (ht : t ∈ Ico (time i w) (time (i+1) w)) (hH : t ≤ H) :
    |A.drift i w t| ≤ A.K*(|A.arc i w t|+worst A.M H w)+A.cost := by
  have hs := (time_nonneg i w).trans ht.1
  have hm := (h.good H).controls ⟨hs,hH⟩
  have hxy : |A.y t-A.x i w| ≤ |A.arc i w t|+worst A.M H w := by
    rw [abs_sub_comm, A.arc_eq ht]
    have he := abs_add_le (A.x i w-A.M t w-A.y t) (A.M t w)
    rw [show A.x i w-A.M t w-A.y t+A.M t w = A.x i w-A.y t by ring] at he
    exact he.trans (add_le_add_right hm _)
  have hy := cooling_height_bounds a_pos (mul_nonneg A.scale_pos.le hs)
  have hl := cooling_quartic_lipschitz (show A.y t ∈ Icc 0 1 from ⟨hy.1.le,hy.2⟩)
    (show A.x i w ∈ Icc 0 1 from h.height i)
  have hK : 0 < A.scale*a := mul_pos A.scale_pos a_pos
  rw [show A.drift i w t = A.scale*a*(A.y t^4-A.x i w^4) +
       (-A.rate*A.m i w + A.scale*(a*A.x i w^4)) by unfold drift; ring]
  refine (abs_add_le _ _).trans (add_le_add ?_ (h.priced hi))
  rw [abs_mul,abs_of_pos hK,K]
  exact (mul_le_mul_of_nonneg_left (hl.trans
    (mul_le_mul_of_nonneg_left hxy (by norm_num))) hK.le).trans_eq (by ring)

end Run

#print axioms Run.K_pos
#print axioms Run.cost_pos
#print axioms Run.pay_mono
#print axioms Run.arc_slope
#print axioms Run.Live.priced
#print axioms Run.Live.slope
end SixBirdsBH.Replica.Gravitational.TimedDrops
