import SixBirdsBH.Closure.Approximate.ReceiverStationRoot
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Sqrt

noncomputable section
namespace SixBirdsBH.Closure.Approximate.ReceiverClock
open Filter Set Real
open scoped Topology ContDiff
set_option maxHeartbeats 1300000
variable {M T t x y s V w u v d : ℝ}

def horizon (M : ℝ) := 4*M*exp 2

def label (M s V : ℝ) := -(s*V)/(16*M^2)
def inside (M T : ℝ) := root (label M T (horizon M + T))
def lapse (x : ℝ) := √(exp (-x)/(1+x))
def A (M T : ℝ) := lapse (inside M T)

theorem e2 : 7 < exp 2 ∧ exp 2 < 8 := by
  rw [show (2:ℝ) = 1+1 from by norm_num,exp_add]
  constructor <;> nlinarith [exp_one_gt_d9,exp_one_lt_d9]

theorem width (hm : 0 < M) : 28*M < horizon M ∧ horizon M < 32*M := by
  unfold horizon
  constructor <;> nlinarith [e2.1,e2.2]

theorem physical (hm : 0 < M) (h : 0 ≤ T) (hu : T ≤ M/40) :
    -1/4 < inside M T ∧ inside M T ≤ 0 ∧
    radial (inside M T) = label M T (horizon M + T) := by
  obtain ⟨hl,hh⟩ := width hm
  have hp : 0 < 16*M^2 := by positivity
  have hn : label M T (horizon M+T) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg h (by linarith))) hp.le
  have hz : -1/16 < label M T (horizon M + T) := by
    apply (lt_div_iff₀ hp).mpr
    nlinarith [mul_le_mul hu (show horizon M+T ≤ 33*M by linarith) (by linarith)
      (by positivity),sq_pos_of_pos hm]
  have ha : radial (-1/4) < -1/16 := by
    unfold radial
    linarith [Real.add_one_le_exp (-1/4)]
  have hb : 0 < radial (1/4) := mul_pos (by norm_num) (exp_pos _)
  obtain ⟨⟨hs,_⟩,he⟩ := bracket (show (-1:ℝ) < -1/4 by norm_num)
    (show (-1:ℝ)/4 < 1/4 by norm_num) ⟨ha.trans hz,hn.trans_lt hb⟩
  refine ⟨hs,?_,he⟩
  by_contra! hpos
  have he' : radial (inside M T) ≤ 0 := he.trans_le hn
  exact (mul_pos hpos (exp_pos _)).not_ge he'

theorem lapse_bounds (hx : -1/4 < x) (hz : x ≤ 0) : 1 ≤ lapse x ∧ lapse x < 3/2 := by
  have hp : 0 < 1+x := by linarith
  have hh : 1 ≤ exp (-x)/(1+x) := (le_div_iff₀ hp).mpr
    (by linarith [add_one_le_exp (-x)])
  have hu : exp (-x) ≤ 4/3 := by
    have hu := exp_bound_div_one_sub_of_interval (neg_nonneg.mpr hz) (by linarith)
    exact hu.trans ((div_le_iff₀ (by linarith)).mpr (by linarith))
  unfold lapse
  exact ⟨by simpa using sqrt_le_sqrt hh,
    (sqrt_lt (by linarith) (by norm_num)).mpr ((div_lt_iff₀ hp).mpr (by linarith))⟩

theorem actual (hm : 0 < M) (h : 0 ≤ T) (hu : T ≤ M/40) :
    1 ≤ A M T ∧ A M T < 3/2 :=
  lapse_bounds (physical hm h hu).1 (physical hm h hu).2.1

#print axioms e2
#print axioms width
#print axioms physical
#print axioms lapse_bounds
#print axioms actual
end SixBirdsBH.Closure.Approximate.ReceiverClock
