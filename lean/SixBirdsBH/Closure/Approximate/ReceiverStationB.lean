import SixBirdsBH.Closure.Approximate.ReceiverStationA

noncomputable section
namespace SixBirdsBH.Closure.Approximate.ReceiverClock
open Filter Set Real
open scoped Topology ContDiff
set_option maxHeartbeats 1300000
variable {M T t x y s V w u v d : ℝ}

def smear (M : ℝ) := M/1000*exp (-256)
def wall (M : ℝ) := smear M * horizon M/16
def outside (M : ℝ) := root (wall M/(16*M^2))
def stock (M : ℝ) := outside M/(1+outside M)
def B (M : ℝ) := √(stock M)

theorem sizes (hm : 0 < M) :
    0 < smear M ∧ smear M < M/1000 ∧
    7*smear M/(64*M) < wall M/(16*M^2) ∧ wall M/(16*M^2) < smear M/(8*M) := by
  have ht : 0 < smear M := by unfold smear; positivity
  have hu : smear M < M/1000 := mul_lt_of_lt_one_right (by positivity)
    (exp_lt_one_iff.mpr (by norm_num))
  obtain ⟨hl,hh⟩ := width hm
  refine ⟨ht,hu,?_,?_⟩ <;> unfold wall <;> field_simp <;>
    nlinarith [mul_lt_mul_of_pos_left hl ht,mul_lt_mul_of_pos_left hh ht]

theorem outside_branch (hm : 0 < M) :
    0 < outside M ∧ outside M < 1/4 ∧ radial (outside M) = wall M/(16*M^2) := by
  obtain ⟨ht,hu,hl,hh⟩ := sizes hm
  have he : smear M/(8*M) < 1/4 := (div_lt_iff₀ (by positivity)).mpr (by linarith)
  have he' : 1/4 < radial (1/4) := by unfold radial; linarith [add_one_le_exp (1/4)]
  have he₀ : radial 0 < wall M/(16*M^2) := by
    rw [radial,zero_mul]
    exact lt_trans (by positivity) hl
  obtain ⟨⟨h₁,h₂⟩,h₃⟩ := bracket (show (-1:ℝ) < 0 by norm_num) (by norm_num : (0:ℝ) < 1/4)
    ⟨he₀,(hh.trans he).trans he'⟩
  exact ⟨h₁,h₂,h₃⟩

theorem slow (hm : 0 < M) :
    7*smear M/(256*M) < stock M ∧ stock M < smear M/(8*M) ∧
    0 < B M ∧ B M < 1 := by
  obtain ⟨ht,hu,hl,hh⟩ := sizes hm
  obtain ⟨hx,hx',he⟩ := outside_branch hm
  have hc : exp (outside M) < 2 := (exp_bound_div_one_sub_of_interval hx.le
    (by linarith)).trans_lt ((div_lt_iff₀ (by linarith)).mpr (by linarith))
  have hs : 1 < exp (outside M) := one_lt_exp_iff.mpr hx
  have hp : 0 < 1+outside M := by linarith
  have hf : 0 < stock M := div_pos hx hp
  have hf' : stock M < outside M := (div_lt_iff₀ hp).mpr (by nlinarith)
  have hf'' : outside M/2 < stock M := (lt_div_iff₀ hp).mpr (by nlinarith)
  unfold radial at he
  refine ⟨?_,?_,sqrt_pos_of_pos hf,(sqrt_lt hf.le (by norm_num)).mpr (by linarith)⟩
  · have eq : 7*smear M/(256*M) = 7*smear M/(64*M)/4 := by ring
    rw [eq]
    nlinarith [mul_lt_mul_of_pos_left hc hx]
  · nlinarith [mul_lt_mul_of_pos_left hs hx]

/-- Using the outside lapse for the inside drive would make the
delivered area factor strictly larger than one. -/
theorem separate (hm : 0 < M) (h : 0 ≤ T) (hu : T ≤ M/40) :
    1 < A M T / B M :=
  (one_lt_div (slow hm).2.2.1).mpr ((slow hm).2.2.2.trans_le (actual hm h hu).1)

#print axioms sizes
#print axioms outside_branch
#print axioms slow
#print axioms separate
end SixBirdsBH.Closure.Approximate.ReceiverClock
