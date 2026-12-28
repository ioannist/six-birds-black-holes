import SixBirdsBH.Closure.Smoothness.TrainRows

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.CompactReader
open Filter Set Real Matrix
open scoped Topology BigOperators
set_option maxHeartbeats 1200000

def width (ε P δ q : ℝ) := ε*(δ*q)/(4*π*P)
def carrier (ε P r q : ℝ) (m : ℕ) := (1/2+ε/2)*q+m*(2*π*P/r)

theorem inside {ε P r q δ : ℝ} (hε : 0 < ε) (hP : 0 < P) (hr : 0 < r)
    (hq : 0 < q) (hδ : 0 < δ) (m : ℕ) :
    m < count (width ε P δ q*r) δ ↔ carrier ε P r q m ≤ (1/2+ε)*q := by
  have hw : 0 ≤ width ε P δ q*r/δ := by unfold width; positivity
  rw [count,Nat.lt_succ_iff,Nat.le_floor_iff hw]
  unfold carrier width
  rw [le_div_iff₀ hδ,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  have he : (m:ℝ)*(2*π*P/r) = m*(2*π*P)/r := by ring
  rw [he,← le_sub_iff_add_le',div_le_iff₀ hr]
  constructor
  · intro hm
    apply le_of_mul_le_mul_left _ (show 0 < 2*δ by positivity)
    linarith
  · intro hm
    linarith [mul_le_mul_of_nonneg_left hm (show 0 ≤ 2*δ by positivity)]

theorem widths {ε P q δ c C : ℝ} (hε : 0 < ε) (hP : 0 < P) (hc : 0 < c)
    (hq : δ*q ∈ Icc (4*c) (4*C)) :
    0 < ε*c/(π*P) ∧ width ε P δ q ∈ Icc (ε*c/(π*P)) (ε*C/(π*P)) := by
  refine ⟨by positivity,?_⟩
  unfold width
  constructor <;> field_simp <;> linarith [hq.1,hq.2]

#print axioms inside
#print axioms widths
end SixBirdsBH.Closure.Smoothness.CompactReader
