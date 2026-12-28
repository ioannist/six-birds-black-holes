import SixBirdsBH.Singularity.RetirementJet

noncomputable section
namespace SixBirdsBH.Singularity.Retirement
open scoped Topology
open Filter Set MeasureTheory
set_option maxHeartbeats 1100000

namespace Area
variable {A B C D x y : ℝ}
def At (A B x : ℝ) : Prop := 1 ≤ x ∧ x = 1+A/x+B/x^2
def factor (A B x y : ℝ) :=
  1+A/(x*y)+B*(x+y)/(x*y)^2

theorem floor (ha : 0 ≤ A) (hb : 0 ≤ B) (hx : 1 ≤ x) (hy : 1 ≤ y) :
    1 ≤ factor A B x y := by
  have hp := zero_lt_one.trans_le hx
  have hq := zero_lt_one.trans_le hy
  unfold factor
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity)

theorem sub (hx : At A B x) (hy : At C D y) :
    (x-y)*factor A B x y = (A-C)/y+(B-D)/y^2 := by
  have hp := zero_lt_one.trans_le hx.1
  have hq := zero_lt_one.trans_le hy.1
  calc
    _ = (x-(1+A/x+B/x^2)) - (y-(1+C/y+D/y^2)) + ((A-C)/y+(B-D)/y^2) := by
      unfold factor
      field_simp
      <;> ring
    _ = _ := by rw [← hx.2,← hy.2]; ring

theorem unique (ha : 0 ≤ A) (hb : 0 ≤ B) (hx : At A B x) (hy : At A B y) : x = y := by
  have h := sub hx hy
  simp only [sub_self,zero_div,zero_add] at h
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right
    (zero_lt_one.trans_le (floor ha hb hx.1 hy.1)).ne')

theorem exists_at (ha : 0 ≤ A) (hb : 0 ≤ B) : ∃ x, At A B x := by
  let z := 1+A+B
  have hz : 1 ≤ z := by unfold z; linarith
  let F := fun x : ℝ => x-(1+A/x+B/x^2)
  have he : ContinuousOn F (Icc 1 z) := by
    have h (x : ℝ) (hx : x ∈ Icc 1 z) : 0 < x := zero_lt_one.trans_le hx.1
    exact continuousOn_id.sub ((continuousOn_const.add
      (continuousOn_const.div continuousOn_id (fun x hx => (h x hx).ne'))).add
      (continuousOn_const.div (continuousOn_id.pow 2) (fun x hx => pow_ne_zero _ (h x hx).ne')))
  have h₀ : F 1 ≤ 0 := by simp [F]; linarith
  have h₁ : 0 ≤ F z := by
    have h := div_le_self ha hz
    have i := div_le_self hb (one_le_pow₀ hz (n:=2))
    change 0 ≤ z-(1+A/z+B/z^2)
    linarith [show z = 1+A+B from rfl]
  obtain ⟨x,hx,ht⟩ := intermediate_value_Icc hz he (show 0 ∈ Icc (F 1) (F z) from ⟨h₀,h₁⟩)
  exact ⟨x,hx.1,sub_eq_zero.mp ht⟩

def root (A B : ℝ) : ℝ :=
  if h : 0 ≤ A ∧ 0 ≤ B then (exists_at h.1 h.2).choose else 1

theorem solves (ha : 0 ≤ A) (hb : 0 ≤ B) : At A B (root A B) := by
  rw [root,dif_pos ⟨ha,hb⟩]
  exact (exists_at ha hb).choose_spec
end Area

#print axioms Area.floor
#print axioms Area.sub
#print axioms Area.unique
#print axioms Area.exists_at
#print axioms Area.solves
end SixBirdsBH.Singularity.Retirement
