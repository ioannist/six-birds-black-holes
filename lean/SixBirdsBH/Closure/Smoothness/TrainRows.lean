import SixBirdsBH.Closure.Smoothness.TrainSignal

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.CompactReader
open Filter Set Real Matrix
open scoped Topology BigOperators
set_option maxHeartbeats 1200000

def count (w s : ℝ) : ℕ := ⌊w/s⌋₊+1

theorem count_bounds {w s : ℝ} (hw : 0 ≤ w) (hs : 0 < s) :
    w ≤ (count w s : ℝ)*s ∧ (count w s : ℝ)*s ≤ w+s := by
  have h₀ := (div_lt_iff₀ hs).mp (Nat.lt_floor_add_one (w/s))
  have h₁ := (le_div_iff₀ hs).mp (Nat.floor_le (div_nonneg hw hs.le))
  unfold count
  push_cast
  constructor <;> linarith

structure Grid (A l u r δ : ℝ) where
  length : 0 < A
  lo : 0 < l
  pitch : 0 < δ
  fits : δ ≤ r
  small : r ≤ 1
  width : Fin (count A r) → ℝ
  window : ∀ i, width i ∈ Icc l u

namespace Grid
variable {A l u r δ : ℝ} (g : Grid A l u r δ)

abbrev Keys := Σ i : Fin (count A r), Fin (count (g.width i*r) δ)

theorem one (i : Fin (count A r)) :
    l*r ≤ (count (g.width i*r) δ : ℝ)*δ ∧
    (count (g.width i*r) δ : ℝ)*δ ≤ (u+1)*r := by
  have hr := g.pitch.trans_le g.fits
  obtain ⟨hl,hu⟩ := g.window i
  obtain ⟨ha,hb⟩ := count_bounds (mul_nonneg (g.lo.le.trans hl) hr.le) g.pitch
  exact ⟨(mul_le_mul_of_nonneg_right hl hr.le).trans ha,
    hb.trans (by nlinarith [g.fits])⟩

theorem size :
    A*l ≤ (Fintype.card g.Keys : ℝ)*δ ∧
    (Fintype.card g.Keys : ℝ)*δ ≤ (A+1)*(u+1) := by
  have hr := g.pitch.trans_le g.fits
  obtain ⟨ha,hb⟩ := count_bounds g.length.le hr
  have hu := g.lo.trans_le ((g.window ⟨0,by unfold count;omega⟩).1.trans
    (g.window ⟨0,by unfold count;omega⟩).2)
  have hl := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => (g.one i).1)
  have hh := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => (g.one i).2)
  simp only [Keys,Fintype.card_sigma,Fintype.card_fin,Nat.cast_sum,Finset.sum_mul]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hl hh
  constructor
  · linarith [mul_le_mul_of_nonneg_right ha g.lo.le]
  · linarith [mul_le_mul_of_nonneg_right (show (count A r : ℝ)*r ≤ A+1 by
      linarith [g.small]) (show 0 ≤ u+1 by linarith)]

theorem weighted {η : ℝ} (hη : 0 ≤ η) :
    A*l*η*(r^4/δ) ≤ (Fintype.card g.Keys : ℝ)*(η*r^4) := by
  rw [← mul_div_assoc,div_le_iff₀ g.pitch]
  have h := mul_le_mul_of_nonneg_right g.size.1 (mul_nonneg hη (by positivity : 0 ≤ r^4))
  linarith

end Grid

#print axioms count_bounds
#print axioms Grid.one
#print axioms Grid.size
#print axioms Grid.weighted
end SixBirdsBH.Closure.Smoothness.CompactReader
