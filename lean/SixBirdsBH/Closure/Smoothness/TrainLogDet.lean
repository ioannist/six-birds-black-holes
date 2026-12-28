import SixBirdsBH.Closure.Smoothness.TrainReference

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.CompactReader
open Filter Set Real Matrix
open scoped Topology BigOperators
set_option maxHeartbeats 1200000

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
  {D C X : ℝ}

theorem one_log {x : ℝ} (hc : 0 < C) (hD : 0 ≤ D) (hs : D ≤ 1/2)
    (hx : 1-D ≤ x) (hb : x ≤ C) : (x-1)/C-2*D ≤ log x := by
  have hp : 0 < x := by linarith
  have h := log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [log_inv] at h
  have hl : (x-1)/x ≤ log x := by
    rw [sub_div,div_self hp.ne',one_div]
    linarith
  rcases le_total 1 x with he|he
  · have := div_le_div_of_nonneg_left (sub_nonneg.mpr he) hp hb
    linarith
  · have h₀ := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr he) hc.le
    have h₁ : -2*D ≤ (x-1)/x := by
      rw [le_div_iff₀ hp]
      nlinarith
    linarith

def ldet (h : A.IsHermitian) := ∑ i, log (h.eigenvalues i)

theorem volume (h : A.IsHermitian) (hc : 0 < C) (hD : 0 ≤ D) (hs : D ≤ 1/2)
    (ha : ∀ v, ‖v‖ = 1 → 1-D ≤ form A v ∧ form A v ≤ C) :
    A.det = exp (ldet h) ∧
    (A.trace-(Fintype.card ι : ℝ))/C-2*(Fintype.card ι : ℝ)*D ≤ ldet h := by
  have hl (i : ι) : 1-D ≤ h.eigenvalues i ∧ h.eigenvalues i ≤ C := by
    rw [← read h i]
    exact ha _ (h.eigenvectorBasis.norm_eq_one i)
  refine ⟨log_diag h (fun i => by linarith [(hl i).1]),?_⟩
  have hm := Finset.sum_le_sum (s:=Finset.univ)
    (fun i _ => one_log hc hD hs (hl i).1 (hl i).2)
  rw [Finset.sum_sub_distrib,← Finset.sum_div,excess h,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul] at hm
  unfold ldet
  linarith

theorem compact (h : A.IsHermitian) (hc : 0 < C) (hD : 0 ≤ D) (hs : D ≤ 1/2)
    (ha : ∀ v, ‖v‖ = 1 → 1-D ≤ form A v ∧ form A v ≤ C)
    (ht : A.trace - (Fintype.card ι : ℝ) = 4*X)
    {r : Law} {S : EReal} {P : ℝ} (hd : r.densityEntropy S)
    (hp : HasSum (fun n => r.p n ^ 2) P) (hpos : 0 < P) (ho : P^2*A.det = 1) :
    2*X/C-(Fintype.card ι : ℝ)*D ≤ -log P ∧ (↑(-log P) : EReal) ≤ S := by
  obtain ⟨he,hb⟩ := volume h hc hD hs ha
  rw [ht] at hb
  rw [he] at ho
  obtain ⟨he',hl⟩ := r.gaussian hd hp hpos ho
  exact ⟨by linarith [show 4*X/C = 2*(2*X/C) by ring],hl⟩

#print axioms one_log
#print axioms volume
#print axioms compact
end SixBirdsBH.Closure.Smoothness.CompactReader
