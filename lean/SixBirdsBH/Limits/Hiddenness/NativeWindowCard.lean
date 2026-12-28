import SixBirdsBH.Limits.Hiddenness.NativeWindowReturn
import SixBirdsBH.Limits.Hiddenness.NativeWindowRates

/-! Cardinality of the ACTUAL row-window complement of OutsideRow. The
sublinear scalar width bound is returned to this original finite clock set. -/

noncomputable section
open Filter
open scoped Topology

namespace SixBirdsBH.Limits.Hiddenness.NativeWindowCard

open SixBirdsBH.Evaporation NativeWindowReturn NativeWindowRates

def rowWindow (N m w : ℕ) : Finset (EvaporationClock N) := by
  classical
  exact Finset.univ.filter (fun c => ¬OutsideRow N m w c)

theorem mem_rowWindow (N m w : ℕ) (c : EvaporationClock N) :
    c ∈ rowWindow N m w ↔ ¬OutsideRow N m w c := by
  classical
  simp [rowWindow]

theorem rowWindow_card (N m w : ℕ) : (rowWindow N m w).card ≤ 2*w+m+3 := by
  classical
  let W := rowWindow N m w
  by_cases hW : W.Nonempty
  · let l := W.min' hW
    have hl : l ∈ W := Finset.min'_mem W hW
    have hmin (c : EvaporationClock N) (hc : c ∈ W) : l.val ≤ c.val :=
      Finset.min'_le W c hc
    have hlo : N < 2*l.val+2*w+m+2 := by
      have h := (mem_rowWindow N m w l).mp hl
      unfold OutsideRow at h
      omega
    have hmap : Set.MapsTo (fun c : EvaporationClock N => c.val-l.val)
        W (Finset.range (2*w+m+3)) := by
      intro c hc
      have hhi : 2*c.val < N+2*w+m+2 := by
        have h := (mem_rowWindow N m w c).mp hc
        unfold OutsideRow at h
        omega
      have hmc := hmin c hc
      apply Finset.mem_range.mpr
      change c.val-l.val < 2*w+m+3
      omega
    have hinj : (W : Set (EvaporationClock N)).InjOn
        (fun c => c.val-l.val) := by
      intro a ha b hb he
      have hma := hmin a ha
      have hmb := hmin b hb
      change a.val-l.val = b.val-l.val at he
      apply Fin.ext
      omega
    exact (Finset.card_le_card_of_injOn _ hmap hinj).trans_eq (Finset.card_range _)
  · have hzero : W = ∅ := Finset.not_nonempty_iff_eq_empty.mp hW
    change W.card ≤ _
    simp [hzero]

/-- The original finite set, rather than an unrelated comparison width,
has vanishing normalized cardinality at the declared logarithmic radius. -/
theorem original_rowWindow_sublinear (m c : ℕ) :
    Tendsto (fun N : ℕ => ((rowWindow N m (logWindow c N)).card : ℝ)/(N : ℝ))
      atTop (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall (fun N => by positivity)) ?_ (widthBill_limit m c)
  apply Eventually.of_forall
  intro N
  have hc := rowWindow_card N m (logWindow c N)
  have hcR : ((rowWindow N m (logWindow c N)).card : ℝ) ≤
      2*(logWindow c N : ℝ)+(m : ℝ)+3 := by exact_mod_cast hc
  exact div_le_div_of_nonneg_right hcR (Nat.cast_nonneg N)

#print axioms mem_rowWindow
#print axioms rowWindow_card
#print axioms original_rowWindow_sublinear

end SixBirdsBH.Limits.Hiddenness.NativeWindowCard
