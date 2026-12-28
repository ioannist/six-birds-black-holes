import SixBirdsBH.Closure.Smoothness.SelectedFullContacts
/-! Proper time, independently on each wing and strictly inside the
support. Allocate the same carrier before the timing perturbations.
The charge includes the actual proper durations on the two wings. -/
noncomputable section
namespace SixBirdsBH.Closure.Smoothness.OccupiedWindows
open scoped Real Topology
open Filter FullContactScale CalibratedPulses CalibratedCommands
set_option maxHeartbeats 1300000

def width (W : ℝ) (n : ℕ) := W / (4 * ((n:ℝ)+1))

theorem guard {W : ℝ} (h : 0 < W) (n : ℕ) :
    0 < width W n ∧ n * (2 * width W n) < W/2 := by
  unfold width
  refine ⟨by positivity,?_⟩
  field_simp
  linarith

theorem proper {W : ℝ} (h : 0 < W) (n : ℕ) (i : Fin n) (d : ℝ)
    (hd : 0 < d) (hu : d ≤ width W n) :
    let a := (2*i.val+1:ℝ)*width W n
    0 < a ∧ a < a+d ∧ a+d < W/2 := by
  obtain ⟨hw,hf⟩ := guard h n
  have hi : (i.val:ℝ)+1 ≤ n := by exact_mod_cast i.isLt
  intro a
  refine ⟨by unfold a; positivity,by linarith,?_⟩
  unfold a
  nlinarith [mul_le_mul_of_nonneg_right hi hw.le]

theorem apart {W : ℝ} (h : 0 < W) {n : ℕ} (i k : Fin n) (hik : i < k) {d : ℝ}
    (hu : d ≤ width W n) :
    (2*i.val+1:ℝ)*width W n + d < (2*k.val+1:ℝ)*width W n := by
  have hi : (i.val:ℝ)+1 ≤ k.val := by exact_mod_cast (show i.val+1 ≤ k.val from hik)
  have hw := (guard h n).1
  nlinarith [mul_le_mul_of_nonneg_right hi hw.le]

def need (p : Accuracy) := 2*π*(2*periods p.b+1000)

def speed (p : Accuracy) (A B : ℝ) := (2 * need p + 1) / min A B

theorem fast {A B : ℝ} (a : 0 < A) (b : 0 < B) (p : Accuracy) :
    0 < speed p A B ∧ need p < speed p A B * (A/2) ∧ need p < speed p A B * (B/2) := by
  have hm := lt_min a b
  have hn : 0 < need p := by unfold need; positivity
  have hp : 0 < speed p A B := by unfold speed; positivity
  have ht : speed p A B * min A B = 2*need p + 1 := div_mul_cancel₀ _ hm.ne'
  have ha := mul_le_mul_of_nonneg_left (min_le_left A B) hp.le
  have hb := mul_le_mul_of_nonneg_left (min_le_right A B) hp.le
  exact ⟨hp,by linarith,by linarith⟩

theorem pack (p : Accuracy) (l : Lab) (s : Fin 4 → ℝ) (w : Fin 2 → ℝ)
    (h : feasible p l s w) (i j : Fin 4) (k : Fin 2) {W : ℝ}
    (hw : need p < l.χ*(W/2)) :
    0 < s i ∧ 0 < s j ∧ 0 < w k ∧ s i + s j + w k < W/2 := by
  obtain ⟨_,hs,_,_,hp,_⟩ := guards p l
  have ha := abs_le.mp (h.1 i)
  have hb := abs_le.mp (h.1 j)
  have hc := abs_le.mp (h.2 k)
  have ht := l.strength
  have hn : l.χ*(2*selectTime p l + 2*selectTime p l +
      2*LaboratoryExchange.length l.χ) = need p := by
    unfold selectTime LaboratoryFrame.duration LaboratoryExchange.length need
    field_simp
    ring
  refine ⟨by linarith,by linarith,by linarith,?_⟩
  refine lt_trans (show s i+s j+w k < 2*selectTime p l + 2*selectTime p l +
      2*LaboratoryExchange.length l.χ by linarith) ?_
  exact lt_of_mul_lt_mul_left (hn.trans_lt hw) ht.le

theorem roster (K : ℕ) (p : Accuracy) {ε A B : ℝ} (he : 0 < ε) (a : 0 < A) (b : 0 < B)
    (nA nB : ℕ) :
    let q : ℝ := periods p.b
    let χ := speed p A B
    ∃ (d : ℕ) (ρ : ℝ), 0 < d ∧ 0 < ρ ∧ ∀ᶠ C : ℕ in atTop,
      0 < C ∧ raised K d < C ∧ swapRaise < C ∧ 0 < χ ∧
      ∀ (L : ℝ) (hL : 0 < L),
        let l := station K d C (fast a b p).1 hL
        feasible p l (fun _ => selectTime p l) (fun _ => LaboratoryExchange.length χ) ∧
        ∀ δ : ℝ, 0 ≤ δ → δ ≤ χ*ρ → ∀ (s : Fin 4 → ℝ) (w : Fin 2 → ℝ),
          feasible p l s w →
          (∀ i, 0 < s i) ∧ (∀ i, 0 < w i) ∧
          s 0 + s 1 + w 0 + nA*(2*width A nA) < A ∧
          s 2 + s 3 + w 1 + nB*(2*width B nB) < B ∧
          (∑ i, selectorBill K q d C (δ/χ) (χ*s i)) +
            (∑ i, swapBill C (δ/χ) (χ*w i)) < ε := by
  intro q χ
  have hf := fast a b p
  obtain ⟨d,ρ,hd,hr,hf'⟩ := payable K p he
  refine ⟨d,ρ,hd,hr,?_⟩
  filter_upwards [hf'] with C hC
  refine ⟨hC.1,hC.2.1,hC.2.2.1,hf.1,?_⟩
  intro L hL l
  refine ⟨nominal_feasible p l,?_⟩
  intro δ hδ hu s w h
  have t (i j : Fin 4) (k : Fin 2) := pack p l s w h i j k hf.2.1
  have v := pack p l s w h 2 3 1 hf.2.2
  exact ⟨fun i => (t i 0 0).1,fun k => (t 0 0 k).2.2.1,
    by linarith [(t 0 1 0).2.2.2,(guard a nA).2],by linarith [v.2.2.2,(guard b nB).2],
    hC.2.2.2 χ L hf.1 hL δ hδ hu s w h⟩

#print axioms guard
#print axioms proper
#print axioms apart
#print axioms fast
#print axioms pack
#print axioms roster
end SixBirdsBH.Closure.Smoothness.OccupiedWindows
