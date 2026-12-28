import SixBirdsBH.Closure.Smoothness.FullContactScale

/-! The proper clock may have different deviations on each wing and
each stroke. Charge comparison to the laboratory reference at the actual
duration. Its subsequent change to nominal is already a finite Issued
replacement. The two errors are never confused. -/
noncomputable section
open scoped Real Topology
namespace SixBirdsBH.Closure.Smoothness.FullContactScale
open Filter CalibratedPulses CalibratedCommands
set_option maxHeartbeats 1300000

def selectorBill (K : ℕ) (q d C δ t : ℝ) :=
  slow K q d t + action (raised K d) (rate K q d) C t δ

def swapBill (C δ t : ℝ) := action swapRaise swapRate C t δ

def station (K d C : ℕ) {χ L : ℝ} (hc : 0 < χ) (hL : 0 < L) : Lab :=
  ⟨C,2*d^2,K+10,χ,L,hc,hL⟩

def feasible (p : Accuracy) (l : Lab) (s : Fin 4 → ℝ) (w : Fin 2 → ℝ) :=
  (∀ i, |s i - selectTime p l| ≤ selectWidth p l) ∧
  ∀ i, |w i - LaboratoryExchange.length l.χ| ≤ swapWidth p l

theorem times (p : Accuracy) (l : Lab) {s : Fin 4 → ℝ} {w : Fin 2 → ℝ}
    (h : feasible p l s w) :
    (∀ i, 0 ≤ l.χ * s i ∧ l.χ * s i ≤ spanTime (periods p.b)) ∧
      ∀ i, 0 ≤ l.χ * w i ∧ l.χ * w i ≤ spanTime (periods p.b) := by
  obtain ⟨_,hs,_,_,hw,_⟩ := guards p l
  have hc := l.strength
  have hq : (0:ℝ) < periods p.b := by exact_mod_cast (period_budget p.pos).1
  have he : l.χ * selectTime p l = π * periods p.b := by
    unfold selectTime LaboratoryFrame.duration
    field_simp
  have hu : l.χ * LaboratoryExchange.length l.χ = 1000*π := by
    unfold LaboratoryExchange.length
    field_simp
    ring
  constructor
  · intro i
    have ht := abs_le.mp (h.1 i)
    refine ⟨mul_nonneg hc.le (by linarith),?_⟩
    have hb := mul_le_mul_of_nonneg_left (show s i ≤ 2*selectTime p l by linarith) hc.le
    unfold spanTime
    linarith [Real.pi_pos]
  · intro i
    have ht := abs_le.mp (h.2 i)
    refine ⟨mul_nonneg hc.le (by linarith),?_⟩
    have hb := mul_le_mul_of_nonneg_left
      (show w i ≤ 2*LaboratoryExchange.length l.χ by linarith) hc.le
    unfold spanTime
    linarith [Real.pi_pos,mul_pos Real.pi_pos hq]

theorem payable (K : ℕ) (p : Accuracy) {ε : ℝ} (he : 0 < ε) :
    let q : ℝ := periods p.b
    ∃ (d : ℕ) (ρ : ℝ), 0 < d ∧ 0 < ρ ∧ ∀ᶠ C : ℕ in atTop,
      0 < C ∧ raised K d < C ∧ swapRaise < C ∧
      ∀ (χ L : ℝ) (hc : 0 < χ) (hL : 0 < L),
        let l := station K d C hc hL
        ∀ δ : ℝ, 0 ≤ δ → δ ≤ χ*ρ → ∀ (s : Fin 4 → ℝ) (w : Fin 2 → ℝ),
          feasible p l s w →
          (∑ i, selectorBill K q d C (δ/χ) (χ*s i)) +
            (∑ i, swapBill C (δ/χ) (χ*w i)) < ε := by
  intro q
  have hq : 0 < q := by unfold q; exact_mod_cast (period_budget p.pos).1
  obtain ⟨d,hd,hs⟩ := choose K hq he
  refine ⟨d,ε/(48*spanTime q),hd,by unfold spanTime; positivity,?_⟩
  filter_upwards [hs] with C hC
  refine ⟨hC.1,hC.2.1,hC.2.2.1,?_⟩
  intro χ L hc hL l δ hδ hu s w h
  obtain ⟨a,b⟩ := times p l h
  obtain ⟨h1,h2⟩ := hC.2.2.2 (δ/χ) (div_nonneg hδ hc.le)
    ((div_le_iff₀ hc).mpr (by rwa [mul_comm]))
  have hf : (∑ i, selectorBill K q d C (δ/χ) (χ*s i)) ≤ ∑ _ : Fin 4, ε/8 :=
    Finset.sum_le_sum fun i _ => (h1 _ (a i).1 (a i).2).le
  have hg : (∑ i, swapBill C (δ/χ) (χ*w i)) ≤ ∑ _ : Fin 2, ε/8 :=
    Finset.sum_le_sum fun i _ => (h2 _ (b i).1 (b i).2).le
  refine (add_le_add hf hg).trans_lt ?_
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  linarith

theorem nominal_feasible (p : Accuracy) (l : Lab) :
    feasible p l (fun _ => selectTime p l) (fun _ => LaboratoryExchange.length l.χ) := by
  obtain ⟨h1,_,_,h2,_,_⟩ := guards p l
  simp [feasible,h1.le,h2.le]

#print axioms times
#print axioms payable
#print axioms nominal_feasible
end SixBirdsBH.Closure.Smoothness.FullContactScale
