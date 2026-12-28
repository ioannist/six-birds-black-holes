import SixBirdsBH.Closure.Smoothness.OccupiedWindows

/-! Three physical visits for each contact with arbitrary correlations
between the orbital and flavor parts. Every visit has its own clock
deviations. The same choice works on both wings. -/
noncomputable section
namespace SixBirdsBH.Closure.Smoothness.OccupiedWindows
open scoped Real Topology
open Filter FullContactScale CalibratedPulses CalibratedCommands
set_option maxHeartbeats 1500000

def clock (A B : ℝ) (p : Accuracy) := speed p (A/3) (B/3)

theorem speed_pos {A B : ℝ} (a : 0 < A) (b : 0 < B) (p : Accuracy) :
    0 < clock A B p := (OccupiedWindows.fast (by positivity : 0 < A/3)
      (by positivity : 0 < B/3) p).1

theorem three {x : Fin 3 → ℝ} {a : ℝ} (h : ∀ i, x i < a/3) :
    ∑ i, x i < a := by
  have hh := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => h i)
  simpa [show 3*(a/3) = a by ring] using hh

theorem all_sites (K : ℕ) (p : Accuracy) {ε A B : ℝ} (he : 0 < ε) (a : 0 < A) (b : 0 < B)
    (nA nB : ℕ) :
    let q : ℝ := periods p.b
    let χ := clock A B p
    ∃ (d : ℕ) (ρ : ℝ), 0 < d ∧ 0 < ρ ∧ ∀ᶠ C : ℕ in atTop,
      0 < C ∧ raised K d < C ∧ swapRaise < C ∧ 0 < χ ∧
      ∀ (L : ℝ) (hL : 0 < L),
        let l := station K d C (speed_pos a b p) hL
        feasible p l (fun _ => selectTime p l) (fun _ => LaboratoryExchange.length χ) ∧
        ∀ δ : ℝ, 0 ≤ δ → δ ≤ χ*ρ → ∀ (s : Fin 3 → Fin 4 → ℝ) (w : Fin 3 → Fin 2 → ℝ),
          (∀ i, feasible p l (s i) (w i)) →
          (∀ i j, 0 < s i j) ∧ (∀ i j, 0 < w i j) ∧
          (∑ i, (s i 0+s i 1+w i 0+nA*(2*width (A/3) nA))) < A ∧
          (∑ i, (s i 2+s i 3+w i 1+nB*(2*width (B/3) nB))) < B ∧
          (∑ i, ((∑ j, selectorBill K q d C (δ/χ) (χ*s i j)) +
            (∑ j, swapBill C (δ/χ) (χ*w i j)))) < ε := by
  intro q χ
  obtain ⟨d,ρ,hd,hr,hf⟩ := roster K p (by positivity : 0 < ε/3)
    (by positivity : 0 < A/3) (by positivity : 0 < B/3) nA nB
  refine ⟨d,ρ,hd,hr,?_⟩
  filter_upwards [hf] with C hC
  refine ⟨hC.1,hC.2.1,hC.2.2.1,hC.2.2.2.1,?_⟩
  intro L hL l
  obtain ⟨h0,h1⟩ := hC.2.2.2.2 L hL
  refine ⟨h0,?_⟩
  intro δ hδ hu s w h
  have z (i : Fin 3) := h1 δ hδ hu (s i) (w i) (h i)
  exact ⟨fun i => (z i).1,fun i => (z i).2.1,three fun i => (z i).2.2.1,
    three fun i => (z i).2.2.2.1,three fun i => (z i).2.2.2.2⟩

/-- Slot placement by cumulative time, with a strictly positive
gap on both sides. Slots may alternate between slow and fast calls.
No common event duration or synchronization between wings is used. -/
theorem placement {W : ℝ} (l : List ℝ) (hp : ∀ x ∈ l, 0 < x) (h : l.sum < W) :
    ∃ s : Fin l.length → ℝ,
      (∀ i, 0 < s i ∧ s i + l.get i < W) ∧
      ∀ i j, i < j → s i + l.get i < s j := by
  induction l generalizing W with
  | nil => exact ⟨Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  | cons x l ih =>
    let g := (W-x-l.sum)/2
    have hg : 0 < g := by unfold g; rw [List.sum_cons] at h; linarith
    have hl := List.sum_nonneg (fun y hy => (hp y (List.mem_cons_of_mem _ hy)).le)
    have hx := hp x (by simp)
    obtain ⟨s,hs,hh⟩ := ih (fun y hy => hp y (List.mem_cons_of_mem _ hy))
      (show l.sum < W-(g+x) by unfold g; rw [List.sum_cons] at h; linarith)
    refine ⟨Fin.cons g (fun i => g+x+s i),?_,?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp only [Fin.cons_zero,List.get_cons_zero]
        exact ⟨hg,by unfold g; rw [List.sum_cons] at h; linarith⟩
      · simp only [Fin.cons_succ]
        change 0 < g+x+s j ∧ g+x+s j+l.get j < W
        constructor <;> linarith [(hs j).1,(hs j).2]
    · intro i j
      refine Fin.cases ?_ (fun k => ?_) j
      · exact fun hz => (Fin.not_lt_zero i hz).elim
      · refine Fin.cases ?_ (fun a => ?_) i
        · intro _
          simp only [Fin.cons_zero,List.get_cons_zero,Fin.cons_succ]
          linarith [(hs k).1]
        · intro hik
          simp only [Fin.cons_succ]
          change g+x+s a + l.get a < g+x+s k
          linarith [hh a k (Fin.succ_lt_succ_iff.mp hik)]

#print axioms three
#print axioms speed_pos
#print axioms all_sites
#print axioms placement
end SixBirdsBH.Closure.Smoothness.OccupiedWindows
