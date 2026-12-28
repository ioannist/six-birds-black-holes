import SixBirdsBH.Limits.RecoveryTime.Boundary
import SixBirdsBH.Limits.RecoveryTime.Finite
import SixBirdsBH.Limits.RecoveryTime.Joint

/-! UNCHECKED. Explicit rounded/clipped integer windows for actual recovery
minima. Generic weighted step is followed by actual-source instantiations. -/
noncomputable section
open scoped BigOperators
namespace SixBirdsBH.Limits.RecoveryTime
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2000000
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
open SixBirdsBH.Evaporation.UniformNormalizerChannels SixBirdsBH.Evaporation.FinalChannelSource
open SixBirdsBH.Limits.EarlyClassical SixBirdsBH.Limits.RecoveryFailure

/-- These are comparison thresholds only, not definitions of collapse time.
Even/odd B uses floor/ceiling explicitly and the upper threshold clips at N. -/
def lowerWindow (B L : ℕ) := B/2-L
def upperWindow (N B L : ℕ) := min N ((B+1)/2+L)

theorem finite_time_window {X : Type*} [Fintype X] (μ : FiniteLaw X)
    (T : X→ℕ) (N B L : ℕ) (hB:0<B) (hBN:B≤2*N)
    (hT:∀x,0<T x∧T x≤N)
    (hEarly:∀c,0<c→c≤N→2*c≤B→eventMass μ (fun x=>T x≤c)≤(1/2 : ℝ)^(B-2*c))
    (hLate:∀c,0<c→c≤N→B≤2*c→eventMass μ (fun x=>c<T x)≤(1/2 : ℝ)^(2*c-B)) :
    eventMass μ (fun x=>T x≤lowerWindow B L ∨ upperWindow N B L<T x)≤
      2*(1/2 : ℝ)^(2*L) := by
  have hE : eventMass μ (fun x=>T x≤lowerWindow B L)≤(1/2 : ℝ)^(2*L) := by
    by_cases hz:lowerWindow B L=0
    · have hh : eventMass μ (fun x=>T x≤lowerWindow B L)=0 := by
        unfold eventMass
        apply Finset.sum_eq_zero
        intro x _
        rw [if_neg (by have := (hT x).1; omega)]
      rw [hh]
      positivity
    · have hp:0<lowerWindow B L := by omega
      have hc:lowerWindow B L≤N := by dsimp [lowerWindow];omega
      have he:2*lowerWindow B L≤B := by dsimp [lowerWindow];omega
      apply (hEarly _ hp hc he).trans
      apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
      dsimp [lowerWindow] at hp ⊢
      omega
  have hL : eventMass μ (fun x=>upperWindow N B L<T x)≤(1/2 : ℝ)^(2*L) := by
    by_cases hclip:N≤(B+1)/2+L
    · have hu:upperWindow N B L=N := Nat.min_eq_left hclip
      have hh : eventMass μ (fun x=>upperWindow N B L<T x)=0 := by
        unfold eventMass
        apply Finset.sum_eq_zero
        intro x _
        rw [if_neg (by have := (hT x).2;omega)]
      rw [hh]
      positivity
    · have hu:upperWindow N B L=(B+1)/2+L := Nat.min_eq_right (by omega)
      have hp:0<upperWindow N B L := by rw [hu];omega
      have hc:upperWindow N B L≤N := Nat.min_le_left _ _
      have hl:B≤2*upperWindow N B L := by rw [hu];omega
      apply (hLate _ hp hc hl).trans
      apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
      rw [hu]
      omega
  have hu := event_mass_or_le μ (fun x=>T x≤lowerWindow B L) (fun x=>upperWindow N B L<T x)
  linarith

universe u
variable {D F Z : Type u} [Fintype D] [DecidableEq D]
  [Fintype F] [DecidableEq F] [Fintype Z] [DecidableEq Z]
  {n : ℕ} {order : ClassicalWires D F Z≃Fin (n+1)}

theorem original_classical_window (d : D) (L : ℕ) :
    eventMass (scheduleLaw (order:=order)) (fun x=>
      descriptiveCollapseTime (sampledSchedule x.1 x.2)≤
        lowerWindow (n+1+Fintype.card D+Fintype.card F) L ∨
      upperWindow (n+1) (n+1+Fintype.card D+Fintype.card F) L<
        descriptiveCollapseTime (sampledSchedule x.1 x.2))≤2*(1/2 : ℝ)^(2*L) := by
  have hN : Fintype.card (ClassicalWires D F Z)=n+1 := by simpa using Fintype.card_congr order
  have hcard:Fintype.card D+Fintype.card F≤n+1 := by
    simp only [ClassicalWires,Fintype.card_sum] at hN
    omega
  apply finite_time_window _ _ (n+1) _ L (by omega) (by omega)
  · intro x
    exact ⟨(nonempty_diary_positive_times _ d).1,descriptiveCollapseTime_bound _⟩
  · intro c hc hcn hce
    exact original_classical_time_early (order:=order) ⟨c,by omega⟩ hc d hce
  · intro c hc hcn hcl
    exact original_classical_time_late (order:=order) ⟨c,by omega⟩ hc hcl

theorem original_quantum_window (d : D) (L : ℕ) :
    eventMass (scheduleLaw (order:=order)) (fun x=>
      coherentCollapseTime (sampledSchedule x.1 x.2)≤
        lowerWindow (n+1+Fintype.card D+Fintype.card F) L ∨
      upperWindow (n+1) (n+1+Fintype.card D+Fintype.card F) L<
        coherentCollapseTime (sampledSchedule x.1 x.2))≤2*(1/2 : ℝ)^(2*L) := by
  have hN : Fintype.card (ClassicalWires D F Z)=n+1 := by simpa using Fintype.card_congr order
  have hcard:Fintype.card D+Fintype.card F≤n+1 := by
    simp only [ClassicalWires,Fintype.card_sum] at hN
    omega
  apply finite_time_window _ _ (n+1) _ L (by omega) (by omega)
  · intro x
    exact ⟨(nonempty_diary_positive_times _ d).2.2,coherentCollapseTime_bound _⟩
  · intro c hc hcn hce
    exact original_quantum_time_early (order:=order) ⟨c,by omega⟩ hc d hce
  · intro c hc hcn hcl
    exact original_quantum_time_late (order:=order) ⟨c,by omega⟩ hc hcl

#print axioms finite_time_window
#print axioms original_classical_window
#print axioms original_quantum_window
end SixBirdsBH.Limits.RecoveryTime
