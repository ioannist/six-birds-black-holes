import SixBirdsBH.Limits.RecoveryTime.Window

/-! UNCHECKED. Finite normalized recovery profiles with explicit rounding
and clipping. No limit coupling across sizes or sampler is assumed. -/
noncomputable section
namespace SixBirdsBH.Limits.RecoveryTime
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2000000
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
open SixBirdsBH.Evaporation.UniformNormalizerChannels SixBirdsBH.Evaporation.FinalChannelSource
open SixBirdsBH.Limits.EarlyClassical SixBirdsBH.Limits.RecoveryFailure

theorem normalized_deviation_implies_window (N B L T : ℕ) (hN:0<N)
    (hdev : |(T : ℝ)/N-(B : ℝ)/(2*N)| >((L+1 : ℕ) : ℝ)/N) :
    T≤lowerWindow B L ∨ upperWindow N B L<T := by
  by_contra hn
  have hlo : lowerWindow B L<T := by omega
  have hhi : T≤upperWindow N B L := by omega
  have hhi' : T≤(B+1)/2+L := hhi.trans (Nat.min_le_right _ _)
  have hl : B≤2*T+2*(L+1) := by dsimp [lowerWindow] at hlo;omega
  have hu : 2*T≤B+2*(L+1) := by omega
  have hlR : (B : ℝ)≤2*(T : ℝ)+2*((L+1 : ℕ) : ℝ) := by exact_mod_cast hl
  have huR : 2*(T : ℝ)≤(B : ℝ)+2*((L+1 : ℕ) : ℝ) := by exact_mod_cast hu
  have hab : |2*(T : ℝ)-(B : ℝ)|≤2*((L+1 : ℕ) : ℝ) := abs_le.mpr ⟨by linarith,by linarith⟩
  have hNr : (0 : ℝ)<N := by exact_mod_cast hN
  have he : (T : ℝ)/N-(B : ℝ)/(2*N)=(2*(T : ℝ)-B)/(2*N) := by field_simp
  have hc : |(T : ℝ)/N-(B : ℝ)/(2*N)|≤((L+1 : ℕ) : ℝ)/N := by
    rw [he,abs_div,abs_of_pos (by positivity : (0 : ℝ)<2*N)]
    apply (div_le_div_iff₀ (by positivity) hNr).2
    nlinarith [mul_le_mul_of_nonneg_right hab hNr.le]
  exact (not_lt_of_ge hc) hdev

universe u
variable {D F Z : Type u} [Fintype D] [DecidableEq D]
  [Fintype F] [DecidableEq F] [Fintype Z] [DecidableEq Z]
  {n : ℕ} {order : ClassicalWires D F Z≃Fin (n+1)}

theorem original_classical_normalized_profile (d : D) (L : ℕ) :
    eventMass (scheduleLaw (order:=order)) (fun x=>
      |(descriptiveCollapseTime (sampledSchedule x.1 x.2) : ℝ)/(n+1)-
        ((n+1+Fintype.card D+Fintype.card F : ℕ) : ℝ)/(2*(n+1))| >
          ((L+1 : ℕ) : ℝ)/(n+1))≤2*(1/2 : ℝ)^(2*L) := by
  apply (event_mass_mono _ _ _ ?_).trans (original_classical_window (order:=order) d L)
  intro x hx
  exact normalized_deviation_implies_window _ _ _ _ (by omega) (by simpa only [Nat.cast_add,Nat.cast_one] using hx)

theorem original_quantum_normalized_profile (d : D) (L : ℕ) :
    eventMass (scheduleLaw (order:=order)) (fun x=>
      |(coherentCollapseTime (sampledSchedule x.1 x.2) : ℝ)/(n+1)-
        ((n+1+Fintype.card D+Fintype.card F : ℕ) : ℝ)/(2*(n+1))| >
          ((L+1 : ℕ) : ℝ)/(n+1))≤2*(1/2 : ℝ)^(2*L) := by
  apply (event_mass_mono _ _ _ ?_).trans (original_quantum_window (order:=order) d L)
  intro x hx
  exact normalized_deviation_implies_window _ _ _ _ (by omega) (by simpa only [Nat.cast_add,Nat.cast_one] using hx)

#print axioms normalized_deviation_implies_window
#print axioms original_classical_normalized_profile
#print axioms original_quantum_normalized_profile
end SixBirdsBH.Limits.RecoveryTime
