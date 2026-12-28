import SixBirdsBH.Limits.RecoveryTime.Normalized

/-! UNCHECKED. Genuine conditioned-source saturation and actual recovery
normalized on the same schedule; no identification of their densities. -/
noncomputable section
namespace SixBirdsBH.Limits.RecoveryTime
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2000000
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
open SixBirdsBH.Evaporation.UniformNormalizerChannels SixBirdsBH.Evaporation.FinalChannelSource
open SixBirdsBH.Limits.EarlyClassical SixBirdsBH.Limits.RecoveryFailure
open SixBirdsBH.Limits.Saturation SixBirdsBH.Prediction.OriginalSaturation

theorem normalized_deviation_implies_upper (N B L T : ℕ) (hN:0<N) (hLower:B/2≤T)
    (hdev : |(T : ℝ)/N-(B : ℝ)/(2*N)| >((L+1 : ℕ) : ℝ)/N) :
    upperWindow N B L<T := by
  by_contra hn
  have hhi : T≤(B+1)/2+L := (Nat.le_of_not_gt hn).trans (Nat.min_le_right _ _)
  have hl : B≤2*T+2*(L+1) := by omega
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

theorem finite_saturation_window {X : Type*} [Fintype X] (μ : FiniteLaw X)
    (T : X→ℕ) (N B L : ℕ) (hN:0<N) (hB:0<B)
    (hT:∀x,T x≤N)
    (hLate:∀c,c≤N→B≤2*c→eventMass μ (fun x=>c<T x)≤(1/2 : ℝ)^Nat.dist (2*c) B) :
    eventMass μ (fun x=>upperWindow N B L<T x)≤(1/2 : ℝ)^(2*L) := by
  by_cases hclip:N≤(B+1)/2+L
  · have hu:upperWindow N B L=N := Nat.min_eq_left hclip
    have hh : eventMass μ (fun x=>upperWindow N B L<T x)=0 := by
      unfold eventMass
      apply Finset.sum_eq_zero
      intro x _
      rw [if_neg (by have := hT x;omega)]
    rw [hh]
    positivity
  · have hu:upperWindow N B L=(B+1)/2+L := Nat.min_eq_right (by omega)
    have hc:upperWindow N B L≤N := Nat.min_le_left _ _
    have hl:B≤2*upperWindow N B L := by rw [hu];omega
    apply (hLate _ hc hl).trans
    rw [Nat.dist_eq_sub_of_le_right hl]
    apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
    rw [hu]
    omega

universe u
variable {D F Z : Type u} [Fintype D] [DecidableEq D]
  [Fintype F] [DecidableEq F] [Fintype Z] [DecidableEq Z]
  {n : ℕ} {order : ClassicalWires D F Z≃Fin (n+1)}

theorem original_classical_saturation_normalized (d : D→Bool) (f : F→Bool) (L : ℕ) :
    eventMass (scheduleLaw (order:=order)) (fun x=>
      |(classicalSaturationTime (sampledSchedule x.1 x.2) (by omega) d f : ℝ)/(n+1)-
        ((n+1 : ℕ) : ℝ)/(2*(n+1))| >((L+1 : ℕ) : ℝ)/(n+1))≤(1/2 : ℝ)^(2*L) := by
  have hw := finite_saturation_window (scheduleLaw (order:=order))
    (fun x=>classicalSaturationTime (sampledSchedule x.1 x.2) (by omega) d f)
    (n+1) (n+1) L (by omega) (by omega)
    (fun x=>Nat.le_of_lt (classicalSaturationTime_spec (sampledSchedule x.1 x.2) (by omega) d f).1) (by
      intro c hc hcenter
      exact classical_saturationTime_tail_bound (physicalOrder:=order) d f ⟨c,by omega⟩ hcenter)
  apply (event_mass_mono _ _ _ ?_).trans hw
  intro x hx
  exact normalized_deviation_implies_upper _ _ _ _ (by omega)
    (classical_saturationTime_lower _ d f) (by simpa only [Nat.cast_add,Nat.cast_one] using hx)

theorem original_quantum_saturation_normalized (f : F→Bool) (L : ℕ) :
    eventMass (scheduleLaw (order:=order)) (fun x=>
      |(quantumSaturationTime (sampledSchedule x.1 x.2) f : ℝ)/(n+1)-
        ((n+1+Fintype.card D : ℕ) : ℝ)/(2*(n+1))| >((L+1 : ℕ) : ℝ)/(n+1))≤(1/2 : ℝ)^(2*L) := by
  have hw := finite_saturation_window (scheduleLaw (order:=order))
    (fun x=>quantumSaturationTime (sampledSchedule x.1 x.2) f)
    (n+1) (n+1+Fintype.card D) L (by omega) (by omega)
    (fun x=>(quantumSaturationTime_spec (sampledSchedule x.1 x.2) f).1) (by
      intro c hc hcenter
      exact quantum_saturationTime_tail_bound (physicalOrder:=order) f ⟨c,by omega⟩ hcenter)
  apply (event_mass_mono _ _ _ ?_).trans hw
  intro x hx
  exact normalized_deviation_implies_upper _ _ _ _ (by omega)
    (quantum_saturationTime_lower _ f) (by simpa only [Nat.cast_add,Nat.cast_one] using hx)

#print axioms normalized_deviation_implies_upper
#print axioms finite_saturation_window
#print axioms original_classical_saturation_normalized
#print axioms original_quantum_saturation_normalized
end SixBirdsBH.Limits.RecoveryTime
