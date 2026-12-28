import SixBirdsBH.Limits.RecoveryTime.Saturation

/-! UNCHECKED. Actual finite joint normalized profiles, on one retained
schedule. Centers/source roles differ; strict ordering is not inferred. -/
noncomputable section
namespace SixBirdsBH.Limits.RecoveryTime
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2000000
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
open SixBirdsBH.Evaporation.UniformNormalizerChannels SixBirdsBH.Evaporation.FinalChannelSource
open SixBirdsBH.Limits.EarlyClassical SixBirdsBH.Limits.RecoveryFailure
open SixBirdsBH.Prediction.OriginalSaturation
universe u
variable {D F Z : Type u} [Fintype D] [DecidableEq D]
  [Fintype F] [DecidableEq F] [Fintype Z] [DecidableEq Z]
  {n : ℕ} {order : ClassicalWires D F Z≃Fin (n+1)}

theorem original_classical_joint_normalized (d0 : D) (d : D→Bool) (f : F→Bool) (L : ℕ) :
    eventMass (scheduleLaw (order:=order)) (fun x=>
      (|(descriptiveCollapseTime (sampledSchedule x.1 x.2) : ℝ)/(n+1)-
        ((n+1+Fintype.card D+Fintype.card F : ℕ) : ℝ)/(2*(n+1))| >
          ((L+1 : ℕ) : ℝ)/(n+1)) ∨
      (|(classicalSaturationTime (sampledSchedule x.1 x.2) (by omega) d f : ℝ)/(n+1)-
        ((n+1 : ℕ) : ℝ)/(2*(n+1))| >((L+1 : ℕ) : ℝ)/(n+1)))≤3*(1/2 : ℝ)^(2*L) := by
  apply (event_mass_or_le (scheduleLaw (order:=order)) _ _).trans
  have hr := original_classical_normalized_profile (order:=order) d0 L
  have hs := original_classical_saturation_normalized (order:=order) d f L
  linarith

theorem original_quantum_joint_normalized (d0 : D) (f : F→Bool) (L : ℕ) :
    eventMass (scheduleLaw (order:=order)) (fun x=>
      (|(coherentCollapseTime (sampledSchedule x.1 x.2) : ℝ)/(n+1)-
        ((n+1+Fintype.card D+Fintype.card F : ℕ) : ℝ)/(2*(n+1))| >
          ((L+1 : ℕ) : ℝ)/(n+1)) ∨
      (|(quantumSaturationTime (sampledSchedule x.1 x.2) f : ℝ)/(n+1)-
        ((n+1+Fintype.card D : ℕ) : ℝ)/(2*(n+1))| >((L+1 : ℕ) : ℝ)/(n+1)))≤3*(1/2 : ℝ)^(2*L) := by
  apply (event_mass_or_le (scheduleLaw (order:=order)) _ _).trans
  have hr := original_quantum_normalized_profile (order:=order) d0 L
  have hs := original_quantum_saturation_normalized (order:=order) f L
  linarith

/-- Operational and descriptive collapse times were independently proved
identical; the same actual normalized classical profile uses either one. -/
theorem original_operational_normalized_profile (d : D) (L : ℕ) :
    eventMass (scheduleLaw (order:=order)) (fun x=>
      |(operationalCollapseTime (sampledSchedule x.1 x.2) : ℝ)/(n+1)-
        ((n+1+Fintype.card D+Fintype.card F : ℕ) : ℝ)/(2*(n+1))| >
          ((L+1 : ℕ) : ℝ)/(n+1))≤2*(1/2 : ℝ)^(2*L) := by
  simpa only [←classical_collapse_times_equal] using original_classical_normalized_profile (order:=order) d L

#print axioms original_classical_joint_normalized
#print axioms original_quantum_joint_normalized
#print axioms original_operational_normalized_profile
end SixBirdsBH.Limits.RecoveryTime
