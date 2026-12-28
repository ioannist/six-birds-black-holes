import SixBirdsBH.Limits.RecoveryTime.Witness
import SixBirdsBH.Limits.RecoveryFailure.Budget

/-! UNCHECKED. Actual original-source EARLY success upper bounds; the one
cleaned-Z witness is NECESSARY only, never declared sufficient. -/
noncomputable section
open scoped BigOperators
namespace SixBirdsBH.Limits.RecoveryTime
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2000000
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Decoding.PartialCut
open SixBirdsBH.Evaporation.UniformNormalizerChannels SixBirdsBH.Evaporation.FinalChannelSource
open SixBirdsBH.Limits.EarlyClassical SixBirdsBH.Limits.RecoveryFailure
universe u
variable {D F Z : Type u} [Fintype D] [DecidableEq D]
  [Fintype F] [DecidableEq F] [Fintype Z] [DecidableEq Z]

def WitnessEvent (C : PhysicalNormalizerChannel (ClassicalWires D F Z))
    (A : Finset (ClassicalWires D F Z)) (d : D) : Prop :=
  ∃z : Z→ZMod 2,labelImage C (correctedInput (F:=F) d z)∈supportedOn A

def earlyBound (A : Finset (ClassicalWires D F Z)) : ℝ :=
  min 1 ((2^Fintype.card Z : ℕ) *
    (((4^A.card-1 : ℕ) : ℝ)/((4^Fintype.card (ClassicalWires D F Z)-1 : ℕ) : ℝ)))

theorem actual_witness_probability_upper (A : Finset (ClassicalWires D F Z)) (d : D) :
    eventMass uniformChannelLaw (fun C=>WitnessEvent C A d)≤earlyBound A := by
  have hu := finite_union_bound uniformChannelLaw
    (fun (C : PhysicalNormalizerChannel (ClassicalWires D F Z)) (z : Z→ZMod 2)=>
      labelImage C (correctedInput (F:=F) d z)∈supportedOn A)
  have he (z : Z→ZMod 2) := actual_single_support_probability
    (⟨correctedInput (F:=F) d z,corrected_input_nonzero d z⟩ : NonzeroLabel (ClassicalWires D F Z)) A
  simp_rw [he] at hu
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,correction_count] at hu
  exact le_min (event_mass_le_one _ _) hu

variable {n : ℕ} {order : ClassicalWires D F Z≃Fin (n+1)}

theorem original_classical_early_upper (c : EvaporationClock (n+1)) (hc:0<c.val)
    (J : Finset (ClassicalWires D F Z)) (d : D) :
    eventMass (scheduleLaw (order:=order))
      (fun x=>ClassicalSuccess (sampledSchedule x.1 x.2) c J)≤
        earlyBound (accessSet (order:=order) c J) := by
  have hsub (x : PhysicalNormalizerChannel (ClassicalWires D F Z) × SuffixChannels order) :
      ClassicalSuccess (sampledSchedule x.1 x.2) c J →
      WitnessEvent (prefixChannel x.1 x.2 c) (accessSet (order:=order) c J) d := by
    intro hs
    obtain ⟨z,hz⟩ := classical_success_support_witness _ c J hs d
    exact ⟨z,by rw [prefix_label_image]; exact hz⟩
  have hl := eventMass_push (scheduleLaw (order:=order))
    (fun x=>prefixChannel x.1 x.2 c) (fun C=>WitnessEvent C (accessSet (order:=order) c J) d)
  rw [prefix_channel_marginal c hc] at hl
  exact (event_mass_mono _ _ _ hsub).trans (hl.symm.le.trans (actual_witness_probability_upper _ d))

theorem original_quantum_early_upper (c : EvaporationClock (n+1)) (hc:0<c.val)
    (J : Finset (ClassicalWires D F Z)) (d : D) :
    eventMass (scheduleLaw (order:=order))
      (fun x=>CoherentSuccess (sampledSchedule x.1 x.2) c J)≤
        earlyBound (accessSet (order:=order) c J) := by
  have hsub (x : PhysicalNormalizerChannel (ClassicalWires D F Z) × SuffixChannels order) :
      CoherentSuccess (sampledSchedule x.1 x.2) c J →
      WitnessEvent (prefixChannel x.1 x.2 c) (accessSet (order:=order) c J) d := by
    intro hs
    obtain ⟨z,hz⟩ := coherent_success_support_witness _ c J hs d
    exact ⟨z,by rw [prefix_label_image]; exact hz⟩
  have hl := eventMass_push (scheduleLaw (order:=order))
    (fun x=>prefixChannel x.1 x.2 c) (fun C=>WitnessEvent C (accessSet (order:=order) c J) d)
  rw [prefix_channel_marginal c hc] at hl
  exact (event_mass_mono _ _ _ hsub).trans (hl.symm.le.trans (actual_witness_probability_upper _ d))

#print axioms actual_witness_probability_upper
#print axioms original_classical_early_upper
#print axioms original_quantum_early_upper
end SixBirdsBH.Limits.RecoveryTime
