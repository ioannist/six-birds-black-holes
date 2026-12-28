import SixBirdsBH.Prediction.OriginalSaturation
import SixBirdsBH.Limits.EarlyClassical.Second
import SixBirdsBH.Evaporation.FinalChannelSource.Entropy

/-! UNCHECKED until focused receipt. SAME final physical channel is fixed
before the TWO original diary inputs and their ONE recovery measurement. -/
noncomputable section
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Limits.EarlyClassical
attribute [local instance] Classical.propDecidable
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Prediction
open SixBirdsBH.Decoding.PartialCut SixBirdsBH.Evaporation.UniformNormalizerChannels
open SixBirdsBH.Evaporation.GeneratorFaithfulness
open SixBirdsBH.Evaporation.FinalChannelSource SixBirdsBH.Prediction.OriginalSaturation
variable {P E : Type*} [Fintype P] [DecidableEq P] [Fintype E] [DecidableEq E]
  {n : ℕ} {order : P≃Fin (n+1)}

theorem selected_radiation_final (S : LegalSchedule order) (c : EvaporationClock (n+1))
    (ρ : Density (Basis P×Basis E)) :
    selectedDensity (radiationSet (order:=order) c) (S.state ρ c.val)=
      selectedDensity (radiationSet (order:=order) c) (S.state ρ (n+1)) := by
  apply density_reindex_injective (wireBasisEquiv (radiationSelection c))
  rw [selected_radiation_return,selected_radiation_return]
  have h := congrArg radiationPart (all_clock_final_return S ρ c.val (by have := c.isLt; omega))
  simpa only [retained_radiation_return] using h

variable {Z : Type*} [Fintype Z] [DecidableEq Z]
  {physicalOrder : EarlyWires Z≃Fin (n+1)}

def finalAccess (C : PhysicalNormalizerChannel (EarlyWires Z)) (c : EvaporationClock (n+1))
    (d : Unit→Bool) (f : Fin 0→Bool) :=
  (evolvedAtCut (physicalAccessWires (accessSet (order:=physicalOrder) c ∅))
    (channelWord C) (classicalConditioned (Z:=Z) d f)).marginalRight

/-- Pointwise catalogue-family return, with one C chosen BEFORE d,f. This
comes from actual all-clock source equality, not two separate marginal laws. -/
theorem sampled_classical_final_return (C : PhysicalNormalizerChannel (EarlyWires Z))
    (tail : SuffixChannels physicalOrder) (c : EvaporationClock (n+1)) :
    ∀ (d : Unit→Bool) (f : Fin 0→Bool),
      classicalAccessDensity (sampledSchedule C tail) c ∅ d f=
        finalAccess (physicalOrder:=physicalOrder) (finalChannel C tail) c d f := by
  intro d f
  let S := sampledSchedule C tail
  have hphys : (classicalConditioned (Z:=Z) d f).encode (S.cumulative (n+1))
      (S.cumulative_isClifford _).1=
    (classicalConditioned (Z:=Z) d f).encode (cliffordCircuitMatrix (channelWord (finalChannel C tail)))
      (cliffordCircuit_isClifford _).1 := by
    apply density_ext
    have h := congrArg (fun D : PhysicalNormalizerChannel (EarlyWires Z)=>
      D.val (classicalConditioned (Z:=Z) d f).matrix) (channelWord_channel (finalChannel C tail))
    change conjugate (cliffordCircuitMatrix (channelWord (finalChannel C tail)))
      (classicalConditioned d f).matrix=conjugate (S.cumulative (n+1)) (classicalConditioned d f).matrix at h
    exact h.symm
  change classicalAccessDensity S c ∅ d f=_
  unfold classicalAccessDensity scheduleAccessDensity finalAccess
  rw [SixBirdsBH.Recovery.accessSet_empty (order:=physicalOrder) c]
  rw [selected_radiation_final S c,classicalScheduleInitial,S.state_tensor,selected_product_marginal,hphys]
  unfold evolvedAtCut
  have hc : cutBasisEquiv (physicalAccessWires (radiationSet (order:=physicalOrder) c))=
      physicalSelectionChart (radiationSet (order:=physicalOrder) c) := by
    apply Equiv.ext
    intro a
    rfl
  rw [hc]

/-- Actual final-C witness gives opposite current eigenvalues on BOTH
original diary inputs, then descriptive and physical operational recovery. -/
theorem sampled_witness_classical_success (C : PhysicalNormalizerChannel (EarlyWires Z))
    (tail : SuffixChannels physicalOrder) (c : EvaporationClock (n+1)) (b : Z→Bool)
    (hs:labelImage (finalChannel C tail) (witnessPauli b).binary∈
      supportedOn (accessSet (order:=physicalOrder) c ∅)) :
    ClassicalSuccess (sampledSchedule C tail) c ∅ := by
  have hs' : (pauliAfter (channelWord (finalChannel C tail)) (witnessPauli b)).binary∈
      supportedOn (accessSet (order:=physicalOrder) c ∅) := by
    simpa only [labelImage,wordBinary_actual] using hs
  have heig (d : Unit→Bool) (f : Fin 0→Bool) :
      (accessPauli (accessSet (order:=physicalOrder) c ∅)
        (pauliAfter (channelWord (finalChannel C tail)) (witnessPauli b))).matrix *
        (finalAccess (physicalOrder:=physicalOrder) (finalChannel C tail) c d f).matrix=
      (if d () then (-1 : ℂ) else 1) •
        (finalAccess (physicalOrder:=physicalOrder) (finalChannel C tail) c d f).matrix :=
    access_pauli_left_eigen _ _ _ _ _ hs' (witness_source_eigen b d f)
  intro a a' he
  dsimp only at he
  rw [sampled_classical_final_return C tail c a.1 a.2,
    sampled_classical_final_return C tail c a'.1 a'.2] at he
  have h1 := heig a.1 a.2
  have h2 := heig a'.1 a'.2
  rw [he] at h1
  have hh := congrArg Matrix.trace (h1.symm.trans h2)
  simp only [Matrix.trace_smul,
    (finalAccess (physicalOrder:=physicalOrder) (finalChannel C tail) c a'.1 a'.2).trace_one,
    smul_eq_mul,mul_one] at hh
  funext u
  cases u
  cases ha:a.1 () <;> cases hb:a'.1 ()
  all_goals first | rfl | norm_num [ha,hb] at hh

theorem sampled_witness_operational_zero (C : PhysicalNormalizerChannel (EarlyWires Z))
    (tail : SuffixChannels physicalOrder) (c : EvaporationClock (n+1)) (b : Z→Bool)
    (hs:labelImage (finalChannel C tail) (witnessPauli b).binary∈
      supportedOn (accessSet (order:=physicalOrder) c ∅)) :
    operationalBudget (sampledSchedule C tail) c=0 := by
  rw [←classical_budgets_equal,descriptiveBudget_zero_iff]
  exact sampled_witness_classical_success C tail c b hs

#print axioms selected_radiation_final
#print axioms sampled_classical_final_return
#print axioms sampled_witness_classical_success
#print axioms sampled_witness_operational_zero
end SixBirdsBH.Limits.EarlyClassical
