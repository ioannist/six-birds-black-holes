import SixBirdsBH.Closure.Smoothness.RetimedInletLaw

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.NarrowStation.OnMember
open scoped Matrix Kronecker Topology ComplexOrder
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Replica.Scrambling
open SixBirdsBH.Access SixBirdsBH.Recovery SixBirdsBH.Instruments
open ProtectedReader ProtectedReader.Narrow Retimed
open Source Source.Live
open Filter Set
set_option synthInstance.maxSize 2300
set_option maxHeartbeats 2100000
variable {F R J C I Z : Type} [Fintype F] [DecidableEq F] [Fintype R] [DecidableEq R]
    [Fintype J] [DecidableEq J] [Fintype C] [DecidableEq C] [Fintype I] [DecidableEq I]
    [Fintype Z] [DecidableEq Z]

open CompleteSuffix CalibratedCommands JointWordErrors NormalRecordPrices ReadoutReplacements
  CalibratedPulses CompletedFlaggedBell GroupedBellRecords WholeRadiationChart
open SixBirdsBH.Closure.Approximate.SelectedEarlyEstimate
open NormalProgramme NormalProgramme.Console
open SixBirdsBH.Decoding PhysicalProcessor SpectralContact
open SixBirdsBH.Closure TemporalProgram TemporalSource
open SixBirdsBH.Architecture.SelectiveTomography
open Classical
attribute [local instance] readSet readEq spentSet spentEq
open Contexts SixBirdsBH.Access.TerminalField
open HeldDiary SixBirdsBH.Closure.Approximate Mail
namespace Spine
variable {m k : ℕ}

def arrange (e : I ≃ ((F × Far m k) × Z) × J) :
    (R × I) ≃ (((R × F) × Far m k) × Z) × J where
  toFun x := ((((x.1,(e x.2).1.1.1),(e x.2).1.1.2),(e x.2).1.2),(e x.2).2)
  invFun x := (x.1.1.1.1,e.symm (((x.1.1.1.2,x.1.1.2),x.1.2),x.2))
  left_inv x := by simp
  right_inv x := by simp

variable (e : I ≃ ((F × Far m k) × Z) × J) (label : Z → C) (σ : Density (R × I))

def measured : Density (C × (R × F) × Far m k) :=
  collectedAt label (σ.reindex (arrange e))

/-- The diagonal pointer selection only happens at this mark.
On both legs use the actual preimage in the reached matrix, and
sum *all* values of the hidden and ineligible registers. -/
theorem measured_entries (r s : R) (a b : C) (u v : F × Far m k) :
    (reindex (measured e label σ)).matrix ((r,a),u) ((s,b),v) =
      if a=b then ∑ z, if label z = a then
        ∑ j : J, σ.matrix (r,e.symm ((u,z),j)) (s,e.symm ((v,z),j)) else 0
      else 0 := by
  let ρ := σ.reindex (arrange e)
  change ((localRead ((R × F) × Far m k) J label).recorded.apply ρ).matrix
    (a, (r,u.1),u.2) (b, (s,v.1),v.2) = _
  rw [Instrument.recorded_entry]
  let M := localRead ((R × F) × Far m k) J label
  change (if a=b then deliver M ρ.matrix a ((r,u.1),u.2) ((s,v.1),v.2) else 0) = _
  unfold M
  rw [Mail.stopped]
  rfl

theorem measured_native :
    ProtectedReader.native (measured e label σ) =
      deliver (localRead (R × F) (Far m k × J) label)
        ((σ.reindex (arrange e)).reindex rightChart).matrix :=
  now label _

theorem measured_ref (r s : R) :
    (∑ a, ∑ u, (reindex (measured e label σ)).matrix ((r,a),u) ((s,a),u)) =
      ref σ.matrix r s := by
  simp only [measured_entries,if_true]
  rw [Finset.sum_comm]
  change _ = ∑ i : I, σ.matrix (r,i) (s,i)
  rw [← e.symm.sum_comp (fun i => σ.matrix (r,i) (s,i))]
  conv_rhs => rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_comm]
  simp
end Spine

#print axioms Spine.measured_ref
#print axioms Spine.arrange
#print axioms Spine.measured_entries
#print axioms Spine.measured_native
end SixBirdsBH.Closure.Smoothness.NarrowStation.OnMember
