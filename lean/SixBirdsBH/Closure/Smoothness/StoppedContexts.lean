import SixBirdsBH.Closure.Smoothness.StoppedEndpoints
import SixBirdsBH.Closure.Smoothness.StoppedCollector
import SixBirdsBH.Closure.Smoothness.StoppedPacket
import SixBirdsBH.Closure.Smoothness.NormalProgrammeJointInput

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.StoppedSource
open scoped Matrix Kronecker Matrix.Norms.L2Operator InnerProductSpace
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Replica.Scrambling
open SixBirdsBH.Access SixBirdsBH.Recovery
open Filter
open scoped Topology
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1300000
variable {F R J : Type} [Fintype F] [DecidableEq F] [Fintype R] [DecidableEq R]
    [Fintype J] [DecidableEq J] {n m : ℕ} {d η τ t r : ℝ}

open SixBirdsBH.Instruments
open CompleteSuffix NormalRecordPrices ReadoutReplacements
  CompletedFlaggedBell GroupedBellRecords FilteredPortSource MatchedPortReadouts
  InstalledReadouts NormalProgramme
open SixBirdsBH.Closure.Approximate.SelectedEarlyEstimate
variable {C I O K : Type} [Fintype C] [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    [Fintype K] {N : ℕ}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
open SixBirdsBH.Closure.Approximate.ReceiverClock
open SixBirdsBH.Closure SixBirdsBH.Decoding TemporalProgram TemporalSource
open SixBirdsBH.Architecture.SelectiveTomography
open CoherentSelectorWord NormalFlux OrderedBareHistory HeldDiary
open NormalProgramme.Console
attribute [local instance] Classical.propDecidable readSet readEq spentSet spentEq
variable {L : Fin (1+5+1) → Type} [∀ t, Fintype (L t)] {lim : Limits}
set_option exponentiation.threshold 1200
set_option maxHeartbeats 2600000

/-- The state σ reached with the installed pulses, before calling
the bounded observer, is both the bare readout input and the actual
port factor in the complete six-cell multi-time instrument. -/
theorem six
    (s : ∀ n : ℕ, Trial (Port R) n) (σ y ρ : Density (Port R))
    (hs : Coeff (fun n => (s n).after control) (fun _ => σ.matrix))
    (hy : Coeff (fun n => (s n).after flags) (fun _ => y.matrix))
    (u v : CMatrix (Port R) (Port R) → ℝ)
    (a : Wall (answer y) u (1/2^849))
    (b : Wall u v (1/2^1080))
    (g : HeldDiary.Variation H v (answer ρ) access)
    (e : Resource U V ρ)
    (x : Qubit) (M h : ℝ) (hm : 0 < M)
    (library : ∀ t, L t → inside 1)
    (c : Contexts.Context (schedule 1) 1 (menu L) lim) (hl : lim.length ≤ 16)
    (w : VisibleHistory (report library) c.2.val)
    (DF : Density (Data (Fin 1) J)) :
    let τ := outer (ports σ)
    let X := ((stoppedSource DF (ports σ)).reindex (chart 1 J)).matrix
    ReturnClock M h (1422*M/100000 + M/4000) (h+222*M/100000+M/4000) (M/100) ∧
    serialEarly M (count lim.nativeGates lim.nativeMeasurements lim.infallerPrimitives) < M/4000 ∧
    1199/1620 - 4/250 < mass completedRecords (blocks (test R) σ) ∧
    (2:ℝ)/3 < purity τ.marginalRight ∧ (2:ℝ)/3 < purity τ ∧
    (2:ℝ)/3 < purity (τ.reindex (Equiv.prodComm _ _)).marginalRight ∧
    purity (late τ x) < 15/32 ∧
    c.1.val ≤ 1 ∧ c.2.val.length ≤ 16 ∧
    (addresses c.2.val).Nodup ∧ (∀ j, j ∈ addresses c.2.val → j < 16) ∧
    ((CompiledContexts.family (report library) (waste library) (wires library)
      (portOp library) (idle (schedule 1)) c).withReference (Qubit × J)).branch
      (((),w),()) X =
      ((Instrument.ofChannel (discard (P:=PortIndex 1) c.1.val)).withReference
       (Qubit × J)).branch ()
        (branchFold (fun i =>
          (lower (order:=schedule 1) (a:=c.1.val) (report library) (waste library)
            (wires library) (portOp library) crossed i).withReference (Qubit × J))
          c.2.val w (((Instrument.ofChannel (TemporalSource.prepare (P:=PortIndex 1) c.1.val)
            ).withReference (Qubit × J)).branch () X)) := by
  intro τ X
  obtain ⟨clock,paid,yes,_,p₁,p₂,p₃,p₄⟩ :=
    measured s σ y ρ hs hy u v a b g e x M h hm
      lim.nativeGates lim.nativeMeasurements lim.infallerPrimitives
  have hp := programme crossed c
  have hw := (Contexts.context_admissible (schedule 1) 1 (menu L) lim c).2.1
  exact ⟨clock,paid,yes,p₁,p₂,p₃,p₄,
    Contexts.context_ancilla_bound _ _ _ _ c,hw.trans hl,hp.2.2.1,
    fun j hj => lt_of_lt_of_le (hp.2.2.2.1 j hj) hl,declared library c w X⟩

#print axioms six
end SixBirdsBH.Closure.Smoothness.StoppedSource
