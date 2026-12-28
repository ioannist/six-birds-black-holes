import SixBirdsBH.Closure.Smoothness.JTFullHistory

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.JTCollector
open scoped Matrix Kronecker Matrix.Norms.L2Operator InnerProductSpace
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Replica.Scrambling
open SixBirdsBH.Access SixBirdsBH.Recovery
open Filter
open scoped Topology
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1300000
variable {F R J : Type} [Fintype F] [DecidableEq F] [Fintype R] [DecidableEq R]
    [Fintype J] [DecidableEq J] {n m : ℕ} {d η τ t r : ℝ}
open ProtectedSlots OccupiedNativeInlet OccupiedBank OccupiedContact
open OccupiedRecordReturn ProtectedRecovery CompletedFlaggedBell
open NormalRecordPrices NormalRecordExtension NormalRecordRestriction
open SixBirdsBH.Closure.Approximate.SelectedEarlyEstimate
open ProtectedChartReturn HeldDiary
variable {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
open SixBirdsBH.Instruments

open SixBirdsBH.Closure SixBirdsBH.Decoding TemporalProgram TemporalSource
open SixBirdsBH.Architecture.SelectiveTomography
open NormalProgramme NormalProgramme.Console
attribute [local instance] Classical.propDecidable

namespace Gauge
variable {cap : ℕ} {lim : Limits}
    {L : Fin (1+5+1) → Type} [∀ t, Fintype (L t)]
    (g : ∀ t, L t → inside 1)
    (c : Contexts.Context (schedule 1) cap (menu L) lim)

attribute [local instance] readSet readEq spentSet spentEq
abbrev Wires := PortIndex 1
def onSource (R : Type) (a : ℕ) (x : R × Basis Wires) : Parities (Wires ⊕ Fin a) :=
  Sum.elim x.2 (fun _ => 0)
def onBank (R : Type) (a : ℕ) (x : R × Physical Wires a) : Parities (Wires ⊕ Fin a) :=
  x.2

/-- Two local modes per mobile wire and per actual fresh qubit.
A pool gauge is present already in the input, with idle data parity
zero. Ref is not in the parity function. The trace is taken only after
the full physical chronology, including both pool boundaries. -/
theorem six (h : VisibleHistory (report g) c.2.val)
    (X : Mat ((R × Basis Wires) × Parities (Wires ⊕ Fin c.1.val))) :
    let a := onSource R c.1.val
    let b := onBank R c.1.val
    forget a
      ((install b a ((Instrument.ofChannel (discard (P:=Wires) c.1.val)).withReference R)).branch ()
        (branchFold (fun i => install b b
          ((lower (order:=schedule 1) (a:=c.1.val) (report g) (waste g) (wires g) (portOp g)
            crossed i).withReference R))
          c.2.val h
          ((install a b ((Instrument.ofChannel
            (TemporalSource.prepare (P:=Wires) c.1.val)).withReference R)).branch () X))) =
    ((CompiledContexts.family (report g) (waste g) (wires g) (portOp g) (idle (schedule 1)) c
      ).withReference R).branch (((),h),()) (forget a X) := by
  intro a b
  rw [record,every,record,declared]

/-- Every single-wire identification in the above chart is the
actual two-mode signed basis used by the held decoder, in both sectors. -/
theorem one_cell (x y p q : Qubit) :
    columns (J:=Unit) (fun u _ => u) (x,fun _ => p) (y,fun _ => q) =
      basis (x,p) (y,q) := by
  fin_cases x <;> fin_cases y <;> fin_cases p <;> fin_cases q <;>
    norm_num [columns,sign,place,basis,Prod.ext_iff,funext_iff] <;> decide

theorem thermal (p q : Rail → H)
    (h : (∑ i, ‖p i‖^2) + (∑ i, ‖q i‖^2) = 2*(8:ℝ)+8) :
    strength 8 = 24 ∧ (∑ i, ‖p i‖^2) ≤ strength 8 ∧
    squeeze 8 * Real.sqrt (8 * 24) ≤ price := by
  have he : strength 8 = 24 := by norm_num [strength]
  have hz : 0 ≤ ∑ i, ‖q i‖^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  exact ⟨he,by linarith,he ▸ (tuned 8).2.1⟩
end Gauge

#print axioms Gauge.onSource
#print axioms Gauge.onBank
#print axioms Gauge.six
#print axioms Gauge.one_cell
#print axioms Gauge.thermal
end SixBirdsBH.Closure.Smoothness.JTCollector
