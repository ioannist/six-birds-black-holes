import SixBirdsBH.Closure.Smoothness.JTFixedMember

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

open FinitePlan

/-- Input on all physical gauge sectors, with a possibly
mixed gauge and all logical reference factors left in place. -/
def start (a : F → Parities J) (X : Mat F) (γ : Density (Parities J)) :=
  columns a * (X ⊗ₖ γ.matrix) * (columns a)ᴴ

theorem read_start (a : F → Parities J) (X : Mat F) (γ : Density (Parities J)) :
    forget a (start a X γ) = X := by
  simp only [forget,start,Matrix.mul_assoc,← Matrix.mul_assoc (columns a)ᴴ (columns a),
    (unit a).1,Matrix.one_mul,Matrix.mul_one]
  ext i j
  simp only [partialTraceRight,Matrix.kronecker_apply,← Finset.mul_sum]
  change X i j * γ.matrix.trace = _
  rw [γ.trace_one,mul_one]

abbrev Record := CompiledContexts.Outcome (report g) c

def lab (X : Mat ((R × Basis Wires) × Parities (Wires ⊕ Fin c.1.val))) :
    CQ (Record g c) (R × Basis Wires) := fun y =>
    let a := onSource R c.1.val
    let b := onBank R c.1.val
    forget a
      ((install b a ((Instrument.ofChannel (discard (P:=Wires) c.1.val)).withReference R)).branch ()
        (branchFold (fun i => install b b
          ((lower (order:=schedule 1) (a:=c.1.val) (report g) (waste g) (wires g) (portOp g)
            crossed i).withReference R))
          c.2.val y.1.2
          ((install a b ((Instrument.ofChannel
            (TemporalSource.prepare (P:=Wires) c.1.val)).withReference R)).branch () X)))

def target (X : Mat (R × Basis Wires)) : CQ (Record g c) (R × Basis Wires) := fun y =>
    ((CompiledContexts.family (report g) (waste g) (wires g) (portOp g) (idle (schedule 1)) c
      ).withReference R).branch y X

theorem restore (X : Mat ((R × Basis Wires) × Parities (Wires ⊕ Fin c.1.val))) :
    lab g c X = target g c (forget (onSource R c.1.val) X) := by
  funext y
  rcases y with ⟨⟨⟨⟩,h⟩,⟨⟩⟩
  exact six g c h X

/-- The measured hybrid endpoints use the very same record
alphabet. No comparison matrix, private history identification,
test extension or positive probability of an outcome is requested. -/
theorem whole {P : Rules} {s : ℕ → ℕ} {N : ℝ} (hs : Fits P s n (margin N))
    (X : Mat ((R × Basis Wires) × Parities (Wires ⊕ Fin c.1.val)))
    (Y : CQ (Record g c) (R × Basis Wires))
    (z : Trial H P s n (prob Y) (prob (lab g c X))) :
    halfDistance Y (target g c (forget (onSource R c.1.val) X)) < 1 / 64000 := by
  have hh : halfDistance Y (lab g c X) ≤ margin N / 2 :=
    branches (settings N).1 hs z id
      (fun T ht => (pi_norm_le_iff_of_nonneg zero_le_one).mpr ht) Y (lab g c X)
      (fun _ _ => rfl) (fun _ _ => rfl)
  rw [← restore]
  exact hh.trans_lt (by have he := (settings N).2.1; unfold price at he; linarith)
end Gauge

#print axioms Gauge.start
#print axioms Gauge.read_start
#print axioms Gauge.lab
#print axioms Gauge.target
#print axioms Gauge.restore
#print axioms Gauge.whole
end SixBirdsBH.Closure.Smoothness.JTCollector
