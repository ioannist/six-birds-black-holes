import SixBirdsBH.Closure.Smoothness.GuardedActionRaw
import SixBirdsBH.Closure.Smoothness.GuardedIssuedCoherent

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.ProtectedReader
open scoped Matrix Kronecker Matrix.Norms.L2Operator InnerProductSpace
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Replica.Scrambling
open SixBirdsBH.Access SixBirdsBH.Recovery SixBirdsBH.Instruments
open CompleteSuffix CalibratedCommands JointWordErrors NormalRecordPrices ReadoutReplacements
  CalibratedPulses CompletedFlaggedBell GroupedBellRecords WholeRadiationChart
open SixBirdsBH.Closure.Approximate.SelectedEarlyEstimate
open Filter
open scoped Topology
set_option synthInstance.maxSize 2000
set_option maxHeartbeats 1650000
variable {F R J : Type} [Fintype F] [DecidableEq F] [Fintype R] [DecidableEq R]
    [Fintype J] [DecidableEq J] {n m : ℕ} {u d δ : ℝ}
variable {C I O K : Type} [Fintype C] [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    [Fintype K] {N : ℕ}

open NormalProgramme NormalProgramme.Console
open SixBirdsBH.Decoding PhysicalProcessor SpectralContact

namespace Mail

open SixBirdsBH.Closure TemporalProgram TemporalSource
open SixBirdsBH.Architecture.SelectiveTomography
open Classical
variable {f cap a : ℕ} {Z V W Y : Type}
attribute [local instance] readSet readEq spentSet spentEq
open Contexts


open SixBirdsBH.Access.TerminalField
open Executed

open HeldDiary
open Retimed SixBirdsBH.Closure.Approximate
variable (c : Legal) (X : Density (Inlet 1 R)) {t k : ℕ}


variable {m₀ : ℕ} {E : Fin m₀ → Type} [∀ i, Fintype (E i)] [∀ i, Nonempty (E i)]
    (σ : Density I) {hu : 0 < u} {hs : u ≤ 1} {r : ℝ} (t n : ℕ)
    (Y : CQ (Letterbox c) (Image 1 t R n))

/-- The measured operation is the reverse pull through the physical
    rows up to this mark. Only the diagonal at the *two* actual board
    locations is used for the clean forward reduction. -/
theorem at_mark (b : Tape c.2.val → J) (label : J → Letterbox c)
    (hlabel : ∀ z, label (b z) = (capWord c).label z)
    (D : Density ((Image 1 t R n × J) × Tape c.2.val))
    (w : Stroke (dial N hu hs) D (injectCell (E:=E) σ (fun _ => none)))
    (hn : m₀ ≤ N)
    (hk : ∀ i j y z, D.matrix ((i,y),z) ((j,y),z) =
       if y=b z then liveTape c X t n (i,z) (j,z) else 0) :
    let a := w.close (localRead (Image 1 t R n) (Tape c.2.val) label)
    letI := a.finite
    physical Y (burn (dial N hu hs) σ a.actual) r →
    a.count ≤ N → r+a.fields ≤ d → Instance c X N u d hu hs t n Y := by
  intro a hp hcount he
  letI f := a.finite
  refine ⟨I,a.hidden,inferInstance,inferInstance,f,m₀,E,inferInstance,inferInstance,σ,
    a.actual,a.count,r,a.fields,hn,hp,?_,hcount,he⟩
  have hh := (ready_face label b (liveTape c X t n) D.matrix hk).trans
    ((nominal_delivery _ _ _ hlabel _).trans (projecting c X t n))
  rw [← hh]
  exact a.program

/-- At the local mark the spectator is arbitrary. No extra physical
    copy is made, nor does the conditional law assume a dephased tape. -/
theorem at_ordinary (D : Density ((Image 1 t R n × Tape c.2.val) × J))
    (w : Stroke (dial N hu hs) D (injectCell (E:=E) σ (fun _ => none))) (hn : m₀ ≤ N)
    (hk : ∀ i j z, partialTraceSpec D.matrix (i,z) (j,z) = liveTape c X t n (i,z) (j,z)) :
    let a := w.close (localRead (Image 1 t R n) J (capWord c).label)
    letI := a.finite
    physical Y (burn (dial N hu hs) σ a.actual) r →
    a.count ≤ N → r+a.fields ≤ d → Instance c X N u d hu hs t n Y := by
  intro a hp hcount he
  letI f := a.finite
  refine ⟨I,a.hidden,inferInstance,inferInstance,f,m₀,E,inferInstance,inferInstance,σ,
    a.actual,a.count,r,a.fields,hn,hp,?_,hcount,he⟩
  have hh : diagonalAt (partialTraceSpec D.matrix) = diagonalAt (liveTape c X t n) :=
    funext fun z => Matrix.ext fun i j => hk i j z
  rw [← tape_diagonal,← hh,← view_sum,← Mail.stopped]
  exact a.program

end Mail

#print axioms Mail.at_mark
#print axioms Mail.at_ordinary
end SixBirdsBH.Closure.Smoothness.ProtectedReader
