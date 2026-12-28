import SixBirdsBH.Closure.Smoothness.NormalProgrammeLaw

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.NormalProgramme
open scoped Matrix Kronecker Matrix.Norms.L2Operator InnerProductSpace
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Replica.Scrambling
open SixBirdsBH.Access SixBirdsBH.Recovery
open Filter
open scoped Topology
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1520000
variable {F R J : Type} [Fintype F] [DecidableEq F] [Fintype R] [DecidableEq R]
    [Fintype J] [DecidableEq J] {n m : ℕ} {d η τ t r : ℝ}
open SixBirdsBH.Instruments
open CompleteSuffix CalibratedCommands JointWordErrors NormalRecordPrices ReadoutReplacements
  CalibratedPulses CompletedFlaggedBell GroupedBellRecords FilteredPortSource MatchedPortReadouts
  InstalledReadouts
open SixBirdsBH.Closure.Approximate.SelectedEarlyEstimate
variable {C I O K : Type} [Fintype C] [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    [Fintype K] {N : ℕ}

namespace Console
open PhysicalProcessor SpectralContact CompleteSuffix
variable [DecidableEq C] [DecidableEq K]
open SixBirdsBH.Closure SixBirdsBH.Decoding TemporalProgram TemporalSource
open SixBirdsBH.Architecture.SelectiveTomography
attribute [local instance] Classical.propDecidable
variable {P : Type} [Fintype P] [DecidableEq P]
  {order : P ≃ Fin n} {cap a : ℕ} {B : Fin (n+1) → Type}
  [∀ t, Fintype (B t)] {lim : Limits}
variable {f : ℕ} {L : Fin (f+5+1) → Type}
    [∀ t, Fintype (L t)]
open HeldDiary

attribute [local instance] readSet readEq spentSet spentEq
variable (g : ∀ t, L t → inside f) (c : Contexts.Context (schedule f) cap (menu L) lim)
  {E : Fin (need c) → Type} [∀ i, Fintype (E i)] [∀ i, Nonempty (E i)]
  {D : Cells E → Type} [∀ j, Fintype (D j)]
open NormalRecordExtension NormalRecordRestriction
variable {G H L' : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup L'] [NormedSpace ℝ L']
variable {z : Full (Fin f) (Port R) → G} (hz : Orthonormal ℂ z)
open scoped ComplexOrder MatrixOrder CStarAlgebra
variable {A : Type} [CStarAlgebra A] [PartialOrder A]
    {ν ω : A →ₚ[ℂ] ℂ}

def inputChart (f : ℕ) (R : Type) :
    Data (Fin f) R × Ports ≃ Inlet f R where
  toFun x := ((x.1.1.1,x.1.1.2,x.2),x.1.2)
  invFun x := (((x.1.1,x.1.2.1),x.2),x.1.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

def stoppedSource (ρ : Density (Data (Fin f) R)) (σ : Density Ports) :=
  (ρ.tensor σ).reindex (inputChart f R)

omit [DecidableEq R] in
theorem stopped_entry (ρ : Density (Data (Fin f) R)) (σ : Density Ports)
    (x y : Data (Fin f) R) (u v : Ports) :
    (stoppedSource ρ σ).matrix (inputChart f R (x,u)) (inputChart f R (y,v)) =
      ρ.matrix x y * σ.matrix u v := rfl

/-- Uniform in the original full ρ_DFRefEF, with the actual stopped
port as in stoppedSource. This holds even on arbitrary joint density
matrices. The output is the complete original context instrument.
No assumed distance, success probability or context comparison. -/
theorem original (X Y Y' : Density (Inlet f R)) (h : Guarded.Transit hz H L' X Y)
    (π : CMatrix (Inlet f R) (Inlet f R) →⋆ₐ[ℂ] A)
    (hy : ∀ T, (ν (π T)).re = (T*Y.matrix).trace.re)
    (hy' : ∀ T, (ω (π T)).re = (T*Y'.matrix).trace.re)
    (q : Guard H (budget (banks (Fin f))) ν ω)
    (B : ∀ j, Instrument (Inlet f R) (Inlet f R) (Records g c) (D j)) :
    let ε := budget (banks (Fin f)) + captureCost (Fin f)
    traceNorm (Y'.matrix-X.matrix) ≤ ε ∧
    halfDistance (runWith g c B Y') (deliver (nativeLaw g c R) X.matrix) ≤
      allowance + ε/2 ∧ allowance + ε/2 ≤ 1/256 := by
  intro ε
  have he := Guarded.through hz X Y Y' h π hy hy' q
  have hp := contract (nativeLaw g c R) Y'.matrix X.matrix
  have hb := Guarded.bill (Fin f)
  refine ⟨he, (triangle _ (deliver (nativeLaw g c R) Y'.matrix) _).trans ?_, ?_⟩
  · have hh := warm g c B Y'
    unfold ε
    linarith
  · unfold ε
    linarith

end Console

#print axioms Console.stopped_entry
#print axioms Console.original
end SixBirdsBH.Closure.Smoothness.NormalProgramme
