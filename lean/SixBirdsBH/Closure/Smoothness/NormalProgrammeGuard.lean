import SixBirdsBH.Closure.Smoothness.NormalProgrammeWord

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

open OrderedBareHistory HeldDiary OccupiedRecordReturn ProtectedSlots
open NormalRecordExtension NormalRecordRestriction
variable {G H L : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup L] [NormedSpace ℝ L]
variable {z : Full F (Port R) → G} (hz : Orthonormal ℂ z)
open scoped ComplexOrder MatrixOrder CStarAlgebra
variable {A : Type} [CStarAlgebra A] [PartialOrder A]
    {ν ω : A →ₚ[ℂ] ℂ}
namespace Guarded

local instance alg : CStarAlgebra (CMatrix I I) := {}

/-- The two states are measured on the entire joint output algebra.
In particular the test need not be a decoder or a product effect. -/
theorem whole (π : CMatrix I I →⋆ₐ[ℂ] A) (Y Y' : Density I)
    (hy : ∀ T, (ν (π T)).re = (T*Y.matrix).trace.re)
    (hy' : ∀ T, (ω (π T)).re = (T*Y'.matrix).trace.re)
    (g : Guard H d ν ω) (hd : 0 < d) :
    traceNorm (Y'.matrix-Y.matrix) ≤ d := by
  have h (i : Fin 4) := dial_cost (d:=d/8) (by positivity) (g.a i)
  have he := chain (paid g.shape (h 0)) (chain (paid g.cell (h 1))
    (chain (paid g.route (h 2)) (paid g.idle (h 3))))
  obtain ⟨T,ht,heq⟩ := traceNorm_attained (Y'.matrix-Y.matrix)
  have hc : ‖π (-T)‖ ≤ 1 :=
    (NonUnitalStarAlgHom.norm_apply_le π _).trans (by simpa using ht)
  specialize he _ hc
  dsimp only at he
  rw [hy,hy',Matrix.neg_mul,Matrix.neg_mul,Matrix.trace_neg,Matrix.trace_neg,
    Complex.neg_re,Complex.neg_re] at he
  rw [← heq,Matrix.mul_sub,Matrix.trace_sub,Complex.sub_re]
  linarith

theorem bill (F : Type) [Fintype F] :
    2*allowance + budget (banks F) + captureCost F ≤ 1/128 := by
  unfold captureCost allowance
  linarith [HeldDiary.total (banks F),budget_pos (banks F)]

/-- Apply the exact-code release expression to the actually guarded
state Y'. It is Y whose reference PAP is identified by the raw limit. -/
theorem finish (σ : Density (Port R)) (x : F → Qubit)
    (Y Y' : Density (Data F (Port R))) (c : Capture hz H L σ x Y)
    (π : CMatrix (Data F (Port R)) (Data F (Port R)) →⋆ₐ[ℂ] A)
    (hy : ∀ T, (ν (π T)).re = (T*Y.matrix).trace.re)
    (hy' : ∀ T, (ω (π T)).re = (T*Y'.matrix).trace.re)
    (g : Guard H (budget (banks F)) ν ω)
    (Z : Density (Last F)) (hl : Carries N Z (Y'.reindex mark).marginalRight) :
    traceNorm (Z.matrix - (late (outer (ports σ)) x).matrix) ≤ 1/128 := by
  have h₁ := whole π Y Y' hy hy' g (budget_pos _)
  have h₂ := reduce mark Y'.matrix Y.matrix
  have h₃ := (reduce mark Y.matrix _).trans (transported hz σ x Y c)
  rw [← identity_cut]
  exact (three _ _ _ (three _ _ _ (prices hl) (h₂.trans h₁)) h₃).trans (bill F)

end Guarded

#print axioms Guarded.whole
#print axioms Guarded.bill
#print axioms Guarded.finish
end SixBirdsBH.Closure.Smoothness.NormalProgramme
