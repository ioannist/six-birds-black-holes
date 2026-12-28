import SixBirdsBH.Closure.Smoothness.NormalProgrammePass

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

open NormalFlux

/-- It is the purity of the true model B block that halves.
There is no factor-of-two reduction of trace distance from
tensoring two states by the same normalized diary. -/
theorem later (σ : Density (Port R)) (x : F → Qubit)
    (h : traceNorm ((outer (ports σ)).matrix-bBlock.matrix) ≤ 33/250)
    (Y : Density (Data F (Port R))) (c : Capture hz H L σ x Y)
    (D : Density (Last F)) (hd : Carries N D (Y.reindex mark).marginalRight) :
    |purity D - purity lateB| ≤ 33/500 + 1/128 ∧ purity D < 61/128 := by
  have he := (abs_le.mp ((nf_density_purity_stability _ _).trans
    (output hz σ x Y c D hd)))
  rw [late_purity] at he
  have hh := abs_le.mp ((nf_density_purity_stability _ _).trans h)
  rw [b_block_purity] at hh
  rw [late_B_purity]
  exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩,by linarith⟩

/-- Boundary control: adjoining the maximally mixed diary does
not halve the full trace norm between orthogonal input blocks. -/
theorem unchanged (A B : Density Flags) :
    traceNorm (A.matrix-B.matrix) ≤
      traceNorm ((A.tensor (bellDensity Qubit).marginalRight).matrix -
        (B.tensor (bellDensity Qubit).marginalRight).matrix) := by
  let δ := (bellDensity Qubit).marginalRight
  have ht (X : Density Flags) :
      partialTraceRight (relocate (Equiv.refl (Flags × Qubit)) (X.tensor δ).matrix) = X.matrix := by
    ext i j
    simp only [relocate,Matrix.submatrix_apply,Equiv.refl_symm,Equiv.refl_apply,
      Density.tensor,partialTraceRight,Matrix.kronecker_apply,← Finset.mul_sum]
    change _ * δ.matrix.trace = _
    rw [δ.trace_one,mul_one]
  simpa only [ht] using
    (reduce (Equiv.refl (Flags × Qubit)) (A.tensor δ).matrix (B.tensor δ).matrix)

#print axioms later
#print axioms unchanged
end SixBirdsBH.Closure.Smoothness.NormalProgramme
