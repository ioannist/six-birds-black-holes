import SixBirdsBH.Closure.Smoothness.NormalProgrammeRaw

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


/-- Weak matrix-element convergence is enough at a fixed visible
dimension. Use the attaining test at the limit, no cutoff factors. -/
theorem weak_return (X Y : CMatrix I I) (Z : ℕ → CMatrix I I)
    (hz : ∀ i j, Tendsto (fun n => Z n i j) atTop (𝓝 (X i j)))
    (h : ∀ n, traceNorm (Z n-Y) ≤ d) : traceNorm (X-Y) ≤ d := by
  obtain ⟨T,ht,he⟩ := traceNorm_attained (X-Y)
  have hc : Tendsto (fun n => ((T*(Z n-Y)).trace).re) atTop (𝓝 ((T*(X-Y)).trace).re) := by
    apply Complex.continuous_re.continuousAt.tendsto.comp
    simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.sub_apply]
    apply tendsto_finset_sum
    intro i _
    apply tendsto_finset_sum
    intro j _
    exact tendsto_const_nhds.mul ((hz j i).sub tendsto_const_nhds)
  rw [← he]
  exact le_of_tendsto' hc (fun n => (trace_pair_le_traceNorm T _).trans
    ((mul_le_of_le_one_left (traceNorm_nonneg_all _) ht).trans (h n)))

theorem transported (σ : Density (Port R)) (x : F → Qubit)
    (Y : Density (Data F (Port R))) (c : Capture hz H L σ x Y) :
    traceNorm (Y.matrix - bellInput (formation σ x).matrix) ≤ captureCost F :=
  weak_return _ _ _ c.normal (before_limit hz σ x Y c)

theorem reserved (F : Type) [Fintype F] :
    2*allowance + captureCost F ≤ 1/128 := by
  unfold captureCost allowance
  linarith [HeldDiary.total (banks F),budget_pos (banks F)]

theorem output (σ : Density (Port R)) (x : F → Qubit)
    (Y : Density (Data F (Port R))) (c : Capture hz H L σ x Y)
    (D : Density (Last F)) (hd : Carries N D (Y.reindex mark).marginalRight) :
    traceNorm (D.matrix - (late (outer (ports σ)) x).matrix) ≤ 1/128 := by
  have he := (reduce mark Y.matrix _).trans (transported hz σ x Y c)
  rw [← identity_cut]
  exact (three _ _ _ (prices hd) he).trans (reserved F)

#print axioms weak_return
#print axioms transported
#print axioms reserved
#print axioms output
end SixBirdsBH.Closure.Smoothness.NormalProgramme
