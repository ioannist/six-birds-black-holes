import SixBirdsBH.Closure.Approximate.SelectedEarlyEstimate
import SixBirdsBH.Closure.Smoothness.NormalFluxProgramme

noncomputable section
open scoped Matrix.Norms.L2Operator

namespace SixBirdsBH.Closure.Smoothness
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Replica.Scrambling
open SixBirdsBH.Closure.Approximate.SelectedEarlyEstimate
open FilteredPortSource NormalFlux

private theorem subprefix_distance (ρ σ : Density (Qubit × Qubit))
    (e : (Qubit × Qubit) ≃ Qubit × Qubit) :
    traceNorm ((ρ.reindex e).marginalRight.matrix-(σ.reindex e).marginalRight.matrix) ≤
      traceNorm (ρ.matrix-σ.matrix) := by
  have h : (ρ.reindex e).marginalRight.matrix-(σ.reindex e).marginalRight.matrix =
      partialTraceRight (relocate e (ρ.matrix-σ.matrix)) := by
    ext i j
    simp [Density.marginalRight, Density.reindex, partialTraceRight, relocate,
      Finset.sum_sub_distrib]
  rw [h]
  exact partial_traceNorm_le e (ρ.matrix-σ.matrix)

/-- Both reduced states inherit the full allowance on the same B/flagB block. -/
theorem normalflux_subprefix_distances (ρ : Density (Qubit × Qubit)) (δ : ℝ)
    (hB : traceNorm (ρ.matrix-bBlock.matrix) ≤ δ) :
    traceNorm (ρ.marginalRight.matrix-bData.matrix) ≤ δ ∧
      traceNorm ((ρ.reindex (Equiv.prodComm Qubit Qubit)).marginalRight.matrix-bFlag.matrix) ≤ δ := by
  constructor
  · simpa [bData] using (subprefix_distance ρ bBlock (Equiv.refl _)).trans hB
  · exact (subprefix_distance ρ bBlock (Equiv.prodComm Qubit Qubit)).trans hB

/-- Both early subprefix margins follow from the single unconditioned
B/flagB block comparison. Each observed state is the actual marginal of
that block in its own port order. -/
theorem normalflux_subprefix_margins (ρ : Density (Qubit × Qubit))
    (hB : traceNorm (ρ.matrix-bBlock.matrix) ≤ 33/250+1/128) :
    let dataPort := ρ.marginalRight
    let flagPort := (ρ.reindex (Equiv.prodComm Qubit Qubit)).marginalRight
    ((2:ℝ)/3-1/128 < purity dataPort) ∧ ((2:ℝ)/3-1/128 < purity flagPort) := by
  intro dataPort flagPort
  obtain ⟨hData, hFlag⟩ := normalflux_subprefix_distances ρ _ hB
  have hde := (nf_density_purity_stability dataPort bData).trans hData
  have hfe := (nf_density_purity_stability flagPort bFlag).trans hFlag
  have hd := (abs_le.mp hde).1
  have hf := (abs_le.mp hfe).1
  rw [b_data_purity] at hd
  rw [b_flag_purity] at hf
  constructor <;> linarith

#print axioms normalflux_subprefix_distances
#print axioms normalflux_subprefix_margins

end SixBirdsBH.Closure.Smoothness
