import SixBirdsBH.Closure.Smoothness.NormalProgrammeEffect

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

open OrderedBareHistory NormalFlux
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {L : Type} [NormedAddCommGroup L] [InnerProductSpace ℂ L]

omit [DecidableEq R] in
theorem early (σ : Density (Port R))
    (h : traceNorm ((outer (ports σ)).matrix-bBlock.matrix) ≤ 33/250)
    (D : Density Qubit) (B : Density Flags)
    (hd : Carries N D (outer (ports σ)).marginalRight)
    (hb : Carries N B (outer (ports σ))) :
    traceNorm (B.matrix - bBlock.matrix) ≤ 33/250 + 1/128 ∧
    traceNorm (D.matrix - bData.matrix) ≤ 33/250 + 1/128 ∧
    (2:ℝ)/3 - 1/128 < purity D ∧ (2:ℝ)/3 - 1/128 < purity B ∧
    (2:ℝ)/3 - 1/128 < purity B.marginalRight ∧
    (2:ℝ)/3 - 1/128 < purity (B.reindex (Equiv.prodComm _ _)).marginalRight := by
  have hh : traceNorm (B.matrix - bBlock.matrix) ≤ 33/250 + 1/128 :=
    (three _ _ _ (prices hb) h).trans (by norm_num [allowance])
  have he : traceNorm (D.matrix - bData.matrix) ≤ 33/250 + 1/128 :=
    (three _ _ _ (prices hd) ((shorter (outer (ports σ))).trans h)).trans (by norm_num [allowance])
  have ht := (abs_le.mp ((nf_density_purity_stability B bBlock).trans hh)).1
  have hu := (abs_le.mp ((nf_density_purity_stability D bData).trans he)).1
  rw [b_block_purity] at ht
  rw [b_data_purity] at hu
  exact ⟨hh,he,by linarith,by linarith,normalflux_subprefix_margins B hh⟩

open scoped ComplexOrder MatrixOrder
open AppendedHandler

theorem signal {ρ σ : Density (Port R)} (a : Resource H L ρ)
    (h : Carries N σ ρ)
    (M : Instrument (Port R) (Port R) Delivered K)
    (k : Runs N (blocks M σ) (appendIdeal (blocks (test R) σ))) :
    7/10 < bellOverlap (ports σ).marginalRight ∧
    ∀ b, let E := selected M (AppendedHandler.yes b)
         E.PosSemidef ∧ (1-E).PosSemidef ∧
         mass (AppendedHandler.yes b) (blocks M σ) = (E*σ.matrix).trace.re ∧
         1199/1620 - 4/250 < mass (AppendedHandler.yes b) (blocks M σ) ∧
         7/10 < mass (AppendedHandler.yes b) (blocks M σ) := by
  have ht := (stopped a h).2.2
  have hu := counted σ
  unfold allowance at ht
  refine ⟨by linarith,fun b => ?_⟩
  obtain ⟨hp,hq,hw,hm⟩ := read_event σ M k b
  have hv := (abs_le.mp hm).1
  unfold allowance at hv
  exact ⟨hp,hq,hw,by linarith,by linarith⟩

#print axioms early
#print axioms signal
end SixBirdsBH.Closure.Smoothness.NormalProgramme
