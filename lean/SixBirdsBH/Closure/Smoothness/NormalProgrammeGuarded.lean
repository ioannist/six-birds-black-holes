import SixBirdsBH.Closure.Smoothness.NormalProgrammeGuard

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
open AppendedHandler NormalProgrammeWord NormalFlux
variable {U V : Type} [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]

theorem joint (pad : ℕ)
    (ρ σ : Density (Port R)) (a : Resource U V ρ)
    (h : Change (cap pad (Fintype.card F)) 196 σ ρ)
    (M : Instrument (Port R) (Port R) Executed.FullRecord K)
    (k : Sequence (cap pad (Fintype.card F)) 9069 (blocks (Executed.group Executed.counted M) σ)
        (appendIdeal (blocks (test R) σ)))
    (D : Density Qubit) (B : Density Flags)
    (hd : Change (cap pad (Fintype.card F)) 141 D (outer (ports σ)).marginalRight)
    (hb : Change (cap pad (Fintype.card F)) 282 B (outer (ports σ)))
    (x : F → Qubit) (Y Y' : Density (Data F (Port R))) (c : Capture hz H L σ x Y)
    (π : CMatrix (Data F (Port R)) (Data F (Port R)) →⋆ₐ[ℂ] A)
    (hy : ∀ T, (ν (π T)).re = (T*Y.matrix).trace.re)
    (hy' : ∀ T, (ω (π T)).re = (T*Y'.matrix).trace.re)
    (g : Guard H (budget (banks F)) ν ω)
    (Z : Density (Last F)) (hl : Change (cap pad (Fintype.card F)) (lateCost (Fintype.card F)) Z (Y'.reindex mark).marginalRight) :
    7/10 < bellOverlap (ports σ).marginalRight ∧
    1199/1620 - 4/250 < mass (yes true) (blocks (Executed.group Executed.counted M) σ) ∧
    7/10 < mass (yes true) (blocks (Executed.group Executed.counted M) σ) ∧
    7/10 < mass (yes true) (blocks (Executed.group Prod.snd M) σ) ∧
    (2:ℝ)/3 - 1/128 < purity D ∧ (2:ℝ)/3 - 1/128 < purity B ∧
    (2:ℝ)/3 - 1/128 < purity B.marginalRight ∧
    (2:ℝ)/3 - 1/128 < purity (B.reindex (Equiv.prodComm _ _)).marginalRight ∧
    purity Z < 61/128 ∧ purity Z < purity B := by
  obtain ⟨hs,hk,hu,hv,hw,_⟩ := cover pad (Fintype.card F)
  have e := on_cut h hs
  obtain ⟨ha,hp⟩ := signal a e _ (limit_cost k hk)
  have he := (stopped a e).2.1
  obtain ⟨_,_,hd',hb',hdm,hfm⟩ := early σ he D B (on_cut hd hu) (on_cut hb hv)
  have hZ := (abs_le.mp ((nf_density_purity_stability _ _).trans
    (finish hz σ x Y Y' c π hy hy' g Z (on_cut hl hw)))).2
  rw [late_purity] at hZ
  have hu' := (abs_le.mp ((nf_density_purity_stability _ _).trans he)).2
  rw [b_block_purity] at hu'
  have hl' : purity Z < 61/128 := by linarith
  obtain ⟨_,_,_,hm,hm'⟩ := hp true
  exact ⟨ha, hm, hm', lt_of_lt_of_le hm' (Executed.inclusion M σ),
    hd',hb',hdm,hfm,hl',by linarith⟩

end Guarded

#print axioms Guarded.joint
end SixBirdsBH.Closure.Smoothness.NormalProgramme
