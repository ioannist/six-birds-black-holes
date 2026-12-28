import SixBirdsBH.Closure.Smoothness.StoppedNormalComparison
import SixBirdsBH.Closure.Smoothness.StoppedClock
import SixBirdsBH.Closure.Smoothness.NormalFluxSubprefix

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.StoppedSource
open scoped Matrix Kronecker Matrix.Norms.L2Operator InnerProductSpace
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Replica.Scrambling
open SixBirdsBH.Access SixBirdsBH.Recovery
open Filter
open scoped Topology
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1300000
variable {F R J : Type} [Fintype F] [DecidableEq F] [Fintype R] [DecidableEq R]
    [Fintype J] [DecidableEq J] {n m : ℕ} {d η τ t r : ℝ}

open SixBirdsBH.Instruments
open CompleteSuffix NormalRecordPrices ReadoutReplacements
  CompletedFlaggedBell GroupedBellRecords FilteredPortSource MatchedPortReadouts
  InstalledReadouts NormalProgramme
open SixBirdsBH.Closure.Approximate.SelectedEarlyEstimate
variable {C I O K : Type} [Fintype C] [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    [Fintype K] {N : ℕ}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
open CoherentSelectorWord NormalFlux OrderedBareHistory
open SixBirdsBH.Closure.Approximate.ReceiverClock
set_option exponentiation.threshold 1200

/-- Neither the nominal Bell measurement nor the actual completed
one selects a normalized success branch. Keep flag failure in both.
Use the same stopped state outside, before the observer intervenes. -/
theorem margins
    (s : ∀ n : ℕ, Trial (Port R) n) (σ y ρ : Density (Port R))
    (hs : Coeff (fun n => (s n).after control) (fun _ => σ.matrix))
    (hy : Coeff (fun n => (s n).after flags) (fun _ => y.matrix))
    (u v : CMatrix (Port R) (Port R) → ℝ)
    (a : Wall (answer y) u (1/2^849))
    (b : Wall u v (1/2^1080))
    (g : HeldDiary.Variation H v (answer ρ) access)
    (e : Resource U V ρ) :
    1199/1620 - 4/250 < mass completedRecords (blocks (test R) σ) ∧
    7/10 < bellOverlap (ports σ).marginalRight ∧
    traceNorm ((outer (ports σ)).matrix-bBlock.matrix) < 31/250 := by
  have hp := producer s σ y ρ hs hy u v a b g
  have hc := prepare e
  have h₀ : traceNorm ((ports σ).matrix - (ports ρ).matrix) ≤ traceNorm (σ.matrix-ρ.matrix) :=
    reduce (Equiv.prodComm _ _) σ.matrix ρ.matrix
  have h₁ := three _ _ _ h₀
    (show traceNorm ((ports ρ).matrix-source.matrix) ≤ 1/10 by linarith only [hc])
  have he := contract (test R) σ.matrix ρ.matrix
  have hh := (abs_le.mp (mass_stability completedRecords (blocks (test R) σ)
    (blocks (test R) ρ) ((normalized _ _).trans (normalized _ _).symm))).1
  have ht : halfDistance (blocks (test R) σ) (blocks (test R) ρ) < 3/250 :=
    he.trans_lt (by linarith only [hp])
  rw [marginal ρ] at hh
  have hy' := ideal_mass (ports ρ) hc
  have hb := (outer_bound _).trans h₁
  exact ⟨by linarith only [hh,ht,hy'], by linarith only [hh,ht,hy',counted σ], by linarith only [hb,hp]⟩

theorem early_late (τ : Density Flags)
    (h : traceNorm (τ.matrix-bBlock.matrix) < 31/250) (f : Qubit) :
    (2:ℝ)/3 < purity τ.marginalRight ∧ (2:ℝ)/3 < purity τ ∧
    (2:ℝ)/3 < purity (τ.reindex (Equiv.prodComm _ _)).marginalRight ∧
    purity (late τ f) < 15/32 := by
  have hp := abs_le.mp ((nf_density_purity_stability τ bBlock).trans h.le)
  obtain ⟨hd,hf⟩ := normalflux_subprefix_distances τ _ h.le
  have he := (abs_le.mp ((nf_density_purity_stability _ _).trans hd)).1
  have hg := (abs_le.mp ((nf_density_purity_stability _ _).trans hf)).1
  rw [b_block_purity] at hp
  rw [b_data_purity] at he
  rw [b_flag_purity] at hg
  rw [late_purity]
  exact ⟨by linarith,by linarith [hp.1],by linarith,by linarith [hp.2]⟩

theorem measured
    (s : ∀ n : ℕ, Trial (Port R) n) (σ y ρ : Density (Port R))
    (hs : Coeff (fun n => (s n).after control) (fun _ => σ.matrix))
    (hy : Coeff (fun n => (s n).after flags) (fun _ => y.matrix))
    (u v : CMatrix (Port R) (Port R) → ℝ)
    (a : Wall (answer y) u (1/2^849))
    (b : Wall u v (1/2^1080))
    (g : HeldDiary.Variation H v (answer ρ) access)
    (e : Resource U V ρ)
    (f : Qubit) (M h : ℝ) (hm : 0 < M) (gates reads fine : ℕ) :
    ReturnClock M h (1422*M/100000 + M/4000) (h+222*M/100000+M/4000) (M/100) ∧
    serialEarly M (count gates reads fine) < M/4000 ∧
    1199/1620 - 4/250 < mass completedRecords (blocks (test R) σ) ∧
    7/10 < bellOverlap (ports σ).marginalRight ∧
    (let τ := outer (ports σ)
     (2:ℝ)/3 < purity τ.marginalRight ∧ (2:ℝ)/3 < purity τ ∧
     (2:ℝ)/3 < purity (τ.reindex (Equiv.prodComm _ _)).marginalRight ∧
     purity (late τ f) < 15/32) := by
  obtain ⟨ht,hb,hp⟩ := margins s σ y ρ hs hy u v a b g e
  have time := slots h gates reads fine hm
  exact ⟨time.2.2.2,time.2.2.1,ht,hb,early_late _ hp f⟩

#print axioms margins
#print axioms early_late
#print axioms measured
end SixBirdsBH.Closure.Smoothness.StoppedSource
