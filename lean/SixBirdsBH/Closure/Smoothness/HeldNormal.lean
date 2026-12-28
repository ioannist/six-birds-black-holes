import SixBirdsBH.Closure.Smoothness.HeldOccupation
import SixBirdsBH.Closure.Smoothness.HeldStorage

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.HeldDiary
open scoped Matrix Kronecker Matrix.Norms.L2Operator InnerProductSpace
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Replica.Scrambling
open SixBirdsBH.Access SixBirdsBH.Recovery
open Filter
open scoped Topology
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 750000
variable {F R J : Type} [Fintype F] [DecidableEq F] [Fintype R] [DecidableEq R]
    [Fintype J] [DecidableEq J] {n m : ℕ} {d η τ t r : ℝ}

open ProtectedSlots OccupiedNativeInlet OccupiedBank OccupiedContact
open OccupiedRecordReturn ProtectedRecovery CompletedFlaggedBell
open NormalRecordPrices NormalRecordExtension NormalRecordRestriction
open SixBirdsBH.Closure.Approximate.SelectedEarlyEstimate
open ProtectedChartReturn
variable {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {K : Type} [NormedAddCommGroup K] [NormedSpace ℝ K]
open scoped ComplexOrder MatrixOrder CStarAlgebra
variable {A D : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [CStarAlgebra D] [PartialOrder D] [StarOrderedRing D]
variable (ι : D →⋆ₐ[ℂ] A) (ref : Mat Qubit →⋆ₐ[ℂ] A)
    (M : CStarMatrix Qubit Qubit ℂ →CP D)
variable (ω ν : A →ₚ[ℂ] ℂ)
variable {basis : Full F R → G} (h : Orthonormal ℂ basis)

/-- Normal exhaustion of the joint material and Ref matrix units,
on the actual state before final shape, timing and storage errors.
This is the infinite-occupation representation input. The left
side uses the actual vacant-cell pulse on every cutoff. -/
def Exhaust (μ : Tests Unit G →ₗ[ℂ] ℂ) (f r : Word F) :=
  ∀ a b c e : Qubit,
    Tendsto (fun n => completed h μ f r n (b,e) (a,c)) atTop
      (𝓝 (ν (joint ι ref M a b c e)))

omit [StarOrderedRing A] in
theorem observed (μ : Tests Unit G →ₗ[ℂ] ℂ) (f r : Word F)
    (hν : Exhaust ι ref M ν h μ f r) :
    Tendsto (fun n => yes (completed h μ f r n)) atTop (𝓝 (score ι ref M ν)) := by
  simp only [along_units,score,test,map_sum,map_smul,smul_eq_mul]
  apply Complex.continuous_re.continuousAt.tendsto.comp
  apply tendsto_finset_sum
  intro i _
  apply tendsto_finset_sum
  intro j _
  exact tendsto_const_nhds.mul (hν i j i j)

/-- Full chronological return on the one held system. The original
stopped source and formation may be correlated and are never replaced
by a model squeezed state. -/
theorem kept (hM : M 1 = 1) (σ : Density (Side F R)) (μ : Tests Unit G →ₗ[ℂ] ℂ)
    (u : ℕ → Tests Unit G → ℝ)
    (start : u 0 = source (basis ∘ forget 0 ∘ inlet 0) (bellInput σ.matrix))
    (stop : u (banks F) = fun a => (μ a).re)
    (p : ∀ i < banks F, Passage H K (budget (banks F)) (u (i+1)) (u i))
    (f r : Word F) (hν : Exhaust ι ref M ν h μ f r)
    (guard : Guard H (budget (banks F)) ν ω) :
    1 - 1 / 64000 ≤ score ι ref M ω := by
  have he := observed ι ref M ν h μ f r hν
  have hb : 1 - 2 * (banks F * (8 * budget (banks F))) ≤ score ι ref M ν := by
    refine ge_of_tendsto' he fun n => ?_
    linarith [every_cut h σ μ u start stop p f r n]
  linarith [final_error ι ref M ω ν hM (budget_pos _) guard,total (banks F)]

#print axioms observed
#print axioms kept
end SixBirdsBH.Closure.Smoothness.HeldDiary
