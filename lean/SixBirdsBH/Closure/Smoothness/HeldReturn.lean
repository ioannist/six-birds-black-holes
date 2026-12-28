import SixBirdsBH.Closure.Smoothness.HeldNormal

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
open NormalFlux

/-- After all captures and before the first handoff. Hardware, guard,
cut and source remain fixed under every choice of decoder in the
commutant of the entire held material and the original reference. -/
theorem before_release (hω : ω 1 = 1) (hM : M 1 = 1)
    (hDR : ∀ x y, Commute (ι x) (ref y))
    (σ : Density (Side F R)) (μ : Tests Unit G →ₗ[ℂ] ℂ)
    (u : ℕ → Tests Unit G → ℝ)
    (start : u 0 = source (basis ∘ forget 0 ∘ inlet 0) (bellInput σ.matrix))
    (stop : u (banks F) = fun a => (μ a).re)
    (p : ∀ i < banks F, Passage H K (budget (banks F)) (u (i+1)) (u i))
    (f r : Word F) (hν : Exhaust ι ref M ν h μ f r)
    (guard : Guard H (budget (banks F)) ν ω) :
    63999 / 64000 ≤ score ι ref M ω ∧
    ∀ C : CStarMatrix Qubit Qubit ℂ →CP A, C 1 = 1 →
      (∀ x y, Commute (ι x) (C (CStarMatrix.ofMatrix y))) →
      (∀ x y, Commute (ref x) (C (CStarMatrix.ofMatrix y))) →
        let field := nfDecoderBellOverlap ω ref (C.toLinearMap.comp CStarMatrix.ofMatrixₗ.toLinearMap)
        score ι ref M ω + field ≤ 3 / 2 ∧ field ≤ 32001 / 64000 := by
  have he := kept ι ref M ω ν h hM σ μ u start stop p f r hν guard
  refine ⟨by linarith, fun C hC hDC hRC => ?_⟩
  have hk := normalflux_completed_memory_monogamy ω hω ι ref M hM C hC hDR hDC hRC
    (1/64000) le_rfl
  exact ⟨hk.1,(hk.2 he).2.2⟩

#print axioms before_release
end SixBirdsBH.Closure.Smoothness.HeldDiary
