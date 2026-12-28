import SixBirdsBH.Singularity.C2.GlobalCausalBridges
import Mathlib.Geometry.Manifold.VectorBundle.Tangent

/-! The continuous Lorentzian extension category in Sbierski's theorem. -/

noncomputable section
open scoped Manifold ContDiff

namespace SixBirdsBH.Singularity.C2.GlobalCausalBridges
open SixBirdsQGGR.Continuum.C2GlobalSphere

private def minkowskiPairing (u v : Fin 4 → ℝ) : ℝ :=
  -(u 0 * v 0) + ∑ i : Fin 3, u i.succ * v i.succ

/-- In the tangent-bundle topology the pairing is jointly continuous on
pairs of vectors in the same tangent fiber. Fiberwise linear equivalence
to the Minkowski pairing specifies a nondegenerate Lorentzian signature.
The extension ambient may have an arbitrary atlas and metric. -/
def ContinuousLorentzianAdmissible : AmbientAdmissibility :=
  fun A _ _ g =>
    SecondCountableTopology A ∧
      (∀ y : A, ∃ E : TangentSpace ProductModel y ≃ₗ[ℝ] (Fin 4 → ℝ),
        ∀ u v, g y u v = minkowskiPairing (E u) (E v)) ∧
      ∃ sm : IsManifold ProductModel ∞ A, letI := sm
        Continuous (fun p : {p : TangentBundle ProductModel A × TangentBundle ProductModel A //
          p.1.proj = p.2.proj} => g p.1.1.proj p.1.1.2 p.1.2.2)

/-- Sbierski, arXiv:1507.00601v2, Definition 2.15 and Theorem 4.9, on
the four-dimensional Kruskal--Szekeres carrier of positive mass. -/
def SbierskiTheorem49 : Prop :=
  ∀ (M : ℝ) (hM : 0 < M),
    IsEmpty (ProperC0IsometricExtension ContinuousLorentzianAdmissible ProductModel
      SbierskiTarget (sbierskiTargetMetric M hM))

/-- The proved global chart and its tangent isometry let the published
theorem exclude the same extension category for the selected carrier. -/
theorem kruskal_C0_inextendible_from_published_sbierski (sbierski : SbierskiTheorem49)
    {M : ℝ} (hM : 0 < M) :
    IsEmpty (ProperC0IsometricExtension ContinuousLorentzianAdmissible ProductModel
      FullTarget (fullTargetMetric M hM)) :=
  kruskal_C0_inextendible_of_sbierski ContinuousLorentzianAdmissible M hM (sbierski M hM)

#print axioms kruskal_C0_inextendible_from_published_sbierski

end SixBirdsBH.Singularity.C2.GlobalCausalBridges
