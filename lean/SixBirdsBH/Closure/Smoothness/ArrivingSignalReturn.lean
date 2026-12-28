import SixBirdsBH.Closure.Smoothness.DetachedExport
import SixBirdsBH.Closure.Smoothness.NormalRecordRestriction
import SixBirdsBH.Closure.Smoothness.OccupiedRecordReturn

/-! The arriving occupation chart and local recovery within one train history.
The four prices refer to normal functionals before raw completion.
The actual post-contact matrix is constructed, including every idle fallback. -/
noncomputable section
open scoped Matrix InnerProductSpace Matrix.Norms.L2Operator
namespace SixBirdsBH.Closure.Smoothness.ArrivingSignalReturn
open SixBirdsQGGR ProtectedSlots ProtectedModes ProtectedChartReturn ProtectedOscillators
open NormalRecordPrices NormalRecordExtension NormalRecordRestriction ProtectedLocalReturn
open OccupiedRecordReturn DetachedExport CompletedFlaggedBell FourDReadouts
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 3200000

variable {F R C H G L : Type} [Fintype F] [DecidableEq F] [Fintype R] [DecidableEq R]
    [Fintype C] [DecidableEq C] {n : ℕ}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [NormedAddCommGroup L] [InnerProductSpace ℂ L]
    (U : H →ₗ[ℂ] G) (V : G →ₗ[ℂ] L) (q p : Rows F H) (q' p' : Rows F G)
    (s : Strokes V q' p')
    (P : Holder → H →ₗ[ℂ] H) (P' : Holder → G →ₗ[ℂ] G)
    (P'' : Holder → L →ₗ[ℂ] L) (v : R → H)
    (hU : ∀ u w, ⟪U u,U w⟫_ℂ = ⟪u,w⟫_ℂ)
    (hV : ∀ u w, ⟪V u,V w⟫_ℂ = ⟪u,w⟫_ℂ)
    (hq : swapRows U q q') (hp : swapRows U p p')
    (hP : ∀ t u, U (P t u) = P' t (U u))
    (hP' : ∀ t u, V (P' t u) = P'' t (V u))
    (hv : Ground (count q p) P v) (hr : Orthonormal ℂ v)
    (hc : Canonical (create (first s) (second s)) (count (first s) (second s)))

omit [Fintype R] in
include hU hV hq hp hP hP' hv hr hc in
theorem orthogonal :
    Orthonormal ℂ (after (V.comp U) (first s) (second s) P'' v ∘ endBasis (n:=n)) :=
  output_orthogonal (V.comp U) q p (first s) (second s) P P'' v
    (fun u w => (hV (U u) (U w)).trans (hU u w))
    (compose s U q p hq hp).1 (compose s U q p hq hp).2
    (holder U P P' P'' hP hP') hv hr hc

include hU hV hq hp hP hP' hv hr hc in
theorem released (X : CQ C (Origin R F n)) (μ : Tests C L →ₗ[ℂ] ℂ)
    (ν₁ ν₂ ν₃ : Tests C L → ℝ) (d c row ready exportCost : ℝ)
    (hexp : Price (fun T => (μ T).re) ν₃ exportCost)
    (hready : Price ν₃ ν₂ (c*ready))
    (hrow : Price ν₂ ν₁ (c*row))
    (hload : Price ν₁ (fun T => ProtectedLocalReturn.ideal (V.comp U) q p P v X
      (fun j => (T j).toLinearMap)) d)
    (fallback remainder : Word F) :
    let he := orthogonal (n:=n) U V q p q' p' s P P' P'' v hU hV hq hp hP hP' hv hr hc
    let Y := density _ he μ
    let Z := fun j => send fallback remainder (Y j)
    let B := fun j => attach remainder n (X j)
    (∀ j, read (B j) = X j) ∧
    (∀ j, partialTraceProtected (Z j) = partialTraceProtected (Y j)) ∧
    halfDistance Z B ≤ d + c*row + c*ready + exportCost ∧
    halfDistance (fun j => read (Z j)) X ≤ d + c*row + c*ready + exportCost := by
  intro he Y Z B
  have ht := installed_return (V.comp U) q p (first s) (second s) P P'' v
    (fun u w => (hV (U u) (U w)).trans (hU u w))
    (compose s U q p hq hp).1 (compose s U q p hq hp).2
    (holder U P P' P'' hP hP') hv hr hc X Y _ ν₁ ν₂ ν₃ d c row ready exportCost
    hexp hready hrow hload (evaluated _ he μ) fallback
  exact records fallback remainder X Y _ ht.2.1

#print axioms orthogonal
#print axioms released
