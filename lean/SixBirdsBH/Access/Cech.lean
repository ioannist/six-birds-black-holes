import SixBirdsBH.Access.Cech.Return
import SixBirdsBH.Access.Cech.Support.Endpoints

/-! Actual finite comparison-access Cech return. The signed coefficient
presheaf is distinct from density marginalization. Its nonzero datum uses
a positive AR01 event; the unconditional mean and PSD converse stay separate. -/
noncomputable section
namespace SixBirdsBH.Access

theorem actual_finite_cech_return :
    CechPresheaf.A∩CechPresheaf.B∩CechPresheaf.R=∅ ∧
    (∀ U V,(h : V⊆U) → Function.Surjective (CechPresheaf.restrict h)) ∧
    CechComparisonReturn.actualClass≠0 ∧
    CechComparisonReturn.deltaOne.comp CechPresheaf.coboundary=0 :=
  ⟨CechPresheaf.actual_triple_empty,
    fun _ _ h => CechPresheaf.restriction_surjective h,
    CechComparisonReturn.actual_stalk_class_nonzero,CechComparisonReturn.actual_complex⟩

end SixBirdsBH.Access
