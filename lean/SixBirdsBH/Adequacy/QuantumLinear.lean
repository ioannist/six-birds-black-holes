import SixBirdsBH.Recovery.FormationEncoding
import SixBirdsQGGR.Foundation.Traceless

noncomputable section
open scoped BigOperators Matrix InnerProductSpace
namespace SixBirdsBH.Adequacy
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
variable {I O K : Type*} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O] [Fintype K]

theorem krausMap_add (M : K → CMatrix O I) (P Q : CMatrix I I) :
    krausMap M (P+Q)=krausMap M P+krausMap M Q := by
  simp [krausMap,Matrix.mul_add,Matrix.add_mul,Finset.sum_add_distrib]

theorem krausMap_adjoint (M : K → CMatrix O I) (P : CMatrix I I) :
    (krausMap M P)ᴴ=krausMap M Pᴴ := by
  simp [krausMap,Matrix.conjTranspose_sum,Matrix.conjTranspose_mul,Matrix.mul_assoc]

/-- Actual finite quantum channels as real-linear Hilbert-Schmidt maps.
The Hermitian/traceless domains follow from matrix action and completeness. -/
def _root_.SixBirdsBH.Recovery.KrausFamily.hermitianMap (M : KrausFamily I O K) : HS.HermitianSpace I →ₗ[ℝ] HS.HermitianSpace O where
  toFun v := HS.hermitianEquiv O ⟨krausMap M.op (HS.toMatrix v),by
    change (krausMap M.op (HS.toMatrix v))ᴴ=krausMap M.op (HS.toMatrix v)
    rw [krausMap_adjoint,HS.toMatrix_hermitian]⟩
  map_add' v w := by
    apply HS.toMatrix_injective
    change krausMap M.op (HS.toMatrix v+HS.toMatrix w)=krausMap M.op (HS.toMatrix v)+krausMap M.op (HS.toMatrix w)
    exact krausMap_add _ _ _
  map_smul' c v := by
    apply HS.toMatrix_injective
    change krausMap M.op (c • HS.toMatrix v)=c • krausMap M.op (HS.toMatrix v)
    simpa only [Complex.coe_smul] using krausMap_smul M.op (c : ℂ) (HS.toMatrix v)

theorem _root_.SixBirdsBH.Recovery.KrausFamily.hermitianMap_matrix (M : KrausFamily I O K) (v : HS.HermitianSpace I) :
    HS.toMatrix (M.hermitianMap v)=krausMap M.op (HS.toMatrix v) := rfl

def _root_.SixBirdsBH.Recovery.KrausFamily.tracelessMap (M : KrausFamily I O K) : HS.TracelessSpace I →ₗ[ℝ] HS.TracelessSpace O where
  toFun v := ⟨M.hermitianMap v.val,by
    apply (HS.realTrace_eq_zero_iff _).mpr
    rw [M.hermitianMap_matrix,trace_krausMap M.op M.complete,HS.traceless_trace]⟩
  map_add' v w := by apply Subtype.ext; exact M.hermitianMap.map_add _ _
  map_smul' c v := by apply Subtype.ext; exact M.hermitianMap.map_smul c v.val

theorem _root_.SixBirdsBH.Recovery.KrausFamily.tracelessMap_matrix (M : KrausFamily I O K) (v : HS.TracelessSpace I) :
    HS.toMatrix (M.tracelessMap v).val=krausMap M.op (HS.toMatrix v.val) := rfl

end SixBirdsBH.Adequacy
