import SixBirdsBH.Adequacy.QuantumLinear

noncomputable section
open scoped BigOperators Matrix
namespace SixBirdsBH.Recovery
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Adequacy
namespace KrausFamily
variable {I O K : Type*} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O] [Fintype K]

def operatorMap (M : KrausFamily I O K) : CMatrix I I →ₗ[ℂ] CMatrix O O where
  toFun := krausMap M.op
  map_add' := krausMap_add M.op
  map_smul' c P := krausMap_smul M.op c P

/-- Trace preservation and the actual Hermitian/anti-Hermitian decomposition
extend traceless HS injectivity to arbitrary complex logical matrices. -/
theorem operator_kernel_zero_of_traceless (M : KrausFamily I O K)
    (hinj : Function.Injective M.tracelessMap) (P : CMatrix I I)
    (hP : krausMap M.op P=0) : P=0 := by
  have ht : Matrix.trace P=0 := by
    have hh := trace_krausMap M.op M.complete P
    rw [hP,Matrix.trace_zero] at hh
    exact hh.symm
  have ha : krausMap M.op Pᴴ=0 := by rw [← krausMap_adjoint,hP]; simp
  let H : HS.HermitianSpace I := HS.hermitianEquiv I ⟨P+Pᴴ,by
    change (P+Pᴴ)ᴴ=P+Pᴴ
    rw [Matrix.conjTranspose_add,Matrix.conjTranspose_conjTranspose]; abel⟩
  let J : HS.HermitianSpace I := HS.hermitianEquiv I ⟨Complex.I • (P-Pᴴ),by
    change (Complex.I • (P-Pᴴ))ᴴ=Complex.I • (P-Pᴴ)
    rw [Matrix.conjTranspose_smul,Matrix.conjTranspose_sub,Matrix.conjTranspose_conjTranspose]
    simp only [Complex.star_def,Complex.conj_I,neg_smul,smul_sub]
    abel⟩
  let v : HS.TracelessSpace I := ⟨H,(HS.realTrace_eq_zero_iff H).mpr (by
    change Matrix.trace (P+Pᴴ)=0
    simp [Matrix.trace_add,Matrix.trace_conjTranspose,ht])⟩
  let w : HS.TracelessSpace I := ⟨J,(HS.realTrace_eq_zero_iff J).mpr (by
    change Matrix.trace (Complex.I • (P-Pᴴ))=0
    simp [Matrix.trace_smul,Matrix.trace_sub,Matrix.trace_conjTranspose,ht])⟩
  have hv : M.tracelessMap v=0 := by
    apply Subtype.ext
    apply HS.toMatrix_injective
    change krausMap M.op (P+Pᴴ)=0
    rw [krausMap_add,hP,ha,add_zero]
  have hw : M.tracelessMap w=0 := by
    apply Subtype.ext
    apply HS.toMatrix_injective
    change M.operatorMap (Complex.I • (P-Pᴴ))=0
    rw [map_smul,map_sub]
    change Complex.I • (krausMap M.op P-krausMap M.op Pᴴ)=0
    rw [hP,ha,sub_self,smul_zero]
  have hv0 : v=0 := hinj (hv.trans M.tracelessMap.map_zero.symm)
  have hw0 : w=0 := hinj (hw.trans M.tracelessMap.map_zero.symm)
  have hplus : P+Pᴴ=0 := congrArg (fun x : HS.TracelessSpace I => HS.toMatrix x.val) hv0
  have him : Complex.I • (P-Pᴴ)=0 := congrArg (fun x : HS.TracelessSpace I => HS.toMatrix x.val) hw0
  have he : P=Pᴴ := sub_eq_zero.mp ((smul_eq_zero.mp him).resolve_left Complex.I_ne_zero)
  rw [← he] at hplus
  ext i j
  change P i j=0
  have hh := congrArg (fun A : CMatrix I I => A i j) hplus
  change P i j+P i j=0 at hh
  linear_combination (1/2 : ℂ)*hh

theorem operatorMap_injective_of_traceless (M : KrausFamily I O K)
    (hinj : Function.Injective M.tracelessMap) : Function.Injective (krausMap M.op) := by
  intro P Q h
  apply sub_eq_zero.mp
  apply M.operator_kernel_zero_of_traceless hinj (P-Q)
  change M.operatorMap (P-Q)=0
  rw [map_sub]
  exact sub_eq_zero.mpr h

end KrausFamily
end SixBirdsBH.Recovery
