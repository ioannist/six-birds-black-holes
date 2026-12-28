import SixBirdsBH.Adequacy.ClassicalBridge

noncomputable section
open scoped Matrix ComplexOrder
namespace SixBirdsBH.Adequacy
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Prediction SixBirdsBH.Recovery

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem krausMap_subtraction {O K : Type*} [Fintype K]
    (M : K → CMatrix O I) (P Q : CMatrix I I) :
    krausMap M (P-Q)=krausMap M P-krausMap M Q := by
  simp only [krausMap,Matrix.mul_sub,Matrix.sub_mul,Finset.sum_sub_distrib]

theorem basisState_isDiag (i : I) : (basisState i).matrix.IsDiag := by
  intro a b hab
  by_cases ha : a=i
  · subst a
    have hb : b≠i := Ne.symm hab
    simp [basisState,Density.pure,Matrix.vecMulVec,hb]
  · simp [basisState,Density.pure,Matrix.vecMulVec,ha]

/-- A difference of actual diary basis projectors is a genuine diagonal,
Hermitian, trace-zero logical direction, including the singleton boundary. -/
def diagonalBasisDifference (i j : I) : DiagonalLogical I :=
  ⟨⟨HS.hermitianEquiv I ⟨(basisState i).matrix-(basisState j).matrix,by
      change ((basisState i).matrix-(basisState j).matrix)ᴴ=(basisState i).matrix-(basisState j).matrix
      rw [Matrix.conjTranspose_sub,(basisState i).positive.isHermitian.eq,
        (basisState j).positive.isHermitian.eq]⟩,
    (HS.realTrace_eq_zero_iff _).mpr (by
      change Matrix.trace ((basisState i).matrix-(basisState j).matrix)=0
      rw [Matrix.trace_sub,(basisState i).trace_one,(basisState j).trace_one,sub_self])⟩,by
    change ((basisState i).matrix-(basisState j).matrix).IsDiag
    intro a b hab
    simp [Matrix.sub_apply,basisState_isDiag i hab,basisState_isDiag j hab]⟩

variable {D F Z : Type*} [Fintype D] [DecidableEq D]
  [Fintype F] [DecidableEq F] [Fintype Z] [DecidableEq Z]
  {n : ℕ} {order : ClassicalWires D F Z ≃ Fin n}

theorem zero_classicalXi_diagonal_injective (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (h : classicalPhysicalXi S c J=0) :
    Function.Injective (fun v : DiagonalLogical (Basis D) => (accessEncodingChannel S c J).tracelessMap v.val) := by
  have hk := (classicalPhysicalXi_zero_iff_kernel S c J).mp h
  intro v w he
  dsimp only at he
  have hz : (accessEncodingChannel S c J).tracelessMap (v.val-w.val)=0 := by rw [map_sub,he,sub_self]
  have hl : classicalAccessProbe S c J (classicalEncodingEquiv S c (v-w))=0 :=
    (classicalAccessProbe_encoded S c J (v-w)).trans hz
  have hd := hk hl
  have hv : v.val-w.val=0 := (classicalDiaryProbe_encoded S c (v-w)).symm.trans hd
  exact Subtype.ext (sub_eq_zero.mp hv)

/-- Actual formation-averaged basis outputs distinguish diary labels whenever
the diagonal physical Xi vanishes. No orthogonality or positive inverse is
inferred from injectivity without the separate primary source theorem. -/
theorem zero_classicalXi_average_injective (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (h : classicalPhysicalXi S c J=0) :
    Function.Injective (averagedClassicalAccessDensity S c J) := by
  intro d e he
  let v := diagonalBasisDifference (flagWord d) (flagWord e)
  have hz : (accessEncodingChannel S c J).tracelessMap v.val=0 := by
    apply Subtype.ext
    apply HS.toMatrix_injective
    change krausMap (accessEncodingChannel S c J).op
      ((basisState (flagWord d)).matrix-(basisState (flagWord e)).matrix)=0
    rw [krausMap_subtraction,accessEncodingChannel_basis,accessEncodingChannel_basis,he,sub_self]
  have hv : v=0 := (zero_classicalXi_diagonal_injective S c J h)
    (hz.trans (by simp))
  have hm := congrArg (fun x : DiagonalLogical (Basis D) => HS.toMatrix x.val.val) hv
  change (basisState (flagWord d)).matrix-(basisState (flagWord e)).matrix=0 at hm
  exact flagWord_injective (basisState_injective (density_ext (sub_eq_zero.mp hm)))

end SixBirdsBH.Adequacy
