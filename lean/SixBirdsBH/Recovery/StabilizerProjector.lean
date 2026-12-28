import SixBirdsBH.Evaporation.TableauState

noncomputable section
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Recovery
open SixBirdsQGGR SixBirdsBH.Evaporation
variable {R B : Type*} [Fintype R] [DecidableEq R] [Fintype B] [DecidableEq B]

local instance instProjectorSupportFintype (word : List (CliffordGate (R ⊕ B))) : Fintype (coefficientSupport word) :=
  Fintype.ofFinite _

def supportMatrix (word : List (CliffordGate (R ⊕ B))) (v : coefficientSupport word) :
    CMatrix (Basis R) (Basis R) :=
  (stabilizerFamily word (coefficientEquiv (R ⊕ B) v.val)).leftPart.matrix

theorem supportMatrix_tensor (word : List (CliffordGate (R ⊕ B))) (v : coefficientSupport word) :
    relocate (sumBasisEquiv R B) (transportedCoefficient word v.val)=
      supportMatrix word v ⊗ₖ (1 : CMatrix (Basis B) _) := by
  have hs := (coefficientSupport_mem word v.val).mp v.property
  rw [transportedCoefficient,stabilizerFamily_conjugation,Pauli.split_matrix,
    rightPauli_identity _ (Finset.mem_filter.mp hs).2]
  rfl

theorem tensor_identity_injective {I J : Type*} [Fintype J] [Nonempty J] [DecidableEq J]
    (A C : CMatrix I I) (h : A ⊗ₖ (1 : CMatrix J J)=C ⊗ₖ (1 : CMatrix J J)) : A=C := by
  ext a b
  let j : J := Classical.choice inferInstance
  have he := congrArg (fun M => M (a,j) (b,j)) h
  simpa using he

theorem supportMatrix_add (word : List (CliffordGate (R ⊕ B))) (v w : coefficientSupport word) :
    supportMatrix word (v+w)=supportMatrix word v*supportMatrix word w := by
  apply tensor_identity_injective (J:=Basis B)
  rw [← supportMatrix_tensor,Submodule.coe_add,transportedCoefficient_add,relocate_mul,
    supportMatrix_tensor,supportMatrix_tensor,← Matrix.mul_kronecker_mul,Matrix.one_mul]

theorem stabilizerRadiation_support_sum (word : List (CliffordGate (R ⊕ B))) :
    (stabilizerRadiation word).matrix=(Fintype.card (Basis R) : ℂ)⁻¹ •
      ∑ v : coefficientSupport word,supportMatrix word v := by
  rw [stabilizerRadiation_expansion]
  congr 1
  rw [← Finset.sum_coe_sort (supportedZ word)]
  exact (Fintype.sum_equiv (supportCoefficientEquiv word) _ _ (fun _ => rfl)).symm

theorem supportMatrix_fixes_sum (word : List (CliffordGate (R ⊕ B))) (v : coefficientSupport word) :
    supportMatrix word v * (∑ w : coefficientSupport word,supportMatrix word w)=
      ∑ w : coefficientSupport word,supportMatrix word w := by
  rw [Matrix.mul_sum]
  simp_rw [← supportMatrix_add]
  exact Fintype.sum_equiv (Equiv.addLeft v) _ _ (fun _ => rfl)

theorem supportMatrix_fixes_density (word : List (CliffordGate (R ⊕ B))) (v : coefficientSupport word) :
    supportMatrix word v*(stabilizerRadiation word).matrix=(stabilizerRadiation word).matrix := by
  rw [stabilizerRadiation_support_sum,Matrix.mul_smul,supportMatrix_fixes_sum]

theorem supportMatrix_density_commute (word : List (CliffordGate (R ⊕ B))) (v : coefficientSupport word) :
    (stabilizerRadiation word).matrix*supportMatrix word v=(stabilizerRadiation word).matrix := by
  have he : (stabilizerRadiation word).matrix*supportMatrix word v=
      supportMatrix word v*(stabilizerRadiation word).matrix := by
    simp only [stabilizerRadiation_support_sum,Matrix.smul_mul,Matrix.mul_smul,
      Matrix.sum_mul,Matrix.mul_sum]
    apply congrArg (fun M : CMatrix (Basis R) _ => (Fintype.card (Basis R) : ℂ)⁻¹ • M)
    apply Finset.sum_congr rfl
    intro w _
    rw [← supportMatrix_add,← supportMatrix_add,add_comm]
  rw [he,supportMatrix_fixes_density]

/-- The actual reduced density is a scalar multiple of a projection. The
coefficient is derived from its constructed stabilizer-support cardinal. -/
theorem stabilizerRadiation_square (word : List (CliffordGate (R ⊕ B))) :
    (stabilizerRadiation word).matrix*(stabilizerRadiation word).matrix=
      ((Fintype.card (coefficientSupport word) : ℂ)/(Fintype.card (Basis R) : ℂ)) •
        (stabilizerRadiation word).matrix := by
  simp only [stabilizerRadiation_support_sum]
  rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    Matrix.sum_mul]
  simp_rw [supportMatrix_fixes_sum]
  rw [Finset.sum_const,Finset.card_univ,← Nat.cast_smul_eq_nsmul ℂ]
  simp only [smul_smul]
  congr 1
  simp only [div_eq_mul_inv]
  ring

end SixBirdsBH.Recovery
