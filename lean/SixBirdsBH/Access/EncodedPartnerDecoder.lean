import SixBirdsBH.Access.NativeEncodedPartner

noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder
namespace SixBirdsBH.Access
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Decoding SixBirdsBH.Instruments

theorem adjoint_encoding {I : Type*} [Fintype I] [DecidableEq I]
    (U : CMatrix I I) (hU : IsEncoding U) : IsEncoding Uᴴ := by
  change Uᴴᴴ*Uᴴ=1
  rw [Matrix.conjTranspose_conjTranspose]
  exact mul_eq_one_comm.mp hU

/-- The named target is the actual decoded Bell partner. -/
theorem encoded_bell_decoder_return (U : CMatrix Qubit Qubit) (hU : IsEncoding U) :
    (encodedBell U hU).encode ((1 : CMatrix Qubit Qubit) ⊗ₖ Uᴴ)
      (local_product_isometry 1 Uᴴ (by simp [IsEncoding]) (adjoint_encoding U hU))=bellDensity Qubit := by
  apply density_ext
  change (1 ⊗ₖ Uᴴ)*((1 ⊗ₖ U)*(bellDensity Qubit).matrix*(1 ⊗ₖ U)ᴴ)*(1 ⊗ₖ Uᴴ)ᴴ=_
  simp only [Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,Matrix.conjTranspose_conjTranspose]
  calc
    _=((1 : CMatrix Qubit Qubit) ⊗ₖ Uᴴ)*((1 ⊗ₖ U)*(bellDensity Qubit).matrix*(1 ⊗ₖ Uᴴ))*(1 ⊗ₖ U) := rfl
    _=(((1 : CMatrix Qubit Qubit) ⊗ₖ Uᴴ)*(1 ⊗ₖ U))*(bellDensity Qubit).matrix*((1 ⊗ₖ Uᴴ)*(1 ⊗ₖ U)) := by noncomm_ring
    _=_ := by rw [← Matrix.mul_kronecker_mul,hU,Matrix.one_mul,Matrix.one_kronecker_one,Matrix.one_mul,Matrix.mul_one]

def phasePartnerInverseWord : List (CliffordGate Unit) := [.single .sdg (),.single .h ()]

theorem phase_partner_inverse_word : relocate unitBasisEquiv (cliffordCircuitMatrix phasePartnerInverseWord)=phasePartnerUnitaryᴴ := by
  have he (a b : Basis Unit) : (fun w : {w : Unit // w≠()} => a w.val)=(fun w => b w.val) := by
    funext w
    exact (w.property (Subsingleton.elim _ _)).elim
  have hs (g : SingleClifford) : relocate unitBasisEquiv (CliffordGate.single g ()).matrix=g.matrix hadamardCoefficient := by
    ext a b
    simp only [relocate,Matrix.submatrix_apply,singleGate_matrix_apply]
    rw [if_pos (he (unitBasisEquiv.symm a) (unitBasisEquiv.symm b)),mul_one]
    rfl
  simp only [phasePartnerInverseWord,cliffordCircuitMatrix,Matrix.one_mul,relocate_mul,hs,
    phasePartnerUnitary,Matrix.conjTranspose_mul]
  change OneGate.h.matrix*OneGate.sdg.matrix=OneGate.h.matrixᴴ*OneGate.s.matrixᴴ
  rw [← OneGate.inverse_matrix,← OneGate.inverse_matrix]
  rfl

theorem phase_partner_inverse_word_length : phasePartnerInverseWord.length=2 := rfl

/-- Explicit source marginal return before applying the early-only inverse. -/
theorem encoded_partner_local_return :
    localMarginal encodedPartnerPrepared=encodedBell phasePartnerUnitary phase_partner_isometry := by
  rw [encoded_partner_prepared_return]
  apply density_ext
  ext p q
  change (∑ a : Qubit,(basisState (0 : Qubit)).matrix a a*(encodedBell phasePartnerUnitary phase_partner_isometry).matrix p q)=_
  simp [basisState,Density.pure,Matrix.vecMulVec]

theorem native_early_decoded_bell :
    (localMarginal encodedPartnerPrepared).encode ((1 : CMatrix Qubit Qubit) ⊗ₖ phasePartnerUnitaryᴴ)
      (local_product_isometry 1 _ (by simp [IsEncoding]) (adjoint_encoding _ phase_partner_isometry))=bellDensity Qubit := by
  rw [encoded_partner_local_return]
  exact encoded_bell_decoder_return _ _

end SixBirdsBH.Access
