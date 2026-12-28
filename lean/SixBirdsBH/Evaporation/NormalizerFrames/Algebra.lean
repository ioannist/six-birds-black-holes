import SixBirdsBH.Evaporation.GeneratorFaithfulness.Products
import SixBirdsBH.Decoding.PartialCut.SignedFrame

noncomputable section
open scoped BigOperators Matrix Kronecker CharTwo
namespace SixBirdsBH.Evaporation.NormalizerFrames
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
open SixBirdsBH.Decoding.PartialCut SixBirdsBH.Evaporation.GeneratorFaithfulness
variable {W : Type*} [Fintype W] [DecidableEq W]

def overlapCount (p : Pauli W) : ℕ := (Finset.univ.filter (fun w=>p.x w && p.z w)).card

theorem phase_square (r : Fin 4) : phase r*phase r=(-1 : ℂ)^r.val := by
  fin_cases r <;> norm_num [phase,pow_succ]

theorem pauli_square_sign (p : Pauli W) :
    p.matrix*p.matrix=(-1 : ℂ)^(p.phaseIndex.val+overlapCount p) • (1 : CMatrix (Basis W) (Basis W)) := by
  have ht : (p.multiply p).TrivialBits := by
    constructor <;> intro w <;> simp [Pauli.multiply]
  calc
    _=phase (p.multiply p).phaseIndex • (1 : CMatrix (Basis W) (Basis W)) := by
      rw [←Pauli.multiply_matrix,Pauli.matrix_of_trivial _ ht]
    _=_ := by simp only [Pauli.multiply_phase,phase_square,pow_add,overlapCount,Bool.and_comm]

/-- The exact Hermitian phase convention used by the tiny signed-frame census. -/
theorem hermitian_phase_parity (p : Pauli W) (hp : p.matrixᴴ=p.matrix) :
    p.phaseIndex.val%2=overlapCount p%2 := by
  have hs : p.matrix*p.matrix=1 := by
    have hu := p.isometry
    change p.matrixᴴ*p.matrix=1 at hu
    rwa [hp] at hu
  rw [pauli_square_sign] at hs
  have he := congrArg (fun M : CMatrix (Basis W) (Basis W)=>M (zeroWord W) (zeroWord W)) hs
  have hc : (-1 : ℂ)^(p.phaseIndex.val+overlapCount p)=1 := by
    simpa [Matrix.smul_apply,smul_eq_mul] using he
  have hev : Even (p.phaseIndex.val+overlapCount p) :=
    (neg_one_pow_eq_one_iff_even (by norm_num : (-1 : ℂ)≠1)).mp hc
  have hm : (p.phaseIndex.val+overlapCount p)%2=0 := Nat.even_iff.mp hev
  omega

theorem pauli_matrix_nonzero (p : Pauli W) : p.matrix≠0 := by
  intro h
  have hu := p.isometry
  change p.matrixᴴ*p.matrix=1 at hu
  rw [h] at hu
  have he := congrArg (fun M : CMatrix (Basis W) (Basis W)=>M (zeroWord W) (zeroWord W)) hu
  norm_num at he

theorem pauli_product_nonzero (p q : Pauli W) : p.matrix*q.matrix≠0 := by
  rw [←Pauli.multiply_matrix]
  exact pauli_matrix_nonzero (p.multiply q)

theorem binary_sign_injective : Function.Injective (fun b : ZMod 2=>(-1 : ℂ)^b.val) := by
  intro a b h
  have h1 : (1 : ZMod 2).val=1 := by decide
  fin_cases a <;> fin_cases b
  all_goals first | rfl | (norm_num [h1] at h)

theorem pairing_of_actual_sign (p q : Pauli W) (b : ZMod 2)
    (h : p.matrix*q.matrix=(-1 : ℂ)^b.val • (q.matrix*p.matrix)) :
    labelPairing p.binary q.binary=b := by
  apply binary_sign_injective
  apply smul_left_injective ℂ (pauli_product_nonzero q p)
  exact (pauli_pairing_commutation p q).symm.trans h

/-- Conjugation transports the actual full signed multiplication relation;
the binary pairing conclusion is derived by nonzero matrix cancellation. -/
theorem conjugation_preserves_pairing (U : CMatrix (Basis W) (Basis W)) (hU : IsEncoding U)
    (p q p' q' : Pauli W) (hp : conjugate U p.matrix=p'.matrix)
    (hq : conjugate U q.matrix=q'.matrix) :
    labelPairing p'.binary q'.binary=labelPairing p.binary q.binary := by
  apply pairing_of_actual_sign
  have he := congrArg (conjugate U) (pauli_pairing_commutation p q)
  simpa only [conjugate_mul U hU,conjugate_smul,hp,hq] using he

abbrev FrameIndex (W : Type*) := Bool × W

def inputAxis (i : FrameIndex W) : Pauli W := if i.1 then inputZ i.2 else inputX i.2

def axisLabel (i : FrameIndex W) : BinaryLabel W := if i.1 then zLabel i.2 else xLabel i.2

def axisGram (i j : FrameIndex W) : ZMod 2 := if i.2=j.2 ∧ i.1≠j.1 then 1 else 0

theorem inputAxis_binary (i : FrameIndex W) : (inputAxis i).binary=axisLabel i := by
  rcases i with ⟨b,q⟩
  cases b <;> apply Prod.ext <;> funext w <;>
    simp [inputAxis,inputX,inputZ,axisLabel,Pauli.binary,bitValue,xLabel,zLabel,Pi.single_apply,eq_comm]

theorem inputAxis_hermitian (i : FrameIndex W) : (inputAxis i).matrixᴴ=(inputAxis i).matrix := by
  rcases i with ⟨b,q⟩
  cases b <;> apply pauli_no_overlap_hermitian
  all_goals simp [inputAxis,inputX,inputZ]

theorem inputAxis_pairing (i j : FrameIndex W) : labelPairing (axisLabel i) (axisLabel j)=axisGram i j := by
  rcases i with ⟨b,q⟩
  rcases j with ⟨c,r⟩
  cases b <;> cases c <;>
    simp [axisLabel,axisGram,labelPairing_apply,dotProduct,xLabel,zLabel,Pi.single_apply,eq_comm]

theorem image_hermitian (U : CMatrix (Basis W) (Basis W)) (rows : FrameIndex W → Pauli W)
    (he : ∀ i,conjugate U (inputAxis i).matrix=(rows i).matrix) (i : FrameIndex W) :
    (rows i).matrixᴴ=(rows i).matrix := by
  rw [←he i]
  simp only [conjugate,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
    inputAxis_hermitian,Matrix.mul_assoc]

theorem image_phase_parity (U : CMatrix (Basis W) (Basis W)) (rows : FrameIndex W → Pauli W)
    (he : ∀ i,conjugate U (inputAxis i).matrix=(rows i).matrix) (i : FrameIndex W) :
    (rows i).phaseIndex.val%2=overlapCount (rows i)%2 :=
  hermitian_phase_parity (rows i) (image_hermitian U rows he i)

/-- The COMPLETE2n-by2n canonical binary Gram, not a supplied pairing premise. -/
theorem images_binary_gram (U : CMatrix (Basis W) (Basis W)) (hU : IsEncoding U)
    (rows : FrameIndex W → Pauli W)
    (he : ∀ i,conjugate U (inputAxis i).matrix=(rows i).matrix) (i j : FrameIndex W) :
    labelPairing (rows i).binary (rows j).binary=axisGram i j := by
  calc
    _=labelPairing (inputAxis i).binary (inputAxis j).binary :=
      conjugation_preserves_pairing U hU _ _ _ _ (he i) (he j)
    _=_ := by rw [inputAxis_binary,inputAxis_binary,inputAxis_pairing]

#print axioms phase_square
#print axioms pauli_square_sign
#print axioms hermitian_phase_parity
#print axioms pauli_matrix_nonzero
#print axioms pauli_product_nonzero
#print axioms binary_sign_injective
#print axioms pairing_of_actual_sign
#print axioms conjugation_preserves_pairing
#print axioms inputAxis_binary
#print axioms inputAxis_hermitian
#print axioms inputAxis_pairing
#print axioms image_hermitian
#print axioms image_phase_parity
#print axioms images_binary_gram
end SixBirdsBH.Evaporation.NormalizerFrames
