import SixBirdsBH.Limits.NativeEscapeBudget

/-!
SOURCE CONSTRUCTION ONLY; the primary agent owns compiler checking.

For a fixed physical effect E, exact discrimination of two basis inputs
forces a concrete real quadratic to vanish. Properness is earned for every
complex matrix E: identity and a literal native H,S,S,H bit-flip exchange
the two columns, and their polynomial values sum to two. The actual native
words lie in the full original special unitary group once N>=4.

This file does not assume or prove a design-implies-hardness principle,
source probability bound, coherent-code effect construction, or final
depth lower bound. The effect/decoder bridge is separate from the actual
polynomial, degree, evaluation, and native properness constructed here.
-/

noncomputable section
open scoped BigOperators Matrix

namespace SixBirdsBH.Limits.Depth.NativeDecoderPolynomial
attribute [local instance] Classical.propDecidable

open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Decoding
open NativeWordSource NativeCutPolynomials NativeAlgebraicLoci NativeEscapeBudget

section QuadraticResponse

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Literal real part of the response of a fixed complex effect to a column. -/
def columnResponse (E U : Matrix I I ℂ) (x : I) : ℝ :=
  (Matrix.trace (E*rawColumn U x)).re

/-- Explicit real-coordinate quadratic, with no polynomial-realization field. -/
def responsePolynomial (E : Matrix I I ℂ) (x : I) : Polynomial I :=
  ∑ i, ∑ k, (MvPolynomial.C (E i k).re * productReal i x k x -
    MvPolynomial.C (E i k).im * productImag i x k x)

def decoderPolynomial (E : Matrix I I ℂ) (x y : I) : Polynomial I :=
  1-responsePolynomial E x+responsePolynomial E y

theorem columnResponse_sum (E U : Matrix I I ℂ) (x : I) :
    columnResponse E U x = ∑ i, ∑ k, (E i k*(star (U i x)*U k x)).re := by
  simp only [columnResponse,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,
    rawColumn,Matrix.vecMulVec_apply,Pi.star_apply,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro k _
  congr 1
  ring

theorem eval_responsePolynomial (E U : Matrix I I ℂ) (x : I) :
    MvPolynomial.eval (coordinates U) (responsePolynomial E x)=columnResponse E U x := by
  rw [columnResponse_sum]
  simp [responsePolynomial,Complex.mul_re]

theorem eval_decoderPolynomial (E U : Matrix I I ℂ) (x y : I) :
    MvPolynomial.eval (coordinates U) (decoderPolynomial E x y)=
      1-columnResponse E U x+columnResponse E U y := by
  simp [decoderPolynomial,eval_responsePolynomial]

private theorem constant_product_degree (a : ℝ) (p : Polynomial I)
    (hp : p.totalDegree≤2) : (MvPolynomial.C a*p).totalDegree≤2 := by
  calc
    _ ≤ (MvPolynomial.C a : Polynomial I).totalDegree+p.totalDegree :=
      MvPolynomial.totalDegree_mul _ _
    _ ≤ 0+2 := Nat.add_le_add (by simp) hp
    _ = _ := rfl

theorem responsePolynomial_degree (E : Matrix I I ℂ) (x : I) :
    (responsePolynomial E x).totalDegree≤2 := by
  unfold responsePolynomial
  apply MvPolynomial.totalDegree_finsetSum_le
  intro i _
  apply MvPolynomial.totalDegree_finsetSum_le
  intro k _
  exact (MvPolynomial.totalDegree_sub _ _).trans (max_le
    (constant_product_degree _ _ (productReal_degree _ _ _ _))
    (constant_product_degree _ _ (productImag_degree _ _ _ _)))

theorem decoderPolynomial_degree (E : Matrix I I ℂ) (x y : I) :
    (decoderPolynomial E x y).totalDegree≤2 := by
  unfold decoderPolynomial
  apply (MvPolynomial.totalDegree_add _ _).trans
  apply max_le
  · exact (MvPolynomial.totalDegree_sub _ _).trans
      (max_le (by simp) (responsePolynomial_degree E x))
  · exact responsePolynomial_degree E y

/-- Physical encoded-basis response, reusing the actual density semantics. -/
theorem columnResponse_encoded_basis (E U : Matrix I I ℂ) (hU : IsEncoding U) (x : I) :
    columnResponse E U x =
      (Matrix.trace (E*((basisState x).encode U hU).matrix)).re := by
  have he : rawColumn U x=((basisState x).encode U hU).matrix := by
    ext i k
    simpa only [rawColumn,Matrix.vecMulVec_apply,Pi.star_apply] using
      (SixBirdsBH.Examples.basis_encoded_matrix x U hU i k).symm
  rw [columnResponse,he]

theorem columnResponse_one (E : Matrix I I ℂ) (x : I) :
    columnResponse E 1 x=(E x x).re := by
  simp [columnResponse,rawColumn,Matrix.trace,Matrix.mul_apply,
    Matrix.vecMulVec,Matrix.one_apply,eq_comm]

/-- Exact two-input correctness is only used for this zero-locus inclusion. -/
theorem decoderPolynomial_zero_of_responses (E U : Matrix I I ℂ) (x y : I)
    (hx : columnResponse E U x=1) (hy : columnResponse E U y=0) :
    MvPolynomial.eval (coordinates U) (decoderPolynomial E x y)=0 := by
  rw [eval_decoderPolynomial,hx,hy]
  norm_num

theorem decoderPolynomial_zero_of_encoded_responses (E U : Matrix I I ℂ)
    (hU : IsEncoding U) (x y : I)
    (hx : (Matrix.trace (E*((basisState x).encode U hU).matrix)).re=1)
    (hy : (Matrix.trace (E*((basisState y).encode U hU).matrix)).re=0) :
    MvPolynomial.eval (coordinates U) (decoderPolynomial E x y)=0 := by
  apply decoderPolynomial_zero_of_responses
  · simpa only [columnResponse_encoded_basis E U hU x] using hx
  · simpa only [columnResponse_encoded_basis E U hU y] using hy

end QuadraticResponse

section ActualNativeFlip

variable {W : Type*} [Fintype W] [DecidableEq W]

def flipQubit (b : Qubit) : Qubit := if b=0 then 1 else 0

def flipBasis (q : W) (b : Basis W) : Basis W :=
  fun w => if w=q then flipQubit (b q) else b w

theorem flipQubit_involutive (b : Qubit) : flipQubit (flipQubit b)=b := by
  fin_cases b <;> norm_num [flipQubit]

theorem flipBasis_involutive (q : W) (b : Basis W) : flipBasis q (flipBasis q b)=b := by
  funext w
  by_cases hw : w=q
  · subst w
    simp [flipBasis,flipQubit_involutive]
  · simp [flipBasis,hw]

theorem flipBasis_ne (q : W) (b : Basis W) : flipBasis q b≠b := by
  intro he
  have hq := congrFun he q
  have hall : ∀ a : Qubit, flipQubit a≠a := by
    intro a
    fin_cases a <;> norm_num [flipQubit]
  have hbit := hall (b q)
  exact hbit (by simpa only [flipBasis,if_pos rfl] using hq)

/-- Literal source alphabet: there is no X letter silently added to the law. -/
def nativeFlipWord (q : W) : List (NativeLetter W) :=
  [.single .h q,.single .s q,.single .s q,.single .h q]

theorem nativeFlipWord_length (q : W) : (nativeFlipWord q).length=4 := rfl

private theorem hssh_matrix :
    OneGate.h.matrix*OneGate.s.matrix*OneGate.s.matrix*OneGate.h.matrix=OneGate.x.matrix := by
  have hr : hadamardCoefficient*hadamardCoefficient=(1/2 : ℂ) := by
    simpa only [hadamardCoefficient_star] using hadamardCoefficient_norm
  ext i k
  fin_cases i <;> fin_cases k <;>
    norm_num [OneGate.matrix,SingleClifford.matrix,xMatrix,Matrix.mul_apply,
      Fin.sum_univ_succ] <;> ring_nf <;> norm_num [Complex.I_sq] <;> linear_combination 2*hr

theorem nativeFlipWord_matrix (q : W) :
    nativeListMatrix (nativeFlipWord q)=(CliffordGate.single .x q).matrix := by
  calc
    _ = singleLift q OneGate.h.matrix * singleLift q OneGate.s.matrix *
        singleLift q OneGate.s.matrix * singleLift q OneGate.h.matrix := by
      simp [nativeFlipWord,nativeListMatrix,NativeLetter.toPlaced,NativeSingle.toOne,
        placedWordMatrix,singleLift_oneGate,PlacedGate.matrix]
    _ = singleLift q (OneGate.h.matrix*OneGate.s.matrix*OneGate.s.matrix*OneGate.h.matrix) := by
      simp only [map_mul]
    _ = _ := by rw [hssh_matrix]; rfl

private theorem xMatrix_column (a b : Qubit) :
    xMatrix a b=if a=flipQubit b then 1 else 0 := by
  fin_cases a <;> fin_cases b <;> norm_num [xMatrix,flipQubit]

private theorem eq_flipBasis_iff (q : W) (a b : Basis W) :
    a=flipBasis q b ↔ a q=flipQubit (b q) ∧
      (fun w : {w : W // w≠q} => a w.val)=(fun w : {w : W // w≠q} => b w.val) := by
  constructor
  · intro he
    subst a
    constructor
    · simp [flipBasis]
    · funext w
      simp [flipBasis,w.property]
  · rintro ⟨hq,hr⟩
    funext w
    by_cases hw : w=q
    · subst w
      simpa only [flipBasis,if_pos rfl] using hq
    · have h := congrFun hr (⟨w,hw⟩ : {w : W // w≠q})
      simpa only [flipBasis,if_neg hw] using h

/-- Exact matrix column permutation of the native HSSH witness. -/
theorem nativeFlipWord_column (q : W) (a b : Basis W) :
    nativeListMatrix (nativeFlipWord q) a b=if a=flipBasis q b then 1 else 0 := by
  rw [nativeFlipWord_matrix,singleGate_matrix_apply]
  change xMatrix (a q) (b q) *
    (if (fun w : {w : W // w≠q} => a w.val)=(fun w : {w : W // w≠q} => b w.val)
      then 1 else 0) = _
  rw [xMatrix_column]
  simp only [eq_flipBasis_iff]
  split_ifs <;> simp_all

theorem nativeFlipWord_response (E : CMatrix (Basis W) (Basis W)) (q : W) (x : Basis W) :
    columnResponse E (nativeListMatrix (nativeFlipWord q)) x=
      columnResponse E 1 (flipBasis q x) := by
  have hc : rawColumn (nativeListMatrix (nativeFlipWord q)) x=rawColumn 1 (flipBasis q x) := by
    ext i k
    simp [rawColumn,Matrix.vecMulVec,nativeFlipWord_column,Matrix.one_apply]
  rw [columnResponse,hc]
  rfl

/-- E is arbitrary: exchanging the two inputs makes the two polynomial
values add to two, so their common-zero locus cannot be all of SU. -/
theorem identity_flip_sum_two (E : CMatrix (Basis W) (Basis W))
    (q : W) (x : Basis W) :
    MvPolynomial.eval (coordinates (1 : CMatrix (Basis W) (Basis W)))
        (decoderPolynomial E x (flipBasis q x)) +
      MvPolynomial.eval (coordinates (nativeListMatrix (nativeFlipWord q)))
        (decoderPolynomial E x (flipBasis q x))=2 := by
  rw [eval_decoderPolynomial,eval_decoderPolynomial,nativeFlipWord_response,
    nativeFlipWord_response,flipBasis_involutive]
  ring

/-- Explicit native properness witness, of length zero or four. The length
need not equal the sampled word length: this certifies algebraic properness. -/
theorem decoderPolynomial_native_proper (E : CMatrix (Basis W) (Basis W))
    (q : W) (x : Basis W) (hW : 4≤Fintype.card W) :
    ∃ word : List (NativeLetter W),
      (word=[] ∨ word=nativeFlipWord q) ∧
      IsEncoding (nativeListMatrix word) ∧ Matrix.det (nativeListMatrix word)=1 ∧
      MvPolynomial.eval (coordinates (nativeListMatrix word))
        (decoderPolynomial E x (flipBasis q x))≠0 := by
  have hs := identity_flip_sum_two E q x
  by_cases hz : MvPolynomial.eval (coordinates (1 : CMatrix (Basis W) (Basis W)))
      (decoderPolynomial E x (flipBasis q x))=0
  · refine ⟨nativeFlipWord q,Or.inr rfl,native_list_isometry _,native_word_determinant hW _,?_⟩
    intro he
    rw [hz,he] at hs
    norm_num at hs
  · refine ⟨[],Or.inl rfl,native_list_isometry _,native_word_determinant hW _,?_⟩
    simpa only [nativeListMatrix,List.map_nil,placedWordMatrix] using hz

theorem decoderPolynomial_proper_SU (E : CMatrix (Basis W) (Basis W))
    (q : W) (x : Basis W) (hW : 4≤Fintype.card W) :
    ∃ U : Matrix.specialUnitaryGroup (Basis W) ℂ,
      MvPolynomial.eval (coordinates (U : CMatrix (Basis W) (Basis W)))
        (decoderPolynomial E x (flipBasis q x))≠0 := by
  letI : Nonempty W := ⟨q⟩
  obtain ⟨word,_,_,_,hp⟩ := decoderPolynomial_native_proper E q x hW
  exact ⟨⟨nativeListMatrix word,native_word_mem_specialUnitaryGroup hW word⟩,hp⟩

end ActualNativeFlip

section OriginalDiaryPair

variable {D F Z : Type*} [Fintype D] [DecidableEq D]
  [Fintype F] [DecidableEq F] [Fintype Z] [DecidableEq Z]

def originalZeroInput : Basis (ClassicalWires D F Z) :=
  flagWord (classicalFlags (Z:=Z) (zeroFlags D) (zeroFlags F))

def originalOneInput (p : D) : Basis (ClassicalWires D F Z) :=
  flagWord (classicalFlags (Z:=Z) (oneDiaryBit p) (zeroFlags F))

theorem original_pair_flip (p : D) :
    originalOneInput (F:=F) (Z:=Z) p=flipBasis (Sum.inl p) (originalZeroInput (D:=D) (F:=F) (Z:=Z)) := by
  funext w
  rcases w with d | f | z
  · by_cases hd : d=p <;>
      simp [originalZeroInput,originalOneInput,flagWord,classicalFlags,
        zeroFlags,oneDiaryBit,flipBasis,flipQubit,hd]
  · simp [originalZeroInput,originalOneInput,flagWord,classicalFlags,
      zeroFlags,oneDiaryBit,flipBasis,flipQubit]
  · simp [originalZeroInput,originalOneInput,flagWord,classicalFlags,
      zeroFlags,oneDiaryBit,flipBasis,flipQubit]

theorem original_inputs_distinct (p : D) :
    originalZeroInput (D:=D) (F:=F) (Z:=Z) ≠ originalOneInput (F:=F) (Z:=Z) p := by
  rw [original_pair_flip]
  exact Ne.symm (flipBasis_ne _ _)

def originalDecoderPolynomial
    (E : CMatrix (Basis (ClassicalWires D F Z)) (Basis (ClassicalWires D F Z)))
    (p : D) : Polynomial (Basis (ClassicalWires D F Z)) :=
  decoderPolynomial E originalZeroInput (originalOneInput p)

theorem originalDecoderPolynomial_degree
    (E : CMatrix (Basis (ClassicalWires D F Z)) (Basis (ClassicalWires D F Z))) (p : D) :
    (originalDecoderPolynomial E p).totalDegree≤2 := decoderPolynomial_degree _ _ _

theorem originalDecoderPolynomial_proper_SU
    (E : CMatrix (Basis (ClassicalWires D F Z)) (Basis (ClassicalWires D F Z))) (p : D)
    (hW : 4≤Fintype.card (ClassicalWires D F Z)) :
    ∃ U : Matrix.specialUnitaryGroup (Basis (ClassicalWires D F Z)) ℂ,
      MvPolynomial.eval (coordinates (U : CMatrix _ _)) (originalDecoderPolynomial E p)≠0 := by
  unfold originalDecoderPolynomial
  rw [original_pair_flip]
  exact decoderPolynomial_proper_SU E (Sum.inl p) originalZeroInput hW

end OriginalDiaryPair

#print axioms columnResponse
#print axioms responsePolynomial
#print axioms decoderPolynomial
#print axioms columnResponse_sum
#print axioms eval_responsePolynomial
#print axioms eval_decoderPolynomial
#print axioms responsePolynomial_degree
#print axioms decoderPolynomial_degree
#print axioms columnResponse_encoded_basis
#print axioms columnResponse_one
#print axioms decoderPolynomial_zero_of_responses
#print axioms decoderPolynomial_zero_of_encoded_responses
#print axioms flipQubit
#print axioms flipBasis
#print axioms flipQubit_involutive
#print axioms flipBasis_involutive
#print axioms flipBasis_ne
#print axioms nativeFlipWord
#print axioms nativeFlipWord_length
#print axioms nativeFlipWord_matrix
#print axioms nativeFlipWord_column
#print axioms nativeFlipWord_response
#print axioms identity_flip_sum_two
#print axioms decoderPolynomial_native_proper
#print axioms decoderPolynomial_proper_SU
#print axioms originalZeroInput
#print axioms originalOneInput
#print axioms original_pair_flip
#print axioms original_inputs_distinct
#print axioms originalDecoderPolynomial
#print axioms originalDecoderPolynomial_degree
#print axioms originalDecoderPolynomial_proper_SU

end SixBirdsBH.Limits.Depth.NativeDecoderPolynomial
