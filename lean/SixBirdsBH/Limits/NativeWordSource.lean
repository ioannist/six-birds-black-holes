import SixBirdsBH.Decoding.PlacedGates
import SixBirdsBH.Foundation.ClockLaw
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Data.Fintype.BigOperators

/-! Actual finite iid H,S,T,CX word source. Uniformity is on syntax, retaining
multiplicities of matrix realizations. The native schedule below uses one
initial word and one retained typed hole-only suffix; it does not use the
Clifford-only LegalSchedule carrier. No escape, moment, or success conclusion
is a field of this source. -/
noncomputable section
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Limits.NativeWordSource
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 3000000
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Decoding

inductive NativeSingle where
  | h | s | t
  deriving DecidableEq, Fintype

def NativeSingle.toOne : NativeSingle → OneGate
  | .h => .h | .s => .s | .t => .t

/-- Exactly the native alphabet; no inverses or lazy letters are inserted. -/
inductive NativeLetter (W : Type*) where
  | single (gate : NativeSingle) (wire : W)
  | cx (pair : {p : W × W // p.1≠p.2})
  deriving DecidableEq

def nativeLetterEquiv (W : Type*) :
    NativeLetter W ≃ ((NativeSingle × W) ⊕ {p : W × W // p.1≠p.2}) where
  toFun
    | .single g w => .inl (g,w)
    | .cx p => .inr p
  invFun
    | .inl p => .single p.1 p.2
    | .inr p => .cx p
  left_inv g := by cases g <;> rfl
  right_inv g := by cases g <;> rfl

instance {W : Type*} [Fintype W] [DecidableEq W] : Fintype (NativeLetter W) :=
  Fintype.ofEquiv _ (nativeLetterEquiv W).symm

instance {W : Type*} [Nonempty W] : Nonempty (NativeLetter W) :=
  ⟨.single .h (Classical.choice ‹Nonempty W›)⟩

variable {W : Type*} [Fintype W] [DecidableEq W]

def NativeLetter.toPlaced : NativeLetter W → PlacedGate W
  | .single g w => .single g.toOne w
  | .cx p => .cx p

def NativeLetter.matrix (g : NativeLetter W) : CMatrix (Basis W) (Basis W) :=
  g.toPlaced.matrix

theorem NativeLetter.isometry (g : NativeLetter W) : IsEncoding g.matrix :=
  g.toPlaced.isometry

/-- Exact syntax count, including directed CX placements. -/
theorem native_alphabet_card :
    Fintype.card (NativeLetter W)=Fintype.card W*(Fintype.card W+2) := by
  let diag : {p : W × W // p.1=p.2} ≃ W :=
    { toFun := fun p => p.val.1
      invFun := fun w => ⟨(w,w),rfl⟩
      left_inv := by
        rintro ⟨⟨a,b⟩,h⟩
        apply Subtype.ext
        dsimp at h ⊢
        cases h
        rfl
      right_inv := fun _ => rfl }
  have hd : Fintype.card {p : W × W // p.1=p.2}=Fintype.card W :=
    Fintype.card_congr diag
  have hp : Fintype.card {p : W × W // p.1≠p.2}=
      Fintype.card W*Fintype.card W-Fintype.card W := by
    simpa only [Fintype.card_prod,hd] using
      Fintype.card_subtype_compl (fun p : W × W => p.1=p.2)
  have hc := Fintype.card_congr (nativeLetterEquiv W)
  have hs : Fintype.card NativeSingle=3 := by decide
  simp only [Fintype.card_sum,Fintype.card_prod,hs,hp] at hc
  have hsub := Nat.sub_add_cancel (Nat.le_mul_self (Fintype.card W))
  nlinarith

/-- Fixed-length chronological syntax. Its law is not a uniform matrix-image law. -/
abbrev NativeWord (W : Type*) (L : ℕ) := Fin L → NativeLetter W

def nativeLetterLaw (W : Type*) [Fintype W] [DecidableEq W] [Nonempty W] :
    FiniteLaw (NativeLetter W) := FiniteLaw.uniform _

def nativeWordLaw (W : Type*) [Fintype W] [DecidableEq W] [Nonempty W] (L : ℕ) :
    FiniteLaw (NativeWord W L) := FiniteLaw.uniform _

theorem native_word_card (L : ℕ) :
    Fintype.card (NativeWord W L)=(Fintype.card W*(Fintype.card W+2))^L := by
  simp only [NativeWord,Fintype.card_fun,Fintype.card_fin,native_alphabet_card]

theorem native_letter_mass [Nonempty W] (g : NativeLetter W) :
    (nativeLetterLaw W).mass g=((Fintype.card W*(Fintype.card W+2) : ℕ) : ℝ)⁻¹ := by
  simp only [nativeLetterLaw,FiniteLaw.uniform,native_alphabet_card]

theorem native_word_mass [Nonempty W] {L : ℕ} (w : NativeWord W L) :
    (nativeWordLaw W L).mass w=
      (((Fintype.card W*(Fintype.card W+2))^L : ℕ) : ℝ)⁻¹ := by
  simp only [nativeWordLaw,FiniteLaw.uniform,native_word_card]

/-- The actual joint point masses factor into the normalized single-letter
law. This proves iid sampling on all positions, without an independence field. -/
theorem native_word_iid_mass [Nonempty W] {L : ℕ} (w : NativeWord W L) :
    (nativeWordLaw W L).mass w=∏ i : Fin L,(nativeLetterLaw W).mass (w i) := by
  simp only [native_word_mass,native_letter_mass,Finset.prod_const,Finset.card_univ,
    Fintype.card_fin,Nat.cast_pow,inv_pow]

/-- Missing even one actual equally weighted letter gives the finite defect
needed by a later proper-coset argument. The missing-letter premise concerns
syntax, so duplicate matrix realizations are charged with their true mass. -/
theorem native_letter_missing_bound [Nonempty W] (P : NativeLetter W→Prop)
    (g : NativeLetter W) (hg : ¬P g) :
    (∑ a,if P a then (nativeLetterLaw W).mass a else 0) ≤
      1-((Fintype.card W*(Fintype.card W+2) : ℕ) : ℝ)⁻¹ := by
  let μ := nativeLetterLaw W
  have hsum : (∑ a,((if P a then μ.mass a else 0)+
      (if a=g then μ.mass g else 0))) ≤ ∑ a,μ.mass a := by
    apply Finset.sum_le_sum
    intro a _
    by_cases ha : a=g
    · subst a
      simp [hg]
    · by_cases hp : P a
      · simp [hp,ha]
      · simpa [hp,ha] using μ.nonneg a
  have hsum' : (∑ a,if P a then μ.mass a else 0)+μ.mass g≤1 := by
    simpa [Finset.sum_add_distrib,μ.total] using hsum
  have hm : μ.mass g=((Fintype.card W*(Fintype.card W+2) : ℕ) : ℝ)⁻¹ :=
    native_letter_mass g
  change (∑ a,if P a then μ.mass a else 0)≤_
  linarith

def nativeListMatrix (w : List (NativeLetter W)) : CMatrix (Basis W) (Basis W) :=
  placedWordMatrix (w.map NativeLetter.toPlaced)

def nativeWordMatrix {L : ℕ} (w : NativeWord W L) : CMatrix (Basis W) (Basis W) :=
  nativeListMatrix (List.ofFn w)

theorem native_list_isometry (w : List (NativeLetter W)) : IsEncoding (nativeListMatrix w) :=
  placedWord_isometry _

theorem native_word_isometry {L : ℕ} (w : NativeWord W L) : IsEncoding (nativeWordMatrix w) :=
  native_list_isometry _

theorem native_list_append (u v : List (NativeLetter W)) :
    nativeListMatrix (u++v)=nativeListMatrix v*nativeListMatrix u := by
  simp only [nativeListMatrix,List.map_append,placedWord_append]

/-- A homomorphism for the already defined exact placement operation. -/
def singleLift (q : W) : CMatrix Qubit Qubit →* CMatrix (Basis W) (Basis W) where
  toFun M := relocate (wireBasisEquiv (singleSplit q))
    (tensorOnSum (relocate unitBasisEquiv.symm M) 1)
  map_one' := by
    simp only [tensorOnSum,relocate_one,Matrix.one_kronecker_one]
  map_mul' M K := by
    simp only [tensorOnSum]
    rw [←relocate_mul]
    congr 1
    rw [←relocate_mul]
    congr 1
    rw [←Matrix.mul_kronecker_mul,Matrix.one_mul,←relocate_mul]

@[simp] theorem singleLift_oneGate (q : W) (g : OneGate) :
    singleLift q g.matrix=embedSingle g q := rfl

theorem native_t_square : (OneGate.t.matrix)^2=OneGate.s.matrix := by
  have hh : hadamardCoefficient*hadamardCoefficient=(1/2 : ℂ) := by
    simpa only [hadamardCoefficient_star] using hadamardCoefficient_norm
  have hp : (hadamardCoefficient*(1+Complex.I))^2=Complex.I := by
    calc
      _ = (hadamardCoefficient*hadamardCoefficient)*
          (1+2*Complex.I+Complex.I^2) := by ring
      _ = Complex.I := by rw [hh,Complex.I_sq]; norm_num; ring
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [pow_two,OneGate.matrix,tMatrix,SingleClifford.matrix,Matrix.mul_apply,
      Fin.sum_univ_succ] <;>
    linear_combination hp

theorem native_s_four : (OneGate.s.matrix)^4=1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [pow_succ,OneGate.matrix,SingleClifford.matrix,Matrix.mul_apply,
      Fin.sum_univ_succ]

theorem native_t_eight : (OneGate.t.matrix)^8=1 := by
  calc
    (OneGate.t.matrix)^8=((OneGate.t.matrix)^2)^4 := by rw [←pow_mul]
    _ = (OneGate.s.matrix)^4 := by rw [native_t_square]
    _ = 1 := native_s_four

theorem native_h_square : (OneGate.h.matrix)^2=1 := by
  have hh : (OneGate.h.matrix)ᴴ=OneGate.h.matrix := by
    simpa only [OneGate.inverse] using (OneGate.inverse_matrix OneGate.h).symm
  have hi := OneGate.isometry OneGate.h
  change (OneGate.h.matrix)ᴴ*OneGate.h.matrix=1 at hi
  simpa only [pow_two,hh] using hi

private theorem adjoint_of_power_one {I : Type*} [Fintype I] [DecidableEq I]
    (U : CMatrix I I) (hU : IsEncoding U) (k : ℕ) (hk : U^(k+1)=1) : U^k=Uᴴ := by
  have hright : U*Uᴴ=1 := mul_eq_one_comm.mp hU
  calc
    U^k = U^k*(U*Uᴴ) := by rw [hright,Matrix.mul_one]
    _ = U^(k+1)*Uᴴ := by rw [pow_succ,Matrix.mul_assoc]
    _ = Uᴴ := by rw [hk,Matrix.one_mul]

/-- Exact T inverse in the original native alphabet. -/
theorem native_t_inverse : (OneGate.t.matrix)^7=(OneGate.t.matrix)ᴴ :=
  adjoint_of_power_one _ (OneGate.isometry .t) 7 native_t_eight

/-- The relation used in the actual placed alphabet, before any group closure
or universality argument. -/
theorem native_placed_t_square (q : W) :
    (NativeLetter.single NativeSingle.t q).matrix^2=
      (NativeLetter.single NativeSingle.s q).matrix := by
  change (singleLift q OneGate.t.matrix)^2=singleLift q OneGate.s.matrix
  rw [←map_pow,native_t_square]

/-- Exact native inverse compilation; the longest letter inverse uses seven
copies of T, so no tdg or sdg is added to the sampled alphabet. -/
def NativeLetter.inverseWord : NativeLetter W → List (NativeLetter W)
  | .single .h q => [.single .h q]
  | .single .s q => List.replicate 3 (.single .s q)
  | .single .t q => List.replicate 7 (.single .t q)
  | .cx p => [.cx p]

theorem native_replicate_matrix (g : NativeLetter W) (k : ℕ) :
    nativeListMatrix (List.replicate k g)=g.matrix^k := by
  induction k with
  | zero => simp [nativeListMatrix,placedWordMatrix]
  | succ k ih =>
    simp only [List.replicate_succ,nativeListMatrix,List.map_cons,placedWordMatrix] at *
    simpa only [NativeLetter.matrix,pow_succ] using congrArg (fun U => U*g.toPlaced.matrix) ih

theorem NativeLetter.inverseWord_matrix (g : NativeLetter W) :
    nativeListMatrix g.inverseWord=g.matrixᴴ := by
  cases g with
  | single s q =>
    cases s with
    | h =>
      change nativeListMatrix [NativeLetter.single NativeSingle.h q]=
        (embedSingle OneGate.h q)ᴴ
      simp only [nativeListMatrix,List.map_cons,List.map_nil,placedWordMatrix,Matrix.one_mul]
      exact PlacedGate.inverse_matrix (.single .h q)
    | s =>
      rw [NativeLetter.inverseWord,native_replicate_matrix]
      apply adjoint_of_power_one _ (NativeLetter.isometry _) 3
      change (singleLift q OneGate.s.matrix)^4=1
      rw [←map_pow,native_s_four,map_one]
    | t =>
      rw [NativeLetter.inverseWord,native_replicate_matrix]
      apply adjoint_of_power_one _ (NativeLetter.isometry _) 7
      change (singleLift q OneGate.t.matrix)^8=1
      rw [←map_pow,native_t_eight,map_one]
  | cx p =>
    simp only [NativeLetter.inverseWord,nativeListMatrix,List.map_cons,List.map_nil,
      placedWordMatrix,Matrix.one_mul]
    exact PlacedGate.inverse_matrix (.cx p)

theorem NativeLetter.inverseWord_length (g : NativeLetter W) : g.inverseWord.length≤7 := by
  cases g with
  | single s q => cases s <;> simp [NativeLetter.inverseWord]
  | cx p => simp [NativeLetter.inverseWord]

def nativeInverseWord (w : List (NativeLetter W)) : List (NativeLetter W) :=
  w.reverse.flatMap NativeLetter.inverseWord

theorem native_inverse_matrix (w : List (NativeLetter W)) :
    nativeListMatrix (nativeInverseWord w)=(nativeListMatrix w)ᴴ := by
  induction w with
  | nil => simp [nativeInverseWord,nativeListMatrix,placedWordMatrix]
  | cons g w ih =>
    simp only [nativeInverseWord,List.reverse_cons,List.flatMap_append,List.flatMap_cons,
      List.flatMap_nil,List.append_nil]
    change nativeListMatrix (nativeInverseWord w ++ g.inverseWord)=_
    rw [native_list_append,NativeLetter.inverseWord_matrix,ih]
    simp only [nativeListMatrix,List.map_cons,placedWordMatrix,Matrix.conjTranspose_mul]
    rfl

theorem native_inverse_length (w : List (NativeLetter W)) :
    (nativeInverseWord w).length≤7*w.length := by
  induction w with
  | nil => simp [nativeInverseWord]
  | cons g w ih =>
    have hg := g.inverseWord_length
    simp only [nativeInverseWord,List.reverse_cons,List.flatMap_append,List.flatMap_cons,
      List.flatMap_nil,List.append_nil,List.length_append,List.length_cons] at *
    omega

/-- Both inverse identities are derived from the exact native compiled word. -/
theorem native_inverse_realization (w : List (NativeLetter W)) :
    nativeListMatrix (nativeInverseWord w)*nativeListMatrix w=1 ∧
    nativeListMatrix w*nativeListMatrix (nativeInverseWord w)=1 := by
  rw [native_inverse_matrix]
  have hi := native_list_isometry w
  exact ⟨hi,mul_eq_one_comm.mp hi⟩

/-- Exact physical determinants; the N≥4 condition is on the FULL original
wire type, including when a placed letter later acts on a smaller hole. -/
theorem native_letter_determinant (hW : 4≤Fintype.card W) (g : NativeLetter W) :
    Matrix.det g.matrix=1 := by
  cases g with
  | single s q =>
    have hc : 3≤Fintype.card {w : W // w≠q} := by
      have he := Fintype.card_congr (singleSplit q)
      simp only [Fintype.card_sum,Fintype.card_unit] at he
      omega
    have hp : 2^(Fintype.card {w : W // w≠q})=
        8*2^(Fintype.card {w : W // w≠q}-3) := by
      conv_lhs => rw [show Fintype.card {w : W // w≠q}=
        3+(Fintype.card {w : W // w≠q}-3) by omega]
      rw [pow_add]
      norm_num
    have hg : s.toOne.matrix^8=1 := by
      cases s with
      | h =>
        change OneGate.h.matrix^8=1
        calc
          _ = (OneGate.h.matrix^2)^4 := by rw [←pow_mul]
          _ = 1 := by rw [native_h_square,one_pow]
      | s =>
        change OneGate.s.matrix^8=1
        calc
          _ = (OneGate.s.matrix^4)^2 := by rw [←pow_mul]
          _ = 1 := by rw [native_s_four,one_pow]
      | t => exact native_t_eight
    have hd : (Matrix.det s.toOne.matrix)^8=1 := by
      rw [←Matrix.det_pow,hg,Matrix.det_one]
    change Matrix.det (embedSingle s.toOne q)=1
    simp only [embedSingle,tensorOnSum,relocate,Matrix.det_submatrix_equiv_self,
      Matrix.det_kronecker,Matrix.det_one,one_pow,mul_one]
    rw [show Fintype.card (Basis {w : W // w≠q})=2^(Fintype.card {w : W // w≠q}) by
      simp [Basis,Fintype.card_fun,Qubit],hp,pow_mul,hd,one_pow]
  | cx p =>
    have hc : 1≤Fintype.card {w : W // w≠p.val.1 ∧ w≠p.val.2} := by
      have he := Fintype.card_congr (pairSplit p.val.1 p.val.2 p.property)
      simp only [Fintype.card_sum,Fintype.card_bool] at he
      omega
    have hp : 2^(Fintype.card {w : W // w≠p.val.1 ∧ w≠p.val.2})=
        2*2^(Fintype.card {w : W // w≠p.val.1 ∧ w≠p.val.2}-1) := by
      conv_lhs => rw [show Fintype.card {w : W // w≠p.val.1 ∧ w≠p.val.2}=
        1+(Fintype.card {w : W // w≠p.val.1 ∧ w≠p.val.2}-1) by omega]
      rw [pow_add]
      norm_num
    have hh : cxMatrix^2=1 := by
      have hi := cxMatrix_isometry
      change cxMatrixᴴ*cxMatrix=1 at hi
      simpa only [pow_two,cxMatrix_adjoint] using hi
    have hd : (Matrix.det cxMatrix)^2=1 := by rw [←Matrix.det_pow,hh,Matrix.det_one]
    change Matrix.det (CliffordGate.cx p.val.1 p.val.2 p.property).matrix=1
    simp only [CliffordGate.matrix,tensorOnSum,cxWireMatrix,relocate,
      Matrix.det_submatrix_equiv_self,Matrix.det_kronecker,Matrix.det_one,one_pow,mul_one]
    rw [show Fintype.card (Basis {w : W // w≠p.val.1 ∧ w≠p.val.2})=
      2^(Fintype.card {w : W // w≠p.val.1 ∧ w≠p.val.2}) by
        simp [Basis,Fintype.card_fun,Qubit],hp,pow_mul,hd,one_pow]

theorem native_word_determinant (hW : 4≤Fintype.card W) (w : List (NativeLetter W)) :
    Matrix.det (nativeListMatrix w)=1 := by
  induction w with
  | nil => simp [nativeListMatrix,placedWordMatrix]
  | cons g w ih =>
    change Matrix.det (nativeListMatrix w*g.matrix)=1
    rw [Matrix.det_mul,ih,native_letter_determinant hW,one_mul]

/-- Named original wires still in the hole after t emissions. -/
abbrev ActiveHole {N : ℕ} (order : W ≃ Fin N) (t : ℕ) :=
  {w : W // t≤(order w).val}

/-- The active subtype is the actual N-t wire hole, via the fixed emission
order. No unrelated auxiliary Hilbert-space dimension is supplied. -/
def activeHoleEquiv {N : ℕ} (order : W ≃ Fin N) (t : ℕ) (ht : t≤N) :
    ActiveHole order t ≃ Fin (N-t) where
  toFun w := ⟨(order w.val).val-t,by
    have hw := (order w.val).isLt
    have ha := w.property
    omega⟩
  invFun i := ⟨order.symm ⟨i.val+t,by have hi:=i.isLt; omega⟩,by
    simp only [Equiv.apply_symm_apply]
    omega⟩
  left_inv w := by
    apply Subtype.ext
    apply order.injective
    apply Fin.ext
    simp only [Equiv.apply_symm_apply]
    have hw := w.property
    omega
  right_inv i := by
    apply Fin.ext
    simp only [Equiv.apply_symm_apply]
    omega

theorem active_hole_card {N : ℕ} (order : W ≃ Fin N) (t : ℕ) (ht : t≤N) :
    Fintype.card (ActiveHole order t)=N-t := by
  simpa only [Fintype.card_fin] using Fintype.card_congr (activeHoleEquiv order t ht)

/-- Literal native placement on original wires. Distinct local CX endpoints
remain distinct after the subtype inclusion. -/
def liftHoleLetter {N : ℕ} (order : W ≃ Fin N) (t : ℕ) :
    NativeLetter (ActiveHole order t) → NativeLetter W
  | .single g q => .single g q.val
  | .cx p => .cx ⟨(p.val.1.val,p.val.2.val),fun h =>
      p.property (Subtype.ext h)⟩

theorem lift_hole_letter_legal {N : ℕ} (order : W ≃ Fin N) (t : ℕ)
    (g : NativeLetter (ActiveHole order t)) (w : W)
    (hw : (liftHoleLetter order t g).toPlaced.touches w) : t≤(order w).val := by
  cases g with
  | single g q =>
    change w=q.val at hw
    simpa only [hw] using q.property
  | cx p =>
    change w=p.val.1.val ∨ w=p.val.2.val at hw
    rcases hw with h | h
    · simpa only [h] using p.val.1.property
    · simpa only [h] using p.val.2.property

variable {n : ℕ}

instance activeSuffix_nonempty (order : W ≃ Fin (n+1)) (c : Fin n) :
    Nonempty (ActiveHole order (c.val+1)) := by
  refine ⟨⟨order.symm ⟨c.val+1,by omega⟩,?_⟩⟩
  simp only [Equiv.apply_symm_apply]
  exact le_rfl

/-- One retained suffix, with independently declared word lengths on every
nonempty shrinking hole. The empty terminal hole has no subsequent gates. -/
abbrev NativeSuffix (order : W ≃ Fin (n+1)) (depth : Fin n→ℕ) :=
  (c : Fin n) → NativeWord (ActiveHole order (c.val+1)) (depth c)

def nativeSuffixLaw (order : W ≃ Fin (n+1)) (depth : Fin n→ℕ) :
    FiniteLaw (NativeSuffix order depth) := FiniteLaw.uniform _

/-- Actual uniform words at different hole sizes are independent: this is a
proved joint mass identity, not a Markov/success premise. -/
theorem native_suffix_iid_mass (order : W ≃ Fin (n+1)) (depth : Fin n→ℕ)
    (s : NativeSuffix order depth) :
    (nativeSuffixLaw order depth).mass s=
      ∏ c : Fin n,(nativeWordLaw (ActiveHole order (c.val+1)) (depth c)).mass (s c) := by
  simp only [nativeSuffixLaw,nativeWordLaw,FiniteLaw.uniform,Fintype.card_pi,
    Nat.cast_prod,Finset.prod_inv_distrib]

/-- This explicit cardinality retains all word multiplicities at every hole. -/
theorem native_suffix_card (order : W ≃ Fin (n+1)) (depth : Fin n→ℕ) :
    Fintype.card (NativeSuffix order depth)=
      ∏ c : Fin n,(Fintype.card (ActiveHole order (c.val+1))*
        (Fintype.card (ActiveHole order (c.val+1))+2))^(depth c) := by
  simp only [NativeSuffix,NativeWord,Fintype.card_pi,Finset.prod_const,
    Finset.card_univ,Fintype.card_fin,native_alphabet_card]

/-- The separate native schedule carrier stores actual words, rather than
asserting that an arbitrary matrix is a native/Clifford gate. -/
structure NativeSchedule (order : W ≃ Fin (n+1)) where
  initial : List (NativeLetter W)
  suffix : (c : Fin n) → List (NativeLetter (ActiveHole order (c.val+1)))

/-- Suffix block c is executed after c+1 emissions, before the next emission. -/
def NativeSchedule.fullSuffixBlock {order : W ≃ Fin (n+1)}
    (S : NativeSchedule order) (c : Fin n) : List (NativeLetter W) :=
  (S.suffix c).map (liftHoleLetter order (c.val+1))

theorem NativeSchedule.suffix_block_legal {order : W ≃ Fin (n+1)}
    (S : NativeSchedule order) (c : Fin n) (g : NativeLetter W)
    (hg : g∈S.fullSuffixBlock c) (w : W) (hw : g.toPlaced.touches w) :
    c.val+1≤(order w).val := by
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hg
  exact lift_hole_letter_legal order (c.val+1) a w hw

/-- The single retained chronological suffix restricted to a clock. -/
def NativeSchedule.suffixPrefixWord {order : W ≃ Fin (n+1)}
    (S : NativeSchedule order) (t : ℕ) : List (NativeLetter W) :=
  ((List.finRange n).filter (fun c => c.val+1<t)).flatMap S.fullSuffixBlock

/-- Clock zero precedes the initial word. Every positive clock contains that
same initial word and the corresponding prefix of the same suffix history. -/
def NativeSchedule.prefixWord {order : W ≃ Fin (n+1)}
    (S : NativeSchedule order) (t : ℕ) : List (NativeLetter W) :=
  if t=0 then [] else S.initial++S.suffixPrefixWord t

def NativeSchedule.prefixMatrix {order : W ≃ Fin (n+1)}
    (S : NativeSchedule order) (t : ℕ) : CMatrix (Basis W) (Basis W) :=
  nativeListMatrix (S.prefixWord t)

theorem NativeSchedule.zero_prefix {order : W ≃ Fin (n+1)}
    (S : NativeSchedule order) : S.prefixMatrix 0=1 := by
  simp [NativeSchedule.prefixMatrix,NativeSchedule.prefixWord,nativeListMatrix,placedWordMatrix]

/-- Actual prefix factorization. T_tail is a function only of the one retained
suffix. It never depends on the initial sampled word or on an access test. -/
theorem NativeSchedule.positive_prefix_return {order : W ≃ Fin (n+1)}
    (S : NativeSchedule order) (t : ℕ) (ht : 0<t) :
    S.prefixMatrix t=nativeListMatrix (S.suffixPrefixWord t)*nativeListMatrix S.initial := by
  simp only [NativeSchedule.prefixMatrix,NativeSchedule.prefixWord,if_neg (Nat.ne_of_gt ht),
    native_list_append]

theorem NativeSchedule.prefix_isometry {order : W ≃ Fin (n+1)}
    (S : NativeSchedule order) (t : ℕ) : IsEncoding (S.prefixMatrix t) :=
  native_list_isometry _

theorem NativeSchedule.prefix_determinant {order : W ≃ Fin (n+1)}
    (S : NativeSchedule order) (hW : 4≤Fintype.card W) (t : ℕ) :
    Matrix.det (S.prefixMatrix t)=1 := native_word_determinant hW _

/-- Exact full-access inverse on the actual prefix word, with its native bill. -/
theorem NativeSchedule.prefix_inverse {order : W ≃ Fin (n+1)}
    (S : NativeSchedule order) (t : ℕ) :
    nativeListMatrix (nativeInverseWord (S.prefixWord t))*S.prefixMatrix t=1 ∧
    S.prefixMatrix t*nativeListMatrix (nativeInverseWord (S.prefixWord t))=1 ∧
    (nativeInverseWord (S.prefixWord t)).length≤7*(S.prefixWord t).length := by
  obtain ⟨hl,hr⟩ := native_inverse_realization (S.prefixWord t)
  exact ⟨hl,hr,native_inverse_length _⟩

/-- A structural inhabitant is available from any positive-size wire order. -/
theorem orderedWires_nonempty (order : W ≃ Fin (n+1)) : Nonempty W :=
  ⟨order.symm ⟨0,by omega⟩⟩

variable [Nonempty W]

/-- Finite sample space for one complete native history. -/
abbrev NativeHistory (order : W ≃ Fin (n+1)) (L : ℕ) (depth : Fin n→ℕ) :=
  NativeWord W L × NativeSuffix order depth

/-- The actual product law, expressed as uniform syntax on its finite product
carrier. No matrix equivalence classes are sampled or deduplicated. -/
def nativeHistoryLaw (order : W ≃ Fin (n+1)) (L : ℕ) (depth : Fin n→ℕ) :
    FiniteLaw (NativeHistory order L depth) := FiniteLaw.uniform _

theorem native_history_mass (order : W ≃ Fin (n+1)) (L : ℕ) (depth : Fin n→ℕ)
    (x : NativeHistory order L depth) :
    (nativeHistoryLaw order L depth).mass x=
      (nativeWordLaw W L).mass x.1*(nativeSuffixLaw order depth).mass x.2 := by
  simp only [nativeHistoryLaw,nativeWordLaw,nativeSuffixLaw,FiniteLaw.uniform,
    Fintype.card_prod,Nat.cast_mul,mul_inv_rev]
  ring

/-- Exact finite disintegration into fixed-suffix slices, with the unchanged
initial iid law on every slice. This is available before any later conditional
escape or moment estimate is proved. -/
theorem native_history_average (order : W ≃ Fin (n+1)) (L : ℕ) (depth : Fin n→ℕ)
    (G : NativeHistory order L depth → ℝ) :
    (∑ x,(nativeHistoryLaw order L depth).mass x*G x)=
      ∑ s : NativeSuffix order depth,(nativeSuffixLaw order depth).mass s*
        ∑ u : NativeWord W L,(nativeWordLaw W L).mass u*G (u,s) := by
  simp only [Fintype.sum_prod_type,native_history_mass]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  ring

/-- A sampled schedule is constructed directly from the retained word sample. -/
def nativeSampledSchedule (order : W ≃ Fin (n+1)) {L : ℕ} {depth : Fin n→ℕ}
    (x : NativeHistory order L depth) : NativeSchedule order where
  initial := List.ofFn x.1
  suffix c := List.ofFn (x.2 c)

/-- The fixed suffix translated to an original-wire prefix word. It does not
read the first component of a history sample. -/
def nativeTailPrefix (order : W ≃ Fin (n+1)) {depth : Fin n→ℕ}
    (s : NativeSuffix order depth) (t : ℕ) : List (NativeLetter W) :=
  ((List.finRange n).filter (fun c => c.val+1<t)).flatMap
    (fun c => (List.ofFn (s c)).map (liftHoleLetter order (c.val+1)))

/-- All actual positive prefix matrices are fixed left translates of the
SAME initial iid native word, conditional on the SAME retained suffix. -/
theorem native_sampled_positive_prefix (order : W ≃ Fin (n+1)) {L : ℕ}
    {depth : Fin n→ℕ} (x : NativeHistory order L depth) (t : ℕ) (ht : 0<t) :
    (nativeSampledSchedule order x).prefixMatrix t=
      nativeListMatrix (nativeTailPrefix order x.2 t)*nativeWordMatrix x.1 := by
  exact (nativeSampledSchedule order x).positive_prefix_return t ht

/-- A native witness W can be pulled back through the actual fixed suffix
using an explicitly compiled native inverse, not an arbitrary matrix input. -/
theorem native_suffix_witness_return (order : W ≃ Fin (n+1)) {depth : Fin n→ℕ}
    (s : NativeSuffix order depth) (t : ℕ) (w : List (NativeLetter W)) :
    nativeListMatrix (nativeTailPrefix order s t)*
      nativeListMatrix (w++nativeInverseWord (nativeTailPrefix order s t))=
        nativeListMatrix w := by
  rw [native_list_append,←Matrix.mul_assoc,(native_inverse_realization _).2,Matrix.one_mul]

#print axioms NativeLetter.isometry
#print axioms native_alphabet_card
#print axioms native_word_card
#print axioms native_letter_mass
#print axioms native_word_mass
#print axioms native_word_iid_mass
#print axioms native_letter_missing_bound
#print axioms native_list_isometry
#print axioms native_word_isometry
#print axioms native_list_append
#print axioms singleLift_oneGate
#print axioms native_t_square
#print axioms native_s_four
#print axioms native_t_eight
#print axioms native_h_square
#print axioms native_t_inverse
#print axioms native_placed_t_square
#print axioms native_replicate_matrix
#print axioms NativeLetter.inverseWord_matrix
#print axioms NativeLetter.inverseWord_length
#print axioms native_inverse_matrix
#print axioms native_inverse_length
#print axioms native_inverse_realization
#print axioms native_letter_determinant
#print axioms native_word_determinant
#print axioms active_hole_card
#print axioms lift_hole_letter_legal
#print axioms native_suffix_iid_mass
#print axioms native_suffix_card
#print axioms NativeSchedule.suffix_block_legal
#print axioms NativeSchedule.zero_prefix
#print axioms NativeSchedule.positive_prefix_return
#print axioms NativeSchedule.prefix_isometry
#print axioms NativeSchedule.prefix_determinant
#print axioms NativeSchedule.prefix_inverse
#print axioms orderedWires_nonempty
#print axioms native_history_mass
#print axioms native_history_average
#print axioms native_sampled_positive_prefix
#print axioms native_suffix_witness_return
end SixBirdsBH.Limits.NativeWordSource
