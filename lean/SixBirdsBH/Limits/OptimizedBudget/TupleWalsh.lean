import SixBirdsBH.Limits.OptimizedBudget.PairWalsh
import SixBirdsBH.Limits.OptimizedBudget.TupleSupport
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Tactic

/-! Rank-sensitive Walsh control of ACTUAL finite row-tuple projections.
The rank factor is constructed from the coefficient matrix's column range.
An explicit extended-label chart consumes accepted weighted Walsh Parseval;
there is no independent physical-row-image, Fourier-bound or moment premise. -/
noncomputable section
open scoped BigOperators Matrix CharTwo
namespace SixBirdsBH.Limits.OptimizedBudget.TupleWalsh
attribute [local instance] Classical.propDecidable
open SixBirdsBH.Evaporation SixBirdsBH.Decoding.PartialCut
open SixBirdsBH.Limits.EarlyClassical
open TupleSupport
variable {W : Type*} [Fintype W] [DecidableEq W] {ell s : ℕ}

abbrev CoefficientMatrix (ell : ℕ) := Matrix (Fin ell) (Fin ell) (ZMod 2)

/-- Actual rank factorization: each projection retains all rankH coordinates. -/
structure RankFactor (H : CoefficientMatrix ell) where
  left : Matrix (Fin H.rank) (Fin ell) (ZMod 2)
  right : Matrix (Fin H.rank) (Fin ell) (ZMod 2)
  factorization : H=left.transpose*right
  left_full : left.rank=H.rank
  right_full : right.rank=H.rank

/-- No factorization is supplied. A basis of the ACTUAL column image earns it,
including rank zero. The right factor is full-row-rank by rank multiplication. -/
def rankFactor (H : CoefficientMatrix ell) : RankFactor H := by
  let C := LinearMap.range H.mulVecLin
  let b : Module.Basis (Fin H.rank) (ZMod 2) C := Module.finBasisOfFinrankEq (ZMod 2) C rfl
  let col (j : Fin ell) : C := ⟨H.col j,by
    refine ⟨Pi.single j 1,?_⟩
    simp [Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,Matrix.col,Pi.single_apply]⟩
  let L : Matrix (Fin H.rank) (Fin ell) (ZMod 2) := fun a i=>(b a).val i
  let T : Matrix (Fin H.rank) (Fin ell) (ZMod 2) := fun a j=>b.repr (col j) a
  have hf : H=L.transpose*T := by
    ext i j
    change H i j=∑ a,(b a).val i*b.repr (col j) a
    calc
      _=(col j).val i := rfl
      _=(∑ a,b.repr (col j) a • b a : C).val i :=
        congrArg (fun v : C=>v.val i) (b.sum_repr (col j)).symm
      _=_ := by
        simp only [Submodule.coe_sum,Submodule.coe_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
        apply Finset.sum_congr rfl
        intro a _
        exact mul_comm _ _
  have hli : LinearIndependent (ZMod 2) L.row := by
    change LinearIndependent (ZMod 2) (fun a=>(b a).val)
    exact b.linearIndependent.map' C.subtype C.ker_subtype
  have hL : L.rank=H.rank := by
    simpa only [Fintype.card_fin] using hli.rank_matrix
  have hT : T.rank=H.rank := by
    apply le_antisymm (Matrix.rank_le_height T)
    have hh := Matrix.rank_mul_le_right L.transpose T
    rw [←hf] at hh
    exact hh
  exact ⟨L,T,hf,hL,hT⟩

def projection (L : Matrix (Fin s) (Fin ell) (ZMod 2)) (p : RowTuple W ell) : RowTuple W s :=
  fun a=>∑ i : Fin ell,L a i • p i

/-- Tuple rows become physical coordinates of ONE auxiliary binary label.
This is a finite chart, not a product law on actual physical channel images. -/
def extendedLabel (s : ℕ) : RowTuple W s ≃ BinaryLabel (Fin s × W) where
  toFun p := (fun aw=>(p aw.1).1 aw.2,fun aw=>(p aw.1).2 aw.2)
  invFun v a := (fun w=>v.1 (a,w),fun w=>v.2 (a,w))
  left_inv p := by funext a; rfl
  right_inv v := by apply Prod.ext <;> funext aw <;> rcases aw with ⟨a,w⟩ <;> rfl

def fiberCount (B : Finset (RowTuple W ell)) (L : Matrix (Fin s) (Fin ell) (ZMod 2))
    (v : RowTuple W s) : ℝ := ∑ p∈B,if projection L p=v then 1 else 0

def fiberEnergy (B : Finset (RowTuple W ell)) (L : Matrix (Fin s) (Fin ell) (ZMod 2)) : ℝ :=
  ∑ v : RowTuple W s,(fiberCount B L v)^2

private def encodedCount (B : Finset (RowTuple W ell)) (L : Matrix (Fin s) (Fin ell) (ZMod 2))
    (v : BinaryLabel (Fin s × W)) : ℝ :=
  ∑ p∈B,if extendedLabel s (projection L p)=v then 1 else 0

private theorem encoded_energy (B : Finset (RowTuple W ell))
    (L : Matrix (Fin s) (Fin ell) (ZMod 2)) :
    (∑ v : BinaryLabel (Fin s × W),(encodedCount B L v)^2)=fiberEnergy B L := by
  rw [←(extendedLabel (W:=W) s).sum_comp (fun v=>(encodedCount B L v)^2)]
  simp only [encodedCount,fiberEnergy,fiberCount,(extendedLabel s).injective.eq_iff]

private theorem group_encoded (B : Finset (RowTuple W ell))
    (L : Matrix (Fin s) (Fin ell) (ZMod 2)) (f : BinaryLabel (Fin s × W)→ℝ) :
    (∑ p∈B,f (extendedLabel s (projection L p)))=
      ∑ v : BinaryLabel (Fin s × W),encodedCount B L v*f v := by
  unfold encodedCount
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p hp
  simp [ite_mul]

private theorem extended_pairing (p q : RowTuple W s) :
    labelPairing (extendedLabel s p) (extendedLabel s q)=
      ∑ a : Fin s,labelPairing (p a) (q a) := by
  simp only [labelPairing_apply,dotProduct,extendedLabel,Equiv.coe_fn_mk,
    Fintype.sum_prod_type,Finset.sum_add_distrib]

def matrixDot (H A : CoefficientMatrix ell) : ZMod 2 := ∑ i,∑ j,H i j*A i j

def crossGram (p q : RowTuple W ell) : CoefficientMatrix ell := fun i j=>labelPairing (p i) (q j)

def phase (H : CoefficientMatrix ell) (p q : RowTuple W ell) : ZMod 2 := matrixDot H (crossGram p q)

def sign (x : ZMod 2) : ℝ := if x=0 then 1 else -1

def character (H : CoefficientMatrix ell) (p q : RowTuple W ell) : ℝ := sign (phase H p q)

def characterSum (B : Finset (RowTuple W ell)) (H : CoefficientMatrix ell) : ℝ :=
  ∑ p∈B,∑ q∈B,character H p q

private theorem factor_pairing (H : CoefficientMatrix ell)
    (L T : Matrix (Fin s) (Fin ell) (ZMod 2)) (hf : H=L.transpose*T)
    (p q : RowTuple W ell) :
    labelPairing (extendedLabel s (projection L p)) (extendedLabel s (projection T q))=phase H p q := by
  rw [extended_pairing]
  unfold projection
  simp only [map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,RingHom.id_apply]
  unfold phase matrixDot crossGram
  rw [hf]
  simp only [Matrix.mul_apply,Matrix.transpose_apply,Finset.sum_mul,Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro a ha
  ring

/-- Directly reused accepted weighted Walsh estimate on the extended label
space. Full row rank is not needed for this stronger factored statement. -/
theorem factored_character_bound (B : Finset (RowTuple W ell)) (H : CoefficientMatrix ell)
    (L T : Matrix (Fin s) (Fin ell) (ZMod 2)) (hf : H=L.transpose*T) :
    |characterSum B H|≤Real.sqrt (((4 : ℝ)^Fintype.card W)^s)*
      Real.sqrt (fiberEnergy B L*fiberEnergy B T) := by
  have hchar (p q : RowTuple W ell) : character H p q=
      walsh (extendedLabel s (projection L p)) (extendedLabel s (projection T q)) := by
    unfold character sign walsh
    rw [factor_pairing H L T hf]
  have hgroup : characterSum B H=
      ∑ x : BinaryLabel (Fin s × W),encodedCount B L x*
        (∑ y : BinaryLabel (Fin s × W),encodedCount B T y*walsh y x) := by
    unfold characterSum
    simp_rw [hchar]
    rw [group_encoded B L (fun x=>∑ q∈B,walsh x (extendedLabel s (projection T q)))]
    apply Finset.sum_congr rfl
    intro x hx
    congr 1
    rw [group_encoded B T (fun y=>walsh x y)]
    simp_rw [show ∀y : BinaryLabel (Fin s × W),walsh x y=walsh y x from
      fun y=>by simp only [walsh,pairing_symm]]
  have hw := PairWalsh.weighted_walsh_bound (encodedCount B L) (encodedCount B T)
  rw [←hgroup,encoded_energy,encoded_energy] at hw
  have hc : (Fintype.card (BinaryLabel (Fin s × W)) : ℝ)=((4 : ℝ)^Fintype.card W)^s := by
    rw [binary_label_card,Fintype.card_prod,Fintype.card_fin]
    push_cast
    rw [←pow_mul,Nat.mul_comm]
  have hE : 0≤fiberEnergy B L := Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  rw [hc] at hw
  rw [Real.sqrt_mul hE]
  simpa only [mul_assoc] using hw

/-- Rank-sensitive bound with factors CONSTRUCTED from H itself. -/
theorem rank_character_bound (B : Finset (RowTuple W ell)) (H : CoefficientMatrix ell) :
    |characterSum B H|≤Real.sqrt (((4 : ℝ)^Fintype.card W)^H.rank)*
      Real.sqrt (fiberEnergy B (rankFactor H).left*fiberEnergy B (rankFactor H).right) :=
  factored_character_bound B H (rankFactor H).left (rankFactor H).right (rankFactor H).factorization

private theorem sign_add (x y : ZMod 2) : sign (x+y)=sign x*sign y := by
  have h11 : (1 : ZMod 2)+1=0 := by decide
  rcases binary_scalar_zero_or_one x with hx|hx <;>
    rcases binary_scalar_zero_or_one y with hy|hy <;> simp [sign,hx,hy,h11]

private theorem sign_abs (x : ZMod 2) : |sign x|=1 := by by_cases hx:x=0 <;> simp [sign,hx]

private theorem dot_add_left (H K A : CoefficientMatrix ell) :
    matrixDot (H+K) A=matrixDot H A+matrixDot K A := by
  simp [matrixDot,add_mul,Finset.sum_add_distrib]

private theorem dot_add_right (H A G : CoefficientMatrix ell) :
    matrixDot H (A+G)=matrixDot H A+matrixDot H G := by
  simp [matrixDot,mul_add,Finset.sum_add_distrib]

private theorem matrix_character_sum (A : CoefficientMatrix ell) :
    (∑ H : CoefficientMatrix ell,sign (matrixDot H A))=
      if A=0 then (2 : ℝ)^(ell^2) else 0 := by
  by_cases hA : A=0
  · subst A
    simp [matrixDot,sign,CoefficientMatrix,Matrix,Fintype.card_fun,Fintype.card_fin,ZMod.card,←pow_mul,pow_two]
  · obtain ⟨i,j,hij⟩ : ∃i j,A i j≠0 := by
      by_contra hn
      push_neg at hn
      exact hA (by funext i j; exact hn i j)
    have hij1 : A i j=1 := (binary_scalar_zero_or_one (A i j)).resolve_left hij
    let E : CoefficientMatrix ell := Pi.single i (Pi.single j 1)
    have hE : matrixDot E A=1 := by
      simp [matrixDot,E,Pi.single_apply,ite_apply,Pi.zero_apply,ite_mul,mul_ite,hij1]
    have hshift (H : CoefficientMatrix ell) : sign (matrixDot (H+E) A)= -sign (matrixDot H A) := by
      rw [dot_add_left,hE,sign_add]
      norm_num [sign]
    have ht := Equiv.sum_comp (Equiv.addRight E) (fun H : CoefficientMatrix ell=>sign (matrixDot H A))
    change (∑ H : CoefficientMatrix ell,sign (matrixDot (H+E) A))=
      ∑ H : CoefficientMatrix ell,sign (matrixDot H A) at ht
    simp_rw [hshift] at ht
    rw [Finset.sum_neg_distrib] at ht
    rw [if_neg hA]
    linarith

private theorem matrix_add_zero_iff (A G : CoefficientMatrix ell) : G+A=0 ↔ A=G := by
  constructor
  · intro h
    have hh := congrArg (fun X : CoefficientMatrix ell=>G+X) h
    have hG : G+G=0 := by funext i j; exact CharTwo.add_self_eq_zero _
    simpa only [←add_assoc,hG,zero_add,add_zero] using hh
  · rintro rfl
    funext i j
    exact CharTwo.add_self_eq_zero _

/-- Number of ordered target pairs satisfying EVERY actual cross-Gram entry. -/
def crossCount (B : Finset (RowTuple W ell)) (G : CoefficientMatrix ell) : ℝ :=
  ∑ p∈B,∑ q∈B,if crossGram p q=G then 1 else 0

/-- Full 2^(ell^2)-character identity; no rank multiplicity or physical
independent-image distribution is needed. -/
theorem cross_gram_fourier (B : Finset (RowTuple W ell)) (G : CoefficientMatrix ell) :
    (2 : ℝ)^(ell^2)*crossCount B G=
      (B.card : ℝ)^2+∑ H ∈ (Finset.univ : Finset (CoefficientMatrix ell)).erase 0,
        sign (matrixDot H G)*characterSum B H := by
  have hp (p q : RowTuple W ell) :
      (∑ H : CoefficientMatrix ell,sign (matrixDot H G)*character H p q)=
        (2 : ℝ)^(ell^2)*(if crossGram p q=G then (1 : ℝ) else 0) := by
    simp only [character,phase,←sign_add,←dot_add_right]
    simp only [matrix_character_sum,matrix_add_zero_iff]
    split_ifs <;> simp
  have hall : (∑ H : CoefficientMatrix ell,sign (matrixDot H G)*characterSum B H)=
      (2 : ℝ)^(ell^2)*crossCount B G := by
    unfold characterSum crossCount
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro p hpB
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro q hqB
    exact hp p q
  have hz : sign (matrixDot (0 : CoefficientMatrix ell) G)*characterSum B 0=(B.card : ℝ)^2 := by
    simp [matrixDot,characterSum,character,phase,sign,pow_two]
  rw [←hall,←Finset.sum_erase_add (Finset.univ : Finset (CoefficientMatrix ell))
    (fun H : CoefficientMatrix ell=>sign (matrixDot H G)*characterSum B H)
    (Finset.mem_univ (0 : CoefficientMatrix ell)),hz,add_comm]

/-- Finite rank-sensitive error sum over ALL nonzero coefficient matrices.
The factors for each rank are actual constructed full-row-rank matrices. -/
theorem cross_gram_count_bound (B : Finset (RowTuple W ell)) (G : CoefficientMatrix ell) :
    crossCount B G≤((B.card : ℝ)^2+
      ∑ H ∈ (Finset.univ : Finset (CoefficientMatrix ell)).erase 0,
        Real.sqrt (((4 : ℝ)^Fintype.card W)^H.rank)*
          Real.sqrt (fiberEnergy B (rankFactor H).left*fiberEnergy B (rankFactor H).right)) /
      (2 : ℝ)^(ell^2) := by
  apply (le_div_iff₀ (by positivity : (0 : ℝ)<(2 : ℝ)^(ell^2))).mpr
  rw [mul_comm,cross_gram_fourier]
  apply add_le_add le_rfl
  apply Finset.sum_le_sum
  intro H hH
  have hh := rank_character_bound B H
  exact (le_abs_self _).trans (by simpa only [abs_mul,sign_abs,one_mul] using hh)

end SixBirdsBH.Limits.OptimizedBudget.TupleWalsh
