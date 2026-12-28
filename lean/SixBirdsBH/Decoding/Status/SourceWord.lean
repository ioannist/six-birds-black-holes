import SixBirdsBH.Decoding.Status.SourceNative

noncomputable section
set_option maxHeartbeats 1200000
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Decoding.Status.Source
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Decoding

theorem placed_single_entry {W : Type*} [Fintype W] [DecidableEq W]
    (g : OneGate) (q : W) (a b : Basis W) :
    (PlacedGate.single g q).matrix a b=g.matrix (a q) (b q)*
      (if (fun w : {w : W // w≠q} => a w.val)=
          (fun w : {w : W // w≠q} => b w.val) then 1 else 0) := by
  simp [PlacedGate.matrix,embedSingle,relocate,wireBasisEquiv,singleSplit,
    tensorOnSum,sumBasisEquiv,unitBasisEquiv,Matrix.kronecker_apply,Matrix.one_apply]

theorem placed_single_first (g : OneGate) :
    relocate twoBasisEquiv (PlacedGate.single g false).matrix=
      g.matrix ⊗ₖ (1 : CMatrix Qubit Qubit) := by
  ext a b
  rw [relocate]
  simp only [Matrix.submatrix_apply,placed_single_entry,twoBasisEquiv,
    Equiv.coe_fn_symm_mk,Bool.false_eq_true,↓reduceIte,Matrix.kronecker_apply,Matrix.one_apply]
  congr 1
  congr 1
  apply propext
  constructor
  · intro h; exact congrFun h ⟨true,by decide⟩
  · intro h
    funext w
    rcases w with ⟨w,hw⟩
    cases w
    · exact (hw rfl).elim
    · exact h

theorem placed_cx_first :
    relocate twoBasisEquiv (PlacedGate.cx ⟨(false,true),by decide⟩).matrix=cxMatrix :=
  twoWire_cx

theorem placed_cx_second :
    relocate twoBasisEquiv (PlacedGate.cx ⟨(true,false),by decide⟩).matrix=
      fun a b => cxMatrix (a.2,a.1) (b.2,b.1) := by
  ext a b
  rw [relocate]
  simp only [PlacedGate.matrix,Matrix.submatrix_apply,cxGate_matrix_apply,twoBasisEquiv,
    Equiv.coe_fn_symm_mk,Bool.false_eq_true,↓reduceIte]
  have he : (fun w : {w : Bool // w≠true ∧ w≠false} => if w.val then a.2 else a.1)=
      (fun w : {w : Bool // w≠true ∧ w≠false} => if w.val then b.2 else b.1) := by
    funext w
    rcases w with ⟨w,hw⟩
    cases w
    · exact (hw.2 rfl).elim
    · exact (hw.1 rfl).elim
  rw [if_pos he,mul_one]

def phaseV (dag : Bool) : CMatrix Qubit Qubit :=
  let z := hadamardCoefficient*(1+(if dag then -Complex.I else Complex.I))
  (1/2:ℂ) • !![1+z,-Complex.I*(1-z);Complex.I*(1-z),1+z]

theorem v_one_matrix (dag : Bool) :
    oneWordMatrix [.sdg,.h,(if dag then .tdg else .t),.h,.s]=phaseV dag := by
  have hs : (starRingEnd ℂ) hadamardCoefficient=hadamardCoefficient :=
    hadamardCoefficient_star
  have hc2 : hadamardCoefficient^2=(1/2:ℂ) := by
    simpa only [pow_two,hadamardCoefficient_star] using hadamardCoefficient_norm
  have hc3 : hadamardCoefficient^3=hadamardCoefficient/2 := by
    rw [pow_succ,hc2]; ring
  ext i j
  cases dag <;> fin_cases i <;> fin_cases j <;>
    norm_num [phaseV,oneWordMatrix,OneGate.matrix,SingleClifford.matrix,tMatrix,
      Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.smul_apply,Matrix.vecMul,dotProduct,
      Fin.sum_univ_succ,hadamardCoefficient_star,map_mul,map_add,hs] <;>
    ring_nf <;> norm_num [hc2,hc3,Complex.I_sq,hs] <;> ring

theorem v_word_pair (dag : Bool) :
    relocate twoBasisEquiv (placedWordMatrix (vWord dag))=
      phaseV dag ⊗ₖ (1 : CMatrix Qubit Qubit) := by
  simp only [vWord,placedWordMatrix,Matrix.one_mul,relocate_mul,placed_single_first]
  rw [← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul]
  simpa only [oneWordMatrix,Matrix.one_mul] using
    congrArg (fun U => U ⊗ₖ (1 : CMatrix Qubit Qubit)) (v_one_matrix dag)

theorem swap_word_pair : relocate twoBasisEquiv (placedWordMatrix swapWord)=
    fun a b => if a.1=b.2 ∧ a.2=b.1 then 1 else 0 := by
  simp only [swapWord,placedWordMatrix,Matrix.one_mul,relocate_mul,
    placed_cx_first,placed_cx_second]
  ext ⟨a,b⟩ ⟨c,d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [Matrix.mul_apply,Fintype.sum_prod_type,Fin.sum_univ_succ,cxMatrix]

theorem cz_word_pair : relocate twoBasisEquiv (placedWordMatrix czWord)=
    fun a b => if a=b then (if a.1=1 ∧ a.2=1 then -1 else 1) else 0 := by
  have hc2 : hadamardCoefficient^2=(1/2:ℂ) := by
    simpa only [pow_two,hadamardCoefficient_star] using hadamardCoefficient_norm
  simp only [czWord,placedWordMatrix,Matrix.one_mul,relocate_mul,
    placed_single_first,placed_cx_second]
  ext ⟨a,b⟩ ⟨c,d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [Matrix.mul_apply,Fintype.sum_prod_type,Fin.sum_univ_succ,cxMatrix,
      Matrix.kronecker_apply,hUnitary,OneGate.matrix,SingleClifford.matrix,Matrix.one_apply] <;>
    ring_nf <;> norm_num [hc2]

/-- Full matrix return of the common sixteen-primitive word, including phases
on all four columns; not just a pair of density-basis checks. -/
theorem primitive_source_matrix :
    relocate twoBasisEquiv (placedWordMatrix primitiveSourceWord)=sourceMatrix := by
  have hc2 : hadamardCoefficient^2=(1/2:ℂ) := by
    simpa only [pow_two,hadamardCoefficient_star] using hadamardCoefficient_norm
  simp only [primitiveSourceWord,placedWord_append,relocate_mul,v_word_pair,
    cz_word_pair,swap_word_pair]
  ext ⟨a,b⟩ ⟨c,d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [Matrix.mul_apply,Fintype.sum_prod_type,Fin.sum_univ_succ,
      Matrix.kronecker_apply,phaseV,Matrix.smul_apply,Matrix.one_apply,sourceMatrix,
      hUnitary,OneGate.matrix,SingleClifford.matrix] <;>
    ring_nf <;> norm_num [hc2,Complex.I_sq] <;> ring

/-- The typed word returns the entire evolved density for every input,
not only on the original classical catalogue. -/
theorem primitive_all_density_return (ρ : Density (Qubit × Qubit)) :
    (((ρ.reindex twoBasisEquiv.symm).encode (placedWordMatrix primitiveSourceWord)
      (placedWord_isometry primitiveSourceWord)).reindex twoBasisEquiv)=
      ρ.encode sourceMatrix source_isometry := by
  rw [density_reindex_encode]
  have hr : (ρ.reindex twoBasisEquiv.symm).reindex twoBasisEquiv=ρ :=
    density_reindex_symm ρ twoBasisEquiv.symm
  rw [hr]
  apply density_ext
  simp only [Density.encode,primitive_source_matrix]

def primitiveRadiation (d : Bool) : Density Qubit :=
  ((((originalState d).reindex twoBasisEquiv.symm).encode
    (placedWordMatrix primitiveSourceWord) (placedWord_isometry primitiveSourceWord)).reindex
    twoBasisEquiv).marginalRight

theorem primitive_radiation_return (d : Bool) : primitiveRadiation d=radiation d :=
  congrArg Density.marginalRight (primitive_all_density_return (originalState d))

theorem primitive_native_chart (d : Bool) :
    (primitiveRadiation d).reindex unitBasisEquiv.symm=nativeRadiation d := by
  rw [primitive_radiation_return]
  rfl

/-- Concrete same-word original-source no-code witness. The source is a
Clifford+T extension; the decoder remains the full declared native language. -/
theorem primitive_no_unbounded_native_code :
    ¬ ∃ (cap depth : ℕ) (c : MultiCode Unit Bool cap depth),
      ∀ d,codeReadout c ((primitiveRadiation d).reindex unitBasisEquiv.symm)=
        FiniteLaw.point d := by
  simpa only [primitive_native_chart] using no_unbounded_native_code

#print axioms placed_single_first
#print axioms v_one_matrix
#print axioms swap_word_pair
#print axioms cz_word_pair
#print axioms primitive_source_matrix
#print axioms primitive_all_density_return
#print axioms primitive_radiation_return
#print axioms primitive_native_chart
#print axioms primitive_no_unbounded_native_code
end SixBirdsBH.Decoding.Status.Source
