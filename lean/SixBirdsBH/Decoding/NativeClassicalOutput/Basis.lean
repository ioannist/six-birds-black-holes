import SixBirdsBH.Decoding.NativeOutput.Run
import SixBirdsBH.Decoding.TerminalZ

/-! P65 DRAFT, not yet compiled: computational diagonal law and actual
singleton-Z eigenstate criterion. Empty wire sets are included. -/
noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder
namespace SixBirdsBH.Decoding.NativeClassicalOutput
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Decoding SixBirdsBH.Recovery
open SixBirdsBH.Instruments SixBirdsBH.Decoding.NativeOutput

variable {I J K : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype K] [DecidableEq K]

def diagonalLaw (σ : Density I) : FiniteLaw I where
  mass i := (σ.matrix i i).re
  nonneg i := (Complex.le_def.mp (σ.positive.diag_nonneg (i:=i))).1
  total := by
    have h := congrArg Complex.re σ.trace_one
    simpa only [Matrix.trace,Complex.re_sum,Complex.one_re] using h

theorem diagonalLaw_basis (i : I) : diagonalLaw (basisState i)=FiniteLaw.point i := by
  apply FiniteLaw.ext
  intro j
  by_cases h : j=i <;> simp [diagonalLaw,FiniteLaw.point,basisState,Density.pure,Matrix.vecMulVec,h]

theorem law_push_comp (μ : FiniteLaw I) (f : I → J) (g : J → K) :
    (μ.push f).push g=μ.push (g ∘ f) := by
  apply FiniteLaw.ext
  intro k
  change (∑ j,if g j=k then ∑ i,if f i=j then μ.mass i else 0 else 0)=_
  simp_rw [Finset.ite_sum_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  have hh (j : J) : (if g j=k then if f i=j then μ.mass i else 0 else 0)=
      if j=f i then (if g (f i)=k then μ.mass i else 0) else 0 := by
    by_cases h : j=f i <;> simp [h,eq_comm]
  simp only [hh]
  simp [FiniteLaw.push,Function.comp_def]

theorem diagonalLaw_reindex (σ : Density I) (e : I ≃ J) :
    diagonalLaw (σ.reindex e)=(diagonalLaw σ).push e := by
  apply FiniteLaw.ext
  intro j
  simp [diagonalLaw,FiniteLaw.push,Density.reindex,Equiv.apply_eq_iff_eq_symm_apply]

theorem diagonalLaw_marginal (σ : Density (I × J)) :
    diagonalLaw σ.marginalRight=(diagonalLaw σ).push Prod.fst := by
  apply FiniteLaw.ext
  intro i
  simp [diagonalLaw,FiniteLaw.push,Density.marginalRight,partialTraceRight,
    Fintype.sum_prod_type,Complex.re_sum]
  rw [Finset.sum_comm]
  simp

universe u
variable {D : Type u} [Fintype D] [DecidableEq D]

def readBits (b : Basis D) : D → Bool := fun d=>decide (b d=(1 : Qubit))

def computationalLaw (σ : Density (Basis D)) : FiniteLaw (D → Bool) :=
  (diagonalLaw σ).push readBits

theorem readBits_flagWord (diary : D → Bool) : readBits (flagWord diary)=diary := by
  funext d
  cases hd : diary d <;> simp [readBits,flagWord,hd]

theorem computationalLaw_basis (diary : D → Bool) :
    computationalLaw (basisState (flagWord diary))=FiniteLaw.point diary := by
  rw [computationalLaw,diagonalLaw_basis,law_push_point,readBits_flagWord]

def bitSign (b : Bool) : ℂ := if b then -1 else 1

def qubitSign (q : Qubit) : ℂ := if q=1 then -1 else 1

theorem qubitSign_eq_iff (q : Qubit) (b : Bool) :
    qubitSign q=bitSign b ↔ q=(if b then (1 : Qubit) else 0) := by
  cases b <;> fin_cases q <;> norm_num [qubitSign,bitSign]

theorem qubitZ_entry (a b : Qubit) :
    zMatrix a b=if a=b then qubitSign a else 0 := by
  fin_cases a <;> fin_cases b <;> norm_num [zMatrix,qubitSign]

theorem singletonZ_diagonal (d : D) :
    (CliffordGate.single .z d).matrix=Matrix.diagonal (fun b : Basis D=>qubitSign (b d)) := by
  ext a b
  by_cases hab : a=b
  · subst b
    simp [singleGate_matrix_apply,SingleClifford.matrix,qubitZ_entry,Matrix.diagonal_apply]
  · have hfull : ¬(a d=b d ∧ (fun w : {w : D // w≠d}=>a w.val)=(fun w=>b w.val)) := by
      rintro ⟨hd,hr⟩
      apply hab
      funext w
      by_cases hw : w=d
      · simpa [hw] using hd
      · exact congrFun hr ⟨w,hw⟩
    by_cases hd : a d=b d
    · have hr : (fun w : {w : D // w≠d}=>a w.val)≠(fun w=>b w.val) := fun h=>hfull ⟨hd,h⟩
      simp [singleGate_matrix_apply,SingleClifford.matrix,qubitZ_entry,Matrix.diagonal_apply,hab,hr]
    · simp [singleGate_matrix_apply,SingleClifford.matrix,qubitZ_entry,Matrix.diagonal_apply,hab,hd]

/-- Actual singleton Z on every coordinate with the diary's prescribed signed
LEFT eigenvalue determines the whole density. This also includes empty D. -/
theorem basis_of_z_generator_eigen (σ : Density (Basis D)) (diary : D → Bool)
    (hz : ∀ d, (CliffordGate.single .z d).matrix*σ.matrix=bitSign (diary d) • σ.matrix) :
    σ=basisState (flagWord diary) := by
  let a0 := flagWord diary
  have hrow (a : Basis D) (ha : a≠a0) (b : Basis D) : σ.matrix a b=0 := by
    obtain ⟨d,hd⟩ : ∃ d,a d≠a0 d := Function.ne_iff.mp ha
    have he := congrFun (congrFun (hz d) a) b
    rw [singletonZ_diagonal,Matrix.diagonal_mul] at he
    change qubitSign (a d)*σ.matrix a b=bitSign (diary d)*σ.matrix a b at he
    by_contra hn
    have hs := mul_right_cancel₀ hn he
    exact hd ((qubitSign_eq_iff _ _).mp hs)
  have hcol (b : Basis D) (hb : b≠a0) : σ.matrix a0 b=0 := by
    have hh := congrFun (congrFun σ.positive.isHermitian.eq a0) b
    change star (σ.matrix b a0)=σ.matrix a0 b at hh
    rw [hrow b hb a0,star_zero] at hh
    exact hh.symm
  have ht : Matrix.trace σ.matrix=σ.matrix a0 a0 := by
    unfold Matrix.trace
    apply Finset.sum_eq_single a0
    · intro a _ ha
      exact hrow a ha a
    · simp
  have haa : σ.matrix a0 a0=1 := ht.symm.trans σ.trace_one
  apply density_ext
  ext a b
  by_cases ha : a=a0
  · subst a
    by_cases hb : b=a0
    · subst b
      simpa [a0,basisState,Density.pure,Matrix.vecMulVec] using haa
    · simpa [a0,basisState,Density.pure,Matrix.vecMulVec,hb] using hcol b hb
  · simpa [a0,basisState,Density.pure,Matrix.vecMulVec,ha] using hrow a ha b

#print axioms diagonalLaw_reindex
#print axioms diagonalLaw_marginal
#print axioms computationalLaw_basis
#print axioms singletonZ_diagonal
#print axioms basis_of_z_generator_eigen
end SixBirdsBH.Decoding.NativeClassicalOutput
