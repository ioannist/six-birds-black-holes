import SixBirdsBH.Prediction.EntropyAmbiguity.Source.Words

noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder
set_option maxHeartbeats 2000000
namespace SixBirdsBH.Prediction.EntropyAmbiguity.Source
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Evaporation.GeometricFrontier
variable {W : Type*} [Fintype W] [DecidableEq W]

def localSwap : List (CliffordGate Bool) :=
  [.cx false true (by decide),.cx true false (by decide),.cx false true (by decide)]

theorem reverse_cx_matrix : relocate twoBasisEquiv
    (CliffordGate.cx true false (by decide)).matrix =
      fun a b=>cxMatrix (a.2,a.1) (b.2,b.1) := by
  ext a b
  simp only [relocate,Matrix.submatrix_apply,cxGate_matrix_apply,twoBasisEquiv,
    Equiv.coe_fn_symm_mk,Bool.false_eq_true,↓reduceIte]
  have he : (fun w : {w : Bool // w≠true ∧ w≠false}=>if w.val then a.2 else a.1)=
      (fun w=>if w.val then b.2 else b.1) := by
    funext w
    rcases w with ⟨w,hw⟩
    cases w
    · exact (hw.2 rfl).elim
    · exact (hw.1 rfl).elim
  rw [if_pos he,mul_one]

theorem local_swap_matrix : relocate twoBasisEquiv (cliffordCircuitMatrix localSwap)=
    fun a b=>if a.1=b.2 ∧ a.2=b.1 then 1 else 0 := by
  simp only [localSwap,cliffordCircuitMatrix,Matrix.one_mul,relocate_mul,
    twoWire_cx,reverse_cx_matrix]
  ext ⟨a,b⟩ ⟨c,d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [Matrix.mul_apply,Fintype.sum_prod_type,Fin.sum_univ_succ,cxMatrix]

def swapBits (a b : W) (x : Basis W) : Basis W := fun q=>x (Equiv.swap a b q)

theorem swapBits_invol (a b : W) (x : Basis W) : swapBits a b (swapBits a b x)=x := by
  funext q
  simp [swapBits]

theorem swap_support (a b : W) (hab : a≠b) (x y : Basis W) :
    (x a=y b ∧ x b=y a ∧ (fun q : PairOutside a b=>x q.val)=(fun q=>y q.val)) ↔
      y=swapBits a b x := by
  constructor
  · intro h
    funext q
    by_cases ha : q=a
    · subst q;simpa [swapBits] using h.2.1.symm
    · by_cases hb : q=b
      · subst q;simpa [swapBits] using h.1.symm
      · simpa [swapBits,Equiv.swap_apply_of_ne_of_ne ha hb] using
          (congrFun h.2.2 ⟨q,ha,hb⟩).symm
  · intro h;subst y
    refine ⟨?_,?_,?_⟩
    · simp [swapBits]
    · simp [swapBits]
    · funext q;simp [swapBits,Equiv.swap_apply_of_ne_of_ne q.property.1 q.property.2]

theorem pair_swap_matrix (a b : W) (hab : a≠b) (x y : Basis W) :
    cliffordCircuitMatrix (pairWord a b hab localSwap) x y=
      if y=swapBits a b x then 1 else 0 := by
  rw [mapped_pair_word_entry]
  have hm:=congrArg (fun M=>M (twoBasisEquiv (pairBits a b x))
    (twoBasisEquiv (pairBits a b y))) local_swap_matrix
  simp only [relocate,Matrix.submatrix_apply,Equiv.symm_apply_apply] at hm
  rw [hm]
  change (if x a=y b ∧ x b=y a then (1 : ℂ) else 0) *
    (if (fun q : PairOutside a b=>x q.val)=(fun q=>y q.val) then 1 else 0) = _
  simp only [← swap_support a b hab x y,← and_assoc]
  by_cases ha : x a=y b ∧ x b=y a <;>
    by_cases ho : (fun q : PairOutside a b=>x q.val)=(fun q=>y q.val) <;>
      simp [ha,ho]

theorem pair_swap_zero_column (a b : W) (hab : a≠b) (first : List (CliffordGate W)) (x : Basis W) :
    cliffordCircuitMatrix (first++pairWord a b hab localSwap) x (zeroWord W)=
      cliffordCircuitMatrix first (swapBits a b x) (zeroWord W) := by
  rw [cliffordCircuit_append,Matrix.mul_apply]
  simp only [pair_swap_matrix,ite_mul,one_mul,zero_mul]
  simp

#print axioms reverse_cx_matrix
#print axioms local_swap_matrix
#print axioms swapBits_invol
#print axioms swap_support
#print axioms pair_swap_matrix
#print axioms pair_swap_zero_column
end SixBirdsBH.Prediction.EntropyAmbiguity.Source
