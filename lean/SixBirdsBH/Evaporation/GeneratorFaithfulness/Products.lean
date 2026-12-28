import SixBirdsBH.Decoding.ControlledPauli.Tensor
import SixBirdsBH.Evaporation.PauliArithmetic

/-! Actual finite generator-product bridge. No Clifford or word premise. -/
noncomputable section
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Evaporation.GeneratorFaithfulness
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Decoding.ControlledPauli
variable {W : Type*} [Fintype W] [DecidableEq W]

abbrev placed (q : W) (A : CMatrix Qubit Qubit) := tensorSingle q A

def inputX (q : W) : Pauli W := ⟨0,fun w=>if w=q then true else false,fun _=>false⟩
def inputZ (q : W) : Pauli W := ⟨0,fun _=>false,fun w=>if w=q then true else false⟩

theorem inputX_matrix (q : W) : (inputX q).matrix=placed q xMatrix := by
  unfold Pauli.matrix inputX placed tensorSingle
  simp only [phase,Fin.val_zero,pow_zero,one_smul]
  apply congrArg FiniteTensor.matrix
  funext w
  by_cases h : w=q <;> simp [h,qubitPauli]

theorem inputZ_matrix (q : W) : (inputZ q).matrix=placed q zMatrix := by
  unfold Pauli.matrix inputZ placed tensorSingle
  simp only [phase,Fin.val_zero,pow_zero,one_smul]
  apply congrArg FiniteTensor.matrix
  funext w
  by_cases h : w=q <;> simp [h,qubitPauli]

theorem placed_one (q : W) : placed q (1 : CMatrix Qubit Qubit)=1 := by
  simpa [placed,tensorSingle] using (FiniteTensor.matrix_one (ι:=fun _ : W=>Qubit))

theorem placed_mul (q : W) (A C : CMatrix Qubit Qubit) :
    placed q (A*C)=placed q A*placed q C := by
  unfold placed tensorSingle
  rw [←FiniteTensor.matrix_mul]
  apply congrArg FiniteTensor.matrix
  funext w
  by_cases h : w=q <;> simp [h]

theorem placed_add (q : W) (A C : CMatrix Qubit Qubit) :
    placed q (A+C)=placed q A+placed q C := by
  ext a b
  simp only [placed,tensorSingle_apply,Matrix.add_apply]
  ring

theorem placed_smul (q : W) (c : ℂ) (A : CMatrix Qubit Qubit) :
    placed q (c • A)=c • placed q A := by
  ext a b
  simp only [placed,tensorSingle_apply,Matrix.smul_apply,smul_eq_mul]
  ring

def partialTensor (A : W → CMatrix Qubit Qubit) (s : Finset W) : CMatrix (Basis W) (Basis W) :=
  FiniteTensor.matrix (fun w=>if w∈s then A w else 1)

theorem partialTensor_empty (A : W → CMatrix Qubit Qubit) : partialTensor A ∅=1 := by
  simpa [partialTensor] using (FiniteTensor.matrix_one (ι:=fun _ : W=>Qubit))

theorem partialTensor_insert (A : W → CMatrix Qubit Qubit) (s : Finset W) (q : W) (hq : q∉s) :
    partialTensor A (insert q s)=placed q (A q)*partialTensor A s := by
  unfold partialTensor placed tensorSingle
  rw [←FiniteTensor.matrix_mul]
  apply congrArg FiniteTensor.matrix
  funext w
  by_cases h : w=q
  · subst w
    simp [hq]
  · simp [h]

/-- Every factor is inserted exactly once; this is an actual matrix product. -/
theorem ordered_tensor_product (A : W → CMatrix Qubit Qubit) (L : List W) (hn : L.Nodup) :
    (L.map (fun w=>placed w (A w))).prod=partialTensor A L.toFinset := by
  induction L with
  | nil => simp [partialTensor_empty]
  | cons q L ih =>
    rcases List.nodup_cons.mp hn with ⟨hq,hN⟩
    simp only [List.map_cons,List.prod_cons,List.toFinset_cons]
    rw [ih hN]
    exact (partialTensor_insert A L.toFinset q (by simpa using hq)).symm

def orderedXZProduct (p : Pauli W) (L : List W) : CMatrix (Basis W) (Basis W) :=
  (L.map (fun w=>(if p.x w then (inputX w).matrix else 1)*
    (if p.z w then (inputZ w).matrix else 1))).prod

/-- Full signed Pauli = its phase times an ordered actual X/Z generator product.
Any nonrepeating complete wire list works; empty W gives the scalar identity. -/
theorem pauli_generator_product (p : Pauli W) (L : List W) (hn : L.Nodup)
    (hc : L.toFinset=Finset.univ) : p.matrix=phase p.phaseIndex • orderedXZProduct p L := by
  have hp := ordered_tensor_product (fun w=>qubitPauli (p.x w) (p.z w)) L hn
  rw [hc] at hp
  simp only [partialTensor,Finset.mem_univ,if_true] at hp
  unfold Pauli.matrix
  rw [←hp]
  apply congrArg (fun M : CMatrix (Basis W) (Basis W)=>phase p.phaseIndex • M)
  unfold orderedXZProduct
  apply congrArg List.prod
  apply List.map_congr_left
  intro q _
  cases hx : p.x q <;> cases hz : p.z q <;>
    simp [qubitPauli,hx,hz,placed_mul,placed_one,inputX_matrix,inputZ_matrix]

def conjugate (U A : CMatrix (Basis W) (Basis W)) := U*A*Uᴴ

theorem conjugate_one (U : CMatrix (Basis W) (Basis W)) (hU : IsEncoding U) : conjugate U 1=1 := by
  have h : U*Uᴴ=1 := mul_eq_one_comm.mp hU
  simpa [conjugate] using h

theorem conjugate_mul (U : CMatrix (Basis W) (Basis W)) (hU : IsEncoding U)
    (A C : CMatrix (Basis W) (Basis W)) :
    conjugate U (A*C)=conjugate U A*conjugate U C := by
  symm
  calc
    _=U*A*(Uᴴ*U)*C*Uᴴ := by simp only [conjugate,Matrix.mul_assoc]
    _=conjugate U (A*C) := by rw [hU];simp [conjugate,Matrix.mul_assoc]

theorem conjugate_add (U A C : CMatrix (Basis W) (Basis W)) :
    conjugate U (A+C)=conjugate U A+conjugate U C := by
  simp [conjugate,Matrix.mul_add,Matrix.add_mul]

theorem conjugate_smul (U A : CMatrix (Basis W) (Basis W)) (c : ℂ) :
    conjugate U (c • A)=c • conjugate U A := by
  simp [conjugate,Matrix.mul_smul,Matrix.smul_mul]

/-- Primitive2n FULL matrix equations. No all-Pauli/probe/channel conclusion is a field. -/
def GeneratorImageEq (U V : CMatrix (Basis W) (Basis W)) : Prop :=
  (∀ w,conjugate U (inputX w).matrix=conjugate V (inputX w).matrix) ∧
  (∀ w,conjugate U (inputZ w).matrix=conjugate V (inputZ w).matrix)

theorem conjugate_tensor (U V : CMatrix (Basis W) (Basis W)) (hU : IsEncoding U) (hV : IsEncoding V)
    (A : W → CMatrix Qubit Qubit)
    (hA : ∀ w,conjugate U (placed w (A w))=conjugate V (placed w (A w))) :
    conjugate U (FiniteTensor.matrix A)=conjugate V (FiniteTensor.matrix A) := by
  have hs (s : Finset W) : conjugate U (partialTensor A s)=conjugate V (partialTensor A s) := by
    induction s using Finset.induction_on with
    | empty => rw [partialTensor_empty,conjugate_one U hU,conjugate_one V hV]
    | @insert q s hq ih =>
      rw [partialTensor_insert A s q hq,conjugate_mul U hU,conjugate_mul V hV,hA q,ih]
  simpa only [partialTensor,Finset.mem_univ,if_true] using hs Finset.univ

theorem generator_eq_placed_qubit (U V : CMatrix (Basis W) (Basis W))
    (hU : IsEncoding U) (hV : IsEncoding V) (hg : GeneratorImageEq U V)
    (q : W) (x z : Bool) :
    conjugate U (placed q (qubitPauli x z))=conjugate V (placed q (qubitPauli x z)) := by
  have hx := hg.1 q
  have hz := hg.2 q
  rw [inputX_matrix] at hx
  rw [inputZ_matrix] at hz
  cases x <;> cases z <;>
    simp [qubitPauli,placed_mul,placed_one,conjugate_mul U hU,conjugate_mul V hV,
      conjugate_one U hU,conjugate_one V hV,hx,hz]

/-- All phases and all non-Hermitian Pauli products are retained. -/
theorem generator_eq_all_pauli (U V : CMatrix (Basis W) (Basis W))
    (hU : IsEncoding U) (hV : IsEncoding V) (hg : GeneratorImageEq U V) (p : Pauli W) :
    conjugate U p.matrix=conjugate V p.matrix := by
  unfold Pauli.matrix
  rw [conjugate_smul,conjugate_smul]
  apply congrArg (fun M : CMatrix (Basis W) (Basis W)=>phase p.phaseIndex • M)
  exact conjugate_tensor U V hU hV _ (fun q=>generator_eq_placed_qubit U V hU hV hg q _ _)

#print axioms inputX_matrix
#print axioms inputZ_matrix
#print axioms placed_mul
#print axioms placed_add
#print axioms placed_smul
#print axioms partialTensor_insert
#print axioms ordered_tensor_product
#print axioms pauli_generator_product
#print axioms conjugate_mul
#print axioms conjugate_tensor
#print axioms generator_eq_placed_qubit
#print axioms generator_eq_all_pauli
end SixBirdsBH.Evaporation.GeneratorFaithfulness
