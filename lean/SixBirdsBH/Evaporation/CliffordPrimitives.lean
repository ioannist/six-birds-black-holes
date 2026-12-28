import SixBirdsBH.Evaporation.CliffordEmbedding

noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder

namespace SixBirdsBH.Evaporation
open SixBirdsQGGR

inductive SingleClifford where
  | h | s | sdg | x | z
  deriving DecidableEq, Fintype

def SingleClifford.matrix (r : ℂ) : SingleClifford → CMatrix Qubit Qubit
  | .h => !![r,r;r,-r]
  | .s => !![1,0;0,Complex.I]
  | .sdg => !![1,0;0,-Complex.I]
  | .x => xMatrix
  | .z => zMatrix

/-- Signed XZ convention, matching the simulator's symplectic update. -/
def SingleClifford.update : SingleClifford → Bool → Bool → Fin 4 × Bool × Bool
  | .h, xb, zb => (if xb && zb then 2 else 0, zb, xb)
  | .s, xb, zb => (if xb then 1 else 0, xb, zb ^^ xb)
  | .sdg, xb, zb => (if xb then 3 else 0, xb, zb ^^ xb)
  | .x, xb, zb => (if zb then 2 else 0, xb, zb)
  | .z, xb, zb => (if xb then 2 else 0, xb, zb)

theorem SingleClifford.isometry (g : SingleClifford) (r : ℂ)
    (hr : star r*r=(1/2 : ℂ)) : IsEncoding (g.matrix r) := by
  have hr' : (starRingEnd ℂ) r*r=(1/2 : ℂ) := hr
  cases g <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [SingleClifford.matrix, IsEncoding, xMatrix, zMatrix,
      Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Fin.sum_univ_succ] <;>
    linear_combination 2*hr'

set_option maxHeartbeats 1200000 in
theorem SingleClifford.conjugate_pauli (g : SingleClifford) (r : ℂ)
    (hr : star r*r=(1/2 : ℂ)) (x z : Bool) :
    g.matrix r * qubitPauli x z * (g.matrix r)ᴴ =
      phase (g.update x z).1 • qubitPauli (g.update x z).2.1 (g.update x z).2.2 := by
  have hr' : (starRingEnd ℂ) r*r=(1/2 : ℂ) := hr
  cases g <;> cases x <;> cases z <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [SingleClifford.matrix, SingleClifford.update, qubitPauli, phase,
      xMatrix, zMatrix, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.smul_apply, Matrix.one_apply, Fin.sum_univ_succ] <;>
    first | linear_combination 2*hr' | linear_combination -2*hr'

def unitBasisEquiv : Basis Unit ≃ Qubit where
  toFun a := a ()
  invFun a := fun _ => a
  left_inv a := by funext w; cases w; rfl
  right_inv _ := rfl

theorem unitPauli_matrix (p : Pauli Unit) :
    relocate unitBasisEquiv p.matrix = phase p.phaseIndex • qubitPauli (p.x ()) (p.z ()) := by
  ext a b
  simp [relocate, unitBasisEquiv, Pauli.matrix, FiniteTensor.matrix]

def singleWireMatrix (g : SingleClifford) (r : ℂ) : CMatrix (Basis Unit) (Basis Unit) :=
  relocate unitBasisEquiv.symm (g.matrix r)

theorem singleWire_isClifford (g : SingleClifford) (r : ℂ)
    (hr : star r*r=(1/2 : ℂ)) : IsWireClifford (singleWireMatrix g r) := by
  refine ⟨relocate_isometry _ _ (g.isometry r hr), ?_⟩
  intro p
  let a := g.update (p.x ()) (p.z ())
  refine ⟨⟨phaseAdd p.phaseIndex a.1, fun _ => a.2.1, fun _ => a.2.2⟩, ?_⟩
  apply relocate_injective unitBasisEquiv
  rw [relocate_mul, relocate_mul, relocate_adjoint, unitPauli_matrix, unitPauli_matrix]
  simp only [singleWireMatrix, relocate_inverse]
  rw [Matrix.mul_smul, Matrix.smul_mul, g.conjugate_pauli r hr, smul_smul]
  simp [a, phase_add]

/-- Control first, target second. Both coordinate conventions are explicit. -/
def cxMatrix : CMatrix (Qubit × Qubit) (Qubit × Qubit) :=
  fun i j => if i.1=j.1 ∧ i.2=(if j.1=0 then j.2 else if j.2=0 then 1 else 0) then 1 else 0

theorem cxMatrix_isometry : IsEncoding cxMatrix := by
  ext ⟨a,b⟩ ⟨c,d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [IsEncoding, cxMatrix, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.one_apply, Fintype.sum_prod_type, Fin.sum_univ_succ, Prod.mk.injEq]

set_option maxHeartbeats 1200000 in
theorem cxMatrix_intertwines_pauli (xc zc xt zt : Bool) :
    cxMatrix * (qubitPauli xc zc ⊗ₖ qubitPauli xt zt) =
      (qubitPauli xc (zc ^^ zt) ⊗ₖ qubitPauli (xt ^^ xc) zt) * cxMatrix := by
  cases xc <;> cases zc <;> cases xt <;> cases zt <;> ext ⟨a,b⟩ ⟨c,d⟩ <;>
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [cxMatrix, qubitPauli, xMatrix, zMatrix, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.kronecker_apply, Matrix.one_apply,
      Fintype.sum_prod_type, Fin.sum_univ_succ] <;> decide

theorem cxMatrix_conjugate_pauli (xc zc xt zt : Bool) :
    cxMatrix * (qubitPauli xc zc ⊗ₖ qubitPauli xt zt) * cxMatrixᴴ =
      qubitPauli xc (zc ^^ zt) ⊗ₖ qubitPauli (xt ^^ xc) zt := by
  have hunit : cxMatrix*cxMatrixᴴ=1 := mul_eq_one_comm.mp cxMatrix_isometry
  rw [cxMatrix_intertwines_pauli, Matrix.mul_assoc, hunit, Matrix.mul_one]

def twoBasisEquiv : Basis Bool ≃ (Qubit × Qubit) where
  toFun a := (a false,a true)
  invFun p := fun b => if b then p.2 else p.1
  left_inv a := by funext b; cases b <;> rfl
  right_inv _ := rfl

theorem twoPauli_matrix (p : Pauli Bool) :
    relocate twoBasisEquiv p.matrix = phase p.phaseIndex •
      (qubitPauli (p.x false) (p.z false) ⊗ₖ qubitPauli (p.x true) (p.z true)) := by
  ext a b
  simp [relocate, twoBasisEquiv, Pauli.matrix, FiniteTensor.matrix, Fintype.prod_bool,
    Matrix.kronecker_apply, mul_comm]

def cxWireMatrix : CMatrix (Basis Bool) (Basis Bool) := relocate twoBasisEquiv.symm cxMatrix

theorem cxWire_isClifford : IsWireClifford cxWireMatrix := by
  refine ⟨relocate_isometry _ _ cxMatrix_isometry, ?_⟩
  intro p
  refine ⟨⟨p.phaseIndex,
    (fun b => if b then p.x true ^^ p.x false else p.x false),
    (fun b => if b then p.z true else p.z false ^^ p.z true)⟩, ?_⟩
  apply relocate_injective twoBasisEquiv
  rw [relocate_mul, relocate_mul, relocate_adjoint, twoPauli_matrix, twoPauli_matrix]
  simp only [cxWireMatrix, relocate_inverse, Bool.false_eq_true, ↓reduceIte]
  rw [Matrix.mul_smul, Matrix.smul_mul, cxMatrix_conjugate_pauli]

end SixBirdsBH.Evaporation
