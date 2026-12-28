import SixBirdsBH.Evaporation.CliffordCircuit

noncomputable section
open scoped Matrix Kronecker

namespace SixBirdsBH.Evaporation
open SixBirdsQGGR
variable {W : Type*} [Fintype W] [DecidableEq W]

/-- The embedded matrix really changes the selected wire and fixes every
other named coordinate; the split is not an opaque semantic assumption. -/
theorem singleGate_matrix_apply (g : SingleClifford) (q : W) (a b : Basis W) :
    (CliffordGate.single g q).matrix a b =
      g.matrix hadamardCoefficient (a q) (b q) *
        (if (fun w : {w : W // w ≠ q} => a w.val) =
          (fun w : {w : W // w ≠ q} => b w.val) then 1 else 0) := by
  simp [CliffordGate.matrix, relocate, wireBasisEquiv, singleSplit, tensorOnSum,
    sumBasisEquiv, singleWireMatrix, unitBasisEquiv, Matrix.kronecker_apply,
    Matrix.one_apply]

/-- CX uses the declared control/target coordinates and fixes all others. -/
theorem cxGate_matrix_apply (c t : W) (hne : c ≠ t) (a b : Basis W) :
    (CliffordGate.cx c t hne).matrix a b =
      cxMatrix (a c,a t) (b c,b t) *
        (if (fun w : {w : W // w ≠ c ∧ w ≠ t} => a w.val) =
          (fun w : {w : W // w ≠ c ∧ w ≠ t} => b w.val) then 1 else 0) := by
  simp [CliffordGate.matrix, relocate, wireBasisEquiv, pairSplit, tensorOnSum,
    sumBasisEquiv, cxWireMatrix, twoBasisEquiv, Matrix.kronecker_apply,
    Matrix.one_apply]

theorem twoWire_single_control (g : SingleClifford) :
    relocate twoBasisEquiv (CliffordGate.single g false).matrix =
      g.matrix hadamardCoefficient ⊗ₖ (1 : CMatrix Qubit Qubit) := by
  ext a b
  rw [relocate]
  simp only [Matrix.submatrix_apply, singleGate_matrix_apply, twoBasisEquiv,
    Equiv.coe_fn_symm_mk, Bool.false_eq_true, ↓reduceIte, Matrix.kronecker_apply,
    Matrix.one_apply]
  congr 1
  congr 1
  apply propext
  constructor
  · intro h
    exact congrFun h ⟨true, by decide⟩
  · intro h
    funext w
    rcases w with ⟨w,hw⟩
    cases w
    · exact (hw rfl).elim
    · exact h

theorem twoWire_cx : relocate twoBasisEquiv
    (CliffordGate.cx false true (by decide)).matrix = cxMatrix := by
  ext a b
  rw [relocate]
  simp only [Matrix.submatrix_apply, cxGate_matrix_apply, twoBasisEquiv,
    Equiv.coe_fn_symm_mk, Bool.false_eq_true, ↓reduceIte]
  have hempty : (fun w : {w : Bool // w ≠ false ∧ w ≠ true} =>
      if w.val then a.2 else a.1) = (fun w => if w.val then b.2 else b.1) := by
    funext w
    rcases w with ⟨w,hw⟩
    cases w
    · exact (hw.1 rfl).elim
    · exact (hw.2 rfl).elim
  rw [if_pos hempty, mul_one]

def bellWord : List (CliffordGate Bool) :=
  [.single .h false, .cx false true (by decide)]

/-- An actual typed, chronological word has the expected nontrivial matrix.
The first qubit is the control, independently of any packed integer order. -/
theorem bellWord_matrix : relocate twoBasisEquiv (cliffordCircuitMatrix bellWord) =
    cxMatrix * (SingleClifford.h.matrix hadamardCoefficient ⊗ₖ (1 : CMatrix Qubit Qubit)) := by
  simp only [bellWord, cliffordCircuitMatrix, Matrix.one_mul, relocate_mul,
    twoWire_cx, twoWire_single_control]

end SixBirdsBH.Evaporation
