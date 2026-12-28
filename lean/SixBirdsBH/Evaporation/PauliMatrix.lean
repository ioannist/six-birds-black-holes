import SixBirdsQGGR.Foundation.PartialTraceTransport
import SixBirdsQGGR.Entropy.Renyi

noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder

namespace SixBirdsBH.Evaporation
open SixBirdsQGGR

abbrev Qubit := Fin 2
abbrev Basis (W : Type*) := W → Qubit

def xMatrix : CMatrix Qubit Qubit := !![0, 1; 1, 0]
def zMatrix : CMatrix Qubit Qubit := !![1, 0; 0, -1]

def qubitPauli (x z : Bool) : CMatrix Qubit Qubit :=
  (if x then xMatrix else 1) * (if z then zMatrix else 1)

theorem qubitPauli_isometry (x z : Bool) : IsEncoding (qubitPauli x z) := by
  have hx : IsEncoding xMatrix := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [xMatrix, IsEncoding, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.one_apply, Fin.sum_univ_succ]
  have hz : IsEncoding zMatrix := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [zMatrix, IsEncoding, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.one_apply, Fin.sum_univ_succ]
  have hu : IsEncoding (if x then xMatrix else 1) := by
    cases x <;> simp_all [IsEncoding]
  have hv : IsEncoding (if z then zMatrix else 1) := by
    cases z <;> simp_all [IsEncoding]
  change ((if x then xMatrix else 1)*(if z then zMatrix else 1))ᴴ *
    ((if x then xMatrix else 1)*(if z then zMatrix else 1)) = 1
  rw [Matrix.conjTranspose_mul]
  calc
    _ = (if z then zMatrix else 1)ᴴ *
        ((if x then xMatrix else 1)ᴴ*(if x then xMatrix else 1))*(if z then zMatrix else 1) := by
      simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hu, Matrix.mul_one, hv]

def phase (r : Fin 4) : ℂ := Complex.I ^ r.val

theorem phase_unit (r : Fin 4) : star (phase r) * phase r = 1 := by
  fin_cases r <;> norm_num [phase, pow_succ]

structure Pauli (W : Type*) where
  phaseIndex : Fin 4
  x : W → Bool
  z : W → Bool

namespace Pauli
variable {W : Type*} [Fintype W] [DecidableEq W]

def matrix (p : Pauli W) : CMatrix (Basis W) (Basis W) :=
  phase p.phaseIndex • FiniteTensor.matrix (fun w => qubitPauli (p.x w) (p.z w))

theorem isometry (p : Pauli W) : IsEncoding p.matrix := by
  have ht := FiniteTensor.matrix_isometry (fun w => qubitPauli (p.x w) (p.z w))
    (fun w => qubitPauli_isometry (p.x w) (p.z w))
  change (phase p.phaseIndex • _)ᴴ * (phase p.phaseIndex • _) = 1
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
    show (FiniteTensor.matrix (fun w => qubitPauli (p.x w) (p.z w)))ᴴ *
      FiniteTensor.matrix (fun w => qubitPauli (p.x w) (p.z w)) = 1 from ht,
    smul_smul, phase_unit, one_smul]

end Pauli

/-- The complete tensor Pauli family on a declared radiation/complement cut.
Both phases and every X/Z bit are retained; no spectral property is a field. -/
structure CutPauli (R B : Type*) where
  radiation : Pauli R
  complement : Pauli B

namespace CutPauli
variable {R B : Type*} [Fintype R] [DecidableEq R] [Fintype B] [DecidableEq B]

def matrix (p : CutPauli R B) :
    CMatrix (Basis R × Basis B) (Basis R × Basis B) :=
  p.radiation.matrix ⊗ₖ p.complement.matrix

theorem isometry (p : CutPauli R B) : IsEncoding p.matrix :=
  local_product_isometry p.radiation.matrix p.complement.matrix
    p.radiation.isometry p.complement.isometry

end CutPauli
end SixBirdsBH.Evaporation
