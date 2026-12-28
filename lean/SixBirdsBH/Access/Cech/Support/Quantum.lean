import SixBirdsBH.Access.Cech.Support.Positive
import SixBirdsBH.Access.CechLinearGluing

/-! Actual local Pauli-Y projective measurement of the three physical qubits.
A hypothetical PSD global density induces a positive REAL joint law with the
actual pair marginals. Its positive AR01 event gives a rational support lift
and hence zero relative class, contradicting the derived class. No converse
from cohomology vanishing to positive quantum-state extension is asserted. -/
noncomputable section
set_option maxHeartbeats 3000000
open scoped BigOperators Matrix Kronecker ComplexOrder
namespace SixBirdsBH.Access.CechSupport
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Access
open SixBirdsBH.Access.CechLinearGluing

def yEffect (b : Bool) : CMatrix Qubit Qubit :=
  if b then !![1/2,Complex.I/2;-Complex.I/2,1/2]
  else !![1/2,-Complex.I/2;Complex.I/2,1/2]

theorem y_effect_hermitian (b : Bool) : (yEffect b)ᴴ=yEffect b := by
  cases b <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [yEffect,Matrix.conjTranspose_apply,Complex.star_def]

theorem y_effect_square (b : Bool) : yEffect b*yEffect b=yEffect b := by
  cases b <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [yEffect,Matrix.mul_apply,Fin.sum_univ_succ,Complex.I_mul_I] <;>
    ring_nf <;> norm_num [Complex.I_sq]

theorem y_effect_positive (b : Bool) : (yEffect b).PosSemidef := by
  simpa only [y_effect_hermitian,y_effect_square] using
    Matrix.posSemidef_conjTranspose_mul_self (yEffect b)

theorem y_effect_complete : yEffect true+yEffect false=1 := by
  ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [yEffect,Matrix.one_apply] <;> ring

def pairYMass (X : PMatrix) (a b : Bool) : ℝ :=
  (Matrix.trace ((yEffect a ⊗ₖ yEffect b)*X)).re

theorem actual_bell_Y_mass (a b : Bool) :
    pairYMass (bellDensity Qubit).matrix a b=if a=b then 0 else 1/2 := by
  cases a <;> cases b <;>
    norm_num [pairYMass,yEffect,Matrix.trace,Matrix.diag,Matrix.mul_apply,
      Matrix.kronecker_apply,Fintype.sum_prod_type,Fin.sum_univ_succ,bell_density_entry,Qubit,
      Complex.I_mul_I]

theorem actual_independent_Y_mass (a r : Bool) :
    pairYMass (maximallyMixed (Qubit × Qubit)).matrix a r=1/4 := by
  cases a <;> cases r <;>
    norm_num [pairYMass,yEffect,maximallyMixed,Matrix.trace,Matrix.diag,Matrix.mul_apply,
      Matrix.diagonal_apply,Matrix.kronecker_apply,Fintype.sum_prod_type,Fin.sum_univ_succ,Qubit]

def globalYMass (ρ : Density ThreeQubits) (a b r : Bool) : ℝ :=
  (Matrix.trace ((yEffect a ⊗ₖ (yEffect b ⊗ₖ yEffect r))*ρ.matrix)).re

theorem actual_global_Y_nonnegative (ρ : Density ThreeQubits) (a b r : Bool) :
    0≤globalYMass ρ a b r := by
  exact positive_trace_pairing _ _
    ((y_effect_positive a).kronecker ((y_effect_positive b).kronecker (y_effect_positive r))) ρ.positive

/-- General arbitrary-complex operator identities on the actual three-qubit
carrier, rather than a fitted law or a table of chosen global densities. -/
theorem pair_AB_trace_return (X Y : QMatrix) (T : TMatrix) :
    Matrix.trace ((X ⊗ₖ (Y ⊗ₖ (1 : QMatrix)))*T)=
      Matrix.trace ((X ⊗ₖ Y)*takeAB T) := by
  norm_num [takeAB,Matrix.trace,Matrix.diag,Matrix.mul_apply,Matrix.kronecker_apply,
    Matrix.one_apply,Fintype.sum_prod_type,Fin.sum_univ_succ,Qubit]
  ring

theorem pair_BR_trace_return (Y Z : QMatrix) (T : TMatrix) :
    Matrix.trace (((1 : QMatrix) ⊗ₖ (Y ⊗ₖ Z))*T)=
      Matrix.trace ((Y ⊗ₖ Z)*takeBR T) := by
  norm_num [takeBR,Matrix.trace,Matrix.diag,Matrix.mul_apply,Matrix.kronecker_apply,
    Matrix.one_apply,Fintype.sum_prod_type,Fin.sum_univ_succ,Qubit]
  ring

def arEffect (X Z : QMatrix) : TMatrix := fun i j =>
  X i.1 j.1*(if i.2.1=j.2.1 then 1 else 0)*Z i.2.2 j.2.2

theorem pair_AR_trace_return (X Z : QMatrix) (T : TMatrix) :
    Matrix.trace (arEffect X Z*T)=Matrix.trace ((X ⊗ₖ Z)*takeAR T) := by
  norm_num [takeAR,arEffect,Matrix.trace,Matrix.diag,Matrix.mul_apply,Matrix.kronecker_apply,
    Fintype.sum_prod_type,Fin.sum_univ_succ,Qubit]
  ring

theorem actual_Y_AB_marginal (ρ : Density ThreeQubits) (a b : Bool) :
    (∑r,globalYMass ρ a b r)=pairYMass (takeAB ρ.matrix) a b := by
  rw [Fintype.sum_bool]
  unfold globalYMass pairYMass
  rw [←Complex.add_re,←Matrix.trace_add,←Matrix.add_mul,
    ←Matrix.kronecker_add,←Matrix.kronecker_add,y_effect_complete]
  exact congrArg Complex.re (pair_AB_trace_return _ _ _)

theorem actual_Y_BR_marginal (ρ : Density ThreeQubits) (b r : Bool) :
    (∑a,globalYMass ρ a b r)=pairYMass (takeBR ρ.matrix) b r := by
  rw [Fintype.sum_bool]
  unfold globalYMass pairYMass
  rw [←Complex.add_re,←Matrix.trace_add,←Matrix.add_mul,
    ←Matrix.add_kronecker,y_effect_complete]
  exact congrArg Complex.re (pair_BR_trace_return _ _ _)

theorem actual_Y_AR_marginal (ρ : Density ThreeQubits) (a r : Bool) :
    (∑b,globalYMass ρ a b r)=pairYMass (takeAR ρ.matrix) a r := by
  rw [Fintype.sum_bool]
  unfold globalYMass pairYMass
  rw [←Complex.add_re,←Matrix.trace_add,←Matrix.add_mul,
    ←Matrix.kronecker_add,←Matrix.add_kronecker,y_effect_complete]
  have he : yEffect a ⊗ₖ ((1 : QMatrix) ⊗ₖ yEffect r)=arEffect (yEffect a) (yEffect r) := by
    ext i j
    simp [arEffect,Matrix.kronecker_apply,Matrix.one_apply]
  rw [he]
  exact congrArg Complex.re (pair_AR_trace_return _ _ _)

/-- The ORIGINAL positive quantum extension would force this ACTUAL nonzero
relative class to vanish, via a positive outcome and rational Dirac lift. -/
theorem actual_quantum_extension_forces_zero_class (ρ : Density ThreeQubits)
    (hAB : takeAB ρ.matrix=(bellDensity Qubit).matrix)
    (hBR : takeBR ρ.matrix=(bellDensity Qubit).matrix)
    (hAR : takeAR ρ.matrix=(maximallyMixed (Qubit × Qubit)).matrix) : actualClass=0 := by
  apply positive_global_law_forces_zero_class (globalYMass ρ) (actual_global_Y_nonnegative ρ)
  · intro a
    rw [actual_Y_AB_marginal,hAB,actual_bell_Y_mass]
    simp
  · intro b
    rw [actual_Y_BR_marginal,hBR,actual_bell_Y_mass]
    simp
  · rw [actual_Y_AR_marginal,hAR,actual_independent_Y_mass]
    norm_num

theorem no_actual_quantum_global_extension (ρ : Density ThreeQubits)
    (hAB : takeAB ρ.matrix=(bellDensity Qubit).matrix)
    (hBR : takeBR ρ.matrix=(bellDensity Qubit).matrix)
    (hAR : takeAR ρ.matrix=(maximallyMixed (Qubit × Qubit)).matrix) : False :=
  actual_relative_class_nonzero (actual_quantum_extension_forces_zero_class ρ hAB hBR hAR)

end SixBirdsBH.Access.CechSupport
