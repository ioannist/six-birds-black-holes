import SixBirdsBH.Evaporation.CanonicalPreparation.Prefix

noncomputable section
open scoped Matrix Kronecker
namespace SixBirdsBH.Evaporation.GeometricFrontier
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Evaporation.CanonicalPreparation

/-- Actual physical low wires followed by untouched numeric environment wires. -/
def numericEnvironmentBasis (n e : ℕ) : Basis (Fin (n+e)) ≃ (Basis (Fin n) × Basis (Fin e)) :=
  (wireBasisEquiv (physicalEnvironmentChart n e (n+e) rfl)).symm.trans (sumBasisEquiv _ _)

def twoInputBasis : Basis (Fin 2) ≃ (Qubit × Qubit) where
  toFun p := (p 0,p 1)
  invFun p := ![p.1,p.2]
  left_inv p := by funext q; fin_cases q <;> rfl
  right_inv _ := rfl

def numericDFEnvironmentBasis (e : ℕ) : Basis (Fin (2+e)) ≃ ((Qubit × Qubit) × Basis (Fin e)) :=
  (numericEnvironmentBasis 2 e).trans (Equiv.prodCongr twoInputBasis (Equiv.refl _))

def numericEnvironmentKernel {n : ℕ} (e : ℕ) (K : CMatrix (Basis (Fin n)) (Qubit × Qubit)) :
    CMatrix (Basis (Fin (n+e))) (Basis (Fin (2+e))) :=
  (K ⊗ₖ (1 : CMatrix (Basis (Fin e)) (Basis (Fin e)))).submatrix
    (numericEnvironmentBasis n e) (numericDFEnvironmentBasis e)

/-- Full rectangular operator in the ordinary high-E/low-physical Kronecker order.
The row/column maps are actual producer wire-offset charts, not output gates. -/
theorem numeric_environment_kernel_order {n : ℕ} (e : ℕ)
    (K : CMatrix (Basis (Fin n)) (Qubit × Qubit)) :
    (numericEnvironmentKernel e K).submatrix
      ((numericEnvironmentBasis n e).trans (Equiv.prodComm _ _)).symm
      ((numericDFEnvironmentBasis e).trans (Equiv.prodComm _ _)).symm =
    (1 : CMatrix (Basis (Fin e)) (Basis (Fin e))) ⊗ₖ K := by
  ext ⟨r,p⟩ ⟨s,d⟩
  simp [numericEnvironmentKernel,Matrix.submatrix_apply,Matrix.kronecker_apply,Matrix.one_apply,mul_comm]

theorem numeric_environment_basis_physical (n e : ℕ) (p : Basis (Fin n)) (r : Basis (Fin e)) (q : Fin n) :
    (numericEnvironmentBasis n e).symm (p,r)
      ((physicalEnvironmentChart n e (n+e) rfl) (.inl q)) = p q := by
  simp [numericEnvironmentBasis,wireBasisEquiv,sumBasisEquiv]

theorem numeric_environment_basis_environment (n e : ℕ) (p : Basis (Fin n)) (r : Basis (Fin e)) (q : Fin e) :
    (numericEnvironmentBasis n e).symm (p,r)
      ((physicalEnvironmentChart n e (n+e) rfl) (.inr q)) = r q := by
  simp [numericEnvironmentBasis,wireBasisEquiv,sumBasisEquiv]

/-- These equalities fix original physical and Ref/E_F NUMERIC roles independently of any source. -/
theorem numeric_environment_offsets (n e : ℕ) :
    (∀q : Fin n, ((physicalEnvironmentChart n e (n+e) rfl) (.inl q)).val=q.val) ∧
    (∀q : Fin e, ((physicalEnvironmentChart n e (n+e) rfl) (.inr q)).val=n+q.val) := by
  exact ⟨fun _ => rfl,fun _ => rfl⟩

#print axioms numeric_environment_kernel_order
#print axioms numeric_environment_basis_physical
#print axioms numeric_environment_basis_environment
#print axioms numeric_environment_offsets
end SixBirdsBH.Evaporation.GeometricFrontier
