import SixBirdsBH.Closure.Smoothness.JumpWeighted
import SixBirdsBH.Closure.Smoothness.GuardedNormal

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.GuardedJump
open Filter Set Real
open scoped Topology BigOperators
set_option maxHeartbeats 1300000
variable {x y t z p e u : ℝ}

open scoped ComplexOrder Matrix Kronecker Matrix.Norms.L2Operator
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Decoding
open ProtectedReader
namespace Paired
abbrev M := Matrix Qubit Qubit ℂ
abbrev P := Matrix (Qubit × Qubit) (Qubit × Qubit) ℂ

theorem ordered (X : M) (h : X.PosSemidef) (ht : X.trace.re ≤ 1) :
    ∃ (f : Flag) (U : M) (a : Qubit → ℝ) (e : Qubit ≃ Qubit),
      f.p = X.trace.re ∧ Uᴴ*U = 1 ∧ X = U*Matrix.diagonal (fun i => (a i:ℂ))*Uᴴ ∧
      a (e 0) = f.a ∧ a (e 1) = f.b := by
  let a := h.1.eigenvalues
  let U := h.1.eigenvectorUnitary
  have he : X.trace.re = a 0 + a 1 := by
    simpa [Qubit,Complex.re_sum,Fin.sum_univ_two,a] using congrArg Complex.re
      h.1.trace_eq_sum_eigenvalues
  have hU : U.valᴴ * U.val = 1 := U.property.1
  have hx : X = U.val*Matrix.diagonal (fun i => (a i:ℂ))*U.valᴴ := h.1.spectral_theorem
  rcases le_total (a 1) (a 0) with h'|h'
  · exact ⟨⟨a 0,a 1,h.eigenvalues_nonneg 1,h',he.symm.le.trans ht⟩,
      U.val,a,Equiv.refl _,he.symm,hU,hx,rfl,rfl⟩
  · rw [add_comm] at he
    exact ⟨⟨a 1,a 0,h.eigenvalues_nonneg 0,h',he.symm.le.trans ht⟩,
      U.val,a,Equiv.swap 0 1,he.symm,hU,hx,by rw [Equiv.swap_apply_left],
      by rw [Equiv.swap_apply_right]⟩

def Spectrum (X : P) (y : Fin 4 → ℝ) :=
  ∃ (V : P) (d : Qubit × Qubit → ℂ) (e : Fin 4 ≃ Qubit × Qubit),
    Vᴴ*V = 1 ∧ X = V * Matrix.diagonal d * Vᴴ ∧ ∀ i, d (e i) = (y i:ℂ)

theorem product (X Y A U : M) (b : Qubit → ℂ) (s : Qubit → ℝ)
    (hA : Aᴴ*A = 1) (hU : Uᴴ*U = 1)
    (hX : X = A*Matrix.diagonal b*Aᴴ)
    (hY : Y = U*Matrix.diagonal (fun i => (s i:ℂ))*Uᴴ)
    (y : Fin 4 → ℝ) (e : Fin 4 ≃ Qubit × Qubit)
    (he : ∀ i, b (e i).1 * (s (e i).2:ℂ) = (y i:ℂ)) :
    Spectrum (X ⊗ₖ Y) y := by
  refine ⟨A ⊗ₖ U,fun z => b z.1 * (s z.2:ℂ),e,?_,?_,he⟩
  · rw [Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,hA,hU,
      Matrix.one_kronecker_one]
  rw [hX,hY,Matrix.mul_kronecker_mul,Matrix.mul_kronecker_mul,
    Matrix.diagonal_kronecker_diagonal,Matrix.conjTranspose_kronecker]

end Paired

#print axioms Paired.ordered
#print axioms Paired.product
end SixBirdsBH.Closure.Smoothness.GuardedJump
