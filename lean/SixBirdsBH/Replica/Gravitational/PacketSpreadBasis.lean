import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.MeasureTheory.Measure.MeasureSpace

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.PacketSpread
open Matrix MeasureTheory Set Filter
open scoped ENNReal Topology Matrix BigOperators
set_option maxHeartbeats 1300000

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem det_price {C : Matrix ι ι ℝ} (hc : C.PosSemidef) :
    C.det ≤ Real.exp (C.trace - (Fintype.card ι : ℝ)) := by
  let d := hc.1.eigenvalues
  have hd : (∑ i, (d i - 1)) = C.trace - (Fintype.card ι : ℝ) := by
    rw [Finset.sum_sub_distrib,hc.1.trace_eq_sum_eigenvalues]
    simp [d]
  rw [← hd,Real.exp_sum,hc.1.det_eq_prod_eigenvalues]
  apply Finset.prod_le_prod
  · intro i _
    exact hc.eigenvalues_nonneg i
  · intro i _
    change d i ≤ Real.exp (d i - 1)
    simpa using Real.add_one_le_exp (d i-1)

open scoped MatrixOrder

/-- A single change of polynomial frame normalizes the unmarked mass and
diagonalizes the first mark on its span. -/
theorem simultaneous {H K : Matrix ι ι ℝ} (hh : H.PosDef) (hk : K.IsHermitian) :
    ∃ (C : Matrix ι ι ℝ) (m : ι → ℝ), Cᵀ*H*C = 1 ∧ Cᵀ*K*C = diagonal m := by
  obtain ⟨B,hb,he⟩ := CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.1 hh.isStrictlyPositive
  rw [star_eq_conjTranspose] at he
  have hi := Matrix.mul_nonsing_inv B (Matrix.isUnit_iff_isUnit_det _ |>.1 hb)
  have he' : (B⁻¹)ᵀ*H*B⁻¹ = 1 := by
    rw [he,conjTranspose_eq_transpose_of_trivial, ← mul_assoc,← transpose_mul,hi,
      transpose_one,one_mul,hi]
  let L := (B⁻¹)ᵀ*K*B⁻¹
  have hl : L.IsHermitian := by
    simpa only [L,conjTranspose_eq_transpose_of_trivial] using Matrix.isHermitian_conjTranspose_mul_mul B⁻¹ hk
  let U := (hl.eigenvectorUnitary : Matrix ι ι ℝ)
  have hu : Uᵀ*U = 1 := by
    simpa only [U,star_eq_conjTranspose,conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hl.eigenvectorUnitary
  have heig : Uᵀ * L * U = diagonal hl.eigenvalues := by
    simpa [U,Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial] using hl.conjStarAlgAut_star_eigenvectorUnitary
  refine ⟨B⁻¹*U, hl.eigenvalues,?_,?_⟩
  · rw [transpose_mul, mul_assoc, mul_assoc, ← mul_assoc _ H, ← mul_assoc _ B⁻¹ U, he',one_mul,hu]
  · rw [transpose_mul,mul_assoc,mul_assoc,← mul_assoc _ K, ← mul_assoc _ B⁻¹ U, ← mul_assoc]
    exact heig

theorem scalar_tilt {x : ℝ} (hx : |x| ≤ 1) : Real.exp x ≤ 1+x+x^2 :=
  by linarith [(le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le hx)]

#print axioms det_price
#print axioms simultaneous
#print axioms scalar_tilt
end SixBirdsBH.Replica.Gravitational.PacketSpread
