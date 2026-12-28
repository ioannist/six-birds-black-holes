import SixBirdsBH.Access.ThermalCoolingHeralded

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.ThermalWindow
open SixBirdsBH.Access.ThermalCoolingHeralded SixBirdsQGGR SixBirdsBH.Replica.Scrambling Filter MeasureTheory Real
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology InnerProductSpace Kronecker ENNReal NNReal
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1300000
variable {x y s t ν ω T : ℝ}

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Unbounded common-domain data for the exact coupled and free
unitaries. Only zero and one photon *inputs* occur in this domain
test. Outputs of U are never truncated. -/
structure Flow (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  η : ℝ
  U : ℝ → H ≃ₗᵢ[ℂ] H
  W : ℝ → H ≃ₗᵢ[ℂ] H
  start : ∀ x, U 0 x = x
  initial : ∀ x, W 0 x = x
  V : H → H
  B : H →L[ℂ] H
  bound : ‖B‖ ≤ 1
  vac : Submodule ℂ H
  one : Submodule ℂ H
  sector : ∀ x ∈ vac, ∀ t, W t x ∈ vac
  hit : ∀ x ∈ vac, V x ∈ one
  bare : ∀ x ∈ vac, ‖V x‖ = ‖B x‖
  split : ∀ x ∈ one, ∀ t, ∃ l r : H, V (W t x) = l + r ∧
    ‖l‖ ≤ ‖B (W t x)‖ ∧ ‖r‖ ≤ √2 * ‖B (W t x)‖
  path : ∀ x, x ∈ vac ∨ x ∈ one → ∀ T s : ℝ,
    HasDerivAt (fun t => U (T-t) (W t x))
      ((Complex.I*η) • U (T-s) (V (W s x))) s
  integrable : ∀ x ∈ vac, ∀ T : ℝ, ∀ L ∈ ({U,W} : Set (ℝ → H ≃ₗᵢ[ℂ] H)),
    IntervalIntegrable (fun s => (Complex.I*η) • L (T-s) (V (W s x))) volume 0 T

namespace Flow
variable (f : Flow H)
theorem contract (x : H) : ‖f.B x‖ ≤ ‖x‖ := by
  simpa using (f.B.le_opNorm x).trans (mul_le_mul_of_nonneg_right f.bound (norm_nonneg x))

theorem first_input {x : H} (hx : x ∈ f.vac) (t : ℝ) : ‖f.V (f.W t x)‖ ≤ ‖x‖ := by
  rw [f.bare _ (f.sector x hx t)]
  exact (f.contract _).trans_eq ((f.W t).norm_map _)

theorem second_input {x : H} (hx : x ∈ f.one) (t : ℝ) : ‖f.V (f.W t x)‖ ≤ 3 * ‖x‖ := by
  obtain ⟨l,r,he,hl,hr⟩ := f.split x hx t
  rw [he]
  refine (norm_add_le l r).trans ?_
  have h := (f.contract (f.W t x)).trans_eq ((f.W t).norm_map _)
  have he2 : √2 ≤ (2:ℝ) := by rw [Real.sqrt_le_iff];norm_num
  linarith [mul_le_mul he2 h (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 2)]
end Flow

#print axioms Flow
#print axioms Flow.contract
#print axioms Flow.first_input
#print axioms Flow.second_input
end SixBirdsBH.Replica.Gravitational.ThermalWindow
