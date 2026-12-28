import SixBirdsBH.Replica.Gravitational.ThermalWindowHartleHawking

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.ThermalWindow
open SixBirdsBH.Access.ThermalCoolingHeralded SixBirdsQGGR SixBirdsBH.Replica.Scrambling Filter MeasureTheory Real
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology InnerProductSpace Kronecker ENNReal NNReal
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1300000
variable {x y s t ν ω T : ℝ}

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The seed eigenspaces are (+,0), (-,0) and (+,1) of joint
first-flavour/bath parity and second-flavour number. The same
spectral projections reduce the evolved energy graph. -/
structure Seeds {f : Flow H} (m : Meter f) where
  y : Fin 3 → f.vac
  hh : ‖y 0‖ = 1
  nz : f.B (y 0) ≠ 0
  exc : (y 1 : H) = (‖f.B (y 0)‖:ℂ)⁻¹ • f.B (y 0)
  swap : H ≃ₗᵢ[ℂ] H
  second : (y 2 : H) = swap (y 1)
  P : Fin 3 → H →L[ℂ] H
  sa : ∀ i, ContinuousLinearMap.adjoint (P i) = P i
  label : ∀ i j, P i (y j) = if i = j then (y j : H) else 0
  conserve : ∀ i t (x : f.vac), ∃ z : f.vac,
    (z : H) = P i x ∧ P i (m.energy t x) = m.energy t z
  p : ℝ
  select : p = 1/4 ∨ p = 1/3

namespace Seeds
variable {f : Flow H} {m : Meter f} (v : Seeds m)

theorem normalized (j : Fin 3) : ‖v.y j‖ = 1 := by
  have he : ‖(v.y 1 : H)‖ = 1 := by
    rw [v.exc,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr v.nz)]
  fin_cases j
  · exact v.hh
  · exact he
  · change ‖(v.y 2 : H)‖ = 1
    rw [v.second,v.swap.norm_map,he]

theorem orth (i j : Fin 3) (hne : i ≠ j) : ⟪v.y i,v.y j⟫_ℂ = 0 := by
  change ⟪(v.y i : H),(v.y j : H)⟫_ℂ = 0
  have hh : v.P i (v.y i) = v.y i := by rw [v.label,if_pos rfl]
  rw [← hh,← ContinuousLinearMap.adjoint_inner_right,v.sa,v.label,if_neg hne,inner_zero_right]

theorem same (i j : Fin 3) (T : ℝ) :
    v.P i (m.energy T (v.y j)) = if i = j then m.energy T (v.y j) else 0 := by
  obtain ⟨z,hz,he⟩ := v.conserve i T (v.y j)
  rw [v.label] at hz
  split_ifs at hz ⊢
  · rw [he,show z = v.y j from Subtype.ext hz]
  · rw [he,show z = 0 from Subtype.ext hz,map_zero]

theorem energy_cross (i j : Fin 3) (hne : i ≠ j) (T : ℝ) :
    ⟪m.energy T (v.y i),m.energy T (v.y j)⟫_ℂ = 0 := by
  have hh : v.P i (m.energy T (v.y i)) = m.energy T (v.y i) := by
    rw [v.same,if_pos rfl]
  rw [← hh,← ContinuousLinearMap.adjoint_inner_right,v.sa,v.same,if_neg hne,inner_zero_right]

theorem bounds : 1/4 ≤ v.p ∧ v.p ≤ 1/3 := by
  rcases v.select with h|h <;> constructor <;> linarith
end Seeds

#print axioms Seeds
#print axioms Seeds.normalized
#print axioms Seeds.orth
#print axioms Seeds.same
#print axioms Seeds.energy_cross
#print axioms Seeds.bounds
end SixBirdsBH.Replica.Gravitational.ThermalWindow
