import SixBirdsBH.Replica.Gravitational.ThermalWindowCatalogue

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.ThermalWindow
open SixBirdsBH.Access.ThermalCoolingHeralded SixBirdsQGGR SixBirdsBH.Replica.Scrambling Filter MeasureTheory Real
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology InnerProductSpace Kronecker ENNReal NNReal
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1300000
variable {x y s t ν ω T : ℝ}

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
namespace Seeds
variable {f : Flow H} {m : Meter f} (v : Seeds m)

theorem match_inner (i j : Fin 2) :
    ⟪v.ψ i,v.ψ j⟫_ℂ = (v.p:ℂ) + (↑(1-v.p):ℂ)*⟪v.rest i,v.rest j⟫_ℂ := by
  have he : ⟪v.rest i,v.y 0⟫_ℂ = 0 := by
    rw [← inner_conj_symm,v.rest_orth,map_zero]
  have h1 : (↑(√v.p):ℂ)^2 = ↑v.p := by
    exact_mod_cast Real.sq_sqrt (show 0 ≤ v.p by linarith [v.bounds.1])
  have h2 : (↑(√(1-v.p)):ℂ)^2 = ↑(1-v.p) := by
    exact_mod_cast Real.sq_sqrt (show 0 ≤ 1-v.p by linarith [v.bounds.2])
  simp only [ψ,inner_add_left,inner_add_right,inner_smul_left,inner_smul_right]
  simp [inner_self_eq_norm_sq_to_K,v.normalized,v.rest_orth,he]
  rw [← sq,h1,← mul_assoc,← sq,h2,Complex.ofReal_sub,Complex.ofReal_one]

theorem unit (i : Fin 2) : ‖v.ψ i‖ = 1 := by
  have he := v.match_inner i i
  rw [inner_self_eq_norm_sq_to_K,v.rest_unit,mul_one,← Complex.ofReal_add,
    add_sub_cancel] at he
  have hs : ‖v.ψ i‖^2 = (1:ℝ) := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_pow]
    exact he
  nlinarith [norm_nonneg (v.ψ i)]

theorem pair : ⟪v.ψ 0,v.ψ 1⟫_ℂ = 0 := by
  rw [match_inner,rest_pair,← Complex.ofReal_mul,← Complex.ofReal_add,cancels,
    Complex.ofReal_zero]

theorem floor (i : Fin 2) (T : ℝ) : v.p*m.heat T (v.y 0) ≤ m.heat T (v.ψ i) := by
  have he : ⟪m.energy T (v.y 0),m.energy T (v.rest i)⟫_ℂ = 0 := by
    unfold rest
    split
    · exact v.energy_cross 0 1 (by decide) T
    rw [map_add,map_smul,map_smul,inner_add_right,inner_smul_right,inner_smul_right,
      v.energy_cross 0 1 (by decide),v.energy_cross 0 2 (by decide)]
    simp
  unfold Meter.heat
  rw [ψ,map_add,map_smul,map_smul,sq (‖_ + _‖),norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
    (𝕜 := ℂ) _ _ (by rw [inner_smul_left,inner_smul_right,he,mul_zero,mul_zero]),
    ← sq,← sq,norm_smul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    sq_sqrt (by linarith [v.bounds.1])]
  exact le_add_of_nonneg_right (sq_nonneg _)

end Seeds

#print axioms Seeds.match_inner
#print axioms Seeds.unit
#print axioms Seeds.pair
#print axioms Seeds.floor
end SixBirdsBH.Replica.Gravitational.ThermalWindow
