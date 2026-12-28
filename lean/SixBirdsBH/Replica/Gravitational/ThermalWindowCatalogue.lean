import SixBirdsBH.Replica.Gravitational.ThermalWindowSectors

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

def a := -v.p/(1-v.p)
def b := √(1-v.a^2)

def rest (i : Fin 2) : f.vac :=
  if i = 0 then v.y 1 else (v.a : ℂ) • v.y 1 + (v.b : ℂ) • v.y 2

def ψ (i : Fin 2) := (↑(√v.p):ℂ) • v.y 0 + (↑(√(1-v.p)):ℂ) • v.rest i

theorem cancels : v.p+(1-v.p)*v.a = 0 := by
  have hn : 0 < 1-v.p := by linarith [v.bounds.2]
  rw [a,mul_div_cancel₀ _ hn.ne']
  ring

theorem circle : v.a^2 + v.b^2 = 1 := by
  have he : v.a^2 ≤ 1 := by
    unfold a
    rcases v.select with h|h <;> rw [h] <;> norm_num
  rw [b,Real.sq_sqrt (by linarith)]
  ring

theorem rest_orth (i : Fin 2) : ⟪v.y 0,v.rest i⟫_ℂ = 0 := by
  unfold rest
  split
  · exact v.orth _ _ (by decide)
  · rw [inner_add_right,inner_smul_right,inner_smul_right,v.orth 0 1 (by decide),
      v.orth 0 2 (by decide)]
    simp

theorem rest_unit (i : Fin 2) : ⟪v.rest i,v.rest i⟫_ℂ = 1 := by
  rw [rest]
  split
  · rw [inner_self_eq_norm_sq_to_K,v.normalized]
    simp
  simp only [inner_add_left,inner_add_right,inner_smul_left,inner_smul_right]
  simp [inner_self_eq_norm_sq_to_K,v.normalized,v.orth 1 2 (by decide),v.orth 2 1 (by decide)]
  have h : (v.a:ℂ)^2+(v.b:ℂ)^2 = 1 := by exact_mod_cast v.circle
  simpa only [sq] using h

theorem rest_pair : ⟪v.rest 0,v.rest 1⟫_ℂ = (v.a:ℂ) := by
  simp [rest,inner_add_right,inner_smul_right,v.orth 1 2 (by decide),
    inner_self_eq_norm_sq_to_K,v.normalized]

end Seeds

#print axioms Seeds.a
#print axioms Seeds.b
#print axioms Seeds.rest
#print axioms Seeds.ψ
#print axioms Seeds.cancels
#print axioms Seeds.circle
#print axioms Seeds.rest_orth
#print axioms Seeds.rest_unit
#print axioms Seeds.rest_pair
end SixBirdsBH.Replica.Gravitational.ThermalWindow
