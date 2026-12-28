import SixBirdsBH.Replica.Gravitational.ThermalWindowReflection

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.ThermalWindow
open SixBirdsBH.Access.ThermalCoolingHeralded SixBirdsQGGR SixBirdsBH.Replica.Scrambling Filter MeasureTheory Real
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology InnerProductSpace Kronecker ENNReal NNReal
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1300000
variable {x y s t ν ω T : ℝ}

variable {H J : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup J] [InnerProductSpace ℂ J]
namespace Decoder
variable {f : Flow H} (D : Decoder f J)

theorem constant {x y : H} (hx : x ∈ f.vac) (hy : y ∈ f.vac)
    (hn : ‖x‖ = 1) (hm : ‖y‖ = 1) (hxy : ⟪x,y⟫_ℂ = 0) : D.bell x y = 1/4 := by
  have he : ‖D.D 1 x‖^2 = ‖D.D 1 y‖^2 := by
    have hh : ⟪D.D 1 x,D.D 1 x⟫_ℂ = ⟪D.D 1 y,D.D 1 y⟫_ℂ := by
      rw [D.vacuum 1 1 x hx x hx,D.vacuum 1 1 y hy y hy,
        inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K,hn,hm]
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ),← inner_self_eq_norm_sq (𝕜 := ℂ),hh]
  have hc : ⟪D.D 0 x,D.D 1 y⟫_ℂ = 0 := by
    rw [D.vacuum 0 1 x hx y hy,hxy,mul_zero]
  rw [bell,sq,norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hc,← sq,← sq,
    ← he,D.iso,hn,one_pow]

theorem signed_delta {x y u v : H} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) {δ : ℝ} (hd : ‖x-u‖ ≤ δ) (hg : ‖y-v‖ ≤ δ) :
    D.bell x y ≤ D.bell u v + min 1 δ := by
  have h1 := D.single (x-u) (y-v) x y hd hg hx.le hy.le
  have h2 := D.single u v (x-u) (y-v) hu.le hv.le hd hg
  have he : D.sign x y x y - D.sign u v u v =
      D.sign (x-u) (y-v) x y + D.sign u v (x-u) (y-v) := by
    simp only [sign,map_sub,inner_sub_left,inner_sub_right,Complex.sub_re]
    ring
  have ha := D.self x y
  have hb := D.self u v
  rw [hx,hy] at ha
  rw [hu,hv] at hb
  by_cases hh : δ ≤ 1
  · rw [min_eq_right hh]
    linarith
  rw [min_eq_left (le_of_not_ge hh)]
  linarith [D.single x y x y hx.le hy.le hx.le hy.le,show 0 ≤ D.bell u v by unfold bell;positivity]

end Decoder

#print axioms Decoder.constant
#print axioms Decoder.signed_delta
end SixBirdsBH.Replica.Gravitational.ThermalWindow
