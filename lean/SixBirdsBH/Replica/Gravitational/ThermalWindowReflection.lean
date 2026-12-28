import SixBirdsBH.Replica.Gravitational.ThermalWindowDecoder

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

theorem coupling (x y u v : H) :
    D.sign x y u v ≤ √(‖x‖^2+‖y‖^2) * √(‖u‖^2+‖v‖^2) := by
  let a : Fin 4 → ℝ := ![‖D.D 0 x‖,‖D.D 1 y‖,‖D.D 1 x‖,‖D.D 0 y‖]
  let b : Fin 4 → ℝ := ![‖D.D 1 v‖,‖D.D 0 u‖,‖D.D 1 u‖,‖D.D 0 v‖]
  have ha : ∑ i, a i^2 = ‖x‖^2+‖y‖^2 := by
    simp [Fin.sum_univ_succ,a]
    linarith [D.iso x,D.iso y]
  have hb : ∑ i, b i^2 = ‖u‖^2+‖v‖^2 := by
    simp [Fin.sum_univ_succ,b]
    linarith [D.iso u,D.iso v]
  rw [← ha,← hb]
  refine le_trans ?_ (Real.sum_mul_le_sqrt_mul_sqrt Finset.univ a b)
  have he (r s : J) : |(⟪r,s⟫_ℂ).re| ≤ ‖r‖*‖s‖ :=
    (Complex.abs_re_le_norm _).trans (norm_inner_le_norm r s)
  simp [Fin.sum_univ_succ,a,b,sign]
  have h1 := (abs_le.mp (he (D.D 0 x) (D.D 1 v))).2
  have h2 := (abs_le.mp (he (D.D 1 y) (D.D 0 u))).2
  have h3 := (abs_le.mp (he (D.D 1 x) (D.D 1 u))).1
  have h4 := (abs_le.mp (he (D.D 0 y) (D.D 0 v))).1
  linarith

theorem single (x y u v : H) {e g : ℝ} (hx : ‖x‖ ≤ e) (hy : ‖y‖ ≤ e)
    (hu : ‖u‖ ≤ g) (hv : ‖v‖ ≤ g) : D.sign x y u v ≤ 2*e*g := by
  have he := (norm_nonneg _).trans hx
  have hg := (norm_nonneg _).trans hu
  refine (D.coupling x y u v).trans ?_
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_sqrt (by positivity),sq_sqrt (by positivity)]
  have hs : ‖x‖^2+‖y‖^2 ≤ 2*e^2 := by nlinarith [norm_nonneg x,norm_nonneg y]
  have ht : ‖u‖^2+‖v‖^2 ≤ 2*g^2 := by nlinarith [norm_nonneg u,norm_nonneg v]
  exact (mul_le_mul hs ht (by positivity) (by positivity)).trans_eq (by ring)

end Decoder

#print axioms Decoder.coupling
#print axioms Decoder.single
end SixBirdsBH.Replica.Gravitational.ThermalWindow
