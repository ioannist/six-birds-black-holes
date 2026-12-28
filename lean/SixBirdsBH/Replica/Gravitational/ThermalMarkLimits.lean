import SixBirdsBH.Replica.Gravitational.ThermalMarkShape

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.ThermalMark
open SixBirdsBH.Access.ThermalCoolingHeralded SixBirdsQGGR SixBirdsBH.Replica.Scrambling Filter MeasureTheory Real
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology InnerProductSpace Kronecker ENNReal NNReal
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1300000
open scoped ComplexConjugate
variable {μ t T δ ε : ℝ} {D n : ℕ}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

open ThermalWindow
variable {κ x y s a : ℝ} {i : ℕ} {ι : Type*} {l : Filter ι} {m S X Y : ι → ℝ}

theorem escaping (hm : Tendsto m l atTop)
    (hx : Tendsto (fun j => X j/m j) l (𝓝 (4*π))) : Tendsto X l atTop := by
  refine tendsto_atTop_mono' l ?_ hm
  filter_upwards [hm.eventually (eventually_gt_atTop (0:ℝ)),hx.eventually
    (lt_mem_nhds (show (1:ℝ) < 4*π by linarith [Real.pi_gt_three]))] with j hj ht
  exact ((one_lt_div hj).mp ht).le

theorem upper_leg (hm : Tendsto m l atTop)
    (hx : Tendsto (fun j => X j/m j) l (𝓝 (4*π)))
    (hy : Tendsto (fun j => Y j/m j) l (𝓝 (4*π))) :
    Tendsto (fun j => 1-exp (-(2*π*(X j+Y j)))) l (𝓝 1) := by
  have ht := ((escaping hm hx).atTop_add_atTop (escaping hm hy)).const_mul_atTop
    (show (0:ℝ) < 2*π by positivity)
  have he := tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ht)
  simpa only [sub_zero] using (tendsto_const_nhds (x := (1:ℝ))).sub he

theorem prefactor (hm : Tendsto m l atTop)
    (hx : Tendsto (fun j => X j/m j) l (𝓝 (4*π)))
    (hy : Tendsto (fun j => Y j/m j) l (𝓝 (4*π))) :
    Tendsto (fun j => (1/m j^2 + ((X j+Y j)/m j)^2)*2*π*((X j+Y j)/m j))
      l (𝓝 ((8*π)^3*2*π)) := by
  have ht : Tendsto (fun j => (X j+Y j)/m j) l (𝓝 (8*π)) := by
    simpa only [add_div,show 4*π+4*π=8*π by ring] using hx.add hy
  have hv := ((((hm.inv_tendsto_atTop.pow 2).add (ht.pow 2)).mul_const 2).mul_const π).mul ht
  simpa only [Pi.inv_apply,one_div,inv_pow,zero_pow (by decide : 2 ≠ 0),zero_add,
    show (8*π)^2*2*π*(8*π) = (8*π)^3*2*π by ring] using hv

theorem relative_tends (hk : 0 < κ) (hm : Tendsto m l atTop)
    (hx : Tendsto (fun j => X j/m j) l (𝓝 (4*π)))
    (hy : Tendsto (fun j => Y j/m j) l (𝓝 (4*π)))
    (dx : Tendsto (fun j => X j - S j) l (𝓝 0))
    (dy : Tendsto (fun j => Y j - S j) l (𝓝 0)) :
    Tendsto (fun j => relative κ (m j) (S j) (X j) (Y j)) l (𝓝 1) := by
  have hxy : Tendsto (fun j => X j-Y j) l (𝓝 0) := by
    simpa only [sub_sub_sub_cancel_right,sub_zero] using dx.sub dy
  have hd := continuous_G.continuousAt.tendsto.comp hxy
  have hw := ((dx.add dy).const_mul (-π)).rexp
  have he := (((((((prefactor hm hx hy).mul hw).div (upper_leg hm hx hy) one_ne_zero).mul hd).div_const
    6).mul (heat_limit κ hm hx hy).rexp).div_const (constant κ))
  have hs : G 0 = 1 := by simp [G]
  have hc : constant κ ≠ 0 := by unfold constant; positivity
  simp only [add_zero,mul_zero,exp_zero,mul_one,div_one,hs,show (8*π)^3*2*π/6*exp (-16*κ*π^2) = constant κ from rfl,div_self hc] at he
  refine he.congr' ?_
  filter_upwards [hm.eventually (eventually_gt_atTop 0),
    (escaping hm hx).eventually (eventually_gt_atTop 0),
    (escaping hm hy).eventually (eventually_gt_atTop 0)] with j hj hu hv
  exact (shape hk hj (add_pos hu hv) (S j)).symm

#print axioms escaping
#print axioms upper_leg
#print axioms prefactor
#print axioms relative_tends
end SixBirdsBH.Replica.Gravitational.ThermalMark
