import SixBirdsBH.Replica.Gravitational.ThermalOrdinaryGaps
import SixBirdsBH.Replica.Gravitational.ThermalOrdinaryFactor

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.ThermalOrdinary
open SixBirdsBH.Access.ThermalCoolingHeralded SixBirdsQGGR SixBirdsBH.Replica.Scrambling Filter MeasureTheory Real
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology InnerProductSpace Kronecker ENNReal NNReal
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1300000
open scoped ComplexConjugate
open ThermalMark ThermalWindow
variable {x y u h s a b d φ κ β C R q : ℝ}
variable {μ t T δ ε : ℝ} {D n : ℕ}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

variable {ι : Type*} {l : Filter ι} {m S : ι → ℝ} {ν : ℝ}

def profile (κ β ν : ℝ) :=
  (2*π^2*β*κ^4/3)*exp (-16*κ*π^2) * (exp (-(β*ν/2)) * G (β*ν/(2*π)))

theorem profile_pos (hk : 0 < κ) (hb : 0 < β) (ν : ℝ) :
    0 < profile κ β ν := by
  have := G_pos (β*ν/(2*π));unfold profile;positivity

theorem shift (hm : Tendsto m l atTop)
    (hs : Tendsto (fun j => S j/m j) l (𝓝 (4*π))) (β ν : ℝ) :
    Tendsto (fun j => hit β (m j) (S j) ν/m j) l (𝓝 (4*π)) ∧
    Tendsto (fun j => S j - hit β (m j) (S j) ν) l (𝓝 (β*ν/(2*π))) := by
  let Y j := hit β (m j) (S j) ν
  have hd := (hs.pow 2).sub ((tendsto_const_nhds (x := 4*β*ν)).div_atTop hm)
  rw [sub_zero] at hd
  have ha : Tendsto (fun j => Y j/m j) l (𝓝 (4*π)) := by
    have hu := hd.sqrt
    rw [sqrt_sq (by positivity)] at hu
    refine hu.congr' ?_
    filter_upwards [hm.eventually (eventually_gt_atTop 0)] with j hj
    dsimp [Y,hit]
    rw [show (S j/m j)^2-4*β*ν/m j = (S j^2-4*β*m j*ν)/(m j)^2 by field_simp,
      Real.sqrt_div' _ (sq_nonneg _),Real.sqrt_sq hj.le]
  refine ⟨ha,?_⟩
  have hh := (tendsto_const_nhds (x := 4*β*ν)).div (hs.add ha) (by positivity)
  rw [show 4*β*ν/(4*π+4*π) = β*ν/(2*π) by field_simp;ring] at hh
  refine hh.congr' ?_
  filter_upwards [hm.eventually (eventually_gt_atTop 0),(escaping hm hs).eventually
    (eventually_gt_atTop 0),(escaping hm ha).eventually (eventually_gt_atTop 0)] with j hj hj' hy
  have hy' : Y j ^2 = S j^2-4*β*m j*ν :=
    sq_sqrt (Real.sqrt_pos.mp hy).le
  change 4*β*ν/(S j/m j+Y j/m j) = S j-Y j
  rw [←add_div]
  field_simp
  nlinarith

theorem gap_limit (hk : 0 < κ) (hb : 0 < β) (hm : Tendsto m l atTop)
    (hs : Tendsto (fun j => S j/m j) l (𝓝 (4*π))) (ν : ℝ) :
    Tendsto (fun j => m j^4 * conditional κ β (m j) (S j) ν) l (𝓝 (profile κ β ν)) := by
  let Y j := hit β (m j) (S j) ν
  obtain ⟨hy,hd⟩ := shift hm hs β ν
  have ht := (escaping hm hy).const_mul_atTop (show (0:ℝ) < 4*π by positivity)
  have he := (tendsto_const_nhds (x := (1:ℝ))).sub
    (tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ht))
  have hr : Tendsto (fun j => ratio (S j) (Y j)) l (𝓝 1) := by
    simpa only [sub_zero,div_one] using he.div (upper_leg hm hs hy) one_ne_zero
  have hd' := (hd.const_mul (-π)).rexp.mul (continuous_G.continuousAt.tendsto.comp hd)
  have hp := (((prefactor hm hs hy).const_mul (β/π^2)).div_const 6).mul hr
  have hw := ((hp.mul hd').mul (heat_limit κ hm hs hy).rexp).div
    (((coeff_limit κ).comp hm).pow 2) (by positivity)
  convert hw.congr' _ using 2
  · unfold profile
    rw [show -π*(β*ν/(2*π))= -(β*ν/2) by field_simp]
    field_simp;ring
  filter_upwards [hm.eventually (eventually_gt_atTop 0),
    (escaping hm hs).eventually (eventually_gt_atTop 0),
    (escaping hm hy).eventually (eventually_gt_atTop 0)] with j hj hx hy'
  exact (factor hk hj (add_pos hx hy') β).symm

#print axioms profile
#print axioms profile_pos
#print axioms shift
#print axioms gap_limit
end SixBirdsBH.Replica.Gravitational.ThermalOrdinary
