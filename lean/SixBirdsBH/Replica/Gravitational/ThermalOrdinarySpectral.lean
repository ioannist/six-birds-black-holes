import SixBirdsBH.Replica.Gravitational.ThermalOrdinaryReturn

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.ThermalOrdinary
open SixBirdsBH.Access.ThermalCoolingHeralded SixBirdsQGGR SixBirdsBH.Replica.Scrambling Filter MeasureTheory Real
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology InnerProductSpace Kronecker ENNReal NNReal
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1300000
open scoped ComplexConjugate
open ThermalMark ThermalWindow
variable {x y u h s a b d φ κ β C R q : ℝ}
variable {μ t T δ ε : ℝ} {n : ℕ}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem energy_measure (hb : 0 < β) (hm : 0 < μ) (t : ℝ) :
    HasDerivAt (energy β μ) (t/(2*β*μ)) t ∧
    ∀ κ s, rate κ β μ s t * (t/(2*β*μ)) = ρ t * vertex κ μ s t := by
  constructor
  · convert ((hasDerivAt_id t).pow 2).div_const (4*β*μ) using 1
    norm_num;ring
  intro κ s;unfold rate ρ;field_simp

def spectral (κ β μ s r : ℝ) :=
  ∫ y in Set.Ioi (0:ℝ),
    (rate κ β μ s (√(4*β*μ*y)):ℂ) * phase ((energy β μ s-y)*r)

theorem signed (hb : 0 < β) (hm : 0 < μ) (κ s r : ℝ) :
    spectral κ β μ s r = ∫ ν, (conditional κ β μ s ν:ℂ)*phase (ν*r) := by
  let f (ν : ℝ) := (conditional κ β μ s ν:ℂ)*phase (ν*r)
  change spectral κ β μ s r = ∫ ν, f ν
  rw [←integral_sub_left_eq_self f volume (energy β μ s),spectral,
    ←integral_indicator measurableSet_Ioi]
  apply integral_congr_ae; filter_upwards with y
  by_cases hy : y ∈ Set.Ioi (0:ℝ)
  · rw [Set.indicator_of_mem hy]
    have he : hit β μ s (energy β μ s-y) = √(4*β*μ*y) := by
      unfold hit energy;congr 1;field_simp;ring
    unfold f conditional;rw [he]
  have hv : y ≤ 0 := not_lt.mp hy
  rw [Set.indicator_of_notMem hy]
  unfold f
  rw [gap_zero hb hm (by linarith : energy β μ s ≤ energy β μ s-y)]
  simp

theorem project (hk : 0 < κ) (hb : 0 < β) (hm : 1 ≤ μ) (hs : 0 ≤ s) :
    (∫ r in Set.Ioi (0:ℝ), ohm r * spectral κ β μ s r) = strength κ β μ s := by
  have hp := one_pos.trans_le hm
  let f (r ν : ℝ) := ohm r * ((conditional κ β μ s ν:ℂ)*phase (ν*r))
  have hi : Integrable (Function.uncurry f)
      ((volume.restrict (Set.Ioi 0)).prod volume) := by
    have hc := gap_cont κ β μ s
    have ho := ohm_cont
    have he : Continuous (Function.uncurry f) := by unfold Function.uncurry f phase;fun_prop
    apply Integrable.mono' ((ohm_int.norm.integrableOn (s := Set.Ioi 0)).mul_prod
      (gap_int hk hb hm hs).norm) he.aestronglyMeasurable
    exact Eventually.of_forall (fun u => by simp [Function.uncurry,f,phase_norm])
  simp_rw [signed hb hp,← integral_const_mul]
  rw [integral_integral_swap hi]
  unfold strength J
  apply integral_congr_ae;filter_upwards with ν
  rw [←integral_const_mul]
  apply integral_congr_ae;filter_upwards with r
  unfold f integrand;ring

theorem trial_density (κ β μ q t s : ℝ) :
    ‖Complex.exp (-((q:ℂ)^2 * t)*strength κ β μ s)‖^2 = law κ β μ q t s := by
  rw [law,Complex.norm_exp,sq,←exp_add]
  rw [show -((q:ℂ)^2*t) = ((-(q^2*t):ℝ):ℂ) by push_cast;rfl, Complex.re_ofReal_mul]
  congr 1;ring

#print axioms energy_measure
#print axioms spectral
#print axioms signed
#print axioms project
#print axioms trial_density
end SixBirdsBH.Replica.Gravitational.ThermalOrdinary
