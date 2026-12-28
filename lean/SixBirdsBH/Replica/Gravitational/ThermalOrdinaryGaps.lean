import SixBirdsBH.Replica.Gravitational.ThermalOrdinaryDispersion
import SixBirdsBH.Replica.Gravitational.ThermalOrdinaryEnvelope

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

def hit (β μ s ν : ℝ) := √(s^2-4*β*μ*ν)
def conditional (κ β μ s ν : ℝ) := rate κ β μ s (hit β μ s ν)
def energy (β μ s : ℝ) := s^2/(4*β*μ)
def strength (κ β μ s : ℝ) : ℂ := ∫ ν, conditional κ β μ s ν * J ν

variable {ν : ℝ}

theorem gap_cont (κ β μ s : ℝ) : Continuous (conditional κ β μ s) := by
  have hc : Continuous G := continuous_G
  unfold conditional rate vertex quartet heat hit
  fun_prop

theorem gap_nonneg (hk : 0 < κ) (hb : 0 < β) (hm : 0 < μ) (s ν : ℝ) :
    0 ≤ conditional κ β μ s ν := rate_nonneg hk hb hm (sqrt_nonneg _) _

theorem gap_zero (hb : 0 < β) (hm : 0 < μ) (hν : energy β μ s ≤ ν) :
    conditional κ β μ s ν = 0 := by
  have ha := (div_le_iff₀ (by positivity : 0 < 4*β*μ)).mp hν
  have hv : hit β μ s ν = 0 := sqrt_eq_zero_of_nonpos (by linarith)
  simp [conditional,hv,rate]

theorem gap_int (hk : 0 < κ) (hb : 0 < β) (hm : 1 ≤ μ) (hs : 0 ≤ s) :
    Integrable (conditional κ β μ s) := by
  have hp := one_pos.trans_le hm
  let d := κ*β/(1+μ)
  have hd : 0 < d := by unfold d;positivity
  have he := IntegrableOn.integrable_indicator ((integrableOn_exp_mul_Iic hd (energy β μ s)).const_mul
    (envelope κ β * μ)) measurableSet_Iic
  apply Integrable.mono' he (gap_cont κ β μ s).aestronglyMeasurable
  refine Eventually.of_forall fun ν => ?_
  rw [Real.norm_eq_abs,abs_of_nonneg (gap_nonneg hk hb hp _ _)]
  by_cases hv : ν ∈ Set.Iic (energy β μ s)
  · rw [Set.indicator_of_mem hv]
    have hv' := (le_div_iff₀ (by positivity : 0 < 4*β*μ)).mp hv
    have hc : (hit β μ s ν)^2 = s^2-4*β*μ*ν := sq_sqrt (by linarith)
    refine (rate_bound hk hb hm hs (sqrt_nonneg _)).trans ?_
    have := envelope_pos hk hb
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by positivity)
    unfold hit at hc
    rw [heat,hc]
    unfold d
    field_simp
    nlinarith [mul_nonneg hk.le (sq_nonneg s)]
  rw [Set.indicator_of_notMem hv,gap_zero hb hp (not_le.mp hv).le]

theorem strength_int (hk : 0 < κ) (hb : 0 < β) (hm : 1 ≤ μ) (hs : 0 ≤ s) :
    Integrable (fun ν => (conditional κ β μ s ν:ℂ)*J ν) := by
  have hc := gap_cont κ β μ s
  have hj := J_cont
  refine ((gap_int hk hb hm hs).norm.mul_const π).mono' (by fun_prop) ?_
  exact Eventually.of_forall fun ν => by rw [norm_mul,Complex.norm_real];gcongr;exact J_bound _

theorem real_strength (hk : 0 < κ) (hb : 0 < β) (hm : 1 ≤ μ) (hs : 0 ≤ s) :
    (strength κ β μ s).re = π * ∫ ν in Set.Ioi (0:ℝ), weight ν * conditional κ β μ s ν := by
  have hr := integral_re (strength_int hk hb hm hs)
  rw [strength,← RCLike.re_to_complex,←hr,← integral_indicator measurableSet_Ioi,
    ←integral_const_mul]
  apply integral_congr_ae;filter_upwards with ν
  rw [RCLike.re_to_complex,Complex.re_ofReal_mul,J_real]
  by_cases hv : ν ∈ Set.Ioi (0:ℝ)
  · rw [Set.indicator_of_mem hv,density,max_eq_left (le_of_lt hv),weight];ring
  rw [Set.indicator_of_notMem hv,density,max_eq_right (not_lt.mp hv)];ring

#print axioms hit
#print axioms conditional
#print axioms energy
#print axioms strength
#print axioms gap_cont
#print axioms gap_nonneg
#print axioms gap_zero
#print axioms gap_int
#print axioms strength_int
#print axioms real_strength
end SixBirdsBH.Replica.Gravitational.ThermalOrdinary
