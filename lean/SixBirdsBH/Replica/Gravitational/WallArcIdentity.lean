import SixBirdsBH.Replica.Gravitational.WallArcLift

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.WallInverse
open Filter MeasureTheory MeasureTheory.Measure Set Real
open scoped ENNReal Topology Interval
set_option maxHeartbeats 650000

open BohrThermalEmissionContinuumReturn BohrBeyEquilibrium
variable {lam : ℝ} {f g : ℝ → ℝ}

open BohrSpectralQuantiles
variable {D : ℕ} {a b C K : ℝ} (hl : 0 < lam) (hd : 0 < D)

variable {X : Fin D → ℝ}

variable {V v : ℝ → ℝ}

open BohrBeyRigidity

variable (bey : BeyTheorem24)

variable (hf : ContDiff ℝ 4 f)

theorem match_deriv (ha : 0 < a) (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (he : EqOn f g (band a)) : EqOn (deriv f) (deriv g) (band a) :=
  interior_dense ha (hf.continuous_deriv le_rfl) (hg.continuous_deriv le_rfl)
    ((he.mono Ioo_subset_Icc_self).deriv isOpen_Ioo)

theorem match_A (ha : 0 < a) (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (he : EqOn f g (band a)) : EqOn (A a f) (A a g) (band a) := by
  intro x hx
  refine integral_congr_ae ?_
  filter_upwards [arc_ae a] with y hy
  rw [abs_of_pos ha] at hy
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
    (measurableSet_Ioc (a := 0) (b := 1))] with t ht
  exact match_deriv ha hf hg he (abs_le.mp (line_mem (abs_le.mpr hx) hy ht))

def edgeMean (lam : ℝ) (f : ℝ → ℝ) := ∫ x, f x ∂arc (bohrRawRadius lam)
def defect (hl : 0 < lam) (f : ℝ → ℝ) (x : ℝ) :=
  xi hl (potential lam) (lift lam f) x - (f x - edgeMean lam f)

include hl hf bey in
theorem solves : EqOn (defect hl f) (fun _ => 0) (band (bohrRawRadius lam)) := by
  let v := lift lam f
  have hv := (lifted hl hf).regular
  have hf' : ContDiff ℝ 2 f := hf.of_le (by norm_num)
  have he := match_A (radius_pos hl) (hv.mul (coeff_one hl))
    (weighted hf' (bohrRawRadius lam)) (fun _ hx => lift_band hl (abs_le.mpr hx))
  intro x hx
  have hg := he hx
  rw [inverse hf'] at hg
  have hp := q_product hl hv x
  have hz : deriv (potential lam) x + arcs lam (coeff lam) x = 0 := vanishes hl bey hx
  change arcs lam (fun z => lift lam f z * coeff lam z) x = edgeMean lam f - f x at hg
  change deriv (potential lam) x * lift lam f x - 2*marginal hl (lift lam f) x -
    (f x - edgeMean lam f) = 0
  rw [hp] at hg
  linear_combination lift lam f x * hz - hg

#print axioms match_deriv
#print axioms match_A
#print axioms edgeMean
#print axioms defect
#print axioms solves
end SixBirdsBH.Replica.Gravitational.WallInverse
