import SixBirdsBH.Replica.Gravitational.WallRampGrid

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

variable {r M L : ℝ} {ψ : ℝ → ℝ}

theorem shifted_interval (hr : 0 ≤ r) (hc : Continuous ψ)
    (hp : ∀ x, ψ x ∈ Icc 0 L) (a : ℝ) :
    (∫ x in -a..a, ψ (x+r) - ψ (x-r)) ≤ 2*r*L := by
  have hh := hc.intervalIntegrable (μ := volume)
  have he := intervalIntegral.integral_add_adjacent_intervals
    (hh (-a-r) (-a+r)) (hh _ (a+r))
  have hf := intervalIntegral.integral_add_adjacent_intervals
    (hh (-a-r) (a-r)) (hh _ (a+r))
  have hi := intervalIntegral.integral_nonneg (μ := volume) (by linarith : -a-r ≤ -a+r)
    (fun x _ => (hp x).1)
  have hj := intervalIntegral.integral_mono_on (by linarith : a-r ≤ a+r)
    (hh _ _) (intervalIntegrable_const (c := L)) (fun x _ => (hp x).2)
  rw [intervalIntegral.integral_const,smul_eq_mul] at hj
  rw [intervalIntegral.integral_sub (f := fun x => ψ (x+r)) (g := fun x => ψ (x-r)) ((hc.comp (continuous_id.add continuous_const)).intervalIntegrable _ _)
    ((hc.comp (continuous_id.sub continuous_const)).intervalIntegrable _ _),
    intervalIntegral.integral_comp_add_right,intervalIntegral.integral_comp_sub_right]
  linarith

def ceiling (lam M : ℝ) := 0 ≤ M ∧ ∀ x, |x| ≤ bohrRawRadius lam → bohrRawQDensity lam x ≤ M

include hl

theorem bounded_density : ∃ M, ceiling lam M := by
  obtain ⟨M,hm⟩ := (isCompact_Icc (a := -bohrRawRadius lam)
    (b := bohrRawRadius lam)).exists_bound_of_continuousOn (density_cont hl).continuousOn
  exact ⟨max M 0,le_max_right _ _,fun x hx =>
    (le_abs_self _).trans ((hm x (abs_le.mp hx)).trans (le_max_left _ _))⟩

theorem q_interval (f : ℝ → ℝ) :
    (∫ x, f x ∂prob hl) = ∫ x in -bohrRawRadius lam..bohrRawRadius lam,
      f x * bohrRawQDensity lam x := by
  rw [prob,density_expectation,intervalIntegral.integral_of_le (by linarith [radius_pos hl]
    : -bohrRawRadius lam ≤ bohrRawRadius lam),Measure.restrict_congr_set Ioc_ae_eq_Icc]
  symm
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
  rw [(bohr_raw_q_density_support hl).2 (le_of_not_ge (fun h => hx (abs_le.mp h))),mul_zero]

#print axioms shifted_interval
#print axioms ceiling
#print axioms bounded_density
#print axioms q_interval
end SixBirdsBH.Replica.Gravitational.WallInverse
