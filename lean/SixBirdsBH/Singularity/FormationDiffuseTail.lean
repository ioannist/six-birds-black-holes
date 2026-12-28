import SixBirdsBH.Singularity.FormationDiffuseBounds

noncomputable section
namespace SixBirdsBH.Singularity.Formation
open scoped NNReal Topology
open Filter Set
set_option maxHeartbeats 1300000

namespace Plant
namespace Source
open MeasureTheory
namespace Profile
variable (s : Profile)

theorem powers {x : ℝ} (hx : 4 ≤ x) :
    x^2*s.shape x = x^(-s.k-1) ∧ x*s.shape x = x^(-(s.k+1)-1) := by
  have hp : 0 < x := by linarith
  rw [shape,θ_late hx,add_zero,← Real.rpow_natCast_mul hp.le]
  constructor
  · rw [← Real.rpow_natCast x 2,← Real.rpow_add hp]
    congr 1
    unfold α
    push_cast
    ring
  · conv_lhs => lhs; rw [← Real.rpow_one x]
    rw [← Real.rpow_add hp]
    congr 1
    unfold α
    push_cast
    ring

theorem limit_formula {f g : ℝ → ℝ} {a : ℝ} (ha : 0 < a) (hc : Continuous g)
    (hf : ∀ x, HasDerivAt f (g x) x) (hpow : ∀ x ≥ 4, g x = x^(-a-1)) :
    Tendsto f atTop (𝓝 (f 16+(16:ℝ)^(-a)/a)) := by
  have ht := (tendsto_rpow_neg_atTop ha).div_const a
  have hu : Tendsto (fun _ : ℝ => f 16+(16:ℝ)^(-a)/a) atTop (𝓝 _) := tendsto_const_nhds
  have he := hu.sub ht
  rw [zero_div,sub_zero] at he
  refine he.congr' ?_
  filter_upwards [eventually_ge_atTop (16:ℝ)] with x hx
  have h₁ := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a:=16) (b:=x) (f:=f) (f':=g) (fun z _ => hf z) (hc.intervalIntegrable _ _)
  have h₂ := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a:=16) (b:=x) (f:=fun z => -(z^(-a)/a)) (f':=g) (by
      rw [uIcc_of_le hx]
      intro z hz
      have hp : 0 < z := by linarith [hz.1]
      rw [hpow z (by linarith [hz.1])]
      refine ((Real.hasDerivAt_rpow_const (p:=-a) (Or.inl hp.ne')).div_const a).neg.congr_deriv ?_
      field_simp) (hc.intervalIntegrable _ _)
  linarith

theorem total_mass : Tendsto s.mass atTop (𝓝 s.amount) :=
  limit_formula s.slow.1 ((continuous_id'.pow 2).mul s.shape_cont) s.dm
    (fun _ hx => (s.powers hx).1)

theorem total_debit : Tendsto s.loss atTop (𝓝 s.debit) := by
  unfold debit tailLoss
  rw [show -s.k-1 = -(s.k+1) by ring]
  exact limit_formula (by linarith [s.slow.1]) (continuous_id'.mul s.shape_cont) s.dl
    (fun _ hx => (s.powers hx).2)

end Profile

end Source
end Plant

#print axioms Plant.Source.Profile.powers
#print axioms Plant.Source.Profile.limit_formula
#print axioms Plant.Source.Profile.total_mass
#print axioms Plant.Source.Profile.total_debit
end SixBirdsBH.Singularity.Formation
