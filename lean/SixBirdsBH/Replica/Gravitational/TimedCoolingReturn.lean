import SixBirdsBH.Replica.Gravitational.TimedBracket

noncomputable section
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology
namespace SixBirdsBH.Replica.Gravitational.TimedDrops
set_option maxHeartbeats 1300000

open Run

/-- Precisely the paper's stop, with its one lower bound on starting height. -/
def experiment {g Φ Ω U T : ℝ} (hg : 0 < g) (hΦ : 0 < Φ) (hΩ : 0 < Ω)
    (ht : 0 ≤ T) (hu : 4/coolingHeight a T ≤ U) : Run where
  g := g
  Φ := Φ
  Ω := Ω
  U := U
  q := coolingHeight a T/4
  hg := hg
  hΦ := hΦ
  hΩ := hΩ
  hU := (div_pos (by norm_num) (cooling_height_bounds a_pos ht).1).trans_le hu
  hq := div_pos (cooling_height_bounds a_pos ht).1 (by norm_num)
  hmin := by linarith [(div_le_iff₀ (cooling_height_bounds a_pos ht).1).1 hu]

theorem initial {T U : ℝ} (ht : 0 ≤ T) (hu : 4/coolingHeight a T ≤ U) :
    1 ≤ U := by
  refine le_trans ?_ hu
  rw [le_div_iff₀ (cooling_height_bounds a_pos ht).1]
  linarith [(cooling_height_bounds a_pos ht).2]

theorem coefficient : a =
    2*(riemannZeta 3).re/(3*Real.pi^3) + 2*(riemannZeta 5).re/Real.pi^5 := by
  simpa only [a,limitingEmissionMoment,pow_one] using bose_drop_first_moment

/-- The clamped height and deterministic curve use the same time. The
variation is the predictable bracket, not the atomic sum of realized squares. -/
theorem continuous_clock {g Φ Ω U T : ℝ} (hg : 0 < g) (hΦ : 0 < Φ) (hΩ : 0 < Ω)
    (ht : 0 ≤ T) (hu : 4/coolingHeight a T ≤ U) :
    let A := experiment hg hΦ hΩ ht hu
    Martingale A.adjusted A.scaled A.law ∧
    (∀ s, Integrable (fun w => (A.adjusted s w)^2) A.law) ∧
    Martingale (fun s w => (A.adjusted s w)^2-A.Q (s/A.scale) w) A.scaled A.law ∧
    (∀ᵐ w ∂A.law, A.Q 0 w = 0 ∧
      (∀ s t, 0 ≤ s → s ≤ t → A.Q (t/A.scale) w-A.Q (s/A.scale) w ∈ Icc 0 (V/U*(t-s))) ∧
      (∀ s, 0 ≤ s → A.adjusted s w =
        emissionHeightAt g U w (A.clamp s w)-1+A.driftSum s w) ∧
      (∀ s, w ∈ A.exitBy s ↔ ∃ z ∈ Icc 0 s, emissionHeightAt g U w z < coolingHeight a T/4) ∧
      (∀ s, A.halted s w = emissionHeightAt g U w (A.clamp s w)-coolingHeight a (A.clamp s w))) ∧
    (∫ w, (worst A.adjusted T w)^2 ∂A.law) ≤ 4*V*T/U := by
  let A := experiment hg hΦ hΩ ht hu
  refine ⟨A.adjusted_fair,A.adjusted_square,A.bracket,?_,A.adjusted_price ht⟩
  filter_upwards [A.live,A.rated] with w hw hr
  exact ⟨A.Q_zero w, fun _ _ hs hst => hw.density hr hs hst,fun _ hs => hw.compensated hs,
    hw.exact_event,hw.stopped⟩

/-- All three printed prices on the original law, with no additional drift,
path, stopping or martingale assumptions. -/
theorem cooling_prices {g Φ Ω U T : ℝ} (hg : 0 < g) (hΦ : 0 < Φ) (hΩ : 0 < Ω)
    (ht : 0 ≤ T) (hu : 4/coolingHeight a T ≤ U) :
    let A := experiment hg hΦ hΩ ht hu
    let Cstop := Real.exp (8*a*T)*(8*V*T+2*(HawkingRate.C₁ Φ Ω)^2*T^2)
    let CT := Cstop*(1+16/(9*(coolingHeight a T)^2))
    Integrable (fun w => (worst A.halted T w)^2) A.law ∧
    Integrable (fun w => (worst A.deviation T w)^2) A.law ∧
    (∫ w, (worst A.halted T w)^2 ∂A.law) ≤ Cstop/U ∧
    A.law.real (A.exitBy T) ≤ 16*Cstop/(9*(coolingHeight a T)^2*U) ∧
    (∫ w, (worst (fun s w => emissionHeightAt g U w s - coolingHeight a s) T w)^2
      ∂emissionPathLaw g Φ Ω U hg hΩ) ≤ CT/U := by
  let A := experiment hg hΦ hΩ ht hu
  have hp := initial ht hu
  exact ⟨(A.finite_prices ht).2,(A.finite_prices ht).1,A.stopped_mean ht hp,
    A.exit_probability ht hp rfl,A.original_mean ht hp rfl⟩

#print axioms initial
#print axioms coefficient
#print axioms continuous_clock
#print axioms cooling_prices
end SixBirdsBH.Replica.Gravitational.TimedDrops
