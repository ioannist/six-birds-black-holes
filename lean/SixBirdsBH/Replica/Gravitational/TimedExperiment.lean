import SixBirdsBH.Replica.Gravitational.TimedIndependentGap
import SixBirdsBH.Replica.Gravitational.HawkingDriftRate

noncomputable section
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology
namespace SixBirdsBH.Replica.Gravitational.TimedDrops
set_option maxHeartbeats 1300000

/-- Only domain hypotheses of the positive-strip estimate. -/
structure Run where
  g : ℝ
  Φ : ℝ
  Ω : ℝ
  U : ℝ
  q : ℝ
  hg : 0 < g
  hΦ : 0 < Φ
  hΩ : 0 < Ω
  hU : 0 < U
  hq : 0 < q
  hmin : 1 ≤ U*q

namespace Run

variable (A : Run)

def rate := emissionTrialFrequency A.g A.U
def scale := A.g ^ 2 * A.U ^ 3
def V : ℝ := 5 * (31/1890) / 4
def μ := emissionTrialHistory A.g A.Φ A.Ω A.U A.hg A.hΩ
def ν := emissionTrialTimes A.rate (emission_trial_frequency_pos A.g A.U)
def law := emissionPathLaw A.g A.Φ A.Ω A.U A.hg A.hΩ
def drop (i : ℕ) := emissionStoppedDrop A.U A.q i
def mean (i : ℕ) := A.μ[A.drop i | emissionPrefix i]
def moment (i : ℕ) := A.μ[(A.drop i)^2 | emissionPrefix i]

instance prob : IsProbabilityMeasure A.law :=
  emission_path_law_probability A.g A.Φ A.Ω A.U A.hg A.hΩ
instance probμ : IsProbabilityMeasure A.μ :=
  emission_trial_history_probability A.g A.Φ A.Ω A.U A.hg A.hΩ
instance probν : IsProbabilityMeasure A.ν :=
  emission_trial_times_probability _

theorem rate_pos : 0 < A.rate := emission_trial_frequency_pos _ _
theorem scale_pos : 0 < A.scale := by
  have := A.hg
  have := A.hU
  unfold scale
  positivity

theorem pull {P : Stream → Prop} (h : ∀ᵐ p ∂A.μ, P p) :
    ∀ᵐ w ∂A.law, P w.1 := by
  have he : A.law.map Prod.fst = A.μ :=
    (emission_path_law_marginals A.g A.Φ A.Ω A.U A.hg A.hΩ).1
  rw [← he] at h
  exact ae_of_ae_map measurable_fst.aemeasurable h

theorem drop_known (i : ℕ) : Measurable[emissionPrefix (i+1)] (A.drop i) := by
  unfold drop emissionStoppedDrop
  have hx := (state_at (Nat.le_succ i)).div_const A.U
  exact Measurable.ite (measurableSet_le measurable_const hx)
    (((state_at (Nat.le_succ i)).sub (state_at le_rfl)).div_const A.U) measurable_const

theorem mean_known (i : ℕ) : Measurable[emissionPrefix i] (A.mean i) :=
  stronglyMeasurable_condExp.measurable
theorem moment_known (i : ℕ) : Measurable[emissionPrefix i] (A.moment i) :=
  stronglyMeasurable_condExp.measurable

theorem drops (i : ℕ) : ∀ᵐ p ∂A.μ, A.drop i p ∈ Icc 0 1 := by
  filter_upwards [emission_trial_history_decreases (Φ := A.Φ) A.hg A.hΩ A.hU.le] with p hp
  unfold drop emissionStoppedDrop
  split
  · exact ⟨div_nonneg (sub_nonneg.mpr (hp.2 i.le_succ)) A.hU.le,
      (div_le_one A.hU).2 ((sub_le_self _ (hp.1 _).1).trans (hp.1 i).2)⟩
  · simp

theorem unit_cond (i : ℕ) (D : Stream → ℝ) (hd : Measurable D)
    (hu : ∀ᵐ p ∂A.μ, D p ∈ Icc 0 1) :
    Integrable D A.μ ∧ ∀ᵐ p ∂A.μ, A.μ[D | emissionPrefix i] p ∈ Icc 0 1 := by
  have hd' : Integrable D A.μ := Integrable.of_bound hd.aestronglyMeasurable 1
    (hu.mono fun _ h => by rw [Real.norm_of_nonneg h.1]; exact h.2)
  have hlo := condExp_nonneg (m := emissionPrefix i) (f := D) (μ := A.μ)
    (hu.mono fun _ h => h.1)
  have hhi := condExp_mono (m := emissionPrefix i) hd' (integrable_const (1 : ℝ))
    (hu.mono fun _ h => h.2)
  rw [condExp_const (emissionPrefix.le i)] at hhi
  exact ⟨hd',hlo.and hhi⟩

theorem means (i : ℕ) :
    Integrable (A.drop i) A.μ ∧ ∀ᵐ p ∂A.μ, A.mean i p ∈ Icc 0 1 :=
  A.unit_cond i _ ((A.drop_known i).mono (emissionPrefix.le _) le_rfl) (A.drops i)

theorem moments (i : ℕ) :
    Integrable (A.drop i ^ 2) A.μ ∧ ∀ᵐ p ∂A.μ, A.moment i p ∈ Icc 0 1 :=
  A.unit_cond i _ (((A.drop_known i).mono (emissionPrefix.le _) le_rfl).pow_const 2)
    ((A.drops i).mono fun _ h => ⟨sq_nonneg _,pow_le_one₀ h.1 h.2⟩)

theorem second (i : ℕ) :
    ∀ᵐ w ∂A.law, A.rate * A.moment i w.1 ≤ A.scale * (V / A.U) := by
  apply A.pull (P := fun p => A.rate * A.moment i p ≤ A.scale * (V / A.U))
  filter_upwards [emission_stopped_second_moment_bound (Φ := A.Φ) A.hg A.hΩ A.hU
    A.hq A.hmin i] with p hp
  apply (mul_le_mul_of_nonneg_left hp A.rate_pos.le).trans_eq
  change A.rate * (A.scale / A.rate * _) = _
  have := A.rate_pos
  unfold V
  field_simp

theorem first (i : ℕ) :
    ∀ᵐ p ∂A.μ, A.rate * A.mean i p =
      if A.q ≤ p i / A.U then
        A.scale * rescaledDropMoment A.g A.Φ A.Ω A.U (p i / A.U) 1 else 0 := by
  have h := emission_stopped_conditional_moment (q := A.q) (Φ := A.Φ) A.hg A.hΩ A.hU i
    (r := 1) (by decide)
  simp only [pow_one] at h
  filter_upwards [h] with p hp
  change A.mean i p = _ at hp
  rw [hp]
  split
  · change A.rate * (A.scale / A.rate * _) = _
    have := A.rate_pos
    field_simp
  · simp

end Run

#print axioms Run.rate_pos
#print axioms Run.scale_pos
#print axioms Run.pull
#print axioms Run.drop_known
#print axioms Run.mean_known
#print axioms Run.moment_known
#print axioms Run.drops
#print axioms Run.unit_cond
#print axioms Run.means
#print axioms Run.moments
#print axioms Run.second
#print axioms Run.first
end SixBirdsBH.Replica.Gravitational.TimedDrops
