import SixBirdsBH.Replica.Gravitational.TimedBracketDensity

noncomputable section
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology
namespace SixBirdsBH.Replica.Gravitational.TimedDrops
set_option maxHeartbeats 1300000

namespace Run

variable (A : Run)

def corrected (t : ℝ) (w : World) := (A.M t w)^2-A.Q t w

theorem corrected_seen (t : ℝ) : Measurable[sight t] (A.corrected t) :=
  ((A.seen t).pow_const 2).sub (A.Q_seen t)

theorem corrected_test (t : ℝ) : Test A.law (A.corrected t) := by
  apply (A.finite t).sq.sub
  refine ⟨(A.Q_seen t).mono (sight.le _) le_rfl,A.scale*(V/A.U)*max t 0,?_⟩
  filter_upwards [A.live,A.rated] with w hw hr
  obtain ⟨n,hn⟩ := (hw.diverges.eventually (eventually_ge_atTop t)).exists
  rw [A.Q_fixed hn,abs_of_nonneg (hr.price n t).1]
  exact (hr.price n t).2

theorem squared_through (t : ℝ) (S : Set World) :
    Tendsto (fun n => ∫ w in S, (A.upto n t w)^2 - A.cum n t w ∂A.law) atTop
      (𝓝 (∫ w in S, A.corrected t w ∂A.law)) := by
  refine tendsto_integral_of_dominated_convergence
    (fun _ => (1+A.rate*max t 0)^2 + A.scale*(V/A.U)*max t 0)
    (fun n => (((A.upto_test n t).sq.1).sub
      ((A.cum_visible n t).mono (sight.le _) le_rfl)).aestronglyMeasurable)
    (integrable_const _) ?_ ?_
  · intro n
    filter_upwards [ae_restrict_of_ae A.live,ae_restrict_of_ae A.rated] with w hw hr
    rw [Real.norm_eq_abs]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_of_nonneg (sq_nonneg _),← sq_abs]
      apply pow_le_pow_left₀ (abs_nonneg _)
      rcases le_total 0 t with ht|ht
      · rw [max_eq_left ht]; exact hw.amount n ht
      · rw [← A.ends (ht.trans (time_nonneg n w)),A.at_zero ht,max_eq_right ht]
        norm_num
    · rw [abs_of_nonneg (hr.price n t).1]; exact (hr.price n t).2
  · filter_upwards [ae_restrict_of_ae A.live] with w hw
    apply tendsto_const_nhds.congr'
    filter_upwards [hw.diverges.eventually (eventually_ge_atTop t)] with n hn
    rw [corrected,A.ends hn,A.Q_fixed hn]

theorem corrected_fair : Martingale A.corrected sight A.law := by
  refine ⟨fun t => (A.corrected_seen t).stronglyMeasurable,fun s t hst => ?_⟩
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq (sight.le s) (A.corrected_test t).integrable
    (fun _ _ _ => (A.corrected_test s).integrable.integrableOn) ?_
    (A.corrected_seen s).stronglyMeasurable.aestronglyMeasurable
  intro S hs _
  exact tendsto_nhds_unique (A.squared_through s S)
    ((A.squared_through t S).congr (fun n => A.change_through n hst S hs))

theorem bracket :
    Martingale (fun s w => (A.adjusted s w)^2-A.Q (s/A.scale) w) A.scaled A.law :=
  ⟨fun s => A.corrected_fair.1 (s/A.scale), fun _ _ h =>
    A.corrected_fair.2 _ _ (div_le_div_of_nonneg_right h A.scale_pos.le)⟩

end Run

#print axioms Run.corrected_seen
#print axioms Run.corrected_test
#print axioms Run.squared_through
#print axioms Run.corrected_fair
#print axioms Run.bracket
end SixBirdsBH.Replica.Gravitational.TimedDrops
