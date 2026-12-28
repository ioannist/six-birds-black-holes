import SixBirdsBH.Replica.Gravitational.TimedAdmissible

noncomputable section
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology
namespace SixBirdsBH.Replica.Gravitational.TimedDrops
set_option maxHeartbeats 1300000

namespace Run

variable (A : Run)

/-- Physical time, before the final linear change to the scaled clock.
The sequence is eventually constant on every admissible path. -/
def M (t : ℝ) (w : World) := limsup (fun n => A.upto n t w) atTop

theorem seen (t : ℝ) : Measurable[sight t] (A.M t) := by
  letI : MeasurableSpace World := sight t
  exact Measurable.limsup (f := fun n => A.upto n t) (fun n => A.upto_visible n t)

theorem constant {w : World} {n : ℕ} {t : ℝ} (ht : t ≤ time n w) :
    ∀ᶠ k in atTop, A.upto k t w = A.upto n t w := by
  filter_upwards [eventually_ge_atTop n] with k hk
  induction k, hk using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    have hh := empty k (ht.trans (time_mono w hk))
    rw [upto_succ,ih,piece,hh.1,hh.2]
    ring

theorem ends {w : World} {n : ℕ} {t : ℝ} (ht : t ≤ time n w) :
    A.M t w = A.upto n t w :=
  (tendsto_const_nhds.congr' ((A.constant ht).mono fun _ e => e.symm)).limsup_eq

theorem at_zero {t : ℝ} (ht : t ≤ 0) (w : World) : A.M t w = 0 := by
  rw [A.ends (ht.trans (time_nonneg 0 w))]
  simp [upto]

variable {A} {w : World}

theorem Live.full (h : A.Live w) (t : ℝ) :
    Tendsto (fun n => A.upto n t w) atTop (𝓝 (A.M t w)) := by
  obtain ⟨n,hn⟩ := (h.diverges.eventually (eventually_ge_atTop t)).exists
  rw [A.ends hn]
  exact tendsto_const_nhds.congr' ((A.constant hn).mono fun _ e => e.symm)

theorem Live.bounded (h : A.Live w) {t : ℝ} (ht : 0 ≤ t) : |A.M t w| ≤ 1+A.rate*t :=
  le_of_tendsto (h.full t).abs (Eventually.of_forall fun n => h.amount n ht)

variable (A)

theorem finite (t : ℝ) : Test A.law (A.M t) := by
  refine ⟨(A.seen t).mono (sight.le _) le_rfl,1+A.rate*(max t 0),?_⟩
  filter_upwards [A.live] with w hw
  rcases le_total 0 t with ht|ht
  · rw [max_eq_left ht]; exact hw.bounded ht
  · rw [A.at_zero ht,max_eq_right ht]; norm_num

theorem through (t : ℝ) (S : Set World) :
    Tendsto (fun n => ∫ w in S, A.upto n t w ∂A.law) atTop
      (𝓝 (∫ w in S, A.M t w ∂A.law)) := by
  apply tendsto_integral_of_dominated_convergence (fun _ => 1+A.rate*max t 0)
    (fun n => (A.upto_test n t).1.aestronglyMeasurable) (integrable_const _)
  · intro n
    filter_upwards [ae_restrict_of_ae A.live] with w hw
    rw [Real.norm_eq_abs]
    rcases le_total 0 t with ht|ht
    · rw [max_eq_left ht]; exact hw.amount n ht
    · rw [← A.ends (ht.trans (time_nonneg n w)),A.at_zero ht,max_eq_right ht]
      norm_num
  · filter_upwards [ae_restrict_of_ae A.live] with w hw
    exact hw.full t

theorem martingale : Martingale A.M sight A.law := by
  refine ⟨fun t => (A.seen t).stronglyMeasurable,fun s t hst => ?_⟩
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq (sight.le s) (A.finite t).integrable
    (fun _ _ _ => (A.finite s).integrable.integrableOn) ?_
    (A.seen s).stronglyMeasurable.aestronglyMeasurable
  intro S hs _
  exact tendsto_nhds_unique (A.through s S)
    ((A.through t S).congr (fun n => A.upto_fair n hst S hs))

theorem quadratic {t : ℝ} (ht : 0 ≤ t) :
    (∫ w, (A.M t w)^2 ∂A.law) ≤ A.scale*(V/A.U)*t := by
  have htend : Tendsto (fun n => ∫ w, (A.upto n t w)^2 ∂A.law) atTop
      (𝓝 (∫ w, (A.M t w)^2 ∂A.law)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => (1+A.rate*t)^2)
      (fun n => (A.upto_test n t).sq.1.aestronglyMeasurable) (integrable_const _)
    · intro n
      filter_upwards [A.live] with w hw
      rw [Real.norm_of_nonneg (sq_nonneg _),← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hw.amount n ht) 2
    · filter_upwards [A.live] with w hw
      exact (hw.full t).pow 2
  exact le_of_tendsto htend (Eventually.of_forall fun n => A.upto_price n ht)

end Run

#print axioms Run.seen
#print axioms Run.constant
#print axioms Run.ends
#print axioms Run.at_zero
#print axioms Run.Live.full
#print axioms Run.Live.bounded
#print axioms Run.finite
#print axioms Run.through
#print axioms Run.martingale
#print axioms Run.quadratic
end SixBirdsBH.Replica.Gravitational.TimedDrops
