import SixBirdsBH.Replica.Gravitational.TimedPast
import SixBirdsBH.Replica.Gravitational.TimedGapIdentities

noncomputable section
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology
namespace SixBirdsBH.Replica.Gravitational.TimedDrops
set_option maxHeartbeats 1300000

theorem unrelated {l : ℝ} (hl : 0 < l) (i : ℕ) {G : Stream → ℝ × ℝ}
    (hG : Measurable[clocks i] G) :
    IndepFun G (fun g => g i) (emissionTrialTimes l hl) := by
  let J := Finset.range i
  have hd : Disjoint J {i} := by simp [J]
  have hi := (emission_trial_times_independent hl).indepFun_finset J {i} hd
    (fun j => measurable_pi_apply j)
  let k : ↑({i} : Finset ℕ) := ⟨i, by simp⟩
  have hh := hi.comp (measurable_id (α := (J → ℝ)))
    (measurable_pi_apply (X := fun _ => ℝ) k)
  exact indep_of_indep_of_le_left hh hG.comap_le

/-- An independent gap with a past-dependent remaining horizon and weight.
The maximum in the integrand makes the zero-mean law total on the target. -/
theorem resample {l : ℝ} (hl : 0 < l) (i : ℕ) (H R : Stream → ℝ)
    (hH : Measurable[clocks i] H) (hR : Measurable[clocks i] R)
    (F : ℝ → ℝ → ℝ) (hm : Measurable (Function.uncurry F))
    (hf : ∀ r, 0 ≤ r → ∫ z, F r z ∂expMeasure l = 0) :
    ∫ g, H g * F (max (R g) 0) (g i) ∂emissionTrialTimes l hl = 0 := by
  let ν := emissionTrialTimes l hl
  letI : IsProbabilityMeasure ν := emission_trial_times_probability hl
  let X (g : Stream) := (H g,R g)
  let Y (g : Stream) := g i
  let L (w : (ℝ × ℝ) × ℝ) := w.1.1 * F (max w.1.2 0) w.2
  have hx : Measurable X := (hH.prodMk hR).mono (clocks_le i) le_rfl
  have hy : Measurable Y := measurable_pi_apply _
  have hL : Measurable L :=
    measurable_fst.fst.mul (hm.comp ((measurable_fst.snd.max measurable_const).prodMk measurable_snd))
  have hind : IndepFun X Y ν := unrelated hl i (hH.prodMk hR)
  have he := (indepFun_iff_map_prod_eq_prod_map_map hx.aemeasurable hy.aemeasurable).1 hind
  change (∫ g, L (X g,Y g) ∂ν) = 0
  rw [← integral_map (hx.prodMk hy).aemeasurable hL.aestronglyMeasurable, he,
    show ν.map Y = expMeasure l from emission_trial_times_eval hl i]
  by_cases h : Integrable L ((ν.map X).prod (expMeasure l))
  · letI := isProbabilityMeasure_expMeasure hl
    rw [integral_prod _ h]
    simp only [L,integral_const_mul,hf _ (le_max_right _ _),mul_zero,integral_zero]
  · exact integral_undef h

theorem gap_zero (μ : Measure Stream) [IsProbabilityMeasure μ]
    {l : ℝ} (hl : 0 < l) (i : ℕ) (t : ℝ) {H : World → ℝ} (hH : Measurable[known i] H)
    (F : ℝ → ℝ → ℝ) (hm : Measurable (Function.uncurry F))
    (hf : ∀ r, 0 ≤ r → ∫ z, F r z ∂expMeasure l = 0) :
    ∫ w, H w * F (left i t w) (w.2 i) ∂μ.prod (emissionTrialTimes l hl) = 0 := by
  letI := emission_trial_times_probability hl
  by_cases h : Integrable (fun w : World => H w * F (left i t w) (w.2 i))
      (μ.prod (emissionTrialTimes l hl))
  · rw [integral_prod _ h]
    suffices he : ∀ p : Stream, (∫ g : Stream, H (p,g) * F (left i t (p,g)) (g i)
        ∂emissionTrialTimes l hl) = 0 by simp_rw [he,integral_zero]
    intro p
    exact resample hl i _ _ (hH.comp (putState i p))
      ((measurable_const.sub (time_meas i)).comp (putState i p)) F hm hf
  · exact integral_undef h

theorem mark_zero (μ ν : Measure Stream) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (i : ℕ) (H : World → ℝ) (D : Stream → ℝ) (hH : Measurable[marked i] H)
    (hD : Integrable D μ) (h : Integrable (fun w => H w * D w.1) (μ.prod ν))
    (hr : Integrable (fun w : World => H w * (μ[D | emissionPrefix i]) w.1) (μ.prod ν)) :
    ∫ w, H w * D w.1 ∂μ.prod ν = ∫ w, H w * (μ[D | emissionPrefix i]) w.1 ∂μ.prod ν := by
  have hm := emissionPrefix.le i
  have he (g : Stream) (hg : Integrable (fun p => H (p,g) * D p) μ) :
      μ[(fun p => H (p,g) * D p) | emissionPrefix i] =ᵐ[μ]
      fun p => H (p,g) * μ[D | emissionPrefix i] p :=
    condExp_mul_of_stronglyMeasurable_left
      (hH.comp (putGap i g)).stronglyMeasurable hg hD
  rw [integral_prod_symm _ h,integral_prod_symm _ hr]
  apply integral_congr_ae
  filter_upwards [h.prod_left_ae] with g hg
  rw [← integral_congr_ae (he g hg),integral_condExp hm]

#print axioms unrelated
#print axioms resample
#print axioms gap_zero
#print axioms mark_zero
end SixBirdsBH.Replica.Gravitational.TimedDrops
