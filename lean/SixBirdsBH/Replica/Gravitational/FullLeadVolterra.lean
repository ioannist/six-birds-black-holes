import SixBirdsBH.Replica.Gravitational.FullLeadSpectralRate

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.FullLead
open SixBirdsQGGR SixBirdsBH.Replica.Scrambling Filter Set
open scoped Matrix Matrix.Norms.L2Operator Topology InnerProductSpace
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1300000
variable {Λ I R E G : Type} [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    {l : Filter Λ}

open MeasureTheory FourierTransform SchwartzMap
open scoped SchwartzMap Real ComplexConjugate ContDiff

def survival (A : ℂ) (t : ℝ) : ℂ := Complex.exp (-A * ↑t)

theorem survival_norm (A : ℂ) (t : ℝ) :
    ‖survival A t‖ = Real.exp (-A.re * t) := by
  simp [survival, Complex.norm_exp, Complex.mul_re]

theorem survival_le {A : ℂ} (h : 0 ≤ A.re) {t : ℝ} (ht : 0 ≤ t) :
    ‖survival A t‖ ≤ 1 := by
  rw [survival_norm,Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h) ht

theorem survival_cont (A : ℂ) : Continuous (survival A) := by
  unfold survival
  fun_prop

def tilted (A : ℂ) (T : ℝ) (m : ℝ → ℂ) (t : ℝ) := survival A (T-t) * m t

theorem tilted_deriv (A : ℂ) (T : ℝ) {m : ℝ → ℂ} {t : ℝ} (h : DifferentiableAt ℝ m t) :
    HasDerivAt (tilted A T m) (survival A (T-t) * (deriv m t + A*m t)) t := by
  have hd := (((hasDerivAt_id' t).const_sub T).ofReal_comp.const_mul (-A)).cexp
  convert hd.mul h.hasDerivAt using 1
  simp only [survival,Complex.ofReal_neg,Complex.ofReal_one]
  ring

/-- The lower endpoint may be the insertion time. No estimate
on the initial layer or first moment of the bath correlation. -/
theorem integrated {A : ℂ} {s T K : ℝ} (hA : 0 ≤ A.re) (hs : s ≤ T)
    (m : ℝ → ℝ → ℂ)
    (hc : ∀ r > 0, ContinuousOn (m r) (Icc s T))
    (hd : ∀ r > 0, ∀ t ∈ Ioo s T, DifferentiableAt ℝ (m r) t)
    (hb : ∀ r > 0, ∀ t ∈ Ioo s T, ‖deriv (m r) t + A*m r t‖ ≤ K)
    (hg : ∀ t ∈ Ioo s T, Tendsto (fun r => deriv (m r) t + A*m r t)
      (𝓝[>] (0:ℝ)) (𝓝 0)) :
    Tendsto (fun r => m r T - survival A (T-s)*m r s) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  let f (r : ℝ) := tilted A T (m r)
  have hc' (r : ℝ) (hr : 0 < r) : ContinuousOn (f r) (Icc s T) :=
    ((survival_cont A).comp (continuous_const.sub continuous_id)).continuousOn.mul (hc r hr)
  have hK : IntegrableOn (fun _ => K) (Ioo s T) :=
    integrableOn_const measure_Ioo_lt_top.ne
  have hm (r : ℝ) : AEStronglyMeasurable (deriv (f r)) (volume.restrict (Ioo s T)) :=
    (measurable_deriv _).aestronglyMeasurable
  have he (r : ℝ) (hr : 0 < r) :
      ∀ᵐ t ∂volume.restrict (Ioo s T), ‖deriv (f r) t‖ ≤ K := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [show deriv (f r) t = _ from (tilted_deriv A T (hd r hr t ht)).deriv,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      (survival_le hA (sub_nonneg.mpr ht.2.le))).trans (hb r hr t ht)
  have hp : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r := self_mem_nhdsWithin
  have hl : Tendsto (fun r => ∫ t in Ioo s T, deriv (f r) t)
      (𝓝[>] (0:ℝ)) (𝓝 (∫ _ in Ioo s T, (0:ℂ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => K)
      (Eventually.of_forall hm) (hp.mono he) hK ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hh := (hg t ht).const_mul (survival A (T-t))
    rw [mul_zero] at hh
    exact hh.congr' (hp.mono fun r hr => (tilted_deriv A T (hd r hr t ht)).deriv.symm)
  rw [integral_zero] at hl
  refine hl.congr' (hp.mono fun r hr => ?_)
  have hi : IntervalIntegrable (deriv (f r)) volume s T :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hs).mpr
      (Integrable.mono' hK (hm r) (he r hr))
  rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le hs,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs (hc' r hr) _ hi]
  · simp [f,tilted,survival]
  · exact fun t ht => (tilted_deriv A T (hd r hr t ht)).differentiableAt.hasDerivAt

#print axioms survival_norm
#print axioms survival_le
#print axioms survival_cont
#print axioms tilted_deriv
#print axioms integrated
end SixBirdsBH.Replica.Gravitational.FullLead
