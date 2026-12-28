import SixBirdsBH.Replica.Gravitational.WallArcEnvelopes

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.WallInverse
open Filter MeasureTheory MeasureTheory.Measure Set Real
open scoped ENNReal Topology Interval
set_option maxHeartbeats 650000

variable {v V : ℝ → ℝ} {D : ℕ} {l r t : ℝ}

theorem integral_derivative {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ] {K : Set X}
    (hk : IsCompact K) (hm : ∀ᵐ x ∂μ, x ∈ K) {F G : ℝ → X → ℝ}
    (hf : ∀ t, Continuous (F t)) (hi : Integrable (F 0) μ)
    (hc : Continuous (Function.uncurry G))
    (hd : ∀ x t, HasDerivAt (fun s => F s x) (G t x) t) :
    HasDerivAt (fun t => ∫ x, F t x ∂μ) (∫ x, G 0 x ∂μ) 0 := by
  obtain ⟨B,hb⟩ := ((isCompact_closedBall (0:ℝ) 1).prod hk).exists_bound_of_continuousOn
    hc.continuousOn
  have hg : Continuous (G 0) := hc.comp (continuous_const.prodMk continuous_id)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := G) (μ := μ) (bound := fun _ => B)
    (Metric.closedBall_mem_nhds 0 zero_lt_one)
    (Eventually.of_forall fun t => (hf t).aestronglyMeasurable)
    hi hg.aestronglyMeasurable (hm.mono fun x hx t ht => hb (t,x) ⟨ht,hx⟩)
    (integrable_const B) (ae_of_all _ fun x t _ => hd x t)).2

theorem differentiate (D : ℕ) (l r : ℝ) (hv : ContDiff ℝ 1 v) (hV : ContDiff ℝ 1 V) :
    HasDerivAt (fun t => ∫ x in bohrOrderedSpectrum D l r, shifted V v t x)
      (∫ x in bohrOrderedSpectrum D l r, changeWeight V v 0 x) 0 := by
  let μ : Measure (Fin D → ℝ) := volume.restrict (bohrOrderedSpectrum D l r)
  haveI : IsFiniteMeasure μ := finite_box D l r
  have hm : ∀ᵐ x ∂μ, x ∈ box D l r :=
    (ae_restrict_mem (bohrOrderedSpectrum_measurable D l r)).mono fun _ hx => hx.2
  exact integral_derivative (μ := μ) (F := shifted V v) (G := changeWeight V v)
    (box_compact D l r) hm (shifted_cont hv hV.continuous)
    (box_int (l := l) (r := r) (shifted_cont hv hV.continuous 0))
    (change_cont hv hV) (measure_diff hV v)

theorem Field.unnormalized (h : Field l r v) (D : ℕ) (hV : ContDiff ℝ 1 V) :
    (∫ x in bohrOrderedSpectrum D l r, bohrRawDensityWeight V x * score V v x) = 0 := by
  have he := (differentiate D l r h.regular hV).congr_of_eventuallyEq
    (f₁ := fun _ => ∫ x in bohrOrderedSpectrum D l r, bohrRawDensityWeight V x)
    (h.small.mono fun _ hp => (h.constant_mass hp D V).symm)
  simp_rw [←score_eq]
  exact he.unique (hasDerivAt_const _ _)

/-- The finite beta-two Ward score on the very density used by the
ordered model. Both wall values and all repeated indices are included. -/
theorem Field.ward (h : Field l r v) (D : ℕ) (hV : ContDiff ℝ 1 V) :
    ∫ x, score V v x ∂bohrRawSpectrumLaw D V l r = 0 := by
  rw [bohrRawSpectrumLaw,integral_smul_measure,integral_withDensity_eq_integral_toReal_smul
    (f := fun x : Fin D → ℝ => ENNReal.ofReal (bohrRawDensityWeight V x))
    (raw_cont hV.continuous).measurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have hn (x : Fin D → ℝ) : 0 ≤ bohrRawDensityWeight V x :=
    mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun _ _ => abs_nonneg _)
  simp only [ENNReal.toReal_ofReal (hn _),smul_eq_mul,h.unnormalized D hV,mul_zero]

#print axioms integral_derivative
#print axioms differentiate
#print axioms Field.unnormalized
#print axioms Field.ward
end SixBirdsBH.Replica.Gravitational.WallInverse
