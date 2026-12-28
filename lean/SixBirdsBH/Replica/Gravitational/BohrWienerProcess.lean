import SixBirdsBH.Replica.Gravitational.BohrBrownianGrid
import SixBirdsBH.Replica.Gravitational.BohrRrvComparison
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Algebra.Order.Floor.Semiring

/-! Return the continuous dyadic process to all finite real grids, including
repeated dates. Its increments and independence have the original Brownian
normalization required by the stochastic Airy comparison. -/

noncomputable section
open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ProbabilityTheory Topology

namespace SixBirdsBH.Replica.Gravitational.BohrRrvComparison

private theorem dyadicTime_approx (t : ℝ) (ht : 0 ≤ t) :
    Tendsto (fun n : ℕ => dyadicTime n ⌊(2:ℝ)^n*t⌋₊) atTop (𝓝 t) := by
  have hz : Tendsto (fun n : ℕ => ((2:ℝ)^n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  have hLow : Tendsto (fun n : ℕ => t - ((2:ℝ)^n)⁻¹) atTop (𝓝 t) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hz
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hLow tendsto_const_nhds ?_ ?_
  · refine Eventually.of_forall fun n => ?_
    have hp : 0 < (2:ℝ)^n := by positivity
    apply (le_div_iff₀ hp).mpr
    rw [sub_mul, inv_mul_cancel₀ hp.ne']
    linarith [Nat.lt_floor_add_one ((2:ℝ)^n*t)]
  · refine Eventually.of_forall fun n => ?_
    apply (div_le_iff₀ (by positivity)).mpr
    rw [mul_comm t]
    apply Nat.floor_le
    positivity

private theorem pushforward_limit {Ω E : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E]
    (P : ProbabilityMeasure Ω) {X : ℕ → Ω → E} {Y : Ω → E}
    (hX : ∀ n, Measurable (X n)) (hY : Measurable Y)
    (h : ∀ᵐ w ∂(P : Measure Ω), Tendsto (fun n => X n w) atTop (𝓝 (Y w))) :
    Tendsto (fun n => P.map (hX n).aemeasurable) atTop (𝓝 (P.map hY.aemeasurable)) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  simp only [ProbabilityMeasure.toMeasure_map]
  simp_rw [integral_map (hX _).aemeasurable f.continuous.measurable.aestronglyMeasurable]
  rw [integral_map hY.aemeasurable f.continuous.measurable.aestronglyMeasurable]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => ‖f‖)
    (Eventually.of_forall fun n => (f.continuous.measurable.comp (hX n)).aestronglyMeasurable)
    (Eventually.of_forall fun n => Eventually.of_forall fun w => f.norm_coe_le_norm (X n w))
    (integrable_const _) ?_
  exact h.mono fun w hw => f.continuous.continuousAt.tendsto.comp hw

private def independentGaussians (m : ℕ) : ProbabilityMeasure (Fin m → ℝ) :=
  ⟨Measure.infinitePi (fun _ => gaussianReal 0 1), inferInstance⟩

private def gaussianScaling {m : ℕ} (a : Fin m → ℝ≥0) (x : Fin m → ℝ) (i : Fin m) : ℝ :=
  Real.sqrt (a i : ℝ)*x i

private theorem gaussianScaling_measurable {m : ℕ} (a : Fin m → ℝ≥0) :
    Measurable (gaussianScaling a) := measurable_pi_lambda _ fun i => (measurable_pi_apply i).const_mul _

private theorem gaussianScaling_law {m : ℕ} (a : Fin m → ℝ≥0) :
    (independentGaussians m : Measure (Fin m → ℝ)).map (gaussianScaling a) =
      Measure.infinitePi (fun i => gaussianReal 0 (a i)) := by
  change (Measure.infinitePi (fun _ : Fin m => gaussianReal 0 1)).map
    (fun x i => Real.sqrt (a i : ℝ) * x i) = _
  have hm (i : Fin m) : Measurable (fun x : ℝ => Real.sqrt (a i : ℝ) * x) := measurable_id.const_mul _
  rw [Measure.infinitePi_map_pi _ hm]
  congr 1
  funext i
  rw [gaussianReal_map_const_mul, mul_zero, mul_one]
  congr 1
  exact NNReal.coe_injective (Real.sq_sqrt (a i).coe_nonneg)

/-- The Brownian law for any finite, ordered real grid on the nonnegative
half-line. This is obtained on the same path by rounding the grid before
passing its joint law to the limit. -/
theorem dyadicWienerPath_real_grid {m : ℕ} (t : Fin (m+1) → ℝ) (ht : Monotone t)
    (ht₀ : ∀ i, 0 ≤ t i) :
    let X (i : Fin m) (w : DyadicNoise) := dyadicWienerPath (t i.succ) w - dyadicWienerPath (t i.castSucc) w
    iIndepFun X dyadicWienerMeasure ∧ ∀ i, dyadicWienerMeasure.map (X i) =
      gaussianReal 0 (Real.toNNReal (t i.succ-t i.castSucc)) := by
  intro X
  let P : ProbabilityMeasure DyadicNoise := ⟨dyadicWienerMeasure,inferInstance⟩
  let k (n : ℕ) (i : Fin (m+1)) := ⌊(2:ℝ)^n*t i⌋₊
  let u (n : ℕ) (i : Fin (m+1)) := dyadicTime n (k n i)
  have hk (n : ℕ) : Monotone (k n) := fun i j h =>
    Nat.floor_mono (mul_le_mul_of_nonneg_left (ht h) (by positivity))
  have hU (i : Fin (m+1)) : Tendsto (fun n => u n i) atTop (𝓝 (t i)) := dyadicTime_approx (t i) (ht₀ i)
  let Xn (n : ℕ) (i : Fin m) (w : DyadicNoise) := dyadicWienerPath (u n i.succ) w - dyadicWienerPath (u n i.castSucc) w
  let vn (n : ℕ) (i : Fin m) := Real.toNNReal (u n i.succ - u n i.castSucc)
  let v (i : Fin m) := Real.toNNReal (t i.succ - t i.castSucc)
  have hV (i : Fin m) : Tendsto (fun n => vn n i) atTop (𝓝 (v i)) :=
    continuous_real_toNNReal.continuousAt.tendsto.comp ((hU i.succ).sub (hU i.castSucc))
  have hXn (n : ℕ) (i : Fin m) : Measurable (Xn n i) :=
    (dyadicWienerPath_measurable _).sub (dyadicWienerPath_measurable _)
  have hX (i : Fin m) : Measurable (X i) :=
    (dyadicWienerPath_measurable _).sub (dyadicWienerPath_measurable _)
  have hXnm (n : ℕ) : Measurable (fun w i => Xn n i w) := measurable_pi_lambda _ (hXn n)
  have hXm : Measurable (fun w i => X i w) := measurable_pi_lambda _ hX
  have hDX : Tendsto (fun n => P.map (hXnm n).aemeasurable) atTop (𝓝 (P.map hXm.aemeasurable)) := by
    apply pushforward_limit P hXnm hXm
    refine Eventually.of_forall fun w => tendsto_pi_nhds.mpr fun i => ?_
    have hC := dyadicWienerPath_continuous w
    exact (hC.continuousAt.tendsto.comp (hU i.succ)).sub (hC.continuousAt.tendsto.comp (hU i.castSucc))
  have hDScale := pushforward_limit (independentGaussians m) (fun n => gaussianScaling_measurable (vn n))
    (gaussianScaling_measurable v) (Eventually.of_forall fun x => tendsto_pi_nhds.mpr fun i =>
      (Real.continuous_sqrt.continuousAt.tendsto.comp
        (NNReal.continuous_coe.continuousAt.tendsto.comp (hV i))).mul_const (x i))
  have he (n : ℕ) : P.map (hXnm n).aemeasurable =
      (independentGaussians m).map (gaussianScaling_measurable (vn n)).aemeasurable := by
    apply Subtype.ext
    change dyadicWienerMeasure.map (fun w i => Xn n i w) =
      (independentGaussians m : Measure (Fin m → ℝ)).map (gaussianScaling (vn n))
    rw [gaussianScaling_law]
    obtain ⟨hn,hlaw⟩ := dyadicWienerPath_grid_law n (k n) (hk n)
    change iIndepFun (Xn n) dyadicWienerMeasure at hn
    change ∀ i, dyadicWienerMeasure.map (Xn n i) = gaussianReal 0 (vn n i) at hlaw
    rw [(iIndepFun_iff_map_fun_eq_infinitePi_map (hXn n)).mp hn]
    simp only [hlaw]
  have hSame := tendsto_nhds_unique hDX (hDScale.congr' (Eventually.of_forall fun n => (he n).symm))
  have hLaw : dyadicWienerMeasure.map (fun w i => X i w) =
      Measure.infinitePi (fun i => gaussianReal 0 (v i)) := by
    have hEqual := congrArg Subtype.val hSame
    change dyadicWienerMeasure.map (fun w i => X i w) =
      (independentGaussians m : Measure (Fin m → ℝ)).map (gaussianScaling v) at hEqual
    exact hEqual.trans (gaussianScaling_law v)
  have hMarg (i : Fin m) : dyadicWienerMeasure.map (X i) = gaussianReal 0 (v i) := by
    change dyadicWienerMeasure.map ((fun z : Fin m → ℝ => z i) ∘ fun w j => X j w) = _
    rw [← Measure.map_map (measurable_pi_apply i) hXm, hLaw, Measure.infinitePi_map_eval]
  refine ⟨(iIndepFun_iff_map_fun_eq_infinitePi_map hX).mpr ?_, hMarg⟩
  rw [hLaw]
  simp only [hMarg]

/-- Existence of the normalized, continuous Brownian process used in the
Ramírez–Rider–Virág application. -/
theorem dyadicWienerPath_standard : StandardBrownian dyadicWienerMeasure dyadicWienerPath where
  continuous_paths w := (dyadicWienerPath_continuous w).continuousOn
  measurable_eval := dyadicWienerPath_measurable
  starts_zero := Eventually.of_forall dyadicWienerPath_zero
  increments s t hs hst := by
    let grid : Fin (1+1) → ℝ := fun i => if i = 0 then s else t
    have hmono : Monotone grid := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [grid]
    have hnonneg : ∀ i, 0 ≤ grid i := by
      intro i
      dsimp only [grid]
      split_ifs with h
      · exact hs
      · exact hs.trans hst
    have h := (dyadicWienerPath_real_grid grid hmono hnonneg).2 (0 : Fin 1)
    simpa [grid] using h
  independent t ht h₀ := (dyadicWienerPath_real_grid t ht h₀).1

#print axioms dyadicWienerPath_real_grid
#print axioms dyadicWienerPath_standard

end SixBirdsBH.Replica.Gravitational.BohrRrvComparison
