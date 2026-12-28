import SixBirdsBH.Replica.Gravitational.BohrHardClipEdge
import SixBirdsBH.Replica.Gravitational.BohrLatentModePrice
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.RingTheory.Polynomial.Chebyshev

/-! The exact-centered scalar correction and the dark code on the same
ordered raw sample. The spectral convergence is an explicit input. -/
noncomputable section
open Filter MeasureTheory Set Matrix SixBirdsQGGR SixBirdsBH.Recovery SixBirdsBH.Evaporation
open scoped Topology ENNReal BigOperators

namespace SixBirdsBH.Replica.Gravitational

private def traceMode {D : ℕ} (a : ℝ) (x : Fin D → ℝ) (m : ℕ) : ℝ :=
  ∑ j : Fin D, (Polynomial.Chebyshev.T ℝ ((m : ℤ)+1)).eval (x j / a)

/-- Mode `m+1` is centered against the raw source measure before applying
the dimension-dependent clip. -/
def hardBohrLatentSpectrum {S : Type*} [MeasurableSpace S] {D : ℕ}
    (μ : Measure S) (x : S → Fin D → ℝ) (a : ℝ)
    (A L : ℕ → ℝ) (φ : ℕ → ℝ → ℝ) (s : S) (i : Fin D) : ℝ :=
  let X (m : ℕ) := traceMode a (x s) m - ∫ t, traceMode a (x t) m ∂μ
  x s i + bohrLatentCorrection D A L X φ (x s i)

theorem hard_bohr_latent_spectrum_measurable {S : Type*} [MeasurableSpace S] {D : ℕ}
    (hD : 0 < D) (μ : Measure S) (x : S → Fin D → ℝ) (hx : Measurable x) (a : ℝ)
    (A L B : ℕ → ℝ) (φ : ℕ → ℝ → ℝ) (hφ : ∀ m, Measurable (φ m))
    (hL : ∀ m, 0 ≤ L m) (hB : ∀ m s i, |φ m (x s i)| ≤ B m)
    (hs : Summable (fun m => |A m| * (m+1 : ℝ)^2*L m*B m)) :
    Measurable (hardBohrLatentSpectrum μ x a A L φ) := by
  refine measurable_pi_lambda _ fun i => ?_
  have hxj (j : Fin D) : Measurable (fun s => x s j) := (measurable_pi_apply j).comp hx
  have htrace (m : ℕ) : Measurable (fun s => traceMode a (x s) m) := by
    unfold traceMode
    exact Finset.measurable_sum _ fun j _ =>
      (Polynomial.continuous _).measurable.comp ((hxj j).div_const a)
  let bound (m : ℕ) := (D : ℝ)^(1/8 : ℝ) * (m+1 : ℝ)^2 * L m
  let clip (m : ℕ) (s : S) := bohrScalarModeClip (bound m)
    (traceMode a (x s) m - ∫ t, traceMode a (x t) m ∂μ)
  let term (m : ℕ) (s : S) := A m * clip m s / (D : ℝ) * φ m (x s i)
  apply (hxj i).add (show Measurable (fun s => ∑' m, term m s) from ?_)
  refine measurable_of_tendsto_metrizable' (atTop : Filter (Finset ℕ))
    (f := fun p s => ∑ m ∈ p, term m s) (fun p => Finset.measurable_sum _ fun m _ => ?_) ?_
  · refine ((measurable_const.mul ?_).div_const _).mul ((hφ m).comp (hxj i))
    exact measurable_const.max (measurable_const.min ((htrace m).sub_const _))
  · apply tendsto_pi_nhds.mpr
    intro s
    have hd : (0 : ℝ) < D := by exact_mod_cast hD
    refine (Summable.of_norm_bounded (hs.mul_left (bohrLatentScale D)) (fun m => ?_)).hasSum
    have hb : 0 ≤ bound m := by have := hL m; unfold bound; positivity
    have hclip : |clip m s| ≤ bound m := by
      rw [abs_le]
      exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
    dsimp [term]
    rw [abs_mul, abs_div, abs_mul, abs_of_nonneg hd.le]
    calc
      _ ≤ |A m| * bound m / D * B m :=
        mul_le_mul (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hclip (abs_nonneg _)) hd.le) (hB m s i)
          (by positivity) (by positivity)
      _ = _ := by unfold bound bohrLatentScale; ring

set_option maxHeartbeats 1500000 in
/-- On the original clipped-mode pushforward, the ground multiplicity and
the fidelity loss follow from one input law for the raw second edge value.
The same fixed diary is used for every sample and finite clock. -/
theorem hard_bohr_latent_clipping_return {S : ℕ → Type*} [∀ n, MeasurableSpace (S n)]
    (μ : ∀ n, ProbabilityMeasure (S n)) (ν : ProbabilityMeasure ℝ)
    (D : ℕ → ℕ) (hD : ∀ n, 2 ≤ D n) (hDlim : Tendsto D atTop atTop)
    (x : ∀ n, S n → Fin (D n) → ℝ) (hx : ∀ n, Measurable (x n))
    (horder : ∀ n s, StrictMono (x n s)) (a C κ u v : ℝ)
    (ha : 0 < a) (hC : 0 ≤ C) (hκ : 0 < κ)
    (hwall : ∀ n s i, x n s i ∈ Ioo u v)
    (A L B₀ B₁ : ℕ → ℝ) (φ φ' : ℕ → ℝ → ℝ) (hL : ∀ m, 0 ≤ L m)
    (hMeas : ∀ m, Measurable (φ m))
    (hφ : ∀ m z, z ∈ Ioo u v → HasDerivAt (φ m) (φ' m z) z)
    (h₀ : ∀ m z, z ∈ Ioo u v → |φ m z| ≤ B₀ m)
    (h₁ : ∀ m z, z ∈ Ioo u v → |φ' m z| ≤ B₁ m)
    (hs₀ : Summable (fun m => |A m| * (m+1 : ℝ)^2*L m*B₀ m))
    (hs₁ : Summable (fun m => |A m| * (m+1 : ℝ)^2*L m*B₁ m))
    (hlim : Tendsto (fun n => (μ n).map
      (f := fun s => hardBohrAnalysisScale κ (D n) * (a - x n s (bohrTopDiary (hD n) 0)))
      ((measurable_const.mul (measurable_const.sub
        ((measurable_pi_apply _).comp (hx n)))).aemeasurable)) atTop (𝓝 ν))
    (hν : ENNReal.ofReal (Real.exp (-430) / 9) ≤ (ν : Measure ℝ) (Iio (-1)))
    (O : ∀ n, S n → Matrix (Fin (D n)) (Fin (D n)) ℂ) (g Ω δ : ℝ) (hδ : 0 ≤ δ)
    (clock : ∀ n, S n → ℕ) {K : ∀ n, S n → Type*} [∀ n s, Fintype (K n s)]
    (decoder : ∀ n s, KrausFamily (BohrRadiation
      (hardBohrEnergy a C (hardBohrLatentSpectrum (μ n : Measure (S n)) (x n) a A L φ s))
      (clock n s)) Qubit (K n s)) :
    let y n := hardBohrLatentSpectrum (μ n : Measure (S n)) (x n) a A L φ
    let F n (s : S n) := bohrDiaryFidelity (hardBohrEnergy a C (y n s)) (O n s) g Ω hδ
      (bohrTopDiary (hD n)) (clock n s) (decoder n s)
    (∀ n, Integrable (F n) (μ n : Measure (S n))) →
    (∀ᶠ n in atTop, ∀ s, StrictMono (y n s)) ∧
    ENNReal.ofReal (Real.exp (-430) / 9) ≤ atTop.liminf (fun n =>
      (μ n : Measure (S n)) {s | 2 ≤ Fintype.card {i // hardBohrEnergy a C (y n s) i = 0}}) ∧
    atTop.limsup (fun n => ∫ s, F n s ∂(μ n : Measure (S n))) ≤
      1 - Real.exp (-430) / 12 := by
  classical
  dsimp only
  intro hF
  let y (n : ℕ) := hardBohrLatentSpectrum (μ n : Measure (S n)) (x n) a A L φ
  let S₀ := ∑' m, |A m| * (m+1 : ℝ)^2*L m*B₀ m
  let S₁ := ∑' m, |A m| * (m+1 : ℝ)^2*L m*B₁ m
  let Δ (n : ℕ) (s : S n) := bohrLatentCorrection (D n) A L
    (fun m => traceMode a (x n s) m - ∫ t, traceMode a (x n t) m ∂(μ n : Measure (S n))) φ
  have hd (n : ℕ) : 0 < D n := by have := hD n; omega
  have hprice (n : ℕ) (s : S n) :=
    bohr_clipped_latent_series_prices (hd n) A L
      (fun m => traceMode a (x n s) m - ∫ t, traceMode a (x n t) m ∂(μ n : Measure (S n)))
      B₀ B₁ φ φ' hL u v hφ h₀ h₁ hs₀ hs₁
  have hclose (n : ℕ) (s : S n) (i : Fin (D n)) :
      |y n s i - x n s i| ≤ S₀ * (D n : ℝ) ^ (-(7 / 8) : ℝ) := by
    change |x n s i + Δ n s (x n s i) - x n s i| ≤ _
    rw [add_sub_cancel_left, show -(7 / 8 : ℝ) = -7 / 8 by ring,
      ← bohr_latent_scale_exact (hd n), mul_comm S₀]
    exact (hprice n s _ (hwall n s i)).1
  have hy : ∀ᶠ n in atTop, ∀ s, StrictMono (y n s) := by
    filter_upwards [hDlim.eventually (bohr_latent_scale_small S₁)] with n hn s
    have hmono : StrictMonoOn (fun z => z + Δ n s z) (Ioo u v) :=
      strictMonoOn_of_deriv_pos (convex_Ioo u v) (fun z hz =>
        (continuousAt_id.add (hprice n s z hz).2.1.continuousAt).continuousWithinAt) (fun z hz => by
        rw [interior_Ioo] at hz
        obtain ⟨hb, hdiff, hbound⟩ := hprice n s z hz
        exact (by norm_num : (0 : ℝ) < 1 / 2).trans_le
          (bohr_latent_positive_slope (Δ n s) z _ _ hdiff hb hbound hn).2)
    intro i j hij
    exact hmono (hwall n s i) (hwall n s j) (horder n s hij)
  let p (n : ℕ) := (μ n : Measure (S n)) {s | a ≤ y n s (bohrTopDiary (hD n) 0)}
  have hp (n : ℕ) : p n ≤ 1 := prob_le_one
  have hmass : ENNReal.ofReal (Real.exp (-430) / 9) ≤ atTop.liminf p :=
    hν.trans (hard_bohr_clipping_liminf μ ν D hD hDlim x y a κ S₀ hκ
      (fun n s => hclose n s _) (fun n => (measurable_const.mul (measurable_const.sub
        ((measurable_pi_apply _).comp (hx n)))).aemeasurable) hlim)
  refine ⟨hy, hmass.trans (liminf_le_liminf ?_ (isBoundedUnder_of ⟨0, fun _ => bot_le⟩)
    (isBoundedUnder_of ⟨1, fun _ => prob_le_one⟩).isCoboundedUnder_ge), ?_⟩
  · filter_upwards [hy] with n hn
    exact measure_mono fun s hs => hard_bohr_ground_multiplicity (hD n) ha (y n s) (hn s).monotone hs
  · let F (n : ℕ) := ∫ s, bohrDiaryFidelity (hardBohrEnergy a C (y n s)) (O n s) g Ω hδ
        (bohrTopDiary (hD n)) (clock n s) (decoder n s) ∂(μ n : Measure (S n))
    let F' (n : ℕ) := if ∀ s, StrictMono (y n s) then F n else 0
    have heq : F =ᶠ[atTop] F' := hy.mono fun n hn => (if_pos hn).symm
    change atTop.limsup F ≤ _
    rw [limsup_congr heq]
    refine hard_bohr_fidelity_limsup F' p hp (fun n => ?_) (fun n => ?_) hmass
    · unfold F'
      split
      · apply integral_nonneg
        intro s
        unfold bohrDiaryFidelity Access.bellOverlap
        exact Access.positive_trace_pairing _ _ (bellDensity Qubit).positive (Density.positive _)
      · exact le_rfl
    · unfold F'
      split
      · rename_i hn
        exact hard_bohr_top_diary_averaged (μ n : Measure (S n)) (hD n) ha hC (y n)
          (hard_bohr_latent_spectrum_measurable (hd n) _ _ (hx n) _ A L B₀ φ hMeas
            hL (fun m s i => h₀ m _ (hwall n s i)) hs₀)
          (fun s => (hn s).monotone) (O n) g Ω hδ (clock n) (decoder n) (hF n)
      · have hb := ENNReal.toReal_mono (by simp : (1 : ℝ≥0∞) ≠ ⊤) (hp n)
        simp only [ENNReal.toReal_one] at hb
        linarith

#print axioms hard_bohr_latent_spectrum_measurable
#print axioms hard_bohr_latent_clipping_return

end SixBirdsBH.Replica.Gravitational
