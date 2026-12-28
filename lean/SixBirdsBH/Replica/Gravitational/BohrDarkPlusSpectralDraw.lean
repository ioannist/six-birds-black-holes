import SixBirdsBH.Replica.Gravitational.BohrHardClipReturn
import SixBirdsBH.Replica.Gravitational.BohrPlusSource
import SixBirdsBH.Replica.Gravitational.BohrWardModeBounds
import Mathlib.MeasureTheory.Measure.Prod

/-! The two-sided clipped spectrum and the independent perturbation used
by the DARK and PLUS completions. -/

noncomputable section
open Filter MeasureTheory Set Real
open scoped Topology

namespace SixBirdsBH.Replica.Gravitational

/-- Only the two saturated ends can have nonsimple old energies. The full
energy vector, including both saturated ends, stays in the same interval. -/
theorem hard_bohr_interior_simple {D : ℕ} {a C : ℝ} (ha : 0 < a) (hC : 0 < C)
    {y : Fin D → ℝ} (hy : StrictMono y) :
    (∀ i, hardBohrEnergy a C y i ∈ Icc 0 (2*C)) ∧
      ∀ i, y i ∈ Ioo (-a) a →
        0 < hardBohrEnergy a C y i ∧
          ∀ j, hardBohrEnergy a C y j = hardBohrEnergy a C y i → j = i := by
  let clip (t : ℝ) := min a (max (-a) t)
  have hl (t : ℝ) : -a ≤ clip t := le_min (by linarith) (le_max_left _ _)
  have hu (t : ℝ) : clip t ≤ a := min_le_left _ _
  have henergy (i : Fin D) : hardBohrEnergy a C y i = C * (1 - clip (y i) / a) := rfl
  constructor
  · intro i
    refine ⟨hard_bohr_energy_nonneg ha hC.le y i, ?_⟩
    rw [henergy]
    have h := (le_div_iff₀ ha).2 (show -1 * a ≤ clip (y i) by simpa using hl (y i))
    exact (mul_le_mul_of_nonneg_left (show 1 - clip (y i) / a ≤ 2 by linarith) hC.le).trans_eq
      (mul_comm C 2)
  · intro i hi
    have hclip : clip (y i) = y i := by
      simp [clip, max_eq_right hi.1.le, min_eq_right hi.2.le]
    refine ⟨?_, ?_⟩
    · rw [henergy, hclip]
      exact mul_pos hC (sub_pos.mpr ((div_lt_one ha).mpr hi.2))
    · intro j hj
      rw [henergy, henergy, hclip] at hj
      have h := mul_left_cancel₀ hC.ne' hj
      have hc : clip (y j) = y i := by
        have hdiv : clip (y j) / a = y i / a := by linarith
        exact (div_left_inj' ha.ne').mp hdiv
      have hlo : -a < y j := by
        by_contra! hle
        have : clip (y j) = -a := by
          simp [clip, max_eq_left hle, min_eq_right (show -a ≤ a by linarith)]
        linarith [hi.1]
      have hhi : y j < a := by
        by_contra! hge
        have : clip (y j) = a := min_eq_left (hge.trans (le_max_right _ _))
        linarith [hi.2]
      apply hy.injective
      simpa only [clip, max_eq_right hlo.le, min_eq_right hhi.le] using hc

/-- The uniform draw for the PLUS perturbation is already normalized. -/
def plusBohrSplitMeasure : Measure ℝ := volume.restrict (Icc 1 2)

instance : IsProbabilityMeasure plusBohrSplitMeasure := by
  constructor
  rw [plusBohrSplitMeasure, Measure.restrict_apply_univ, Real.volume_Icc]
  norm_num

/-- Simplicity holds on the independent product with the original source.
In particular this argument never selects a new original draw. -/
theorem plus_bohr_split_on_same_draw {S : Type*} [MeasurableSpace S] (μ : Measure S)
    [IsProbabilityMeasure μ] {D : ℕ} (hD : 0 < D) {Φ : ℝ} (hΦ : 0 < Φ)
    (E : S → Fin D → ℝ) (hE : Measurable E) :
    ∀ᵐ w ∂μ.prod plusBohrSplitMeasure,
      w.2 ∈ Icc (1 : ℝ) 2 ∧ Function.Injective (plusBohrEnergy (E w.1) Φ w.2) := by
  let P (w : S × ℝ) (i : Fin D) := plusBohrEnergy (E w.1) Φ w.2 i
  have hm (i : Fin D) : Measurable (fun w => P w i) := by
    unfold P plusBohrEnergy darkBohrEnergy
    split
    · fun_prop
    · have hEi : Measurable (fun w : S × ℝ => E w.1 i) :=
        (measurable_pi_apply i).comp (hE.comp measurable_fst)
      fun_prop
  have hgood : MeasurableSet {w : S × ℝ | w.2 ∈ Icc (1 : ℝ) 2 ∧ Function.Injective (P w)} := by
    change MeasurableSet ({w | w.2 ∈ Icc (1 : ℝ) 2} ∩ {w | Function.Injective (P w)})
    apply (measurable_snd measurableSet_Icc).inter
    have heq : {w : S × ℝ | Function.Injective (P w)} =
        ⋂ i : Fin D, ⋂ j : Fin D, if i = j then univ else {w | P w i ≠ P w j} := by
      ext w
      simp only [mem_setOf_eq, mem_iInter, Function.Injective]
      exact ⟨fun h i j => by
        split
        · exact mem_univ _
        · rename_i hne
          exact fun he => hne (h he), fun h i j he => by
        by_contra hij
        have hj := h i j
        rw [if_neg hij] at hj
        exact hj he⟩
    rw [heq]
    apply MeasurableSet.iInter
    intro i
    apply MeasurableSet.iInter
    intro j
    split
    · exact MeasurableSet.univ
    · exact (measurableSet_eq_fun (hm i) (hm j)).compl
  apply (Measure.ae_prod_iff_ae_ae hgood).2
  refine ae_of_all _ fun s => ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc, plus_bohr_simple_almost_sure hD (E s) hΦ]
    with ξ hξ hs
  exact ⟨hξ, hs⟩

private theorem raw_ordered_almost_sure (D : ℕ) (V : ℝ → ℝ) (lo hi : ℝ) :
    ∀ᵐ s ∂bohrRawSpectrumLaw D V lo hi, s ∈ bohrOrderedSpectrum D lo hi := by
  apply ae_iff.mpr
  change (bohrRawSpectrumLaw D V lo hi) (bohrOrderedSpectrum D lo hi)ᶜ = 0
  rw [bohr_raw_spectrum_law_apply V lo hi (bohrOrderedSpectrum_measurable D lo hi).compl,
    inter_compl_self, setLIntegral_empty]
  simp

/-- Measurability and the uniform displacement and order of the actual
Ward correction. Both statements center the modes using the same wall law. -/
theorem ward_latent_ordered_wall {lam b₀ : ℝ} (hlam : 0 < lam) (hb₀ : 0 < b₀)
    (D : ℕ → ℕ) (hD : ∀ n, 2 ≤ D n) (hDlim : Tendsto D atTop atTop) :
    let q := canonicalHeatQ lam
    let b := bohrRawWallScale q * bohrRawWallFactor q
    let μ (n : ℕ) := bohrRawSpectrumLaw (D n) (bohrRawPotential q) (-b) b
    let y (n : ℕ) := hardBohrLatentSpectrum (μ n) id (bohrRawRadius lam)
      (bohrAnnularModeAmplitude lam b₀) (bohrWardModeClipPrice lam) (bohrWardMode lam)
    (∀ n, AEMeasurable (y n) (μ n)) ∧
      ∃ S₀ : ℝ, 0 ≤ S₀ ∧ ∀ᶠ n in atTop, ∀ᵐ s ∂μ n,
        s ∈ bohrOrderedSpectrum (D n) (-b) b ∧ StrictMono (y n s) ∧
          ∀ i, |y n s i - s i| ≤ S₀ * (D n : ℝ)^(-7/8 : ℝ) := by
  intro q b μ y
  obtain ⟨R,C₀,_,CL,hR,hC₀,_,hCL,hL,hφ⟩ := bohr_ward_native_envelopes hlam
  change b < R at hR
  have hq : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hlam)
  have hb : 0 < b := mul_pos
    (div_pos (by norm_num) (Real.sqrt_pos.mpr (sub_pos.mpr hq)))
    (zero_lt_one.trans_le (bohr_raw_wall_factor_ge_one q))
  have hwall : Icc (-b) b ⊆ Ioo (-R) R :=
    fun _ hz => ⟨(neg_lt_neg hR).trans_le hz.1, hz.2.trans_lt hR⟩
  have hraw (n : ℕ) := raw_ordered_almost_sure (D n) (bohrRawPotential q) (-b) b
  let a := bohrRawRadius lam
  let A := bohrAnnularModeAmplitude lam b₀
  let L := bohrWardModeClipPrice lam
  let φ := bohrWardMode lam
  let B₀ (m : ℕ) := C₀ * exp (lam/2*(m+1 : ℝ))
  have hsum : Summable (fun m => |A m| * (m+1 : ℝ)^2 * L m * B₀ m) :=
    bohr_annular_spatial_price_summable hlam hb₀ L B₀ 2 0 hCL hL (fun m =>
      ⟨by unfold B₀; positivity, by simp only [pow_zero,mul_one]; exact le_rfl⟩)
  have hmeas (m : ℕ) : Measurable (φ m) := by
    unfold φ bohrWardMode
    exact measurable_const.mul
      (((Polynomial.continuous _).measurable.comp (measurable_id.div_const _)).mul
        ((bohr_raw_q_profile_smooth hlam).continuous.measurable.inv))
  let trace {d : ℕ} (s : Fin d → ℝ) (m : ℕ) :=
    ∑ j : Fin d, (Polynomial.Chebyshev.T ℝ ((m : ℤ)+1)).eval (s j / a)
  constructor
  · intro n
    let clamp (s : Fin (D n) → ℝ) (i : Fin (D n)) := max (-b) (min b (s i))
    have hclamp : Measurable clamp := measurable_pi_lambda _ fun i =>
      measurable_const.max (measurable_const.min (measurable_pi_apply i))
    have hbounded (s i) : clamp s i ∈ Icc (-b) b :=
      ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
    have heq : clamp =ᵐ[μ n] id := by
      filter_upwards [hraw n] with s hs
      funext i
      exact (max_eq_right ((hs.2 i).1.trans_eq (min_eq_right (hs.2 i).2).symm)).trans
        (min_eq_right (hs.2 i).2)
    refine (hard_bohr_latent_spectrum_measurable (Nat.zero_lt_two.trans_le (hD n)) (μ n)
      clamp hclamp a A L B₀ φ hmeas (fun m => (hL m).1)
      (fun m s i => (hφ m _ (hwall (hbounded s i))).2.1) hsum).aemeasurable.congr ?_
    have hmean (m : ℕ) : (∫ t, trace (clamp t) m ∂μ n) = ∫ t, trace t m ∂μ n :=
      integral_congr_ae (heq.mono fun _ h => congrArg (fun x => trace x m) h)
    filter_upwards [heq] with s hs
    funext i
    change clamp s i + bohrLatentCorrection (D n) A L
      (fun m => trace (clamp s) m - ∫ t, trace (clamp t) m ∂μ n) φ (clamp s i) =
        s i + bohrLatentCorrection (D n) A L
          (fun m => trace s m - ∫ t, trace t m ∂μ n) φ (s i)
    simp only [hmean, hs, id_eq]
  · obtain ⟨R',S₀,S₁,hR',hprice⟩ := bohr_actual_annular_clipped_series_prices hlam hb₀
    change b < R' at hR'
    have hwall' : Icc (-b) b ⊆ Ioo (-R') R' :=
      fun _ hz => ⟨(neg_lt_neg hR').trans_le hz.1, hz.2.trans_lt hR'⟩
    refine ⟨max S₀ 0, le_max_right _ _, ?_⟩
    filter_upwards [hDlim.eventually (bohr_latent_scale_small S₁)] with n hn
    filter_upwards [hraw n] with s hs
    let X (m : ℕ) := trace s m - ∫ t, trace t m ∂μ n
    let Δ := bohrLatentCorrection (D n) A L X φ
    have hd : 0 < D n := Nat.zero_lt_two.trans_le (hD n)
    have hscale : 0 ≤ bohrLatentScale (D n) := by unfold bohrLatentScale; positivity
    have hΔ (z : ℝ) (hz : z ∈ Ioo (-R') R') :
        |Δ z| ≤ bohrLatentScale (D n) * S₀ ∧ DifferentiableAt ℝ Δ z ∧
          |deriv Δ z| ≤ bohrLatentScale (D n) * S₁ := hprice _ hd X z hz
    have hmono : StrictMonoOn (fun z => z + Δ z) (Ioo (-R') R') :=
      strictMonoOn_of_deriv_pos (convex_Ioo _ _) (fun z hz =>
        (continuousAt_id.add (hΔ z hz).2.1.continuousAt).continuousWithinAt) (fun z hz => by
          rw [interior_Ioo] at hz
          obtain ⟨hbnd, hdiff, hslope⟩ := hΔ z hz
          exact (by norm_num : (0 : ℝ) < 1/2).trans_le
            (bohr_latent_positive_slope Δ z _ _ hdiff hbnd hslope hn).2)
    refine ⟨hs, fun i j hij =>
      hmono (hwall' (hs.2 i)) (hwall' (hs.2 j)) (hs.1 hij), fun i => ?_⟩
    change |s i + Δ (s i) - s i| ≤ _
    rw [add_sub_cancel_left, ← bohr_latent_scale_exact hd, mul_comm (max S₀ 0)]
    exact ((hΔ _ (hwall' (hs.2 i))).1).trans
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hscale)

/-- On one old wall draw and its independent PLUS split, the original
energies off both clipped faces are positive and simple, and the changed
spectrum is simple everywhere. -/
theorem ward_dark_plus_spectral_draw {lam b₀ C Φ : ℝ} (hlam : 0 < lam) (hb₀ : 0 < b₀)
    (hC : 0 < C) (hΦ : 0 < Φ) (D : ℕ → ℕ) (hD : ∀ n, 2 ≤ D n)
    (hDlim : Tendsto D atTop atTop) :
    let q := canonicalHeatQ lam
    let b := bohrRawWallScale q * bohrRawWallFactor q
    let a := bohrRawRadius lam
    let μ (n : ℕ) := bohrRawSpectrumLaw (D n) (bohrRawPotential q) (-b) b
    let y (n : ℕ) := hardBohrLatentSpectrum (μ n) id a
      (bohrAnnularModeAmplitude lam b₀) (bohrWardModeClipPrice lam) (bohrWardMode lam)
    let E (n : ℕ) (s : Fin (D n) → ℝ) := hardBohrEnergy a C (y n s)
    ∀ᶠ n in atTop, ∀ᵐ w ∂(μ n).prod plusBohrSplitMeasure,
      w.2 ∈ Icc (1 : ℝ) 2 ∧ Function.Injective (plusBohrEnergy (E n w.1) Φ w.2) ∧
      (∀ i, E n w.1 i ∈ Icc 0 (2*C)) ∧
      ∀ i, y n w.1 i ∈ Ioo (-a) a →
        0 < E n w.1 i ∧ ∀ j, E n w.1 j = E n w.1 i → j = i := by
  intro q b a μ y E
  have hq₀ : 0 < q := Real.exp_pos _
  have hq₁ : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hlam)
  have ha : 0 < a := div_pos (by norm_num) (Real.sqrt_pos.mpr (sub_pos.mpr hq₁))
  haveI (n : ℕ) : IsProbabilityMeasure (μ n) :=
    (bohr_soft_actual_raw_spacing_normalized (hD n) hq₀ hq₁).1
  obtain ⟨hy,_,_,hOrder⟩ := ward_latent_ordered_wall hlam hb₀ D hD hDlim
  change (∀ n, AEMeasurable (y n) (μ n)) at hy
  have hE (n : ℕ) : AEMeasurable (E n) (μ n) := by
    refine (show Continuous (hardBohrEnergy (D := D n) a C) by
      unfold hardBohrEnergy
      fun_prop).measurable.comp_aemeasurable (hy n)
  filter_upwards [hOrder] with n hn
  let F := (hE n).mk (E n)
  have hsplit := plus_bohr_split_on_same_draw (μ n) (Nat.zero_lt_two.trans_le (hD n))
    hΦ F (hE n).measurable_mk
  have hp := Measure.quasiMeasurePreserving_fst (μ := μ n) (ν := plusBohrSplitMeasure)
  filter_upwards [hsplit, hp.ae (hE n).ae_eq_mk, hp.ae hn] with w hw hEq hY
  change E n w.1 = F w.1 at hEq
  rw [← hEq] at hw
  exact ⟨hw.1, hw.2, hard_bohr_interior_simple ha hC hY.2.1⟩

#print axioms hard_bohr_interior_simple
#print axioms plus_bohr_split_on_same_draw
#print axioms ward_latent_ordered_wall
#print axioms ward_dark_plus_spectral_draw

end SixBirdsBH.Replica.Gravitational
