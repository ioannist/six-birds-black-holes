import SixBirdsBH.Replica.Gravitational.BohrRawPotential
import SixBirdsBH.Replica.Gravitational.BohrRawQEdge
import SixBirdsBH.Replica.Gravitational.BohrHardClipEdge
import Mathlib.Probability.ConditionalProbability

/-! The finite raw source is the wall conditioning of the ordered global
ensemble. Vanishing wall loss preserves its second-edge weak limit. -/
noncomputable section
open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal

namespace SixBirdsBH.Replica.Gravitational

private def rawOrdered (D : ℕ) : Set (Fin D → ℝ) := {x | StrictMono x}

def bohrRawWall (D : ℕ) (lo hi : ℝ) : Set (Fin D → ℝ) :=
  {x | ∀ i, x i ∈ Icc lo hi}

private theorem raw_ordered_measurable (D : ℕ) : MeasurableSet (rawOrdered D) := by
  have he : rawOrdered D = ⋂ i : Fin D, ⋂ j : Fin D, ⋂ _h : i < j, {x | x i < x j} := by
    ext x
    simp only [rawOrdered, mem_setOf_eq, mem_iInter, StrictMono]
  rw [he]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
    MeasurableSet.iInter fun _ => measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j)

theorem bohr_raw_wall_measurable (D : ℕ) (lo hi : ℝ) :
    MeasurableSet (bohrRawWall D lo hi) := by
  have he : bohrRawWall D lo hi = ⋂ i : Fin D, {x | x i ∈ Icc lo hi} := by
    ext x
    simp only [bohrRawWall, mem_iInter, mem_setOf_eq]
  rw [he]
  exact MeasurableSet.iInter fun i => measurableSet_Icc.preimage (measurable_pi_apply i)

def bohrGlobalRawWeight (D : ℕ) (V : ℝ → ℝ) : Measure (Fin D → ℝ) :=
  (volume.restrict (rawOrdered D)).withDensity fun x => ENNReal.ofReal (bohrRawDensityWeight V x)

def bohrGlobalRawLaw (D : ℕ) (V : ℝ → ℝ) : Measure (Fin D → ℝ) :=
  (bohrGlobalRawWeight D V univ)⁻¹ • bohrGlobalRawWeight D V

theorem bohr_global_raw_probability (D : ℕ) (V : ℝ → ℝ)
    (hZ₀ : bohrGlobalRawWeight D V univ ≠ 0) (hZfin : bohrGlobalRawWeight D V univ ≠ ⊤) :
    IsProbabilityMeasure (bohrGlobalRawLaw D V) := by
  constructor
  rw [bohrGlobalRawLaw, Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hZ₀ hZfin]

/-- In the same finite coordinates and at the same inverse temperature
`β=2`, the auxiliary global potential has exactly the original finite
conditional law when its potential agrees on the original wall. -/
theorem bohr_global_raw_condition_on_wall (D : ℕ) (Vglobal V : ℝ → ℝ) (lo hi : ℝ)
    (hV : EqOn Vglobal V (Icc lo hi))
    (hZ₀ : bohrGlobalRawWeight D Vglobal univ ≠ 0)
    (hZfin : bohrGlobalRawWeight D Vglobal univ ≠ ⊤) :
    ProbabilityTheory.cond (bohrGlobalRawLaw D Vglobal) (bohrRawWall D lo hi) =
      bohrRawSpectrumLaw D V lo hi := by
  let W := bohrGlobalRawWeight D Vglobal
  let B := bohrRawWall D lo hi
  let Z := W univ
  let P := bohrRawPartition D V lo hi
  let W₀ : Measure (Fin D → ℝ) :=
    (volume.restrict (bohrOrderedSpectrum D lo hi)).withDensity
      fun x => ENNReal.ofReal (bohrRawDensityWeight V x)
  have hB : MeasurableSet B := bohr_raw_wall_measurable D lo hi
  have hS : MeasurableSet (bohrOrderedSpectrum D lo hi) := bohrOrderedSpectrum_measurable D lo hi
  have hw : W.restrict B = W₀ := by
    ext A hA
    have he : (A ∩ B) ∩ rawOrdered D = A ∩ bohrOrderedSpectrum D lo hi := by
      ext x
      simp only [mem_inter_iff, B, bohrRawWall, rawOrdered, bohrOrderedSpectrum, mem_setOf_eq]
      tauto
    rw [Measure.restrict_apply hA]
    unfold W W₀ bohrGlobalRawWeight
    rw [withDensity_apply _ (hA.inter hB), withDensity_apply _ hA,
      Measure.restrict_restrict (hA.inter hB), Measure.restrict_restrict hA, he]
    refine setLIntegral_congr_fun (hA.inter hS) fun x hx => ?_
    unfold bohrRawDensityWeight
    rw [show (∑ i, Vglobal (x i)) = ∑ i, V (x i) from
      Finset.sum_congr rfl fun i _ => hV (hx.2.2 i)]
  have hmass : W B = P := by
    rw [← Measure.restrict_apply_univ, hw]
    exact withDensity_apply _ MeasurableSet.univ |>.trans (by
      rw [Measure.restrict_univ]
      rfl)
  change ProbabilityTheory.cond (Z⁻¹ • W) B = P⁻¹ • W₀
  rw [ProbabilityTheory.cond, Measure.smul_apply, smul_eq_mul, Measure.restrict_smul, hw, hmass, smul_smul]
  congr 1
  have hZinv₀ : Z⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr hZfin
  have hZinvfin : Z⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hZ₀
  rw [ENNReal.mul_inv (Or.inl hZinv₀) (Or.inl hZinvfin), inv_inv, mul_right_comm,
    ENNReal.mul_inv_cancel hZ₀ hZfin, one_mul]

private theorem conditioned_integral_error {S : Type*} [MeasurableSpace S]
    (μ : Measure S) [IsProbabilityMeasure μ] {B : Set S} (hB : MeasurableSet B)
    (hmass : μ B ≠ 0) {f : S → ℝ} (hf : Measurable f) {M : ℝ} (hb : ∀ x, ‖f x‖ ≤ M) :
    ‖(∫ x, f x ∂ProbabilityTheory.cond μ B) - ∫ x, f x ∂μ‖ ≤ 2*M*μ.real Bᶜ := by
  letI : IsProbabilityMeasure (ProbabilityTheory.cond μ B) := cond_isProbabilityMeasure hmass
  have hfb (ν : Measure S) [IsFiniteMeasure ν] : Integrable f ν :=
    Integrable.of_bound hf.aestronglyMeasurable M (ae_of_all _ hb)
  have hscale : μ B • ProbabilityTheory.cond μ B = μ.restrict B := by
    rw [ProbabilityTheory.cond, smul_smul, ENNReal.mul_inv_cancel hmass (measure_ne_top μ _), one_smul]
  have hI : (∫ x, f x ∂μ) = μ.real B * (∫ x, f x ∂ProbabilityTheory.cond μ B) +
      ∫ x in Bᶜ, f x ∂μ := by
    conv_lhs => rw [← Measure.restrict_add_restrict_compl (μ := μ) hB, integral_add_measure (hfb _) (hfb _),
      ← hscale, integral_smul_measure, smul_eq_mul]
    rw [measureReal_def]
  have hmass' : μ.real B + μ.real Bᶜ = 1 := probReal_add_probReal_compl hB
  have hW : ‖∫ x, f x ∂ProbabilityTheory.cond μ B‖ ≤ M := by
    simpa [Measure.real] using norm_integral_le_of_norm_le_const
      (μ := ProbabilityTheory.cond μ B) (ae_of_all _ hb)
  have hR : ‖∫ x in Bᶜ, f x ∂μ‖ ≤ M * μ.real Bᶜ := by
    simpa [Measure.real, Measure.restrict_apply_univ] using norm_integral_le_of_norm_le_const
      (μ := μ.restrict Bᶜ) (ae_of_all _ hb)
  rw [hI, show (∫ x, f x ∂ProbabilityTheory.cond μ B) -
      (μ.real B * (∫ x, f x ∂ProbabilityTheory.cond μ B) + ∫ x in Bᶜ, f x ∂μ) =
      μ.real Bᶜ * (∫ x, f x ∂ProbabilityTheory.cond μ B) - ∫ x in Bᶜ, f x ∂μ by
    rw [show μ.real B = 1 - μ.real Bᶜ by linarith]
    ring]
  calc
    _ ≤ ‖μ.real Bᶜ * (∫ x, f x ∂ProbabilityTheory.cond μ B)‖ + ‖∫ x in Bᶜ, f x ∂μ‖ := norm_sub_le _ _
    _ ≤ μ.real Bᶜ * M + M * μ.real Bᶜ := by
      rw [norm_mul, Real.norm_of_nonneg (measureReal_nonneg (μ := μ))]
      exact add_le_add (mul_le_mul_of_nonneg_left hW measureReal_nonneg) hR
    _ = _ := by ring

/-- Conditioning changes each measurable event in any readout by at
most twice the discarded mass. -/
theorem conditioned_readout_event_error {S E : Type*} [MeasurableSpace S] [MeasurableSpace E]
    (μ : Measure S) [IsProbabilityMeasure μ] {B : Set S} (hB : MeasurableSet B)
    (hmass : μ B ≠ 0) {X : S → E} (hX : Measurable X) {A : Set E} (hA : MeasurableSet A) :
    |(Measure.map X (ProbabilityTheory.cond μ B)).real A - (Measure.map X μ).real A| ≤
      2 * μ.real Bᶜ := by
  have hpre := hA.preimage hX
  have hb (x : S) : ‖(X ⁻¹' A).indicator (fun _ => (1 : ℝ)) x‖ ≤ 1 := by
    by_cases hx : x ∈ X ⁻¹' A <;> simp [hx]
  have h := conditioned_integral_error μ hB hmass
    (measurable_const.indicator hpre) hb
  change ‖(∫ x, (X ⁻¹' A).indicator (1 : S → ℝ) x ∂ProbabilityTheory.cond μ B) -
    (∫ x, (X ⁻¹' A).indicator (1 : S → ℝ) x ∂μ)‖ ≤ 2 * 1 * μ.real Bᶜ at h
  rw [integral_indicator_one hpre, integral_indicator_one hpre, Real.norm_eq_abs, mul_one] at h
  simp only [Measure.real, Measure.map_apply hX hA] at h ⊢
  exact h

theorem conditioned_readout_tendsto {S : ℕ → Type*} [∀ n, MeasurableSpace (S n)]
    {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    (μ μwall : ∀ n, ProbabilityMeasure (S n)) (B : ∀ n, Set (S n))
    (hB : ∀ n, MeasurableSet (B n))
    (hWall : ∀ n, (μwall n : Measure (S n)) = ProbabilityTheory.cond (μ n : Measure (S n)) (B n))
    (X : ∀ n, S n → E) (hX : ∀ n, Measurable (X n)) (ν : ProbabilityMeasure E)
    (hLoss : Tendsto (fun n => (μ n : Measure (S n)).real (B n)ᶜ) atTop (𝓝 0))
    (hlim : Tendsto (fun n => (μ n).map (hX n).aemeasurable) atTop (𝓝 ν)) :
    Tendsto (fun n => (μwall n).map (hX n).aemeasurable) atTop (𝓝 ν) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto] at hlim ⊢
  intro f
  let G (n : ℕ) := ∫ x, f (X n x) ∂(μ n : Measure (S n))
  let H (n : ℕ) := ∫ x, f (X n x) ∂(μwall n : Measure (S n))
  have hG : Tendsto G atTop (𝓝 (∫ y, f y ∂(ν : Measure E))) := by
    convert hlim f using 1
    ext n
    dsimp [G]
    rw [integral_map (hX n).aemeasurable
      f.continuous.measurable.aestronglyMeasurable]
  have hbound (n : ℕ) : ‖H n - G n‖ ≤ 2*‖f‖ * (μ n : Measure (S n)).real (B n)ᶜ := by
    have hm : (μ n : Measure (S n)) (B n) ≠ 0 := by
      intro hz
      have hu := congrArg (· univ) (hWall n)
      simp [cond_eq_zero_of_meas_eq_zero hz] at hu
    dsimp [H, G]
    rw [hWall n]
    exact conditioned_integral_error _ (hB n) hm (f.continuous.measurable.comp (hX n))
      (fun x => f.norm_coe_le_norm _)
  have hdiff : Tendsto (fun n => H n - G n) atTop (𝓝 0) :=
    squeeze_zero_norm hbound (by simpa only [mul_zero] using hLoss.const_mul (2*‖f‖))
  have hH : Tendsto H atTop (𝓝 (∫ y, f y ∂(ν : Measure E))) := by
    simpa only [sub_add_cancel, zero_add] using hdiff.add hG
  convert hH using 1
  ext n
  dsimp [H]
  rw [integral_map (hX n).aemeasurable
    f.continuous.measurable.aestronglyMeasurable]

def bohrRawSecondEdge (lam k : ℝ) {D : ℕ} (hD : 2 ≤ D) (x : Fin D → ℝ) : ℝ :=
  hardBohrAnalysisScale (k * bohrRawQEdgeScale lam) D *
    (bohrRawRadius lam - x (bohrTopDiary hD 0))

private theorem bohr_raw_second_edge_measurable (lam k : ℝ) {D : ℕ} (hD : 2 ≤ D) :
    Measurable (bohrRawSecondEdge lam k hD) := by
  unfold bohrRawSecondEdge
  exact measurable_const.mul (measurable_const.sub (measurable_pi_apply _))

def bohrRawRigidityRadius {D : ℕ} (i : Fin D) : ℝ :=
  (D : ℝ)^(-(1/3) : ℝ) * ((min (i.val+1) (D-i.val) : ℕ) : ℝ)^(-(1/3) : ℝ)

/-- The per-slot rigidity estimate at `ξ = 1/3` covers the whole
original wall, whose slack over the native support is fixed at fixed q. -/
theorem bohr_raw_wall_loss_bound {lam : ℝ} (h : 0 < lam)
    (D : ℕ → ℕ) (hDlim : Tendsto D atTop atTop)
    (μ : ∀ n, ProbabilityMeasure (Fin (D n) → ℝ))
    (γ : ∀ n, Fin (D n) → ℝ) (hγ : ∀ n i, |γ n i| ≤ bohrRawRadius lam)
    (c : ℝ)
    (hrig : ∀ᶠ n in atTop, ∀ i, (μ n : Measure (Fin (D n) → ℝ)).real
      {x | bohrRawRigidityRadius i < |x i - γ n i|} ≤ Real.exp (-(D n : ℝ)^c)) :
    let b := bohrRawWallScale (canonicalHeatQ lam) * bohrRawWallFactor (canonicalHeatQ lam)
    ∀ᶠ n in atTop, (μ n : Measure (Fin (D n) → ℝ)).real (bohrRawWall (D n) (-b) b)ᶜ ≤
      (D n : ℝ)*Real.exp (-(D n : ℝ)^c) := by
  dsimp only
  let a := bohrRawRadius lam
  let F := bohrRawWallFactor (canonicalHeatQ lam)
  let b := a*F
  have ha : 0 < a := div_pos (by norm_num)
    (Real.sqrt_pos.2 (sub_pos.2 (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr h))))
  have hF : 1 < F := by
    change 1 < bohrRawWallFactor (canonicalHeatQ lam)
    rw [bohrRawWallFactor, canonicalHeatQ, Real.log_exp, neg_neg, lt_add_iff_pos_right]
    exact lt_min
      (div_pos (sub_pos.2 (Real.one_lt_cosh.mpr (div_pos h two_pos).ne')) (by norm_num))
      (div_pos (sq_pos_of_pos h) (by norm_num))
  have hab : a < b := by
    simpa only [one_mul, mul_one] using mul_lt_mul_of_pos_left hF ha
  have hd : Tendsto (fun n => (D n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hDlim
  have hradius : ∀ᶠ n in atTop, (D n : ℝ)^(-(1/3) : ℝ) < b-a :=
    ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1/3)).comp hd).eventually_lt_const
      (sub_pos.2 hab)
  filter_upwards [hrig, hradius] with n hn hsmall
  let E (i : Fin (D n)) : Set (Fin (D n) → ℝ) :=
    {x | bohrRawRigidityRadius i < |x i-γ n i|}
  have hsub : (bohrRawWall (D n) (-b) b)ᶜ ⊆ ⋃ i, E i := by
    intro x hx
    have hnwall : ¬ ∀ i, x i ∈ Icc (-b) b := hx
    obtain ⟨i, hi⟩ := not_forall.mp hnwall
    have hRank : (1 : ℝ) ≤ (min (i.val+1) (D n-i.val) : ℕ) := by
      exact_mod_cast le_min (show 1 ≤ i.val+1 by omega) (show 1 ≤ D n-i.val by omega)
    have hrad : bohrRawRigidityRadius i ≤ (D n : ℝ)^(-(1/3) : ℝ) :=
      mul_le_of_le_one_right (by positivity)
        (Real.rpow_le_one_of_one_le_of_nonpos hRank (by norm_num))
    have hx' : b < |x i| := lt_of_not_ge (fun hle => hi (abs_le.mp hle))
    have htri : |x i| ≤ |x i-γ n i| + |γ n i| := by
      simpa only [sub_add_cancel] using abs_add_le (x i-γ n i) (γ n i)
    exact mem_iUnion.mpr ⟨i, show bohrRawRigidityRadius i < |x i-γ n i| by
      linarith [hγ n i]⟩
  change (μ n : Measure (Fin (D n) → ℝ)).real (bohrRawWall (D n) (-b) b)ᶜ ≤ _
  calc
    _ ≤ (μ n : Measure (Fin (D n) → ℝ)).real (⋃ i, E i) := measureReal_mono hsub
    _ ≤ ∑ i, (μ n : Measure (Fin (D n) → ℝ)).real (E i) := measureReal_iUnion_fintype_le E
    _ ≤ ∑ _i : Fin (D n), Real.exp (-(D n : ℝ)^c) := Finset.sum_le_sum fun i _ => hn i
    _ = _ := by simp

/-- The wall loss vanishes after multiplication by any fixed power
of the physical dimension. -/
theorem bohr_raw_wall_loss_superpolynomial {lam : ℝ} (h : 0 < lam)
    (D : ℕ → ℕ) (hDlim : Tendsto D atTop atTop)
    (μ : ∀ n, ProbabilityMeasure (Fin (D n) → ℝ))
    (γ : ∀ n, Fin (D n) → ℝ) (hγ : ∀ n i, |γ n i| ≤ bohrRawRadius lam)
    (c : ℝ) (hc : 0 < c)
    (hrig : ∀ᶠ n in atTop, ∀ i, (μ n : Measure (Fin (D n) → ℝ)).real
      {x | bohrRawRigidityRadius i < |x i - γ n i|} ≤ Real.exp (-(D n : ℝ)^c))
    (p : ℝ) :
    let b := bohrRawWallScale (canonicalHeatQ lam) * bohrRawWallFactor (canonicalHeatQ lam)
    Tendsto (fun n => (D n : ℝ)^p *
      (μ n : Measure (Fin (D n) → ℝ)).real (bohrRawWall (D n) (-b) b)ᶜ) atTop (𝓝 0) := by
  intro b
  have hd : Tendsto (fun n => (D n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hDlim
  have htail : Tendsto (fun n => (D n : ℝ)^(p+1)*Real.exp (-(D n : ℝ)^c)) atTop (𝓝 0) := by
    refine ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((p+1)/c) 1 one_pos).comp
      ((tendsto_rpow_atTop hc).comp hd)).congr ?_
    intro n
    simp only [Function.comp_apply, neg_mul, one_mul]
    rw [← Real.rpow_mul (by positivity : 0 ≤ (D n : ℝ)),
      show c * ((p+1)/c) = p+1 by field_simp [hc.ne']]
  refine squeeze_zero_norm' ?_ htail
  filter_upwards [bohr_raw_wall_loss_bound h D hDlim μ γ hγ c hrig,
    hDlim.eventually_gt_atTop 0] with n hn hd₀
  have hd' : 0 < (D n : ℝ) := by exact_mod_cast hd₀
  change ‖(D n : ℝ)^p * (μ n : Measure _).real (bohrRawWall (D n) (-b) b)ᶜ‖ ≤ _
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hd'.le _) measureReal_nonneg),
    Real.rpow_add hd', Real.rpow_one, mul_assoc]
  exact mul_le_mul_of_nonneg_left hn (Real.rpow_nonneg hd'.le _)

theorem bohr_raw_wall_loss_of_rigidity {lam : ℝ} (h : 0 < lam)
    (D : ℕ → ℕ) (hDlim : Tendsto D atTop atTop)
    (μ : ∀ n, ProbabilityMeasure (Fin (D n) → ℝ))
    (γ : ∀ n, Fin (D n) → ℝ) (hγ : ∀ n i, |γ n i| ≤ bohrRawRadius lam)
    (c : ℝ) (hc : 0 < c)
    (hrig : ∀ᶠ n in atTop, ∀ i, (μ n : Measure (Fin (D n) → ℝ)).real
      {x | bohrRawRigidityRadius i < |x i - γ n i|} ≤ Real.exp (-(D n : ℝ)^c)) :
    let b := bohrRawWallScale (canonicalHeatQ lam) * bohrRawWallFactor (canonicalHeatQ lam)
    Tendsto (fun n => (μ n : Measure (Fin (D n) → ℝ)).real (bohrRawWall (D n) (-b) b)ᶜ)
      atTop (𝓝 0) := by
  simpa only [Real.rpow_zero, one_mul] using bohr_raw_wall_loss_superpolynomial
    h D hDlim μ γ hγ c hc hrig 0

/-- Edge convergence on the auxiliary global ordered law transfers to
the original compact q-loggas along the physical dimensions using the
global rigidity estimate. The statistic uses the original second-largest slot. -/
theorem bohr_raw_second_edge_of_global {lam : ℝ} (h : 0 < lam) (k : ℝ)
    (D : ℕ → ℕ) (hD : ∀ n, 2 ≤ D n) (hDlim : Tendsto D atTop atTop) (Vglobal : ℝ → ℝ)
    (γ : ∀ n, Fin (D n) → ℝ) (hγ : ∀ n i, |γ n i| ≤ bohrRawRadius lam)
    (c : ℝ) (hc : 0 < c)
    (ν : ProbabilityMeasure ℝ)
    (hZ₀ : ∀ n, bohrGlobalRawWeight (D n) Vglobal univ ≠ 0)
    (hZfin : ∀ n, bohrGlobalRawWeight (D n) Vglobal univ ≠ ⊤) :
    let q := canonicalHeatQ lam
    let b := bohrRawWallScale q * bohrRawWallFactor q
    let μ n : ProbabilityMeasure (Fin (D n) → ℝ) :=
      ⟨bohrGlobalRawLaw (D n) Vglobal, bohr_global_raw_probability _ _ (hZ₀ n) (hZfin n)⟩
    let μwall n : ProbabilityMeasure (Fin (D n) → ℝ) :=
      ⟨bohrRawSpectrumLaw (D n) (bohrRawPotential q) (-b) b,
        (bohr_soft_actual_raw_spacing_normalized (hD n) (Real.exp_pos _)
          (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr h))).1⟩
    EqOn Vglobal (bohrRawPotential q) (Icc (-b) b) →
    (∀ᶠ n in atTop, ∀ i, (μ n : Measure (Fin (D n) → ℝ)).real
      {x | bohrRawRigidityRadius i < |x i - γ n i|} ≤ Real.exp (-(D n : ℝ)^c)) →
    Tendsto (fun n => (μ n).map (bohr_raw_second_edge_measurable lam k (hD n)).aemeasurable)
      atTop (𝓝 ν) →
    Tendsto (fun n => (μwall n).map (bohr_raw_second_edge_measurable lam k (hD n)).aemeasurable)
      atTop (𝓝 ν) := by
  intro q b μ μwall hV hrig hlim
  exact conditioned_readout_tendsto μ μwall (fun n => bohrRawWall (D n) (-b) b)
    (fun n => bohr_raw_wall_measurable _ _ _)
    (fun n => (bohr_global_raw_condition_on_wall _ _ _ _ _ hV (hZ₀ n) (hZfin n)).symm)
    _ (fun n => bohr_raw_second_edge_measurable lam k (hD n)) ν
    (bohr_raw_wall_loss_of_rigidity h D hDlim _ γ hγ c hc hrig) hlim

#print axioms bohr_global_raw_probability
#print axioms bohr_global_raw_condition_on_wall
#print axioms conditioned_readout_event_error
#print axioms bohr_raw_wall_loss_superpolynomial
#print axioms bohr_raw_wall_loss_of_rigidity
#print axioms bohr_raw_second_edge_of_global

end SixBirdsBH.Replica.Gravitational
