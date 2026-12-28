import SixBirdsBH.Replica.Gravitational.BohrDarkPlusSpectralDraw
import SixBirdsBH.Replica.Gravitational.BohrEdgeMass
import SixBirdsBH.Replica.Gravitational.BohrBeyRigidity

/-! Count both clipped faces, using the original quantile ranks and a
single rigidity event on the specified ordered wall. -/

noncomputable section
open Filter MeasureTheory Set Real
open scoped Topology ENNReal

namespace SixBirdsBH.Replica.Gravitational
open BohrSpectralQuantiles BohrBeyRigidity BohrThermalEmissionContinuumReturn

def wardClippedIndices {D : ℕ} (a : ℝ) (y : Fin D → ℝ) : Finset (Fin D) :=
  Finset.univ.filter fun i => y i ∉ Ioo (-a) a

private theorem cumulative_reflection {lam x : ℝ} (hlam : 0 < lam) :
    cumulative lam (-x) = 1 - cumulative lam x := by
  let a := bohrRawRadius lam
  let f := bohrRawQDensity lam
  have hi := (cumulative_geometry hlam).2.2.2
  have hf : Continuous f :=
    ((bohr_raw_q_profile_smooth hlam).continuous.mul
      (Real.continuous_sqrt.comp (continuous_const.sub (continuous_id.pow 2)))).div_const _
  have hs := intervalIntegral.integral_interval_sub_left
    (hf.intervalIntegrable (μ := volume) (-a) a) (hf.intervalIntegrable (-a) x)
  change (∫ y in -a..a, f y) - (∫ y in -a..x, f y) = _ at hs
  change (∫ y in -a..a, f y) = 1 at hi
  rw [hi] at hs
  have he : (∫ y in -a..(-x), f y) = ∫ y in x..a, f y := by
    simpa only [neg_neg, f, bohr_raw_q_density_even] using
      (intervalIntegral.integral_comp_neg (f := f) (a := -a) (b := -x))
  exact he.trans hs.symm

private theorem count_rank_le {D : ℕ} (s : Finset (Fin D)) {r : ℝ} (hr : 0 ≤ r)
    (hs : ∀ i ∈ s, (i.val : ℝ) ≤ r) : (s.card : ℝ) ≤ r+1 := by
  let embed (i : ↥s) : Fin (⌊r⌋₊+1) :=
    ⟨i.val.val, Nat.lt_succ_of_le ((Nat.le_floor_iff hr).mpr (hs i.val i.property))⟩
  have hinj : Function.Injective embed := fun i j h =>
    Subtype.ext (Fin.ext (congrArg (fun k : Fin (⌊r⌋₊+1) => k.val) h))
  have hc := Fintype.card_le_of_injective embed hinj
  rw [Fintype.card_coe, Fintype.card_fin] at hc
  exact (by exact_mod_cast hc : (s.card : ℝ) ≤ (⌊r⌋₊ : ℝ)+1).trans
    (by linarith [Nat.floor_le hr])

theorem ward_clipped_rank_of_uniform_location_bound {lam C : ℝ} (hlam : 0 < lam)
    (hC : 0 ≤ C) (D : ℕ → ℕ) (hD : ∀ n, 2 ≤ D n) (hDlim : Tendsto D atTop atTop) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop, ∀ y : Fin (D n) → ℝ,
      (∀ i, |y i - classicalLocation hlam i| ≤ C * (D n : ℝ)^(-5/8 : ℝ)) →
      ((wardClippedIndices (bohrRawRadius lam) y).card : ℝ) ≤ K * (D n : ℝ)^(1/12 : ℝ) := by
  classical
  let a := bohrRawRadius lam
  let s := bohrRawQEdgeScale lam
  have ha := (BohrThermalEmissionContinuumReturn.bohr_raw_radius_lt_wall hlam).1
  have hs := (bohr_raw_q_reflected_edge hlam).1
  obtain ⟨ε,M,hε,hM,hmass⟩ := BohrEdgeMass.mass_remainder hlam
  let K₀ := (2/3 : ℝ) + M * ε
  let K₁ := K₀ * (s*C)^(3/2 : ℝ)
  have hK₀ : 0 ≤ K₀ := by dsimp [K₀]; positivity
  have hK₁ : 0 ≤ K₁ := by dsimp [K₁]; positivity
  refine ⟨2*(K₁+1),by positivity,?_⟩
  have hdlim : Tendsto (fun n => (D n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hDlim
  have hδlim : Tendsto (fun n => C * (D n : ℝ)^(-5/8 : ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, neg_div, mul_zero] using
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 5/8)).comp hdlim).const_mul C
  have hτlim : Tendsto (fun n => s * (C * (D n : ℝ)^(-5/8 : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using hδlim.const_mul s
  filter_upwards [hδlim.eventually_le_const (by linarith : 0 < 2*a),
    hτlim.eventually_le_const hε] with n hδ hτ y hclose
  let d : ℝ := D n
  let δ := C * d^(-5/8 : ℝ)
  let τ := s * δ
  let r := d * (K₀ * τ^(3/2 : ℝ))
  change δ ≤ 2*a at hδ
  change τ ≤ ε at hτ
  change ∀ i, |y i - classicalLocation hlam i| ≤ δ at hclose
  have hd : 1 ≤ d := by
    dsimp [d]
    exact_mod_cast (le_trans (by norm_num : 1 ≤ (2 : ℕ)) (hD n))
  have hd₀ := zero_lt_one.trans_le hd
  have hδ₀ : 0 ≤ δ := by dsimp [δ]; positivity
  have hτ₀ : 0 ≤ τ := mul_nonneg hs.le hδ₀
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hTail : 1 - cumulative lam (a-δ) ≤ K₀ * τ^(3/2 : ℝ) := by
    have hRem := (abs_le.mp (hmass τ ⟨hτ₀,hτ⟩)).2
    have hrpow : τ^(5/2 : ℝ) = τ^(3/2 : ℝ) * τ := by
      rw [show (5/2 : ℝ) = 3/2 + 1 by norm_num,
        Real.rpow_add_of_nonneg hτ₀ (by norm_num) (by norm_num), Real.rpow_one]
    rw [← reflected_mass hlam, show s*(a-(a-δ)) = τ by dsimp [τ]; ring]
    change BohrEdgeMass.mass lam τ ≤ K₀ * τ^(3/2 : ℝ)
    rw [hrpow] at hRem
    dsimp [K₀]
    nlinarith [mul_le_mul_of_nonneg_left hτ
      (mul_nonneg hM (Real.rpow_nonneg hτ₀ (3/2 : ℝ)))]
  have hge (i : Fin (D n)) (hi : a ≤ y i) : (i.rev.val : ℝ) ≤ r := by
    have hγ := raw_locations hlam i
    have hle : a-δ ≤ classicalLocation hlam i := by
      linarith [(abs_le.mp (hclose i)).2]
    have hmono := (cumulative_geometry hlam).2.1.monotoneOn
      (show a-δ ∈ Icc (-a) a from ⟨by linarith, by linarith⟩) (abs_le.mp hγ.1) hle
    have hfrac : (i.rev.val : ℝ)/d ≤ K₀ * τ^(3/2 : ℝ) := by
      have hsum : i.rev.val + (i.val+1) = D n := by simp only [Fin.val_rev]; omega
      have hsum' : (i.rev.val : ℝ) + (i.val+1) = d := by
        dsimp [d]
        exact_mod_cast hsum
      have hh := hTail.trans' (show 1 - cumulative lam (classicalLocation hlam i) ≤
        1 - cumulative lam (a-δ) by linarith)
      rw [hγ.2.1] at hh
      have hh' : (i.rev.val : ℝ)/d = 1 - (i.val+1)/d := by
        field_simp [hd₀.ne']; linarith
      exact hh'.trans_le hh
    exact (div_le_iff₀ hd₀).mp hfrac |>.trans_eq (mul_comm _ _)
  have hle (i : Fin (D n)) (hi : y i ≤ -a) : (i.val : ℝ) ≤ r := by
    have hγ := raw_locations hlam i
    have hle : classicalLocation hlam i ≤ -a+δ := by
      linarith [(abs_le.mp (hclose i)).1]
    have hmono := (cumulative_geometry hlam).2.1.monotoneOn (abs_le.mp hγ.1)
      (show -a+δ ∈ Icc (-a) a from ⟨by linarith,by linarith⟩) hle
    have hfrac : (i.val+1:ℝ)/d ≤ K₀ * τ^(3/2 : ℝ) := by
      rw [hγ.2.1, show -a+δ = -(a-δ) by ring, cumulative_reflection hlam] at hmono
      exact hmono.trans hTail
    have hh := (div_le_iff₀ hd₀).mp hfrac
    change (i.val : ℝ) ≤ d * (K₀ * τ^(3/2 : ℝ))
    linarith
  let low := Finset.univ.filter fun i => y i ≤ -a
  let high := Finset.univ.filter fun i => a ≤ y i
  have hc : wardClippedIndices a y = low ∪ high := by
    ext i
    simp only [wardClippedIndices, low, high, Finset.mem_filter, Finset.mem_univ, true_and,
      mem_Ioo, not_and_or, not_lt, Finset.mem_union]
  have hlow : (low.card : ℝ) ≤ r+1 :=
    count_rank_le low hr fun i hi => hle i (Finset.mem_filter.mp hi).2
  let rev : Fin (D n) ↪ Fin (D n) := ⟨Fin.rev,Fin.rev_injective⟩
  have hhigh : (high.card : ℝ) ≤ r+1 := by
    rw [← Finset.card_map rev]
    refine count_rank_le (high.map rev) hr fun i hi => ?_
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hi
    exact hge j (Finset.mem_filter.mp hj).2
  have hr' : r ≤ K₁ * d^(1/12 : ℝ) := by
    have hscale : r = K₁ * d^(1/16 : ℝ) := by
      dsimp [r,K₁,τ,δ]
      rw [← mul_assoc s C, Real.mul_rpow (mul_nonneg hs.le hC) (Real.rpow_nonneg hd₀.le _),
        ← Real.rpow_mul hd₀.le, show (-5/8 : ℝ)*(3/2) = -15/16 by norm_num,
        show (1/16 : ℝ) = 1 + (-15/16) by norm_num,
        Real.rpow_add hd₀, Real.rpow_one]
      ring
    rw [hscale]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hd (by norm_num)) hK₁
  have hp : 1 ≤ d^(1/12 : ℝ) := Real.one_le_rpow hd (by norm_num)
  rw [hc]
  have hUnion : (((low ∪ high).card : ℕ) : ℝ) ≤ (low.card : ℝ) + high.card := by
    exact_mod_cast Finset.card_union_le low high
  change _ ≤ 2*(K₁+1)*d^(1/12 : ℝ)
  linarith

theorem ward_rank_exponential_tail_tendsto {c : ℝ} (hc : 0 < c) (p : ℝ)
    {D : ℕ → ℕ} (hDlim : Tendsto D atTop atTop) :
    Tendsto (fun n => (D n : ℝ)^p * Real.exp (-(D n : ℝ)^c)) atTop (𝓝 0) := by
  have hdlim : Tendsto (fun n => (D n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hDlim
  refine ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (p/c) 1 one_pos).comp
    ((tendsto_rpow_atTop hc).comp hdlim)).congr ?_
  intro n
  simp only [Function.comp_apply, neg_mul, one_mul]
  rw [← Real.rpow_mul (by positivity : 0 ≤ (D n : ℝ)),
    show c * (p/c) = p by field_simp [hc.ne']]

/-- BEY rigidity on the actual ordered wall, at the looser uniform radius
obtained by taking `ξ = 1/24` and dropping the inverse-rank factor. -/
theorem ward_uniform_rank_rigidity_tail (bey : BeyTheorem24)
    {lam : ℝ} (hlam : 0 < lam) (D : ℕ → ℕ) (hD : ∀ n, 2 ≤ D n)
    (hDlim : Tendsto D atTop atTop) :
    let q := canonicalHeatQ lam
    let b := bohrRawWallScale q * bohrRawWallFactor q
    let μ (n : ℕ) := bohrRawSpectrumLaw (D n) (bohrRawPotential q) (-b) b
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, (μ n).real {s | ∃ i,
      (D n : ℝ)^(-5/8 : ℝ) < |s i - classicalLocation hlam i|} ≤
      2 * ((D n : ℝ)*Real.exp (-(D n : ℝ)^c)) := by
  intro q b μ
  let a := bohrRawRadius lam
  obtain ⟨c,hc,_,_,M,hM,hfin,hmin⟩ := BohrBeyEquilibrium.selected_unique_equilibrium hlam
  let V := bohrC4GlobalPotential q c
  have hreg := raw_regular hlam hc hM hfin hmin
  have hγ (d : ℕ) (i : Fin d) : classicalLocation hlam i ∈ Icc (-a) a ∧
      (BohrBeyEquilibrium.qLaw hlam : Measure ℝ).real (Iic (classicalLocation hlam i)) =
        (i.val+1:ℝ)/d := ⟨abs_le.mp (raw_locations hlam i).1,
          BohrBeyEquilibrium.qLaw_classical_rank hlam i⟩
  obtain ⟨cRig,hcRig,N₀,hN₀⟩ := bey 2 (by norm_num) V _ _ _ _ hreg _ hγ
    (1/24 : ℝ) (by norm_num)
  let σ (n : ℕ) := bohrGlobalRawLaw (D n) V
  have hz (n : ℕ) := selected_global_raw_partition (Nat.zero_lt_two.trans_le (hD n)) hlam hc
  haveI (n : ℕ) : IsProbabilityMeasure (σ n) :=
    bohr_global_raw_probability _ _ (hz n).1 (hz n).2
  haveI (n : ℕ) : IsProbabilityMeasure (μ n) :=
    (bohr_soft_actual_raw_spacing_normalized (hD n) (Real.exp_pos _)
      (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hlam))).1
  let B (n : ℕ) := bohrRawWall (D n) (-b) b
  let bad (n : ℕ) : Set (Fin (D n) → ℝ) :=
    {s | ∃ i, (D n : ℝ)^(-5/8 : ℝ) < |s i - classicalLocation hlam i|}
  have hB (n : ℕ) : MeasurableSet (B n) := bohr_raw_wall_measurable _ _ _
  have hCond (n : ℕ) : μ n = ProbabilityTheory.cond (σ n) (B n) :=
    (bohr_global_raw_condition_on_wall (D n) V (bohrRawPotential q) (-b) b
      (bohr_c4_global_potential_properties hlam hc).2.2.1 (hz n).1 (hz n).2).symm
  have hdlim : Tendsto (fun n => (D n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hDlim
  have htail : Tendsto (fun n => (D n : ℝ)*Real.exp (-(D n : ℝ)^cRig)) atTop (𝓝 0) := by
    simpa only [Real.rpow_one] using ward_rank_exponential_tail_tendsto hcRig 1 hDlim
  have hbad : ∀ᶠ n in atTop, (σ n).real (bad n) ≤ (D n : ℝ)*Real.exp (-(D n : ℝ)^cRig) := by
    filter_upwards [hDlim.eventually_ge_atTop N₀] with n hn
    let slots (i : Fin (D n)) : Set (Fin (D n) → ℝ) :=
      {s | (D n : ℝ)^(-5/8 : ℝ) < |s i - classicalLocation hlam i|}
    have hslot (i : Fin (D n)) : (σ n).real (slots i) ≤ Real.exp (-(D n : ℝ)^cRig) := by
      have h := hN₀ (D n) hn i
      change (orderedGibbsLaw 2 V (D n)).real _ ≤ _ at h
      have hLaw : orderedGibbsLaw 2 V (D n) = σ n :=
        BohrBeyOrdered.eq22_law (Nat.zero_lt_of_lt i.isLt) V
      rw [hLaw] at h
      refine (measureReal_mono (s₂ := _) ?_).trans h
      intro s hs
      have hr : (1 : ℝ) ≤ (min (i.val+1) (D n+1-(i.val+1)) : ℕ) := by
        exact_mod_cast le_min (show 1 ≤ i.val+1 by omega)
          (show 1 ≤ D n+1-(i.val+1) by omega)
      have hrad : (D n : ℝ)^(-(2/3:ℝ)+1/24) *
          ((min (i.val+1) (D n+1-(i.val+1)) : ℕ):ℝ)^(-(1/3):ℝ) ≤ (D n : ℝ)^(-5/8 : ℝ) := by
        rw [show -(2/3 : ℝ)+1/24 = -5/8 by norm_num]
        exact mul_le_of_le_one_right (by positivity)
          (Real.rpow_le_one_of_one_le_of_nonpos hr (by norm_num))
      exact hrad.trans_lt hs
    have he : bad n = ⋃ i, slots i := by
      ext s
      simp [bad, slots]
    calc
      (σ n).real (bad n) = (σ n).real (⋃ i, slots i) := by rw [he]
      _ ≤ ∑ i, (σ n).real (slots i) := measureReal_iUnion_fintype_le slots
      _ ≤ ∑ _ : Fin (D n), Real.exp (-(D n : ℝ)^cRig) := Finset.sum_le_sum fun i _ => hslot i
      _ = _ := by simp
  have hmargin : 0 < b-a := sub_pos.mpr (bohr_raw_radius_lt_wall hlam).2.1
  have hsmall : Tendsto (fun n => (D n : ℝ)^(-5/8 : ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, neg_div] using
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 5/8)).comp hdlim
  have hwall : ∀ᶠ n in atTop, (B n)ᶜ ⊆ bad n := by
    filter_upwards [hsmall.eventually_lt_const hmargin] with n hn s hs
    have hnot : ¬ ∀ i, s i ∈ Icc (-b) b := hs
    obtain ⟨i,hi⟩ := not_forall.mp hnot
    have hab : b < |s i| := lt_of_not_ge (fun h => hi (abs_le.mp h))
    have ht : |s i| ≤ |s i-classicalLocation hlam i| + |classicalLocation hlam i| := by
      simpa only [sub_add_cancel] using abs_add_le (s i-classicalLocation hlam i)
        (classicalLocation hlam i)
    exact ⟨i, by linarith [(raw_locations hlam i).1]⟩
  refine ⟨cRig,hcRig,?_⟩
  filter_upwards [hbad,hwall,htail.eventually_le_const (by norm_num : (0 : ℝ)<1/2)] with n hn hw ht
  have hhalf : (1/2 : ℝ) ≤ (σ n).real (B n) := by
    have hsum := probReal_add_probReal_compl (μ := σ n) (hB n)
    have hle := (measureReal_mono (μ := σ n) hw).trans (hn.trans ht)
    linarith
  have hinv : ((σ n).real (B n))⁻¹ ≤ 2 := by
    apply (inv_le_comm₀ (by linarith : 0 < (σ n).real (B n)) (by norm_num : (0 : ℝ) < 2)).mpr
    norm_num
    exact hhalf
  change (μ n).real (bad n) ≤ _
  rw [hCond, Measure.real,
    ProbabilityTheory.cond_apply (hB n), ENNReal.toReal_mul, ENNReal.toReal_inv]
  exact mul_le_mul hinv ((measureReal_mono (μ := σ n) inter_subset_right).trans hn)
    measureReal_nonneg (by norm_num)

theorem ward_uniform_rank_rigidity (bey : BeyTheorem24)
    {lam : ℝ} (hlam : 0 < lam) (D : ℕ → ℕ) (hD : ∀ n, 2 ≤ D n)
    (hDlim : Tendsto D atTop atTop) :
    let q := canonicalHeatQ lam
    let b := bohrRawWallScale q * bohrRawWallFactor q
    let μ (n : ℕ) := bohrRawSpectrumLaw (D n) (bohrRawPotential q) (-b) b
    Tendsto (fun n => (μ n).real {s | ∃ i,
      (D n : ℝ)^(-5/8 : ℝ) < |s i - classicalLocation hlam i|}) atTop (𝓝 0) := by
  intro q b μ
  obtain ⟨c,hc,htail⟩ := ward_uniform_rank_rigidity_tail bey hlam D hD hDlim
  refine squeeze_zero_norm' ?_
    (by simpa only [mul_zero,Real.rpow_one] using
      (ward_rank_exponential_tail_tendsto hc 1 hDlim).const_mul 2)
  filter_upwards [htail] with n hn
  simpa only [Real.norm_of_nonneg measureReal_nonneg] using hn

/-- In the actual corrected source, the probability of exceeding the
two-sided clipping-rank budget tends to zero. -/
theorem ward_clipped_rank_on_native_wall (bey : BeyTheorem24)
    {lam b₀ : ℝ} (hlam : 0 < lam) (hb₀ : 0 < b₀)
    (D : ℕ → ℕ) (hD : ∀ n, 2 ≤ D n) (hDlim : Tendsto D atTop atTop) :
    let q := canonicalHeatQ lam
    let b := bohrRawWallScale q * bohrRawWallFactor q
    let a := bohrRawRadius lam
    let μ (n : ℕ) := bohrRawSpectrumLaw (D n) (bohrRawPotential q) (-b) b
    let y (n : ℕ) := hardBohrLatentSpectrum (μ n) id a
      (bohrAnnularModeAmplitude lam b₀) (bohrWardModeClipPrice lam) (bohrWardMode lam)
    ∃ K : ℝ, 0 ≤ K ∧ Tendsto (fun n => (μ n).real {s |
      K * (D n : ℝ)^(1/12 : ℝ) < (wardClippedIndices a (y n s)).card}) atTop (𝓝 0) := by
  intro q b a μ y
  haveI (n : ℕ) : IsProbabilityMeasure (μ n) :=
    (bohr_soft_actual_raw_spacing_normalized (hD n) (Real.exp_pos _)
      (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hlam))).1
  obtain ⟨_,S,hS,hshift⟩ := ward_latent_ordered_wall hlam hb₀ D hD hDlim
  obtain ⟨K,hK,hrank⟩ := ward_clipped_rank_of_uniform_location_bound hlam
    (C := S+1) (by positivity) D hD hDlim
  refine ⟨K,hK,squeeze_zero_norm' ?_ (ward_uniform_rank_rigidity bey hlam D hD hDlim)⟩
  filter_upwards [hshift, hrank] with n hs hr
  rw [Real.norm_of_nonneg measureReal_nonneg]
  apply ENNReal.toReal_mono (measure_ne_top (μ n) _)
  apply measure_mono_ae
  filter_upwards [hs] with s hS' hbad
  by_contra hgood
  have hRaw (i : Fin (D n)) : |s i - classicalLocation hlam i| ≤ (D n : ℝ)^(-5/8 : ℝ) :=
    le_of_not_gt (fun h => hgood ⟨i,h⟩)
  have hd : 1 ≤ (D n : ℝ) := by
    exact_mod_cast (le_trans (by norm_num : 1 ≤ (2 : ℕ)) (hD n))
  have he (i : Fin (D n)) : |y n s i - classicalLocation hlam i| ≤
      (S+1)*(D n : ℝ)^(-5/8 : ℝ) := by
    calc
      _ ≤ |y n s i - s i| + |s i - classicalLocation hlam i| := by
        simpa only [sub_add_sub_cancel] using abs_add_le (y n s i - s i)
          (s i - classicalLocation hlam i)
      _ ≤ S * (D n : ℝ)^(-5/8 : ℝ) + (D n : ℝ)^(-5/8 : ℝ) :=
        add_le_add ((hS'.2.2 i).trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hd (by norm_num)) hS)) (hRaw i)
      _ = _ := by ring
  exact (not_lt_of_ge (hr _ he)) hbad

/-- One good event supplies the old energy prices, the PLUS splitting
and the two-sided clipping-rank bound on the same pair of draws. -/
theorem ward_dark_plus_good_draw (bey : BeyTheorem24)
    {lam b₀ C Φ : ℝ} (hlam : 0 < lam) (hb₀ : 0 < b₀) (hC : 0 < C) (hΦ : 0 < Φ)
    (D : ℕ → ℕ) (hD : ∀ n, 2 ≤ D n) (hDlim : Tendsto D atTop atTop) :
    let q := canonicalHeatQ lam
    let b := bohrRawWallScale q * bohrRawWallFactor q
    let a := bohrRawRadius lam
    let μ (n : ℕ) := bohrRawSpectrumLaw (D n) (bohrRawPotential q) (-b) b
    let y (n : ℕ) := hardBohrLatentSpectrum (μ n) id a
      (bohrAnnularModeAmplitude lam b₀) (bohrWardModeClipPrice lam) (bohrWardMode lam)
    let E (n : ℕ) (s : Fin (D n) → ℝ) := hardBohrEnergy a C (y n s)
    ∃ K : ℝ, 0 ≤ K ∧ Tendsto (fun n => ((μ n).prod plusBohrSplitMeasure).real
      {w | ¬ (w.2 ∈ Icc (1 : ℝ) 2 ∧ Function.Injective (plusBohrEnergy (E n w.1) Φ w.2) ∧
        (∀ i, E n w.1 i ∈ Icc 0 (2*C)) ∧
        (∀ i, y n w.1 i ∈ Ioo (-a) a →
          0 < E n w.1 i ∧ ∀ j, E n w.1 j = E n w.1 i → j = i) ∧
        ((wardClippedIndices a (y n w.1)).card : ℝ) ≤ K * (D n : ℝ)^(1/12 : ℝ))})
      atTop (𝓝 0) := by
  intro q b a μ y E
  haveI (n : ℕ) : IsProbabilityMeasure (μ n) :=
    (bohr_soft_actual_raw_spacing_normalized (hD n) (Real.exp_pos _)
      (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hlam))).1
  obtain ⟨K,hK,hrank⟩ := ward_clipped_rank_on_native_wall bey hlam hb₀ D hD hDlim
  have hspec := ward_dark_plus_spectral_draw hlam hb₀ hC hΦ D hD hDlim
  refine ⟨K,hK,squeeze_zero_norm' ?_ hrank⟩
  filter_upwards [hspec] with n hn
  rw [Real.norm_of_nonneg measureReal_nonneg]
  let bad : Set (Fin (D n) → ℝ) :=
    {s | K * (D n : ℝ)^(1/12 : ℝ) < (wardClippedIndices a (y n s)).card}
  have hf := measurePreserving_fst (μ := μ n) (ν := plusBohrSplitMeasure)
  apply ENNReal.toReal_mono (measure_ne_top (μ n) bad)
  refine (measure_mono_ae (t := Prod.fst ⁻¹' bad) ?_).trans (hf.measure_preimage_le bad)
  filter_upwards [hn] with w hw hbad
  exact lt_of_not_ge (fun h => hbad ⟨hw.1,hw.2.1,hw.2.2.1,hw.2.2.2,h⟩)

#print axioms ward_clipped_rank_of_uniform_location_bound
#print axioms ward_rank_exponential_tail_tendsto
#print axioms ward_uniform_rank_rigidity_tail
#print axioms ward_uniform_rank_rigidity
#print axioms ward_clipped_rank_on_native_wall
#print axioms ward_dark_plus_good_draw

end SixBirdsBH.Replica.Gravitational
