import SixBirdsBH.Replica.Gravitational.BohrRrvComparison
import SixBirdsBH.Replica.Gravitational.BohrWienerProcess

/-! Compare the two upper raw levels jointly by applying the published
edge law to a single test of the two reflected ranks. -/

noncomputable section
open Filter Function MeasureTheory Real Set
open scoped Topology

namespace SixBirdsBH.Replica.Gravitational
open BohrBeyEdgeComparison BohrBeyRigidity BohrBeyEquilibrium BohrRrvComparison BohrGaussianEquilibrium
open BohrThermalEmissionContinuumReturn

abbrev BohrEdgePair := Fin 2 → ℝ

def bohrEdgePairScale : ℝ := Real.pi^(2/3 : ℝ)

def bohrReflectedPair {D : ℕ} (hD : 2 ≤ D) (x : Fin D → ℝ) : BohrEdgePair :=
  fun i => bohrEdgePairScale * (D : ℝ)^(2/3 : ℝ) * x (i.castLE hD)

theorem bohr_reflected_pair_measurable {D : ℕ} (hD : 2 ≤ D) :
    Measurable (bohrReflectedPair hD) :=
  measurable_pi_lambda _ fun _ => measurable_const.mul (measurable_pi_apply _)

def bohrCenteredPair {D : ℕ} (hD : 2 ≤ D) (γ : Fin D → ℝ) (x : Fin D → ℝ) : BohrEdgePair :=
  fun i => bohrEdgePairScale * (D : ℝ)^(2/3 : ℝ) * (x (i.castLE hD)-γ (i.castLE hD))

theorem bohr_centered_pair_measurable {D : ℕ} (hD : 2 ≤ D) (γ : Fin D → ℝ) :
    Measurable (bohrCenteredPair hD γ) :=
  measurable_pi_lambda _ fun _ => measurable_const.mul ((measurable_pi_apply _).sub_const _)

def bohrCenteredPairLaw {D : ℕ} (hD : 2 ≤ D) (γ : Fin D → ℝ)
    (P : ProbabilityMeasure (Fin D → ℝ)) : ProbabilityMeasure BohrEdgePair :=
  P.map (bohr_centered_pair_measurable hD γ).aemeasurable

/-- BEY (2.9) on the first two ranks together, with the two
published rank-dependent factors converted to the physical scale. -/
theorem bohr_joint_centered_comparison (bey : BeyTheorem21)
    {V ρ W σ : ℝ → ℝ} {μ ν : ProbabilityMeasure ℝ} {B C : ℝ}
    (hV : RegularPotential V ρ μ 0 B) (hρ : LeftNormalized ρ B)
    (hW : RegularPotential W σ ν 0 C) (hσ : LeftNormalized σ C)
    {γ δ : ∀ D, Fin D → ℝ} (hγ : ClassicalRanks μ B γ) (hδ : ClassicalRanks ν C δ)
    (D : ℕ → ℕ) (hD : ∀ n, 2 ≤ D n) (hDlim : Tendsto D atTop atTop)
    (P Q : ∀ n, ProbabilityMeasure (Fin (D n) → ℝ))
    (hP : ∀ n, (P n : Measure _) = orderedGibbsLaw 2 V (D n))
    (hQ : ∀ n, (Q n : Measure _) = orderedGibbsLaw 2 W (D n))
    {L : ProbabilityMeasure BohrEdgePair}
    (hQlim : Tendsto (fun n => bohrCenteredPairLaw (hD n) (δ (D n)) (Q n)) atTop (𝓝 L)) :
    Tendsto (fun n => bohrCenteredPairLaw (hD n) (γ (D n)) (P n)) atTop (𝓝 L) := by
  apply BohrEdgeCentering.tendsto_of_smooth_comparison hQlim
  intro f hf hfc
  let r (i : Fin 2) := (i.val+1 : ℝ)^(1/3 : ℝ)
  have hr (i : Fin 2) : r i ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
  have hk : bohrEdgePairScale ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
  let e : BohrEdgePair ≃ₜ BohrEdgePair := Homeomorph.piCongrRight fun i =>
    Homeomorph.mulLeft₀ (bohrEdgePairScale/r i) (div_ne_zero hk (hr i))
  let O (v : BohrEdgePair) := f (e v)
  have he (v : BohrEdgePair) (i : Fin 2) : e v i = (bohrEdgePairScale/r i) * v i := rfl
  have hd : ContDiff ℝ 1 e := by
    change ContDiff ℝ 1 (fun v => e v)
    simp only [contDiff_pi, he]
    exact fun i => contDiff_const.mul (contDiff_apply ℝ ℝ i)
  have hOc : HasCompactSupport O := hfc.comp_homeomorph e
  obtain ⟨χ,hχ,law⟩ := bey 2 (by norm_num) V ρ μ B hV hρ W σ ν C hW hσ γ δ hγ hδ
    (1/5) (by norm_num)
  obtain ⟨M,_,hM⟩ := law 2 two_pos O (hf.comp hd) hOc
  have hdim : Tendsto (fun n => (D n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hDlim
  have hvanish : Tendsto (fun n => M*(D n:ℝ)^(-χ)) atTop (𝓝 0) := by
    simpa only [mul_zero] using ((tendsto_rpow_neg_atTop hχ).comp hdim).const_mul M
  apply squeeze_zero_norm' _ hvanish
  filter_upwards [((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/5)).comp hdim).eventually_ge_atTop (2:ℝ)]
    with n hn
  let ranks : Fin 2 ↪ Fin (D n) := ⟨Fin.castLE (hD n), Fin.castLE_injective (hD n)⟩
  have hmono : StrictMono ranks := fun _ _ h => h
  have hfit (i : Fin 2) : ((ranks i).val+1:ℝ) ≤ (D n:ℝ)^(1/5:ℝ) := by
    have h : ((ranks i).val+1:ℝ) ≤ 2 := by
      change (i.val+1:ℝ) ≤ 2
      exact_mod_cast (show i.val+1 ≤ 2 from i.isLt)
    exact h.trans hn
  have H := hM (D n) ranks hmono hfit
  have hnorm (x z : Fin (D n) → ℝ) :
      e (fun i => (D n:ℝ)^(2/3:ℝ)*((ranks i).val+1:ℝ)^(1/3:ℝ)*
        (x (ranks i)-z (ranks i))) = bohrCenteredPair (hD n) z x := by
    funext i
    rw [he]
    change bohrEdgePairScale/r i*((D n:ℝ)^(2/3:ℝ)*r i*
      (x (ranks i)-z (ranks i))) =
        bohrEdgePairScale*(D n:ℝ)^(2/3:ℝ)*(x (ranks i)-z (ranks i))
    field_simp [hr i]
  have hint (T : ProbabilityMeasure (Fin (D n) → ℝ)) (z : Fin (D n) → ℝ) :
      (∫ x, f x ∂(bohrCenteredPairLaw (hD n) z T : Measure BohrEdgePair)) =
        (∫ x, f (bohrCenteredPair (hD n) z x) ∂(T : Measure (Fin (D n) → ℝ))) :=
    integral_map (bohr_centered_pair_measurable (hD n) z).aemeasurable hf.continuous.aestronglyMeasurable
  rw [Real.norm_eq_abs, hint, hint, hP, hQ]
  simpa only [O, hnorm] using H

private theorem hermite_pair_measurable {D : ℕ} (hD : 2 ≤ D) :
    Measurable (hermiteEdges hD) :=
  measurable_pi_lambda _ fun _ => measurable_const.mul (measurable_const.sub (measurable_pi_apply _))

private theorem hermite_reference_pair_identity {D : ℕ} (hD : 2 ≤ D) :
    let hd : 0 < D := Nat.zero_lt_two.trans_le hD
    (gaussianReferenceLaw D hd).map (bohr_reflected_pair_measurable hD).aemeasurable =
      (hermiteProb D hd).map (hermite_pair_measurable hD).aemeasurable := by
  intro hd
  have hf : Measurable (hermiteToReference (D := D)) := by
    unfold hermiteToReference BohrBeyReflection.reflectedPoints
    exact measurable_pi_lambda _ fun i =>
      measurable_const.mul (measurable_const.sub (measurable_pi_apply i.rev))
  apply Subtype.ext
  change Measure.map (bohrReflectedPair hD) (gaussianReferenceLaw D hd : Measure _) =
    Measure.map (hermiteEdges hD) (hermiteLaw 2 D)
  rw [← hermite_to_reference hd, Measure.map_map (bohr_reflected_pair_measurable hD) hf]
  congr 1
  funext x i
  simp only [Function.comp_apply, bohrReflectedPair, hermiteEdges, hermiteToReference,
    BohrBeyReflection.reflectedPoints, bohrEdgePairScale]
  have hsqrt : Real.sqrt (D:ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast hd)).ne'
  have hh (t : ℝ) : leftScale/(2*Real.sqrt (D:ℝ))*(2*Real.sqrt (D:ℝ)-t) =
      leftScale*(1-t/(2*Real.sqrt (D:ℝ))) := by
    field_simp [hsqrt]
  rw [hh, rrv_edge_coordinate hd]

/-- Both reference ranks converge jointly to the eigenvalues on one
standard Brownian path, in the same normalization as the old wall. -/
theorem rrv_reference_joint_limit (rrv : RrvTheorem11)
    {Ω : Type} [MeasurableSpace Ω] (μ : ProbabilityMeasure Ω) (B : ℝ → Ω → ℝ)
    (hB : StandardBrownian (μ : Measure Ω) B)
    (D : ℕ → ℕ) (hD : ∀ n, 2 ≤ D n) (hDlim : Tendsto D atTop atTop) :
    ∃ (L : ℕ → Ω → ℝ) (hL : ∀ j, Measurable (L j)),
      (∀ᵐ ω ∂(μ : Measure Ω), AirySpectrum 2 (fun t => B t ω) (fun j => L j ω)) ∧
      Tendsto (fun n => (gaussianReferenceLaw (D n) (Nat.zero_lt_two.trans_le (hD n))).map
        (bohr_reflected_pair_measurable (hD n)).aemeasurable) atTop
        (𝓝 (μ.map ((measurable_pi_lambda _ fun i : Fin 2 => hL i.val).aemeasurable))) := by
  obtain ⟨L,hL,hSpec,hlim⟩ := rrv 2 (by norm_num) μ B hB hermiteProb (fun _ _ => rfl)
  refine ⟨L,hL,hSpec,?_⟩
  have hDsub : Tendsto (fun n => D n-2) atTop atTop := by
    refine tendsto_atTop.mpr fun k => ?_
    filter_upwards [hDlim.eventually_ge_atTop (k+2)] with n hn
    omega
  apply ((hlim 2 two_pos).comp hDsub).congr
  intro n
  let ref (k : ℕ) := (hermiteProb (k+2) (by omega)).map
    (hermite_pair_measurable (show 2 ≤ k+2 by omega)).aemeasurable
  have he (d : ℕ) (h : 2 ≤ d) : ref (d-2) =
        (hermiteProb d (Nat.zero_lt_two.trans_le h)).map (hermite_pair_measurable h).aemeasurable := by
    generalize hk : d-2 = k
    have hd : k+2 = d := hk ▸ Nat.sub_add_cancel h
    clear hk
    subst d
    rfl
  exact (he (D n) (hD n)).trans (hermite_reference_pair_identity (hD n)).symm

private theorem centered_pair_eq_translate {D : ℕ} (hD : 2 ≤ D) (γ : Fin D → ℝ)
    (P : ProbabilityMeasure (Fin D → ℝ)) :
    bohrCenteredPairLaw hD γ P =
      BohrEdgeCentering.translate (P.map (bohr_reflected_pair_measurable hD).aemeasurable)
        (-bohrReflectedPair hD γ) := by
  apply Subtype.ext
  change Measure.map (bohrCenteredPair hD γ) (P : Measure _) =
    Measure.map (fun x : BohrEdgePair => x + -bohrReflectedPair hD γ)
      (Measure.map (bohrReflectedPair hD) (P : Measure _))
  rw [Measure.map_map (show Measurable (fun x : BohrEdgePair => x + -bohrReflectedPair hD γ) by
    fun_prop) (bohr_reflected_pair_measurable hD)]
  congr 1
  funext x i
  change bohrEdgePairScale * (D : ℝ)^(2/3 : ℝ) * (x (i.castLE hD)-γ (i.castLE hD)) =
    bohrEdgePairScale * (D : ℝ)^(2/3 : ℝ) * x (i.castLE hD) +
      -(bohrEdgePairScale * (D : ℝ)^(2/3 : ℝ) * γ (i.castLE hD))
  ring

private def limitingRankPair : BohrEdgePair :=
  fun i => bohrEdgePairScale * (3*(i.val+1:ℝ)/2)^(2/3:ℝ)

private theorem gaussian_pair_shift (D : ℕ → ℕ) (hD : ∀ n, 2 ≤ D n)
    (hDlim : Tendsto D atTop atTop) :
    Tendsto (fun n => bohrReflectedPair (hD n) (gaussianReferenceRank (D n)))
      atTop (𝓝 limitingRankPair) := by
  obtain ⟨R,hR,hρ⟩ := reflected_edge_shape
  apply tendsto_pi_nhds.mpr
  intro i
  let γ (n : ℕ) := gaussianReferenceRank (D n) (i.castLE (hD n))
  have hrank := BohrEdgeMass.fixed_rank_center_of_shape (k := (i.val+1:ℝ))
    gaussian_reference_regular.endpoints (by positivity)
    gaussian_reference_regular.density_continuous gaussian_reference_regular.interior
    hR hρ D hDlim γ ?_
  · change Tendsto (fun n => bohrEdgePairScale * (D n:ℝ)^(2/3:ℝ) * γ n)
      atTop (𝓝 (bohrEdgePairScale * (3*(i.val+1:ℝ)/2)^(2/3:ℝ)))
    simpa only [mul_assoc] using hrank.const_mul bohrEdgePairScale
  · apply Eventually.of_forall
    intro n
    exact ⟨(gaussian_reference_rank (D n) (i.castLE (hD n))).1,
      gaussian_reference_rank_interval (D n) (i.castLE (hD n))⟩

private def selectedPairRanks {lam : ℝ} (hlam : 0 < lam) (d : ℕ) (i : Fin d) : ℝ :=
  BohrEdgeMass.reflectedLocation hlam (i.val+1) d (Nat.succ_pos _)

private theorem selected_pair_shift {lam : ℝ} (hlam : 0 < lam)
    (D : ℕ → ℕ) (hD : ∀ n, 2 ≤ D n) (hDlim : Tendsto D atTop atTop) :
    Tendsto (fun n => bohrReflectedPair (hD n) (selectedPairRanks hlam (D n)))
      atTop (𝓝 limitingRankPair) := by
  apply tendsto_pi_nhds.mpr
  intro i
  change Tendsto (fun n => bohrEdgePairScale * (D n:ℝ)^(2/3:ℝ) *
    BohrEdgeMass.reflectedLocation hlam (i.val+1) (D n) (Nat.succ_pos _))
      atTop (𝓝 (bohrEdgePairScale * (3*(i.val+1:ℝ)/2)^(2/3:ℝ)))
  have h := BohrEdgeMass.selected_fixed_rank_center hlam (k := i.val+1) (Nat.succ_pos _) D hDlim
  simpa only [Nat.cast_add, Nat.cast_one, mul_assoc] using h.const_mul bohrEdgePairScale

def bohrRawEdgePair (lam : ℝ) {D : ℕ} (hD : 2 ≤ D) (x : Fin D → ℝ) : BohrEdgePair :=
  fun i => (bohrEdgePairScale * bohrRawQEdgeScale lam) * (D : ℝ)^(2/3 : ℝ) *
    (bohrRawRadius lam - x (i.castLE hD).rev)

theorem bohr_raw_edge_pair_measurable (lam : ℝ) {D : ℕ} (hD : 2 ≤ D) :
    Measurable (bohrRawEdgePair lam hD) :=
  measurable_pi_lambda _ fun _ => measurable_const.mul (measurable_const.sub (measurable_pi_apply _))

theorem bohr_raw_edge_pair_second (lam : ℝ) {D : ℕ} (hD : 2 ≤ D) (x : Fin D → ℝ) :
    bohrRawEdgePair lam hD x 1 = bohrRawSecondEdge lam bohrEdgePairScale hD x := by
  have hi : ((1 : Fin 2).castLE hD).rev = bohrTopDiary hD 0 := by
    apply Fin.ext
    change D - (1+1) = D - 2 + 0
    omega
  simp only [bohrRawEdgePair, bohrRawSecondEdge, hardBohrAnalysisScale, hi]

/-- On one continuation, all polynomially rescaled wall losses vanish,
and the same losses bound the paired readout in total variation. -/
def bohrJointWallTransfer {lam : ℝ} (hlam : 0 < lam)
    (D : ℕ → ℕ) (hD : ∀ n, 2 ≤ D n)
    (P : ∀ n, ProbabilityMeasure (Fin (D n) → ℝ)) : Prop :=
  let q := canonicalHeatQ lam
  let b := bohrRawWallScale q * bohrRawWallFactor q
  ∃ (c : ℝ) (hc : 0 < c),
    let R n := selectedGlobalLaw hlam hc (Nat.zero_lt_two.trans_le (hD n))
    let loss n := (R n : Measure _).real (bohrRawWall (D n) (-b) b)ᶜ
    (∀ p : ℝ, Tendsto (fun n => (D n : ℝ)^p * loss n) atTop (𝓝 0)) ∧
      ∀ n (S : Set BohrEdgePair), MeasurableSet S →
        |(Measure.map (bohrRawEdgePair lam (hD n)) (P n : Measure _)).real S -
          (Measure.map (bohrRawEdgePair lam (hD n)) (R n : Measure _)).real S| ≤ 2 * loss n

private theorem bohr_joint_wall_transfer_of_conditioning {lam : ℝ} (hlam : 0 < lam)
    (D : ℕ → ℕ) (hD : ∀ n, 2 ≤ D n)
    (P : ∀ n, ProbabilityMeasure (Fin (D n) → ℝ)) (c : ℝ) (hc : 0 < c) :
    let q := canonicalHeatQ lam
    let b := bohrRawWallScale q * bohrRawWallFactor q
    let R n := selectedGlobalLaw hlam hc (Nat.zero_lt_two.trans_le (hD n))
    let W n := bohrRawWall (D n) (-b) b
    (∀ p : ℝ, Tendsto (fun n => (D n : ℝ)^p * (R n : Measure _).real (W n)ᶜ)
      atTop (𝓝 0)) →
    (∀ n, (P n : Measure _) = ProbabilityTheory.cond (R n : Measure _) (W n)) →
    bohrJointWallTransfer hlam D hD P := by
  intro q b R W hLoss hCond
  refine ⟨c,hc,hLoss,?_⟩
  intro n S hS
  let X := bohrRawEdgePair lam (hD n)
  change |(Measure.map X (P n : Measure _)).real S -
    (Measure.map X (R n : Measure _)).real S| ≤ 2 * (R n : Measure _).real (W n)ᶜ
  have hmass : (R n : Measure (Fin (D n) → ℝ)) (W n) ≠ 0 := by
    intro hz
    have hzero : (P n : Measure (Fin (D n) → ℝ)) = 0 :=
      (hCond n).trans (ProbabilityTheory.cond_eq_zero_of_meas_eq_zero hz)
    have h := congrArg (fun m : Measure (Fin (D n) → ℝ) => m univ) hzero
    change (P n : Measure (Fin (D n) → ℝ)) univ = 0 at h
    have hfalse : (1 : ENNReal) = 0 := by rwa [measure_univ] at h
    exact one_ne_zero hfalse
  rw [hCond n]
  exact conditioned_readout_event_error (R n : Measure (Fin (D n) → ℝ))
    (bohr_raw_wall_measurable (D n) (-b) b) hmass (bohr_raw_edge_pair_measurable lam (hD n)) hS

/-- The auxiliary global ordered law, followed by its actual compact
wall condition, has the full two-coordinate stochastic Airy limit. -/
theorem rrv_original_wall_joint_limit (bey : BeyTheorem21)
    (rigidity : BeyTheorem24) (rrv : RrvTheorem11) {Ω : Type} [MeasurableSpace Ω]
    (μ : ProbabilityMeasure Ω) (B : ℝ → Ω → ℝ)
    (hB : StandardBrownian (μ : Measure Ω) B) {lam : ℝ} (hlam : 0 < lam)
    (D : ℕ → ℕ) (hD : ∀ n, 2 ≤ D n) (hDlim : Tendsto D atTop atTop) :
    let q := canonicalHeatQ lam
    let b := bohrRawWallScale q * bohrRawWallFactor q
    let P (n : ℕ) : ProbabilityMeasure (Fin (D n) → ℝ) :=
      ⟨bohrRawSpectrumLaw (D n) (bohrRawPotential q) (-b) b,
        (bohr_soft_actual_raw_spacing_normalized (hD n) (Real.exp_pos _)
          (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hlam))).1⟩
    ∃ (L : ℕ → Ω → ℝ) (hL : ∀ j, Measurable (L j)),
      (∀ᵐ ω ∂(μ : Measure Ω), AirySpectrum 2 (fun t => B t ω) (fun j => L j ω)) ∧
      Tendsto (fun n => (P n).map (bohr_raw_edge_pair_measurable lam (hD n)).aemeasurable)
        atTop (𝓝 (μ.map ((measurable_pi_lambda _ fun i : Fin 2 => hL i.val).aemeasurable))) ∧
      bohrJointWallTransfer hlam D hD P := by
  intro q b P
  obtain ⟨L,hL,hSpec,hRef⟩ := rrv_reference_joint_limit rrv μ B hB D hD hDlim
  refine ⟨L,hL,hSpec,?_⟩
  let Airy := μ.map ((measurable_pi_lambda _ fun i : Fin 2 => hL i.val).aemeasurable)
  let Q (n : ℕ) := gaussianReferenceLaw (D n) (Nat.zero_lt_two.trans_le (hD n))
  have hQ (n : ℕ) : (Q n : Measure _) = orderedGibbsLaw 2 gaussianReferencePotential (D n) :=
    gaussian_reference_eq22 (D n) (Nat.zero_lt_two.trans_le (hD n))
  have hQlim : Tendsto (fun n => bohrCenteredPairLaw (hD n)
      (gaussianReferenceRank (D n)) (Q n)) atTop
      (𝓝 (BohrEdgeCentering.translate Airy (-limitingRankPair))) := by
    refine (BohrEdgeCentering.translation_limit hRef (gaussian_pair_shift D hD hDlim).neg).congr ?_
    intro n
    exact (centered_pair_eq_translate (hD n) (gaussianReferenceRank (D n)) (Q n)).symm
  obtain ⟨c,hc,_,_,hraw,hreg,hedge⟩ := BohrBeyReflection.selected_joint_regular hlam
  let a := bohrRawRadius lam
  let s := bohrRawQEdgeScale lam
  let V := bohrC4GlobalPotential q c
  let R (n : ℕ) := selectedGlobalLaw hlam hc (Nat.zero_lt_two.trans_le (hD n))
  have hs : 0 < s := (bohr_raw_q_reflected_edge hlam).1
  have hr (n : ℕ) : Measurable (BohrBeyReflection.reflectedPoints (D := D n) a s) := by
    unfold BohrBeyReflection.reflectedPoints
    exact measurable_pi_lambda _ fun i =>
      measurable_const.mul (measurable_const.sub (measurable_pi_apply i.rev))
  let G (n : ℕ) := (R n).map (hr n).aemeasurable
  have hG (n : ℕ) : (G n : Measure _) =
      orderedGibbsLaw 2 (fun y => V (a-y/s)) (D n) := by
    change Measure.map (BohrBeyReflection.reflectedPoints a s) (bohrGlobalRawLaw (D n) V) = _
    rw [BohrBeyReflection.reflect_law a hs hraw.smooth.continuous]
    exact (BohrBeyOrdered.eq22_law (Nat.zero_lt_two.trans_le (hD n)) _).symm
  have hγ : ClassicalRanks (BohrBeyEquilibrium.reflectProb a s (qLaw hlam))
      (2*a*s) (selectedPairRanks hlam) :=
    fun _ i => BohrBeyReflection.reflected_measure_rank hlam i
  have hcenter := bohr_joint_centered_comparison bey hreg hedge gaussian_reference_regular
    reflected_edge_shape hγ gaussian_reference_rank D hD hDlim G Q hG hQ hQlim
  have H := BohrEdgeCentering.translation_limit hcenter (selected_pair_shift hlam D hD hDlim)
  rw [BohrEdgeCentering.cancel_shift] at H
  have hGlobal : Tendsto (fun n => (R n).map
      (bohr_raw_edge_pair_measurable lam (hD n)).aemeasurable) atTop (𝓝 Airy) := by
    refine H.congr fun n => ?_
    rw [centered_pair_eq_translate, BohrEdgeCentering.cancel_shift]
    apply Subtype.ext
    change Measure.map (bohrReflectedPair (hD n))
      (Measure.map (BohrBeyReflection.reflectedPoints a s) (R n : Measure _)) =
        Measure.map (bohrRawEdgePair lam (hD n)) (R n : Measure _)
    rw [Measure.map_map (bohr_reflected_pair_measurable (hD n)) (hr n)]
    congr 1
    funext x i
    change bohrEdgePairScale * (D n : ℝ)^(2/3 : ℝ) *
      (s*(a-x (i.castLE (hD n)).rev)) = _
    unfold bohrRawEdgePair
    ring
  let γ (d : ℕ) (i : Fin d) := BohrSpectralQuantiles.classicalLocation hlam i
  have hClass : ∀ d i, γ d i ∈ Icc (-a) a ∧
      (qLaw hlam : Measure ℝ).real (Iic (γ d i)) = (i.val+1:ℝ)/d :=
    fun _ i => ⟨abs_le.mp (BohrSpectralQuantiles.raw_locations hlam i).1,
      qLaw_classical_rank hlam i⟩
  obtain ⟨cRig,hcRig,N₀,hN₀⟩ :=
    rigidity 2 (by norm_num) V _ _ _ _ hraw γ hClass (1/3) (by norm_num)
  have hRig : ∀ᶠ n in atTop, ∀ i, (R n : Measure (Fin (D n) → ℝ)).real
      {x | bohrRawRigidityRadius i < |x i - γ (D n) i|} ≤ Real.exp (-(D n : ℝ)^cRig) := by
    filter_upwards [hDlim.eventually_ge_atTop N₀] with n hn i
    have H := hN₀ (D n) hn i
    change (orderedGibbsLaw 2 V (D n)).real _ ≤ _ at H
    have hLaw : orderedGibbsLaw 2 V (D n) = bohrGlobalRawLaw (D n) V :=
      BohrBeyOrdered.eq22_law (Nat.zero_lt_two.trans_le (hD n)) _
    rw [hLaw,BohrBeyOrdered.eq211_radius] at H
    exact H
  have hZ (n : ℕ) := selected_global_raw_partition (Nat.zero_lt_two.trans_le (hD n)) hlam hc
  have hCond (n : ℕ) : (P n : Measure _) =
      ProbabilityTheory.cond (R n : Measure _) (bohrRawWall (D n) (-b) b) :=
    (bohr_global_raw_condition_on_wall (D n) V (bohrRawPotential q) (-b) b
      (bohr_c4_global_potential_properties hlam hc).2.2.1 (hZ n).1 (hZ n).2).symm
  have hloss (p : ℝ) := bohr_raw_wall_loss_superpolynomial hlam D hDlim R (fun n => γ (D n))
    (fun _ i => (BohrSpectralQuantiles.raw_locations hlam i).1) cRig hcRig hRig p
  have hWeak := conditioned_readout_tendsto R P (fun n => bohrRawWall (D n) (-b) b)
    (fun n => bohr_raw_wall_measurable _ _ _) hCond
    (fun n => bohrRawEdgePair lam (hD n)) (fun n => bohr_raw_edge_pair_measurable lam (hD n))
    Airy (by simpa only [Real.rpow_zero,one_mul] using hloss 0) hGlobal
  exact ⟨hWeak, bohr_joint_wall_transfer_of_conditioning hlam D hD P c hc hloss hCond⟩

theorem native_ward_joint_edge_from_published_laws (bey : BeyTheorem21)
    (rigidity : BeyTheorem24) (rrv : RrvTheorem11) {lam : ℝ} (hlam : 0 < lam)
    (D : ℕ → ℕ) (hD : ∀ n, 2 ≤ D n) (hDlim : Tendsto D atTop atTop) :
    let q := canonicalHeatQ lam
    let b := bohrRawWallScale q * bohrRawWallFactor q
    let P (n : ℕ) : ProbabilityMeasure (Fin (D n) → ℝ) :=
      ⟨bohrRawSpectrumLaw (D n) (bohrRawPotential q) (-b) b,
        (bohr_soft_actual_raw_spacing_normalized (hD n) (Real.exp_pos _)
          (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hlam))).1⟩
    ∃ (L : ℕ → DyadicNoise → ℝ) (hL : ∀ j, Measurable (L j)),
      (∀ᵐ ω ∂dyadicWienerMeasure,
        AirySpectrum 2 (fun t => dyadicWienerPath t ω) (fun j => L j ω)) ∧
      Tendsto (fun n => (P n).map (bohr_raw_edge_pair_measurable lam (hD n)).aemeasurable)
        atTop (𝓝 (ProbabilityMeasure.map ⟨dyadicWienerMeasure, inferInstance⟩
          ((measurable_pi_lambda _ fun i : Fin 2 => hL i.val).aemeasurable))) ∧
      bohrJointWallTransfer hlam D hD P :=
  rrv_original_wall_joint_limit bey rigidity rrv
    ⟨dyadicWienerMeasure, inferInstance⟩ dyadicWienerPath dyadicWienerPath_standard
    hlam D hD hDlim

#print axioms bohr_joint_centered_comparison
#print axioms rrv_reference_joint_limit
#print axioms bohr_raw_edge_pair_second
#print axioms rrv_original_wall_joint_limit
#print axioms native_ward_joint_edge_from_published_laws

end SixBirdsBH.Replica.Gravitational
