import SixBirdsBH.Replica.Gravitational.BohrThermalEmissionContinuumReturn
import SixBirdsBH.Replica.Gravitational.BohrWardModeBounds
import SixBirdsBH.Replica.Gravitational.BohrRrvRayleigh

/-! The native Ward modes and annular coefficients in the hard-wall clipping bound. -/
noncomputable section
namespace SixBirdsBH.Replica.Gravitational
open SixBirdsQGGR Matrix
open Filter MeasureTheory Real Set BohrThermalEmissionContinuumReturn BohrRrvComparison
open SixBirdsBH.Recovery SixBirdsBH.Evaporation SixBirdsBH.Decoding LogicalEmission
open scoped ENNReal Topology Matrix.Norms.L2Operator MatrixOrder ComplexOrder

private theorem bell_fidelity_integrable {S : Type*} [MeasurableSpace S]
    (μ : Measure S) [IsFiniteMeasure μ] (ρ : S → Density (Qubit × Qubit))
    (hf : AEStronglyMeasurable (fun s => Access.bellOverlap (ρ s)) μ) :
    Integrable (fun s => Access.bellOverlap (ρ s)) μ := by
  apply (integrable_const (μ := μ) ‖(bellDensity Qubit).matrix‖).mono' hf
  filter_upwards with s
  have hn := Access.positive_trace_pairing _ _ (bellDensity Qubit).positive (ρ s).positive
  have ht : traceNorm (ρ s).matrix = 1 := by
    rw [traceNorm, CFC.abs_of_nonneg _ (Matrix.nonneg_iff_posSemidef.mpr (ρ s).positive),
      (ρ s).trace_one]
    simp
  rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ Access.bellOverlap (ρ s) from hn)]
  simpa only [ht, mul_one] using
    Scrambling.trace_pair_le_traceNorm (bellDensity Qubit).matrix (ρ s).matrix

/-- On the original clipped ensemble a single interior neighborhood controls both
the Ward series and its derivative, uniformly in dimension and spectral draw. -/
theorem native_ward_clipping_from_wall_limit
    {lam b₀ C_en : ℝ} (hlam : 0 < lam) (hb₀ : 0 < b₀) (hC_en : 0 ≤ C_en)
    (D : ℕ → ℕ) (hD : ∀ n, 2 ≤ D n) (hDlim : Tendsto D atTop atTop)
    (ν_Airy : ProbabilityMeasure ℝ)
    (O : ∀ n, (Fin (D n) → ℝ) → Matrix (Fin (D n)) (Fin (D n)) ℂ)
    (g Ω δ : ℝ) (hδ : 0 ≤ δ)
    (clock : ∀ n, (Fin (D n) → ℝ) → ℕ)
    {K : ∀ n, (Fin (D n) → ℝ) → Type*} [∀ n s, Fintype (K n s)]
    (decoder : ∀ n s,
      let q := canonicalHeatQ lam
      let b := bohrRawWallScale q * bohrRawWallFactor q
      KrausFamily (BohrRadiation
        (hardBohrEnergy (bohrRawRadius lam) C_en
          (hardBohrLatentSpectrum (bohrRawSpectrumLaw (D n) (bohrRawPotential q) (-b) b)
            id (bohrRawRadius lam) (bohrAnnularModeAmplitude lam b₀)
            (bohrWardModeClipPrice lam) (bohrWardMode lam) s))
        (clock n s)) Qubit (K n s)) :
    let q := canonicalHeatQ lam
    let b := bohrRawWallScale q * bohrRawWallFactor q
    let μwall (n : ℕ) : Measure (Fin (D n) → ℝ) :=
      bohrRawSpectrumLaw (D n) (bohrRawPotential q) (-b) b
    let y (n : ℕ) :=
      hardBohrLatentSpectrum (μwall n) id (bohrRawRadius lam)
        (bohrAnnularModeAmplitude lam b₀) (bohrWardModeClipPrice lam) (bohrWardMode lam)
    let F (n : ℕ) (s : Fin (D n) → ℝ) :=
      bohrDiaryFidelity (hardBohrEnergy (bohrRawRadius lam) C_en (y n s)) (O n s) g Ω hδ
        (bohrTopDiary (hD n)) (clock n s) (decoder n s)
    let μwallP (n : ℕ) : ProbabilityMeasure (Fin (D n) → ℝ) :=
      ⟨μwall n, (bohr_soft_actual_raw_spacing_normalized (hD n) (Real.exp_pos _)
        (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hlam))).1⟩
    Tendsto (fun n => (μwallP n).map
      ((measurable_const.mul (measurable_const.sub
        (measurable_pi_apply (bohrTopDiary (hD n) 0)))).aemeasurable :
        AEMeasurable (bohrRawSecondEdge lam (Real.pi ^ (2 / 3 : ℝ)) (hD n))
          (μwallP n : Measure (Fin (D n) → ℝ)))) atTop (𝓝 ν_Airy) →
    ENNReal.ofReal (Real.exp (-430) / 9) ≤ (ν_Airy : Measure ℝ) (Iio (-1)) →
    (∀ n, AEStronglyMeasurable (F n) (μwall n)) →
    ENNReal.ofReal (Real.exp (-430) / 9) ≤ atTop.liminf (fun n =>
      μwall n {s | 2 ≤ Fintype.card {i // hardBohrEnergy (bohrRawRadius lam) C_en (y n s) i = 0}}) ∧
    atTop.limsup (fun n => ∫ s, F n s ∂(μwall n)) ≤ 1 - Real.exp (-430) / 12 := by
  obtain ⟨R,C₀,C₁,CL,hr,hC₀,hC₁,hCL,hL,hφ⟩ := bohr_ward_native_envelopes hlam
  let b := bohrRawWallScale (canonicalHeatQ lam) * bohrRawWallFactor (canonicalHeatQ lam)
  change b < R at hr
  let B₀ (m : ℕ) := C₀ * exp (lam/2*(m+1 : ℝ))
  let B₁ (m : ℕ) := C₁ * (m+1 : ℝ)^2 * exp (lam/2*(m+1 : ℝ))
  let L := bohrWardModeClipPrice lam
  let A := bohrAnnularModeAmplitude lam b₀
  have hs₀ : Summable (fun m => |A m| * (m+1 : ℝ)^2 * L m * B₀ m) :=
    bohr_annular_spatial_price_summable hlam hb₀ L B₀ 2 0 hCL hL (fun m =>
      ⟨by unfold B₀; positivity, by simp only [pow_zero,mul_one]; exact le_rfl⟩)
  have hs₁ : Summable (fun m => |A m| * (m+1 : ℝ)^2 * L m * B₁ m) :=
    bohr_annular_spatial_price_summable hlam hb₀ L B₁ 2 2 hCL hL (fun m =>
      ⟨by unfold B₁; positivity, le_rfl⟩)
  have hmeas (m : ℕ) : Measurable (bohrWardMode lam m) := by
    unfold bohrWardMode
    exact measurable_const.mul
      (((Polynomial.continuous _).measurable.comp (measurable_id.div_const _)).mul
        ((bohr_raw_q_profile_smooth hlam).continuous.measurable.inv))
  have hR : b + (R - b) = R := by ring
  have env (m : ℕ) (z : ℝ) (hz : z ∈ Ioo (-(b+(R-b))) (b+(R-b))) :=
    hφ m z (by simpa only [hR] using hz)
  dsimp only
  intro hlim hmass hF
  refine bohr_hard_clip_from_wall_limit (margin := R-b) (sub_pos.mpr hr) hlam hC_en
    D hD hDlim ν_Airy A L B₀ B₁ (bohrWardMode lam) (fun m => deriv (bohrWardMode lam m))
    (fun m => (hL m).1) hmeas (fun m z hz => (env m z hz).1)
    (fun m z hz => (env m z hz).2.1) (fun m z hz => (env m z hz).2.2)
    hs₀ hs₁ O g Ω δ hδ clock decoder (fun n => by
      let μ := bohrRawSpectrumLaw (D n) (bohrRawPotential (canonicalHeatQ lam)) (-b) b
      letI : IsProbabilityMeasure μ := (bohr_soft_actual_raw_spacing_normalized (hD n) (Real.exp_pos _)
        (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hlam))).1
      exact bell_fidelity_integrable μ _ (hF n)) hlim hmass

/-- The original package yields the two Ward clipping bounds. -/
theorem native_ward_clipping_return
    {lam b₀ c_ext C_en : ℝ} (hlam : 0 < lam) (hb₀ : 0 < b₀) (hc_ext : 0 < c_ext) (hC_en : 0 ≤ C_en)
    (D : ℕ → ℕ) (hD : ∀ n, 2 ≤ D n) (hDlim : Tendsto D atTop atTop)
    (pkg : PublishedRMTEdgePackage lam c_ext D hD)
    (O : ∀ n, (Fin (D n) → ℝ) → Matrix (Fin (D n)) (Fin (D n)) ℂ)
    (g Ω δ : ℝ) (hδ : 0 ≤ δ)
    (clock : ∀ n, (Fin (D n) → ℝ) → ℕ)
    {K : ∀ n, (Fin (D n) → ℝ) → Type*} [∀ n s, Fintype (K n s)]
    (decoder : ∀ n s,
      let q := canonicalHeatQ lam
      let b := bohrRawWallScale q * bohrRawWallFactor q
      KrausFamily (BohrRadiation
        (hardBohrEnergy (bohrRawRadius lam) C_en
          (hardBohrLatentSpectrum (bohrRawSpectrumLaw (D n) (bohrRawPotential q) (-b) b)
            id (bohrRawRadius lam) (bohrAnnularModeAmplitude lam b₀)
            (bohrWardModeClipPrice lam) (bohrWardMode lam) s))
        (clock n s)) Qubit (K n s)) :
    let q := canonicalHeatQ lam
    let b := bohrRawWallScale q * bohrRawWallFactor q
    let μwall (n : ℕ) : Measure (Fin (D n) → ℝ) :=
      bohrRawSpectrumLaw (D n) (bohrRawPotential q) (-b) b
    let y (n : ℕ) :=
      hardBohrLatentSpectrum (μwall n) id (bohrRawRadius lam)
        (bohrAnnularModeAmplitude lam b₀) (bohrWardModeClipPrice lam) (bohrWardMode lam)
    let F (n : ℕ) (s : Fin (D n) → ℝ) :=
      bohrDiaryFidelity (hardBohrEnergy (bohrRawRadius lam) C_en (y n s)) (O n s) g Ω hδ
        (bohrTopDiary (hD n)) (clock n s) (decoder n s)
    (∀ n, AEStronglyMeasurable (F n) (μwall n)) →
    ENNReal.ofReal (Real.exp (-430) / 9) ≤ atTop.liminf (fun n =>
      μwall n {s | 2 ≤ Fintype.card {i // hardBohrEnergy (bohrRawRadius lam) C_en (y n s) i = 0}}) ∧
    atTop.limsup (fun n => ∫ s, F n s ∂(μwall n)) ≤ 1 - Real.exp (-430) / 12 := by
  letI := pkg.instMeasB
  letI := pkg.instProbB
  let q := canonicalHeatQ lam
  let b := bohrRawWallScale q * bohrRawWallFactor q
  let ν_Airy : ProbabilityMeasure ℝ :=
    ⟨pkg.μ_B.map pkg.Λ₂, Measure.isProbabilityMeasure_map pkg.hΛ₂_meas.aemeasurable⟩
  have hAgree : EqOn (bohrC4GlobalPotential q c_ext) (bohrRawPotential q) (Icc (-b) b) :=
    (bohr_c4_global_potential_properties hlam hc_ext).2.2.1
  have hlim := bohr_raw_second_edge_of_global hlam (Real.pi ^ (2 / 3 : ℝ)) D hD hDlim
    (bohrC4GlobalPotential q c_ext) pkg.γ pkg.hγ pkg.c_rig pkg.hc_rig ν_Airy
    pkg.hZ₀ pkg.hZfin hAgree pkg.hRigidity pkg.hEdgeWeak
  have htube := bohr_airy_wiener_tube pkg.hB_cont pkg.hB_meas pkg.hB_terminal
    pkg.hGrid_nested pkg.hGrid_dense pkg.hTubeMeas pkg.hGrid_tilted
  have hmass := bohr_airy_second_spectrum_mass pkg.B_proc pkg.ψ_ground pkg.Λ₂
    pkg.hΛ₂_meas.aemeasurable pkg.hB_cont pkg.hRRV_Rayleigh htube
  exact native_ward_clipping_from_wall_limit hlam hb₀ hC_en D hD hDlim ν_Airy
    O g Ω δ hδ clock decoder hlim hmass

/-- The selected spectral law and the original Ward-mode correction satisfy the two
clipping bounds after applying the published BEY and RRV laws to the same spectrum. -/
theorem native_ward_clipping_from_rrv
    {lam b₀ C_en : ℝ} (hlam : 0 < lam) (hb₀ : 0 < b₀) (hC_en : 0 ≤ C_en)
    (D : ℕ → ℕ) (hD : ∀ n, 2 ≤ D n) (hDlim : Tendsto D atTop atTop)
    (bey : BohrBeyEdgeComparison.BeyTheorem21)
    (rigidity : BohrBeyRigidity.BeyTheorem24)
    (rrv : RrvTheorem11) (variational : RrvSecondVariational)
    {ΩB : Type} [MeasurableSpace ΩB] (μ : ProbabilityMeasure ΩB) (B : ℝ → ΩB → ℝ)
    (hB : StandardBrownian (μ : Measure ΩB) B)
    (O : ∀ n, (Fin (D n) → ℝ) → Matrix (Fin (D n)) (Fin (D n)) ℂ)
    (g Ω δ : ℝ) (hδ : 0 ≤ δ)
    (clock : ∀ n, (Fin (D n) → ℝ) → ℕ)
    {K : ∀ n, (Fin (D n) → ℝ) → Type*} [∀ n s, Fintype (K n s)]
    (decoder : ∀ n s,
      let q := canonicalHeatQ lam
      let b := bohrRawWallScale q * bohrRawWallFactor q
      KrausFamily (BohrRadiation
        (hardBohrEnergy (bohrRawRadius lam) C_en
          (hardBohrLatentSpectrum (bohrRawSpectrumLaw (D n) (bohrRawPotential q) (-b) b)
            id (bohrRawRadius lam) (bohrAnnularModeAmplitude lam b₀)
            (bohrWardModeClipPrice lam) (bohrWardMode lam) s))
        (clock n s)) Qubit (K n s)) :
    let q := canonicalHeatQ lam
    let b := bohrRawWallScale q * bohrRawWallFactor q
    let μwall (n : ℕ) : Measure (Fin (D n) → ℝ) :=
      bohrRawSpectrumLaw (D n) (bohrRawPotential q) (-b) b
    let y (n : ℕ) :=
      hardBohrLatentSpectrum (μwall n) id (bohrRawRadius lam)
        (bohrAnnularModeAmplitude lam b₀) (bohrWardModeClipPrice lam) (bohrWardMode lam)
    let F (n : ℕ) (s : Fin (D n) → ℝ) :=
      bohrDiaryFidelity (hardBohrEnergy (bohrRawRadius lam) C_en (y n s)) (O n s) g Ω hδ
        (bohrTopDiary (hD n)) (clock n s) (decoder n s)
    (∀ n, AEStronglyMeasurable (F n) (μwall n)) →
    ENNReal.ofReal (Real.exp (-430) / 9) ≤ atTop.liminf (fun n =>
      μwall n {s | 2 ≤ Fintype.card {i // hardBohrEnergy (bohrRawRadius lam) C_en (y n s) i = 0}}) ∧
    atTop.limsup (fun n => ∫ s, F n s ∂(μwall n)) ≤ 1 - Real.exp (-430) / 12 := by
  obtain ⟨L,hL,hSpec,hlim⟩ := rrv_original_wall_limit bey rigidity rrv μ B hB hlam D hD hDlim
  have hmass := rrv_second_spectrum_mass variational μ B hB L (hL 1) hSpec
  exact native_ward_clipping_from_wall_limit hlam hb₀ hC_en D hD hDlim (μ.map (hL 1).aemeasurable)
    O g Ω δ hδ clock decoder hlim hmass

#print axioms BohrThermalEmissionContinuumReturn.bohr_hard_clip_on_wall_neighborhood
#print axioms native_ward_clipping_return
#print axioms native_ward_clipping_from_rrv
end SixBirdsBH.Replica.Gravitational
