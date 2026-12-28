import SixBirdsBH.Replica.Gravitational.BohrWardPublishedClipping
import SixBirdsBH.Replica.Gravitational.BohrDarkPlusSpectralDraw

/-! Clipping on the full draw. The raw spectrum determines a measurable
event. It does not have to determine the coupling matrix, time, decoder,
its Kraus rank, or the fidelity being integrated. -/
noncomputable section
namespace SixBirdsBH.Replica.Gravitational.WardFullDraw
open SixBirdsQGGR Matrix Filter MeasureTheory Real Set
open BohrThermalEmissionContinuumReturn BohrRrvComparison
open SixBirdsBH.Recovery SixBirdsBH.Evaporation SixBirdsBH.Decoding LogicalEmission
open scoped ENNReal Topology Matrix.Norms.L2Operator MatrixOrder ComplexOrder

def wall (lam : ℝ) (d : ℕ) :=
  let q := canonicalHeatQ lam
  let b := bohrRawWallScale q * bohrRawWallFactor q
  bohrRawSpectrumLaw d (bohrRawPotential q) (-b) b

def corrected (lam b₀ : ℝ) (d : ℕ) :=
  hardBohrLatentSpectrum (wall lam d) id (bohrRawRadius lam)
    (bohrAnnularModeAmplitude lam b₀) (bohrWardModeClipPrice lam) (bohrWardMode lam)

def bad (lam : ℝ) {d : ℕ} (h : 2 ≤ d) :=
  bohrRawSecondEdge lam (Real.pi^(2/3:ℝ)) h ⁻¹' Iio (-1)

theorem measurable_bad (lam : ℝ) {d : ℕ} (h : 2 ≤ d) : MeasurableSet (bad lam h) :=
  isOpen_Iio.measurableSet.preimage
    (measurable_const.mul (measurable_const.sub (measurable_pi_apply _)))

theorem wall_probability {lam : ℝ} (hlam : 0 < lam) {d : ℕ} (h : 2 ≤ d) :
    IsProbabilityMeasure (wall lam d) :=
  (bohr_soft_actual_raw_spacing_normalized h (show 0 < canonicalHeatQ lam from Real.exp_pos _)
    (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hlam))).1

/-- The probability statement is about the raw event. No choice of a
decoder on a spectral fiber is used to prove it. -/
theorem event_mass
    (bey : BohrBeyEdgeComparison.BeyTheorem21)
    (rigidity : BohrBeyRigidity.BeyTheorem24)
    (rrv : RrvTheorem11) (variational : RrvSecondVariational)
    {lam : ℝ} (hlam : 0 < lam) (D : ℕ → ℕ) (hD : ∀ n, 2 ≤ D n)
    (hDlim : Tendsto D atTop atTop) :
    ENNReal.ofReal (exp (-430) / 9) ≤
      atTop.liminf (fun n => wall lam (D n) (bad lam (hD n))) := by
  obtain ⟨L, hL, hSpec, hlim⟩ :=
    native_ward_edge_from_published_laws bey rigidity rrv hlam D hD hDlim
  have hp := rrv_second_spectrum_mass variational
    ⟨dyadicWienerMeasure, inferInstance⟩ dyadicWienerPath dyadicWienerPath_standard L (hL 1) hSpec
  have hr := hp.trans (ProbabilityMeasure.le_liminf_measure_open_of_tendsto hlim isOpen_Iio)
  simpa only [ProbabilityMeasure.map_apply' _ _ isOpen_Iio.measurableSet] using hr

theorem hits_both {lam b₀ : ℝ} (hlam : 0 < lam) (hb₀ : 0 < b₀)
    (D : ℕ → ℕ) (hD : ∀ n, 2 ≤ D n) (hDlim : Tendsto D atTop atTop) :
    ∀ᶠ n in atTop, ∀ᵐ s ∂wall lam (D n), s ∈ bad lam (hD n) →
      Monotone (corrected lam b₀ (D n) s) ∧
        bohrRawRadius lam ≤ corrected lam b₀ (D n) s (bohrTopDiary (hD n) 0) := by
  obtain ⟨_, S, _, hgood⟩ := ward_latent_ordered_wall hlam hb₀ D hD hDlim
  let k := Real.pi ^ (2/3:ℝ) * bohrRawQEdgeScale lam
  have hk : 0 < k :=
    mul_pos (Real.rpow_pos_of_pos Real.pi_pos _) (bohr_raw_q_reflected_edge hlam).1
  have hn : Tendsto (fun n => (D n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hDlim
  have hscale : Tendsto (fun n => k * S * (D n : ℝ)^(-(5/24):ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 5 / 24)).comp hn)
  filter_upwards [hgood, hscale (gt_mem_nhds zero_lt_one)] with n h hn'
  filter_upwards [h] with s hs
  intro he
  refine ⟨hs.2.1.monotone, ?_⟩
  let i := bohrTopDiary (hD n) 0
  let t := hardBohrAnalysisScale k (D n)
  have hd := Nat.zero_lt_two.trans_le (hD n)
  have ht : 0 < t := by unfold t hardBohrAnalysisScale; positivity
  have hshift : |t * (corrected lam b₀ (D n) s i - s i)| < 1 :=
    (hard_bohr_scaled_displacement hk hd (by rw [← neg_div]; exact hs.2.2 i)).trans_lt hn'
  have he' : t * (bohrRawRadius lam - s i) < -1 := he
  change _ ≤ corrected lam b₀ (D n) s i
  by_contra! hlt
  linarith [(abs_lt.mp hshift).1, mul_pos ht (sub_pos.mpr hlt)]

private theorem score_range (ρ : Density (Qubit × Qubit)) :
    Access.bellOverlap ρ ∈ Icc (0:ℝ) 1 := by
  let B := (bellDensity Qubit).matrix
  have hB : B * B = B := (show HasPureKet (bellDensity Qubit) from ⟨_,rfl⟩).idempotent
  refine ⟨Access.positive_trace_pairing _ _ (bellDensity Qubit).positive ρ.positive, ?_⟩
  have hp : (1-B).PosSemidef := by
    have hh := Matrix.posSemidef_conjTranspose_mul_self (1-B)
    rwa [Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
      show Bᴴ = B from (bellDensity Qubit).positive.isHermitian.eq,
      sub_mul, mul_sub B, hB, Matrix.mul_one, sub_self, sub_zero, Matrix.one_mul] at hh
  have h := Access.positive_trace_pairing _ _ hp ρ.positive
  rw [sub_mul, Matrix.one_mul, Matrix.trace_sub, ρ.trace_one, Complex.sub_re, Complex.one_re] at h
  exact sub_nonneg.mp h

theorem score_bound {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (F : X → ℝ) (hf : AEStronglyMeasurable F μ) (hr : ∀ s, F s ∈ Icc 0 1)
    (A : Set X) (hA : MeasurableSet A) (he : ∀ᵐ s ∂μ, s ∈ A → F s = 1/4) :
    (∫ s, F s ∂μ) ≤ 1 - (3/4) * (μ A).toReal := by
  have hi : Integrable F μ := (integrable_const (1:ℝ)).mono' hf (ae_of_all _ fun s => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hr s).1]
    exact (hr s).2)
  have hj := (integrable_const (μ:=μ) (3/4 : ℝ)).indicator hA
  refine (integral_mono_ae hi ((integrable_const 1).sub hj) ?_).trans_eq ?_
  · filter_upwards [he] with s hs
    change F s ≤ 1 - A.indicator (fun _ => (3/4:ℝ)) s
    by_cases h : s ∈ A
    · norm_num [hs h, Set.indicator_of_mem h]
    · simpa [Set.indicator_of_notMem h] using (hr s).2
  · simp only [Pi.sub_apply]
    rw [integral_sub (integrable_const 1) hj, integral_indicator_const _ hA]
    simp [Measure.real, mul_comm]

/-- Auxiliary randomness can contain the entire family of Gaussian
fields, and any further randomness used for the read. The coupling can be
a function of BOTH coordinates. The wall marginal in the centering
integrals is unchanged. The code slots are fixed before the draw. -/
theorem full_draw
    {lam b₀ C : ℝ} (hlam : 0 < lam) (hb₀ : 0 < b₀) (hC : 0 ≤ C)
    (D : ℕ → ℕ) (hD : ∀ n, 2 ≤ D n) (hDlim : Tendsto D atTop atTop)
    (bey : BohrBeyEdgeComparison.BeyTheorem21)
    (rigidity : BohrBeyRigidity.BeyTheorem24)
    (rrv : RrvTheorem11) (variational : RrvSecondVariational)
    {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)] (ν : ∀ n, ProbabilityMeasure (X n))
    (O : ∀ n, ((Fin (D n) → ℝ) × X n) → Matrix (Fin (D n)) (Fin (D n)) ℂ)
    (g Ω δ : ℝ) (hδ : 0 ≤ δ)
    (clock : ∀ n, ((Fin (D n) → ℝ) × X n) → ℕ)
    {K : ∀ n, ((Fin (D n) → ℝ) × X n) → Type*} [∀ n s, Fintype (K n s)]
    (decoder : ∀ n (s : (Fin (D n) → ℝ) × X n),
      KrausFamily (BohrRadiation
        (hardBohrEnergy (bohrRawRadius lam) C (corrected lam b₀ (D n) s.1))
        (clock n s)) Qubit (K n s)) :
    let a := bohrRawRadius lam
    let P (n : ℕ) := (wall lam (D n)).prod (ν n : Measure (X n))
    let E (n : ℕ) (s : (Fin (D n) → ℝ) × X n) :=
      hardBohrEnergy a C (corrected lam b₀ (D n) s.1)
    let F (n : ℕ) (s : (Fin (D n) → ℝ) × X n) :=
      bohrDiaryFidelity (E n s) (O n s) g Ω hδ
        (bohrTopDiary (hD n)) (clock n s) (decoder n s)
    (∀ n, AEStronglyMeasurable (F n) (P n)) →
    ENNReal.ofReal (exp (-430) / 9) ≤ atTop.liminf (fun n =>
      P n {s | 2 ≤ Fintype.card {i // E n s i = 0}}) ∧
    atTop.limsup (fun n => ∫ s, F n s ∂P n) ≤ 1 - exp (-430) / 12 := by
  intro a P E F hF
  haveI hw (n : ℕ) : IsProbabilityMeasure (wall lam (D n)) := wall_probability hlam (hD n)
  haveI hP (n : ℕ) : IsProbabilityMeasure (P n) := by unfold P; infer_instance
  let A (n : ℕ) : Set ((Fin (D n) → ℝ) × X n) := Prod.fst ⁻¹' bad lam (hD n)
  have hm (n : ℕ) : MeasurableSet (A n) := (measurable_bad lam (hD n)).preimage measurable_fst
  have proj (n : ℕ) : MeasurePreserving Prod.fst (P n) (wall lam (D n)) :=
    measurePreserving_fst
  let p n := P n (A n)
  have hp (n : ℕ) : p n ≤ 1 := prob_le_one
  have hmass : ENNReal.ofReal (exp (-430)/9) ≤ atTop.liminf p := by
    have heq : p = fun n => wall lam (D n) (bad lam (hD n)) :=
      funext fun n => (proj n).measure_preimage (measurable_bad lam (hD n)).nullMeasurableSet
    rw [heq]
    exact event_mass bey rigidity rrv variational hlam D hD hDlim
  have ha : 0 < a := (bohr_raw_radius_lt_wall hlam).1
  have hr (n : ℕ) (s : (Fin (D n) → ℝ) × X n) : F n s ∈ Icc 0 1 := score_range _
  have both : ∀ᶠ n in atTop, ∀ᵐ s ∂P n, s ∈ A n →
      2 ≤ Fintype.card {i // E n s i = 0} ∧ F n s = 1/4 := by
    filter_upwards [hits_both hlam hb₀ D hD hDlim] with n hn
    filter_upwards [(proj n).quasiMeasurePreserving.ae hn] with s hs
    intro h
    obtain ⟨ho, hc⟩ := hs h
    exact ⟨hard_bohr_ground_multiplicity (hD n) ha _ ho hc,
      hard_bohr_top_diary_fidelity (hD n) ha hC _ ho hc _ g Ω hδ _ _⟩
  constructor
  · refine hmass.trans (liminf_le_liminf ?_ (isBoundedUnder_of ⟨0,fun _ => bot_le⟩)
      (isBoundedUnder_of ⟨1,fun _ => prob_le_one⟩).isCoboundedUnder_ge)
    filter_upwards [both] with n hn
    exact measure_mono_ae (hn.mono fun s hs h => (hs h).1)
  · let f n := ∫ s, F n s ∂P n
    let u n := 1 - (3/4:ℝ)*(p n).toReal
    have heq : f =ᶠ[atTop] fun n => min (f n) (u n) := by
      filter_upwards [both] with n hn
      exact (min_eq_left (score_bound (P n) (F n) (hF n) (hr n) (A n) (hm n)
        (hn.mono fun s hs h => (hs h).2))).symm
    change atTop.limsup f ≤ _
    rw [limsup_congr heq]
    refine hard_bohr_fidelity_limsup _ p hp (fun n => le_min ?_ ?_)
      (fun _ => min_le_right _ _) hmass
    · exact integral_nonneg (fun s => (hr n s).1)
    · have h := ENNReal.toReal_mono (by simp : (1:ℝ≥0∞) ≠ ⊤) (hp n)
      rw [ENNReal.toReal_one] at h
      unfold u
      linarith

#print axioms full_draw
#print axioms event_mass
#print axioms hits_both
#print axioms score_bound
end SixBirdsBH.Replica.Gravitational.WardFullDraw
