import SixBirdsBH.Replica.Gravitational.ReplicaComplexArcTransfer

/-!
# Original Two-Time `F₂₂` No-Open-Window Obstruction

Assembles the final original-observable comparison on identical physical factor data:

1. `diracPartnerQ_pos` and `diracBaseF0_pos`:
   strict positivity of the real disk spectator `diracBaseF0 C S T` on `(0, ∞)²` (paired with
   `diracBaseF0_symm` from `ReplicaCoMovingCollision`).
2. `OriginalGravitationalData`, `toGravSource`, `differentiableOn_gF_full_arcStrip`,
   `differentiableOn_C_FZ_full_arcStrip`, and `differentiableOn_J_grav_full_arcStrip`:
   one fixed time-independent geometric and physical source package on `arcStrip a β`, constructing
   `ReplicaDirac.IndependentDiracGeometricSource` at every real time pair `(t₁, t₂)` and proving
   holomorphy of `gF_full`, `C_FZ_full`, and `J_grav_full` on `arcStrip a β` by dominated
   differentiation under the integral sign.
3. `b2Factor2_eq_b2Factor1_identical`, `b2GravFull_eq_doubleCap`, and
   `original_f22_no_open_window_agreement`:
   connects `physical_joint_doubleCap_f2_tendsto`, `physical_complex_arc_transfer`,
   `two_factor_independent_receiving_assembly`, `prescribed_qjt_staged_collision_application`,
   `real_second_deriv_doubleCap_eq`, `analytic_vanish_on_timeStrip_of_real_interval`, and
   `normalizedResidue_pos` to prove that the gravitational and co-moving own-normalized two-time
   first-cap coefficients cannot agree on any nonempty open rectangle `Ioo u₁ v₁ × Ioo u₂ v₂`
   (including at distinct times `t₁ ≠ t₂`).
-/

noncomputable section

namespace SixBirdsBH.Replica.Gravitational.ReplicaCoMoving

open Filter Topology MeasureTheory Set Metric
open scoped BigOperators

/-! ### Section 1: Real Disk Spectator Positivity and Symmetry -/

section RealDiskSpectator

private lemma diracRhoS_pos_of_pos {s : ℝ} (hs : 0 < s) : 0 < diracRhoS s := by
  unfold diracRhoS
  have hsh : 0 < Real.sinh (2 * Real.pi * s) := by
    rw [Real.sinh_eq]
    have h1 : Real.exp (-(2 * Real.pi * s)) < Real.exp (2 * Real.pi * s) :=
      Real.exp_lt_exp.mpr (by linarith [mul_pos (mul_pos two_pos Real.pi_pos) hs])
    linarith
  exact div_pos (mul_pos hs hsh) (sq_pos_of_pos Real.pi_pos)

private lemma diracPartnerQ_integrable {C T : ℝ} (hC : 0 < C) (hT : 0 < T) (s : ℝ) :
    IntegrableOn (fun r : ℝ => diracRhoS r * diracBareKernelS C s r * Real.exp (-T * diracEnergyS C r))
      (Ioi 0) volume := by
  refine ((integrableOn_diracRhoS_exp hC hT).const_mul (Real.pi / (4 * C))).mono'
    (by unfold diracRhoS diracBareKernelS diracEnergyS; fun_prop (disch := intro x; exact ne_of_gt (mul_pos (by positivity) (add_pos (Real.cosh_pos _) (Real.cosh_pos _)))) : Continuous _).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
  have hnn : 0 ≤ diracRhoS r * diracBareKernelS C s r * Real.exp (-T * diracEnergyS C r) :=
    mul_nonneg (mul_nonneg (diracRhoS_pos_of_pos hr).le (diracBareKernelS_pos hC s r).le) (Real.exp_pos _).le
  rw [Real.norm_of_nonneg hnn]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (diracBareKernelS_le hC s r)
    (diracRhoS_pos_of_pos hr).le) (Real.exp_pos _).le).trans_eq (by ring)

/-- Strict positivity of the bare thermal partner row `Q_T(s) > 0` for `C, T > 0`. -/
theorem diracPartnerQ_pos {C T : ℝ} (hC : 0 < C) (hT : 0 < T) (s : ℝ) :
    0 < diracPartnerQ C T s := by
  unfold diracPartnerQ
  rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun r (hr : 0 < r) =>
      mul_nonneg (mul_nonneg (diracRhoS_pos_of_pos hr).le (diracBareKernelS_pos hC s r).le) (Real.exp_pos _).le))
    (diracPartnerQ_integrable hC hT s)]
  have hsub : Ioi (0 : ℝ) ⊆ Function.support
      (fun r : ℝ => diracRhoS r * diracBareKernelS C s r * Real.exp (-T * diracEnergyS C r)) ∩ Ioi 0 :=
    fun r (hr : 0 < r) => ⟨ne_of_gt (mul_pos (mul_pos (diracRhoS_pos_of_pos hr) (diracBareKernelS_pos hC s r))
      (Real.exp_pos _)), hr⟩
  exact lt_of_lt_of_le (by rw [Real.volume_Ioi]; exact ENNReal.zero_lt_top) (measure_mono hsub)

private lemma diracPartnerQ_le {C T : ℝ} (hC : 0 < C) (hT : 0 < T) (s : ℝ) :
    diracPartnerQ C T s ≤ (Real.pi / (4 * C)) * canonZ C T := by
  unfold diracPartnerQ canonZ
  refine (setIntegral_mono_on (diracPartnerQ_integrable hC hT s)
    ((integrableOn_diracRhoS_exp hC hT).const_mul (Real.pi / (4 * C))) measurableSet_Ioi fun r (hr : 0 < r) => ?_).trans_eq
      (integral_const_mul _ _)
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (diracBareKernelS_le hC s r)
    (diracRhoS_pos_of_pos hr).le) (Real.exp_pos _).le).trans_eq (by ring)

private lemma continuous_diracPartnerQ {C T : ℝ} (hC : 0 < C) (hT : 0 < T) :
    Continuous (diracPartnerQ C T) := by
  refine continuous_of_dominated (μ := volume.restrict (Ioi (0 : ℝ)))
    (bound := fun r => (Real.pi / (4 * C)) * (diracRhoS r * Real.exp (-T * diracEnergyS C r)))
    (fun s => (by unfold diracRhoS diracBareKernelS diracEnergyS; fun_prop (disch := intro x; exact ne_of_gt (mul_pos (by positivity) (add_pos (Real.cosh_pos _) (Real.cosh_pos _)))) : Continuous _).aestronglyMeasurable)
    (fun s => (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun r (hr : 0 < r) => by
      have hnn : 0 ≤ diracRhoS r * diracBareKernelS C s r * Real.exp (-T * diracEnergyS C r) :=
        mul_nonneg (mul_nonneg (diracRhoS_pos_of_pos hr).le (diracBareKernelS_pos hC s r).le) (Real.exp_pos _).le
      rw [Real.norm_of_nonneg hnn]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (diracBareKernelS_le hC s r)
        (diracRhoS_pos_of_pos hr).le) (Real.exp_pos _).le).trans_eq (by ring)))
    ((integrableOn_diracRhoS_exp hC hT).const_mul (Real.pi / (4 * C)))
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun r _ => by
      unfold diracBareKernelS; fun_prop (disch := intro x; exact ne_of_gt (mul_pos (by positivity) (add_pos (Real.cosh_pos _) (Real.cosh_pos _))))))

/-- Strict positivity of the real disk spectator `F₀(S, T) > 0` for `C, S, T > 0`. -/
theorem diracBaseF0_pos {C S T : ℝ} (hC : 0 < C) (hS : 0 < S) (hT : 0 < T) :
    0 < diracBaseF0 C S T := by
  have hint : IntegrableOn (fun s : ℝ => diracRhoS s * Real.exp (-S * diracEnergyS C s) * diracPartnerQ C T s)
      (Ioi 0) volume := by
    refine ((integrableOn_diracRhoS_exp hC hS).const_mul ((Real.pi / (4 * C)) * canonZ C T)).mono'
      (((by unfold diracRhoS diracEnergyS; fun_prop : Continuous _).mul (continuous_diracPartnerQ hC hT)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
    have hnn : 0 ≤ diracRhoS s * Real.exp (-S * diracEnergyS C s) * diracPartnerQ C T s :=
      mul_nonneg (mul_nonneg (diracRhoS_pos_of_pos hs).le (Real.exp_pos _).le) (diracPartnerQ_pos hC hT s).le
    rw [Real.norm_of_nonneg hnn]
    exact (mul_le_mul_of_nonneg_left (diracPartnerQ_le hC hT s)
      (mul_nonneg (diracRhoS_pos_of_pos hs).le (Real.exp_pos _).le)).trans_eq (by ring)
  unfold diracBaseF0
  rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun s (hs : 0 < s) =>
      mul_nonneg (mul_nonneg (diracRhoS_pos_of_pos hs).le (Real.exp_pos _).le) (diracPartnerQ_pos hC hT s).le)) hint]
  have hsub : Ioi (0 : ℝ) ⊆ Function.support
      (fun s : ℝ => diracRhoS s * Real.exp (-S * diracEnergyS C s) * diracPartnerQ C T s) ∩ Ioi 0 :=
    fun s (hs : 0 < s) => ⟨ne_of_gt (mul_pos (mul_pos (diracRhoS_pos_of_pos hs) (Real.exp_pos _))
      (diracPartnerQ_pos hC hT s)), hs⟩
  exact lt_of_lt_of_le (by rw [Real.volume_Ioi]; exact ENNReal.zero_lt_top) (measure_mono hsub)

end RealDiskSpectator

/-! ### Section 2: Fixed Complex Gravitational Operand Package and Holomorphy -/

section FixedGravitationalPackage

/-- Fixed time-independent geometric and physical co-moving source data on identical factors.
All thermal, moduli, spin-section, and spectral operands are frozen independently of `(t₁, t₂)`.
Assembled receiving coefficients, holomorphy of integrated functionals, thermal strictness, and
curvature are NOT fields; they are proved from these operands below. -/
structure OriginalGravitationalData (SpinSection : Type*) where
  Q : PrescribedQJTData
  σ : SpinSection
  N : ℕ
  hN : 1 ≤ N
  β : ℝ
  a : ℝ
  r : ℝ
  hβ : 0 < β
  ha : 0 < a
  hr : 0 < r
  D_int_C : SpinSection → ℝ → ℂ
  H_int_C : SpinSection → ℝ → ℂ → ℂ → ℂ
  Z_dirac_C : ℝ → ℂ
  M_geo_C : ℝ → ℂ → ℂ → ℂ
  F₀_C : ℂ → ℂ → ℂ
  D_int_R : ℝ → ℝ
  P₀ : ℝ → ℝ
  P₁ : ℝ → ℝ
  M_geo_R : ℝ → ℝ → ℝ → ℝ
  H_int_R : ℝ → ℝ → ℝ → ℝ
  μ_fk : ℝ → ℝ → ℝ → Measure ℝ
  K : ℝ
  η : ℝ
  hK : 0 ≤ K
  hη : 0 ≤ η
  hP₀_nn : ∀ L ∈ Ioi Q.b₀, 0 ≤ P₀ L
  hP₁_nn : ∀ L ∈ Ioi Q.b₀, 0 ≤ P₁ L
  hP_bd : ∀ L ∈ Ioi Q.b₀, P₀ L + P₁ L ≤ K * ReplicaDirac.wpVolume11 L * Real.exp (η * L)
  hD_meas : AEStronglyMeasurable D_int_R (volume.restrict (Ioi Q.b₀))
  hD_bd : ∀ L ∈ Ioi Q.b₀, |D_int_R L| ≤ P₀ L
  hD_nn : ∀ L ∈ Ioi Q.b₀, 0 ≤ D_int_R L
  hpatch : ∃ E ⊆ Ioi Q.b₀, MeasurableSet E ∧ 0 < volume E ∧ ∀ L ∈ E, 0 < D_int_R L
  K_ann : ℝ
  η_ann : ℝ
  hK_ann : 0 ≤ K_ann
  hη_ann : 0 ≤ η_ann
  hZ_dirac_bound : ∀ b ∈ Ioi Q.b₀, ‖Z_dirac_C b‖ ≤ K_ann * (1 + b) ^ 2 * Real.exp (η_ann * b)
  hZ_dirac_cont : ContinuousOn Z_dirac_C (Ici Q.b₀)
  hF₀_real : ∀ S_arc T_arc : ℝ, 0 < S_arc → 0 < T_arc →
    F₀_C (S_arc : ℂ) (T_arc : ℂ) = (diracBaseF0 Q.C S_arc T_arc : ℂ)
  hD_real : ∀ L ∈ Ioi Q.b₀, D_int_C σ L = (D_int_R L : ℂ)
  hZ_real : ∀ b ∈ Ioi Q.b₀, Z_dirac_C b = (Q.Z_Dir b : ℂ)
  hH_real : ∀ L ∈ Ioi Q.b₀, ∀ S_arc T_arc : ℝ, 0 < S_arc → 0 < T_arc →
    H_int_C σ L (S_arc : ℂ) (T_arc : ℂ) = (H_int_R L S_arc T_arc : ℂ)
  hM_real : ∀ b ∈ Ioi Q.b₀, ∀ S_arc T_arc : ℝ, 0 < S_arc → 0 < T_arc →
    M_geo_C b (S_arc : ℂ) (T_arc : ℂ) = (M_geo_R b S_arc T_arc : ℂ)
  hM_meas : ∀ S_arc T_arc : ℝ, 0 < S_arc → 0 < T_arc →
    AEStronglyMeasurable (fun b => M_geo_R b S_arc T_arc) (volume.restrict (Ioi Q.b₀))
  hμ_fin : ∀ L ∈ Ioi Q.b₀, ∀ S_arc T_arc : ℝ, 0 < S_arc → 0 < T_arc → S_arc + T_arc = β + 4 * a →
    μ_fk L S_arc T_arc (Ioo 0 L) ≠ ⊤
  hμ_mass : ∀ L ∈ Ioi Q.b₀, ∀ S_arc T_arc : ℝ, 0 < S_arc → 0 < T_arc → S_arc + T_arc = β + 4 * a →
    (μ_fk L S_arc T_arc).real (Ioo 0 L) ≤ fkMassBound Q.C L S_arc T_arc
  hM_fk : ∀ L ∈ Ioi Q.b₀, ∀ S_arc T_arc : ℝ, 0 < S_arc → 0 < T_arc → S_arc + T_arc = β + 4 * a →
    M_geo_R L S_arc T_arc - primMarkedKernel Q.C L S_arc T_arc =
      ∫ x in Ioo 0 L, (∑' k : ℕ, nsPairedSummand L x (k + 1)) ∂(μ_fk L S_arc T_arc)
  hH_meas_real : ∀ S_arc T_arc : ℝ, 0 < S_arc → 0 < T_arc →
    AEStronglyMeasurable (fun L => H_int_R L S_arc T_arc) (volume.restrict (Ioi Q.b₀))
  hH_decomp : ∀ L ∈ Ioi Q.b₀, ∀ S_arc T_arc : ℝ, 0 < S_arc → 0 < T_arc → S_arc + T_arc = β + 4 * a →
    |H_int_R L S_arc T_arc - D_int_R L * M_geo_R L S_arc T_arc| ≤ P₁ L * fkMassBound Q.C L S_arc T_arc
  hF₀_hol : DifferentiableOn ℂ (fun α => F₀_C (ReplicaDirac.arcS a α) (ReplicaDirac.arcT a β α))
    (ReplicaDirac.arcStrip a β)
  hH_hol : ∀ᵐ L ∂(volume.restrict (Ioi Q.b₀)),
    DifferentiableOn ℂ (fun α => H_int_C σ L (ReplicaDirac.arcS a α) (ReplicaDirac.arcT a β α))
      (ReplicaDirac.arcStrip a β)
  hH_meas_strip : ∀ α ∈ ReplicaDirac.arcStrip a β,
    AEStronglyMeasurable (fun L => H_int_C σ L (ReplicaDirac.arcS a α) (ReplicaDirac.arcT a β α))
      (volume.restrict (Ioi Q.b₀))
  hH_compact_bd : ∀ K_c : Set ℂ, IsCompact K_c → K_c ⊆ ReplicaDirac.arcStrip a β →
    ∃ τ_star > 0, ∃ M_aux ≥ 0, ∀ L ∈ Ioi Q.b₀, ∀ α ∈ K_c,
      ‖H_int_C σ L (ReplicaDirac.arcS a α) (ReplicaDirac.arcT a β α)‖ ≤
        (M_aux * (2 * Real.sinh (L / 2)) * Real.exp (-Q.C * L ^ 2 / (4 * τ_star))) * (P₀ L + P₁ L)
  hM_hol : ∀ b ∈ Ioi Q.b₀,
    DifferentiableOn ℂ (fun α => M_geo_C b (ReplicaDirac.arcS a α) (ReplicaDirac.arcT a β α))
      (ReplicaDirac.arcStrip a β)
  hM_cont_strip : ContinuousOn
    (fun p : ℝ × ℂ => M_geo_C p.1 (ReplicaDirac.arcS a p.2) (ReplicaDirac.arcT a β p.2))
    (Ici Q.b₀ ×ˢ ReplicaDirac.arcStrip a β)
  hM_compact_bd : ∀ K_c : Set ℂ, IsCompact K_c → K_c ⊆ ReplicaDirac.arcStrip a β →
    ∃ τ_ann > 0, ∃ M_ann ≥ 0, ∀ b ∈ Ioi Q.b₀, ∀ α ∈ K_c,
      ‖M_geo_C b (ReplicaDirac.arcS a α) (ReplicaDirac.arcT a β α)‖ ≤
        M_ann * (2 * Real.sinh (b / 2)) * Real.exp (-Q.C * b ^ 2 / (4 * τ_ann))

namespace OriginalGravitationalData

variable {SpinSection : Type*}

private lemma capSquare_compact_subset (OG : OriginalGravitationalData SpinSection) (t₁ t₂ : ℝ) :
    let φ : Bool → ℝ × ℝ → ℂ := fun τ q =>
      ReplicaDirac.capAlpha (ReplicaDirac.realTimeZ OG.β (if τ then t₂ else t₁)) (OG.β : ℂ) q.1 q.2
    let K_cap : Set ℂ := φ false '' (Icc 0 1 ×ˢ Icc 0 1) ∪ φ true '' (Icc 0 1 ×ˢ Icc 0 1)
    IsCompact K_cap ∧ K_cap ⊆ ReplicaDirac.arcStrip OG.a OG.β ∧
    ∀ τ : Bool, Continuous (φ τ) := by
  intro φ K_cap
  have hφ_c : ∀ τ : Bool, Continuous (φ τ) := fun τ =>
    ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_fst)).mul continuous_const).add
      ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_snd)).mul continuous_const)
  have hmem : ∀ τ : Bool, ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, φ τ q ∈ ReplicaDirac.arcStrip OG.a OG.β := fun τ q hq => by
    have ht : ((if τ then t₂ else t₁ : ℝ) : ℂ) ∈ ReplicaDirac.timeStrip OG.a OG.β := by
      simp only [ReplicaDirac.timeStrip, mem_setOf_eq, Complex.ofReal_im, abs_zero]
      linarith [OG.ha, OG.hβ]
    have hz := ReplicaDirac.complexTimeZ_mem_arcStrip ht
    rw [ReplicaDirac.complexTimeZ_ofReal] at hz
    exact ReplicaDirac.capAlpha_mem_arcStrip OG.ha OG.hβ hz.1 hz.2 hq.1 hq.2
  refine ⟨((isCompact_Icc.prod isCompact_Icc).image (hφ_c false)).union
      ((isCompact_Icc.prod isCompact_Icc).image (hφ_c true)), ?_, hφ_c⟩
  rintro α (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩)
  · exact hmem false q hq
  · exact hmem true q hq

/-- Construct the independent Dirac gravitational source at any real time pair `(t₁, t₂)` from
the single fixed operand dataset `OG`. -/
def toGravSource (OG : OriginalGravitationalData SpinSection) (t₁ t₂ : ℝ) :
    ReplicaDirac.IndependentDiracGeometricSource SpinSection :=
  let φ : Bool → ℝ × ℝ → ℂ := fun τ q =>
    ReplicaDirac.capAlpha (ReplicaDirac.realTimeZ OG.β (if τ then t₂ else t₁)) (OG.β : ℂ) q.1 q.2
  let K_cap : Set ℂ := φ false '' (Icc 0 1 ×ˢ Icc 0 1) ∪ φ true '' (Icc 0 1 ×ˢ Icc 0 1)
  have hK := OG.capSquare_compact_subset t₁ t₂
  have hH_ex := OG.hH_compact_bd K_cap hK.1 hK.2.1
  have hM_ex := OG.hM_compact_bd K_cap hK.1 hK.2.1
  have hmem_K : ∀ τ : Bool, ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, φ τ q ∈ K_cap := fun τ q hq => by
    cases τ
    · exact Or.inl ⟨q, hq, rfl⟩
    · exact Or.inr ⟨q, hq, rfl⟩
  have hpt : ∀ τ : Bool, ∀ u v : ℝ,
      2 * (OG.a : ℂ) + ReplicaDirac.capAlpha (ReplicaDirac.realTimeZ OG.β (if τ then t₂ else t₁)) (OG.β : ℂ) u v =
        ReplicaDirac.arcS OG.a (φ τ (u, v)) ∧
      2 * (OG.a : ℂ) + ReplicaDirac.capAlphaPrime (ReplicaDirac.realTimeZ OG.β (if τ then t₂ else t₁)) (OG.β : ℂ) u v =
        ReplicaDirac.arcT OG.a OG.β (φ τ (u, v)) := fun τ u v =>
    ⟨rfl, by unfold ReplicaDirac.arcT ReplicaDirac.capAlphaPrime φ; ring⟩
  { σ := OG.σ
    C₁ := OG.Q.C
    C₂ := OG.Q.C
    hC₁ := OG.Q.hC
    hC₂ := OG.Q.hC
    N := OG.N
    hN := OG.hN
    β := OG.β
    β_max := OG.β
    hβ := OG.hβ
    hβ_le := le_rfl
    a₁ := OG.a
    a₂ := OG.a
    ha₁ := OG.ha
    ha₂ := OG.ha
    b₀ := OG.Q.b₀
    hb₀ := OG.Q.hb₀
    t₁ := t₁
    t₂ := t₂
    Z₁ := (canonZ OG.Q.C OG.β : ℂ)
    Z₂ := (canonZ OG.Q.C OG.β : ℂ)
    hZ₁ := Complex.ofReal_ne_zero.mpr (canonZ_pos OG.Q.hC OG.hβ).ne'
    hZ₂ := Complex.ofReal_ne_zero.mpr (canonZ_pos OG.Q.hC OG.hβ).ne'
    D_int := OG.D_int_C
    H_int := OG.H_int_C
    Z_dirac := OG.Z_dirac_C
    M_geo := OG.M_geo_C
    F₀ := OG.F₀_C
    F₂ := OG.F₀_C
    P₀ := OG.P₀
    P₁ := OG.P₁
    hP₀_nn := OG.hP₀_nn
    hP₁_nn := OG.hP₁_nn
    K := OG.K
    η := OG.η
    hK := OG.hK
    hη := OG.hη
    hP_bound := OG.hP_bd
    hD_bound := fun L hL => by
      rw [OG.hD_real L hL, Complex.norm_real, Real.norm_eq_abs]; exact OG.hD_bd L hL
    τ_star := hH_ex.choose
    M_aux := hH_ex.choose_spec.2.choose
    hτ_star := hH_ex.choose_spec.1
    hM_aux := hH_ex.choose_spec.2.choose_spec.1
    hH_bound := fun τ L hL u hu v hv => by
      rw [(hpt τ u v).1, (hpt τ u v).2]
      exact hH_ex.choose_spec.2.choose_spec.2 L hL (φ τ (u, v)) (hmem_K τ (u, v) ⟨hu, hv⟩)
    K_ann := OG.K_ann
    η_ann := OG.η_ann
    τ_ann := hM_ex.choose
    M_ann := hM_ex.choose_spec.2.choose
    hK_ann := OG.hK_ann
    hη_ann := OG.hη_ann
    hτ_ann := hM_ex.choose_spec.1
    hM_ann := hM_ex.choose_spec.2.choose_spec.1
    hZ_dirac_bound := OG.hZ_dirac_bound
    hM_geo_bound := fun τ b hb u hu v hv => by
      rw [(hpt τ u v).1, (hpt τ u v).2]
      exact hM_ex.choose_spec.2.choose_spec.2 b hb (φ τ (u, v)) (hmem_K τ (u, v) ⟨hu, hv⟩)
    hD_meas := (Complex.continuous_ofReal.comp_aestronglyMeasurable OG.hD_meas).congr
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun L hL => (OG.hD_real L hL).symm))
    hH_meas := fun τ q hq => by
      simpa only [(hpt τ q.1 q.2).1, (hpt τ q.1 q.2).2] using
        OG.hH_meas_strip (φ τ q) (hK.2.1 (hmem_K τ q hq))
    hH_cont := fun τ => by
      filter_upwards [OG.hH_hol] with L hLh
      exact (hLh.continuousOn.comp (hK.2.2 τ).continuousOn fun q hq => hK.2.1 (hmem_K τ q hq)).congr
        fun q _ => by dsimp only [Function.comp_apply]; rw [(hpt τ q.1 q.2).1, (hpt τ q.1 q.2).2]
    hZ_dirac_cont := OG.hZ_dirac_cont
    hM_geo_cont := fun τ =>
      (OG.hM_cont_strip.comp (continuous_fst.prodMk ((hK.2.2 τ).comp continuous_snd)).continuousOn
        fun p hp => ⟨hp.1, hK.2.1 (hmem_K τ p.2 hp.2)⟩).congr
        fun p _ => by dsimp only [Function.comp_apply]; rw [(hpt τ p.2.1 p.2.2).1, (hpt τ p.2.1 p.2.2).2]
    hF₀_cont := fun τ =>
      (OG.hF₀_hol.continuousOn.comp (hK.2.2 τ).continuousOn fun q hq => hK.2.1 (hmem_K τ q hq)).congr
        fun q _ => by dsimp only [Function.comp_apply]; rw [(hpt τ q.1 q.2).1, (hpt τ q.1 q.2).2]
    hF₂_cont := fun τ =>
      (OG.hF₀_hol.continuousOn.comp (hK.2.2 τ).continuousOn fun q hq => hK.2.1 (hmem_K τ q hq)).congr
        fun q _ => by dsimp only [Function.comp_apply]; rw [(hpt τ q.1 q.2).1, (hpt τ q.1 q.2).2] }

/-- Identical-factor exchange witness for `OG.toGravSource t₁ t₂`. -/
lemma toGravSource_exchanged (OG : OriginalGravitationalData SpinSection) (t₁ t₂ : ℝ) :
    ReplicaDirac.ExchangedFactorPair (OG.toGravSource t₁ t₂) (OG.toGravSource t₁ t₂) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Original two-factor gravitational own-normalized coefficient `B_grav,2(t₁, t₂)`. -/
def b2GravFull (OG : OriginalGravitationalData SpinSection) (t₁ t₂ : ℝ) : ℂ :=
  ReplicaDirac.twoFactorGravReceivingB2_full (OG.toGravSource t₁ t₂) (OG.toGravSource t₁ t₂) OG.r

private lemma two_sinh_half_le_exp_half (x : ℝ) : 2 * Real.sinh (x / 2) ≤ Real.exp (x / 2) := by
  rw [Real.sinh_eq]; linarith [Real.exp_pos (-(x / 2))]

/-- Holomorphy of the marked handle integral `gF_full` on `arcStrip a β` by dominated
differentiation under the integral sign. -/
theorem differentiableOn_gF_full_arcStrip (OG : OriginalGravitationalData SpinSection) :
    DifferentiableOn ℂ (fun α => ReplicaDirac.gF_full (OG.toGravSource 0 0)
      (ReplicaDirac.arcS OG.a α) (ReplicaDirac.arcT OG.a OG.β α)) (ReplicaDirac.arcStrip OG.a OG.β) := by
  refine ReplicaDirac.differentiableOn_integral_of_hol_dominated (μ := volume.restrict (Ioi OG.Q.b₀))
    (ReplicaDirac.isOpen_arcStrip OG.a OG.β) ?_ ?_ ?_
  · filter_upwards [OG.hH_hol] with L hLh
    exact (differentiableOn_const _).mul hLh
  · intro α hα
    exact ((continuous_const.mul Complex.continuous_ofReal).aestronglyMeasurable).mul
      (OG.hH_meas_strip α hα)
  · intro c _ rad _ hsub
    obtain ⟨τ_star, hτ_star, M_aux, hM_aux, hbd⟩ :=
      OG.hH_compact_bd (closedBall c rad) (isCompact_closedBall c rad) hsub
    set a_h : ℝ := OG.Q.C / (4 * τ_star)
    have ha_h : 0 < a_h := by have := OG.Q.hC; positivity
    have hnu : 0 ≤ ReplicaDirac.nuTop := by unfold ReplicaDirac.nuTop; positivity
    set K_eff : ℝ := ReplicaDirac.nuTop * (M_aux * OG.K * ((1 + 4 * Real.pi ^ 2) / 48))
    have hK_eff : 0 ≤ K_eff := by dsimp only [K_eff]; have := OG.hK; positivity
    refine ⟨fun L => K_eff * ((1 + L) ^ 3 * Real.exp (-a_h * L ^ 2 + (OG.η + 1 / 2) * L)),
      (ReplicaDirac.integrableOn_cubicGaussian_Ioi (b₀ := OG.Q.b₀) ha_h (by linarith [OG.hη] : 0 ≤ OG.η + 1 / 2)).const_mul K_eff,
      (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun L (hL : OG.Q.b₀ < L) => ?_)⟩
    have hL0 : 0 < L := lt_trans OG.Q.hb₀ hL
    refine ⟨by positivity, fun α hα => ?_⟩
    change ‖(ReplicaDirac.nuTop : ℂ) * (L : ℂ) * OG.H_int_C OG.σ L
      (ReplicaDirac.arcS OG.a α) (ReplicaDirac.arcT OG.a OG.β α)‖ ≤ _
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hnu, Real.norm_of_nonneg hL0.le]
    have hP : OG.P₀ L + OG.P₁ L ≤ (OG.K * ((1 + 4 * Real.pi ^ 2) / 48)) * (1 + L) ^ 2 * Real.exp (OG.η * L) := by
      calc OG.P₀ L + OG.P₁ L ≤ OG.K * ReplicaDirac.wpVolume11 L * Real.exp (OG.η * L) := OG.hP_bd L hL
        _ ≤ OG.K * (((1 + 4 * Real.pi ^ 2) / 48) * (1 + L) ^ 2) * Real.exp (OG.η * L) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (ReplicaDirac.wpVolume11_le_quad hL0.le) OG.hK)
              (Real.exp_pos _).le
        _ = _ := by ring
    have hH1 : ‖OG.H_int_C OG.σ L (ReplicaDirac.arcS OG.a α) (ReplicaDirac.arcT OG.a OG.β α)‖ ≤
        (M_aux * Real.exp (L / 2) * Real.exp (-a_h * L ^ 2)) *
          ((OG.K * ((1 + 4 * Real.pi ^ 2) / 48)) * (1 + L) ^ 2 * Real.exp (OG.η * L)) := by
      refine (hbd L hL α hα).trans <| mul_le_mul ?_ hP (add_nonneg (OG.hP₀_nn L hL) (OG.hP₁_nn L hL)) (by positivity)
      rw [show -OG.Q.C * L ^ 2 / (4 * τ_star) = -a_h * L ^ 2 by dsimp only [a_h]; ring]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (two_sinh_half_le_exp_half L) hM_aux)
        (Real.exp_pos _).le
    have hexp : Real.exp (L / 2) * Real.exp (-a_h * L ^ 2) * Real.exp (OG.η * L) =
        Real.exp (-a_h * L ^ 2 + (OG.η + 1 / 2) * L) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have hL_le : L ≤ 1 + L := by linarith
    have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hL_le hnu)
      hH1 (norm_nonneg _) (mul_nonneg hnu (by linarith))
    refine h1.trans_eq ?_; dsimp only [K_eff]
    calc ReplicaDirac.nuTop * (1 + L) * (M_aux * Real.exp (L / 2) * Real.exp (-a_h * L ^ 2) *
            (OG.K * ((1 + 4 * Real.pi ^ 2) / 48) * (1 + L) ^ 2 * Real.exp (OG.η * L)))
        = ReplicaDirac.nuTop * (M_aux * OG.K * ((1 + 4 * Real.pi ^ 2) / 48)) *
            ((1 + L) ^ 3 * (Real.exp (L / 2) * Real.exp (-a_h * L ^ 2) * Real.exp (OG.η * L))) := by ring
      _ = _ := by rw [hexp]

/-- Holomorphy of the reflecting NS annular covariance `C_FZ_full` on `arcStrip a β`. -/
theorem differentiableOn_C_FZ_full_arcStrip (OG : OriginalGravitationalData SpinSection) :
    DifferentiableOn ℂ (fun α => ReplicaDirac.C_FZ_full (OG.toGravSource 0 0)
      (ReplicaDirac.arcS OG.a α) (ReplicaDirac.arcT OG.a OG.β α)) (ReplicaDirac.arcStrip OG.a OG.β) := by
  refine ReplicaDirac.differentiableOn_integral_of_hol_dominated (μ := volume.restrict (Ioi OG.Q.b₀))
    (ReplicaDirac.isOpen_arcStrip OG.a OG.β) ?_ ?_ ?_
  · exact (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun b hb =>
      (differentiableOn_const _).mul (OG.hM_hol b hb))
  · intro α hα
    have h1 : ContinuousOn (fun b : ℝ => ((b * ReplicaDirac.jtTrumpet OG.Q.C OG.β b : ℝ) : ℂ) * OG.Z_dirac_C b) (Ioi OG.Q.b₀) :=
      (Complex.continuous_ofReal.comp (by unfold ReplicaDirac.jtTrumpet; fun_prop : Continuous _)).continuousOn.mul
        (OG.hZ_dirac_cont.mono Ioi_subset_Ici_self)
    have h2 : ContinuousOn (fun b : ℝ => OG.M_geo_C b (ReplicaDirac.arcS OG.a α) (ReplicaDirac.arcT OG.a OG.β α)) (Ioi OG.Q.b₀) :=
      OG.hM_cont_strip.comp (continuousOn_id.prodMk continuousOn_const) fun b (hb : OG.Q.b₀ < b) => ⟨hb.le, hα⟩
    exact (h1.mul h2).aestronglyMeasurable measurableSet_Ioi
  · intro c _ rad _ hsub
    obtain ⟨τ_ann, hτ_ann, M_ann, hM_ann, hbd⟩ :=
      OG.hM_compact_bd (closedBall c rad) (isCompact_closedBall c rad) hsub
    set a_a : ℝ := OG.Q.C / (4 * τ_ann)
    have ha_a : 0 < a_a := by have := OG.Q.hC; positivity
    set K_eff : ℝ := Real.sqrt (OG.Q.C / (2 * Real.pi * OG.β)) * OG.K_ann * M_ann
    have hK_eff : 0 ≤ K_eff := by have := OG.hK_ann; positivity
    refine ⟨fun b => K_eff * ((1 + b) ^ 3 * Real.exp (-a_a * b ^ 2 + (OG.η_ann + 1 / 2) * b)),
      (ReplicaDirac.integrableOn_cubicGaussian_Ioi (b₀ := OG.Q.b₀) ha_a (by linarith [OG.hη_ann] : 0 ≤ OG.η_ann + 1 / 2)).const_mul K_eff,
      (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun b (hb : OG.Q.b₀ < b) => ?_)⟩
    have hb0 : 0 < b := lt_trans OG.Q.hb₀ hb
    refine ⟨by positivity, fun α hα => ?_⟩
    change ‖((b * ReplicaDirac.jtTrumpet OG.Q.C OG.β b : ℝ) : ℂ) * OG.Z_dirac_C b *
      OG.M_geo_C b (ReplicaDirac.arcS OG.a α) (ReplicaDirac.arcT OG.a OG.β α)‖ ≤ _
    have hT_nn : 0 ≤ ReplicaDirac.jtTrumpet OG.Q.C OG.β b := by unfold ReplicaDirac.jtTrumpet; positivity
    have hT_le : ReplicaDirac.jtTrumpet OG.Q.C OG.β b ≤ Real.sqrt (OG.Q.C / (2 * Real.pi * OG.β)) := by
      unfold ReplicaDirac.jtTrumpet
      have hneg : -OG.Q.C * b ^ 2 / (2 * OG.β) ≤ 0 := by
        rw [neg_mul, neg_div]; exact neg_nonpos.mpr (by have := OG.Q.hC; have := OG.hβ; positivity)
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr hneg)
        (Real.sqrt_nonneg (OG.Q.C / (2 * Real.pi * OG.β)))
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg hb0.le hT_nn)]
    have hM1 : ‖OG.M_geo_C b (ReplicaDirac.arcS OG.a α) (ReplicaDirac.arcT OG.a OG.β α)‖ ≤
        M_ann * Real.exp (b / 2) * Real.exp (-a_a * b ^ 2) := by
      refine (hbd b hb α hα).trans ?_
      rw [show -OG.Q.C * b ^ 2 / (4 * τ_ann) = -a_a * b ^ 2 by dsimp only [a_a]; ring]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (two_sinh_half_le_exp_half b) hM_ann) (Real.exp_pos _).le
    have h1 := mul_le_mul (mul_le_mul (mul_le_mul (show b ≤ 1 + b by linarith) hT_le hT_nn (by positivity))
      (OG.hZ_dirac_bound b hb) (norm_nonneg _) (by positivity)) hM1 (norm_nonneg _) (by have := OG.hK_ann; positivity)
    have hexp : Real.exp (OG.η_ann * b) * (Real.exp (b / 2) * Real.exp (-a_a * b ^ 2)) =
        Real.exp (-a_a * b ^ 2 + (OG.η_ann + 1 / 2) * b) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    refine h1.trans_eq ?_; dsimp only [K_eff]
    calc (1 + b) * Real.sqrt (OG.Q.C / (2 * Real.pi * OG.β)) * (OG.K_ann * (1 + b) ^ 2 * Real.exp (OG.η_ann * b)) *
            (M_ann * Real.exp (b / 2) * Real.exp (-a_a * b ^ 2))
        = Real.sqrt (OG.Q.C / (2 * Real.pi * OG.β)) * OG.K_ann * M_ann *
            ((1 + b) ^ 3 * (Real.exp (OG.η_ann * b) * (Real.exp (b / 2) * Real.exp (-a_a * b ^ 2)))) := by ring
      _ = _ := by rw [hexp]

/-- Holomorphy of the assembled gravitational receiving functional `J_grav_full` on `arcStrip a β`. -/
theorem differentiableOn_J_grav_full_arcStrip (OG : OriginalGravitationalData SpinSection) :
    DifferentiableOn ℂ (fun α => ReplicaDirac.J_grav_full (OG.toGravSource 0 0)
      (ReplicaDirac.arcS OG.a α) (ReplicaDirac.arcT OG.a OG.β α)) (ReplicaDirac.arcStrip OG.a OG.β) := by
  unfold ReplicaDirac.J_grav_full ReplicaDirac.gravReceivingJ ReplicaDirac.ownReceivingQuotient
  exact (((OG.differentiableOn_gF_full_arcStrip.div_const _).sub
    ((OG.hF₀_hol.mul (differentiableOn_const _)).div_const _)).sub
    (OG.differentiableOn_C_FZ_full_arcStrip.div_const _)).add
    ((OG.hF₀_hol.mul (differentiableOn_const _)).div_const _)

/-- Exact identical-factor double-cap representation of `b2GravFull` via
`two_factor_independent_receiving_assembly`. -/
theorem b2GravFull_eq_doubleCap (OG : OriginalGravitationalData SpinSection) (t₁ t₂ : ℝ) :
    Tendsto (ReplicaDirac.twoFactorGravReceivingB2_R (OG.toGravSource t₁ t₂) (OG.toGravSource t₁ t₂) OG.r)
      atTop (𝓝 (OG.b2GravFull t₁ t₂)) ∧
    OG.b2GravFull t₁ t₂ =
      -(4 * (OG.N : ℂ) * (1 + (OG.r : ℂ) ^ 2) / (canonZ OG.Q.C OG.β : ℂ)) *
        (ReplicaDirac.doubleCapIntegral (ReplicaDirac.realTimeZ OG.β t₁) (OG.β : ℂ) (OG.a : ℂ) (OG.a : ℂ)
            (ReplicaDirac.J_grav_full (OG.toGravSource 0 0)) OG.F₀_C +
         ReplicaDirac.doubleCapIntegral (ReplicaDirac.realTimeZ OG.β t₂) (OG.β : ℂ) (OG.a : ℂ) (OG.a : ℂ)
            (ReplicaDirac.J_grav_full (OG.toGravSource 0 0)) OG.F₀_C) := by
  have hass := ReplicaDirac.two_factor_independent_receiving_assembly
    (OG.toGravSource t₁ t₂) (OG.toGravSource t₁ t₂) (OG.toGravSource_exchanged t₁ t₂) OG.r OG.hr
  refine ⟨hass.2.2.1, ?_⟩
  change ReplicaDirac.twoFactorGravReceivingB2_full (OG.toGravSource t₁ t₂) (OG.toGravSource t₁ t₂) OG.r = _
  rw [hass.2.2.2]
  have hJ_eq : ReplicaDirac.J_grav_full (OG.toGravSource t₁ t₂) = ReplicaDirac.J_grav_full (OG.toGravSource 0 0) := rfl
  rw [hJ_eq]
  unfold ReplicaDirac.geomTimeZ
  simp only [Bool.false_eq_true, ↓reduceIte]
  dsimp only [OriginalGravitationalData.toGravSource]
  push_cast; ring

end OriginalGravitationalData

end FixedGravitationalPackage

/-! ### Section 3: Identical-Factor Co-Moving Assembly and Original `F₂₂` Obstruction -/

section OriginalF22Obstruction

/-- Under identical factor data (`P₁ = P₂`, `a₁ = a₂`), the exchanged factor-2 receiving
coefficient equals the factor-1 receiving coefficient (`b2Factor₂ = b2Factor₁`). -/
theorem b2Factor2_eq_b2Factor1_identical (P : PhysicalCoMovingDensityData) (N : ℕ) {β : ℝ} (hβ : 0 < β)
    {a : ℂ} (ha : 0 < a.re) (t₁ t₂ : ℝ)
    (he : ContinuousOn P.e_canon (Icc (-P.a_raw) P.a_raw))
    (hEq : ContinuousOn P.E_q (Icc (-P.a_raw) P.a_raw)) :
    let G := PhysicalCoMovingDensityData.physicalJointDoubleCapSource P P N hβ ha ha t₁ t₂ he he hEq hEq
    G.b2Factor₂ = G.b2Factor₁ := by
  intro G
  unfold JointDoubleCapCoMovingSource.b2Factor₂ JointDoubleCapCoMovingSource.b2Factor₁
  congr 1; congr 1 <;>
  · unfold ReplicaDirac.doubleCapIntegral; congr 1
    exact intervalIntegral.integral_congr fun u _ => intervalIntegral.integral_congr fun v _ => mul_comm _ _

/-- Finite-mesh two-factor co-moving receiving coefficient `b_{2,1}^{(k)} + r² b_{2,2}^{(k)}`
returned by `physical_joint_doubleCap_f2_tendsto` on identical physical factor data. -/
def OriginalGravitationalData.b2CoMovingJoint {SpinSection : Type*}
    (OG : OriginalGravitationalData SpinSection) (k : ℕ) (t₁ t₂ : ℝ) : ℂ :=
  let S := OG.Q.toPhysicalSourceSequence
  let P := S.toPhysicalData k
  have haC : 0 < (OG.a : ℂ).re := by simpa using OG.ha
  let G := PhysicalCoMovingDensityData.physicalJointDoubleCapSource P P OG.N OG.hβ haC haC t₁ t₂
    (S.he_cont k) (S.he_cont k) (S.hEq_cont k) (S.hEq_cont k)
  G.b2Factor₁ + (OG.r : ℂ) ^ 2 * G.b2Factor₂

private lemma analytic_eq_on_arcStrip_of_real_interval {a β : ℝ} (ha : 0 < a) (hβ : 0 < β)
    {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ReplicaDirac.arcStrip a β))
    (hg : DifferentiableOn ℂ g (ReplicaDirac.arcStrip a β))
    (heq : ∀ x ∈ Ioo (-2 * a) (β + 2 * a), f (x : ℂ) = g (x : ℂ)) :
    ∀ α ∈ ReplicaDirac.arcStrip a β, f α = g α := by
  have hdiff : DifferentiableOn ℂ (fun α => f α - g α) (ReplicaDirac.arcStrip a β) := hf.sub hg
  have hI : ∀ w ∈ ReplicaDirac.timeStrip a β, (f - g) (ReplicaDirac.complexTimeZ β w) = 0 := by
    have hana := hdiff.analyticOnNhd (ReplicaDirac.isOpen_arcStrip a β)
    have h0_mem : (0 : ℂ) ∈ ReplicaDirac.arcStrip a β := by
      simp only [ReplicaDirac.arcStrip, mem_setOf_eq, Complex.zero_re]; exact ⟨by linarith, by linarith⟩
    have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), f z - g z = 0 := by
      rw [Filter.frequently_iff]; intro U hU
      rw [mem_nhdsWithin] at hU; rcases hU with ⟨V, hV_open, h0V, hVU⟩
      obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hV_open 0 h0V
      set ε : ℝ := min (δ / 2) (min a (β / 2))
      have hε : 0 < ε := lt_min (half_pos hδ_pos) (lt_min ha (half_pos hβ))
      refine ⟨(ε : ℂ), hVU ⟨hball ?_, Complex.ofReal_ne_zero.mpr hε.ne'⟩, sub_eq_zero.mpr (heq ε ⟨by linarith [min_le_right (δ / 2) (min a (β / 2)), min_le_left a (β / 2)], by linarith [min_le_right (δ / 2) (min a (β / 2)), min_le_right a (β / 2)]⟩)⟩
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hε.le]
      linarith [min_le_left (δ / 2) (min a (β / 2))]
    have hzero := hana.eqOn_zero_of_preconnected_of_frequently_eq_zero (ReplicaDirac.convex_arcStrip a β).isPreconnected h0_mem hfreq
    intro w hw; exact hzero (ReplicaDirac.complexTimeZ_mem_arcStrip hw).1
  intro α hα
  set w : ℂ := -Complex.I * (α - ((β / 2 : ℝ) : ℂ))
  have hw_eq : ReplicaDirac.complexTimeZ β w = α := by
    unfold ReplicaDirac.complexTimeZ; dsimp only [w]
    linear_combination -(α - ((β / 2 : ℝ) : ℂ)) * Complex.I_sq
  have hw_mem : w ∈ ReplicaDirac.timeStrip a β := by
    simp only [ReplicaDirac.timeStrip, mem_setOf_eq, w, Complex.mul_im, Complex.neg_im,
      Complex.I_re, Complex.I_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, neg_mul, one_mul, zero_add, abs_neg]
    simp only [ReplicaDirac.arcStrip, mem_setOf_eq] at hα
    rw [abs_lt]; constructor <;> linarith [hα.1, hα.2]
  have hz := hI w hw_mem
  rw [hw_eq] at hz
  exact sub_eq_zero.mp hz

private lemma doubleCapIntegral_div_const (z β a₁ a₂ c : ℂ) (K₁ F₂ : ℂ → ℂ → ℂ) :
    ReplicaDirac.doubleCapIntegral z β a₁ a₂ K₁ (fun S T => F₂ S T / c) =
      ReplicaDirac.doubleCapIntegral z β a₁ a₂ K₁ F₂ / c := by
  unfold ReplicaDirac.doubleCapIntegral
  have h1 : ∀ u : ℝ, ∫ v in (0 : ℝ)..1, K₁ (2 * a₁ + ReplicaDirac.capAlpha z β u v) (2 * a₁ + ReplicaDirac.capAlphaPrime z β u v) *
        (F₂ (2 * a₂ + ReplicaDirac.capAlpha z β u v) (2 * a₂ + ReplicaDirac.capAlphaPrime z β u v) / c) =
      (∫ v in (0 : ℝ)..1, K₁ (2 * a₁ + ReplicaDirac.capAlpha z β u v) (2 * a₁ + ReplicaDirac.capAlphaPrime z β u v) *
        F₂ (2 * a₂ + ReplicaDirac.capAlpha z β u v) (2 * a₂ + ReplicaDirac.capAlphaPrime z β u v)) / c := fun u => by
    simp_rw [← mul_div_assoc]; exact intervalIntegral.integral_div c _
  simp_rw [h1]; rw [intervalIntegral.integral_div c _, mul_div_assoc]

private lemma doubleCapIntegral_sub_eq_diff {a β : ℝ} (ha : 0 < a) (hβ : 0 < β) (t : ℝ)
    {J₁ J₂ F : ℂ → ℂ → ℂ} {F_1v : ℂ → ℂ}
    (hJ₁ : DifferentiableOn ℂ (fun α => J₁ (ReplicaDirac.arcS a α) (ReplicaDirac.arcT a β α)) (ReplicaDirac.arcStrip a β))
    (hJ₂ : DifferentiableOn ℂ (fun α => J₂ (ReplicaDirac.arcS a α) (ReplicaDirac.arcT a β α)) (ReplicaDirac.arcStrip a β))
    (hF_hol : DifferentiableOn ℂ F_1v (ReplicaDirac.arcStrip a β))
    (hF_eq : ∀ α ∈ ReplicaDirac.arcStrip a β, F (ReplicaDirac.arcS a α) (ReplicaDirac.arcT a β α) = F_1v α) :
    ReplicaDirac.doubleCapIntegral (ReplicaDirac.realTimeZ β t) (β : ℂ) (a : ℂ) (a : ℂ) J₁ F -
      ReplicaDirac.doubleCapIntegral (ReplicaDirac.realTimeZ β t) (β : ℂ) (a : ℂ) (a : ℂ) J₂ (fun S _ => F_1v (S - 2 * (a : ℂ))) =
    ReplicaDirac.doubleCapIntegral (ReplicaDirac.realTimeZ β t) (β : ℂ) (a : ℂ) (a : ℂ)
      (fun S _ => F_1v (S - 2 * (a : ℂ)) * (J₁ S (2 * (a : ℂ) + (β : ℂ) - (S - 2 * (a : ℂ))) -
        J₂ S (2 * (a : ℂ) + (β : ℂ) - (S - 2 * (a : ℂ))))) (fun _ _ => 1) := by
  set z : ℂ := ReplicaDirac.realTimeZ β t
  have hz : z ∈ ReplicaDirac.arcStrip a β ∧ (β : ℂ) - z ∈ ReplicaDirac.arcStrip a β := by
    have ht : (t : ℂ) ∈ ReplicaDirac.timeStrip a β := by simp [ReplicaDirac.timeStrip]; linarith
    simpa [z, ReplicaDirac.complexTimeZ_ofReal] using ReplicaDirac.complexTimeZ_mem_arcStrip ht
  let φ : ℝ × ℝ → ℂ := fun q => ReplicaDirac.capAlpha z (β : ℂ) q.1 q.2
  have hφ_c : Continuous φ :=
    ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_fst)).mul continuous_const).add
      ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_snd)).mul continuous_const)
  have hφ_mem : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, φ q ∈ ReplicaDirac.arcStrip a β := fun q hq =>
    ReplicaDirac.capAlpha_mem_arcStrip ha hβ hz.1 hz.2 hq.1 hq.2
  have hpt : ∀ u v : ℝ, 2 * (a : ℂ) + ReplicaDirac.capAlpha z (β : ℂ) u v = ReplicaDirac.arcS a (φ (u, v)) ∧
      2 * (a : ℂ) + ReplicaDirac.capAlphaPrime z (β : ℂ) u v = ReplicaDirac.arcT a β (φ (u, v)) ∧
      ReplicaDirac.arcS a (φ (u, v)) - 2 * (a : ℂ) = φ (u, v) := fun u v =>
    ⟨rfl, by unfold ReplicaDirac.arcT ReplicaDirac.capAlphaPrime φ; ring, by unfold ReplicaDirac.arcS; ring⟩
  have hint_out : ∀ {g : ℂ → ℂ}, ContinuousOn g (ReplicaDirac.arcStrip a β) →
      IntervalIntegrable (fun u => ∫ v in (0 : ℝ)..1, g (φ (u, v))) volume 0 1 := fun {g} hg => by
    have hc : ContinuousOn (fun q => g (φ q)) (Icc 0 1 ×ˢ Icc 0 1) := hg.comp hφ_c.continuousOn hφ_mem
    obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hc
    exact ((continuousOn_of_dominated (μ := volume.restrict (Ioc 0 1)) (bound := fun _ => B)
      (fun u hu => ((hc.comp (continuousOn_const.prodMk continuousOn_id) fun v hv => ⟨hu, hv⟩).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
      (fun u hu => (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun v hv => hB (u, v) ⟨hu, Ioc_subset_Icc_self hv⟩))
      (integrableOn_const (hs := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne))
      ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun v hv =>
        hc.comp (continuousOn_id.prodMk continuousOn_const) fun u hu => ⟨hu, Ioc_subset_Icc_self hv⟩))).congr
      fun _ _ => intervalIntegral.integral_of_le zero_le_one).intervalIntegrable_of_Icc zero_le_one
  unfold ReplicaDirac.doubleCapIntegral; rw [← mul_sub]; congr 1
  have hL1 : (∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, J₁ (2 * (a : ℂ) + ReplicaDirac.capAlpha z (β : ℂ) u v)
      (2 * (a : ℂ) + ReplicaDirac.capAlphaPrime z (β : ℂ) u v) *
      F (2 * (a : ℂ) + ReplicaDirac.capAlpha z (β : ℂ) u v) (2 * (a : ℂ) + ReplicaDirac.capAlphaPrime z (β : ℂ) u v)) =
    ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, J₁ (ReplicaDirac.arcS a (φ (u, v))) (ReplicaDirac.arcT a β (φ (u, v))) * F_1v (φ (u, v)) :=
    intervalIntegral.integral_congr fun u hu => intervalIntegral.integral_congr fun v hv => by
      rw [Set.uIcc_of_le zero_le_one] at hu hv
      rw [(hpt u v).1, (hpt u v).2.1, hF_eq (φ (u, v)) (hφ_mem (u, v) ⟨hu, hv⟩)]
  have hL2 : (∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, J₂ (2 * (a : ℂ) + ReplicaDirac.capAlpha z (β : ℂ) u v)
      (2 * (a : ℂ) + ReplicaDirac.capAlphaPrime z (β : ℂ) u v) * F_1v (2 * (a : ℂ) + ReplicaDirac.capAlpha z (β : ℂ) u v - 2 * (a : ℂ))) =
    ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, J₂ (ReplicaDirac.arcS a (φ (u, v))) (ReplicaDirac.arcT a β (φ (u, v))) * F_1v (φ (u, v)) :=
    intervalIntegral.integral_congr fun u _ => intervalIntegral.integral_congr fun v _ => by
      rw [(hpt u v).1, (hpt u v).2.1, (hpt u v).2.2]
  rw [hL1, hL2, ← intervalIntegral.integral_sub
    (hint_out (g := fun α => J₁ (ReplicaDirac.arcS a α) (ReplicaDirac.arcT a β α) * F_1v α) (hJ₁.continuousOn.mul hF_hol.continuousOn))
    (hint_out (g := fun α => J₂ (ReplicaDirac.arcS a α) (ReplicaDirac.arcT a β α) * F_1v α) (hJ₂.continuousOn.mul hF_hol.continuousOn))]
  refine intervalIntegral.integral_congr fun u hu => ?_
  rw [Set.uIcc_of_le zero_le_one] at hu
  have hi1 : IntervalIntegrable (fun v => J₁ (ReplicaDirac.arcS a (φ (u, v))) (ReplicaDirac.arcT a β (φ (u, v))) * F_1v (φ (u, v))) volume 0 1 :=
    (((hJ₁.continuousOn.mul hF_hol.continuousOn).comp hφ_c.continuousOn hφ_mem).comp
      (continuousOn_const.prodMk continuousOn_id) fun v hv => ⟨hu, hv⟩).intervalIntegrable_of_Icc zero_le_one
  have hi2 : IntervalIntegrable (fun v => J₂ (ReplicaDirac.arcS a (φ (u, v))) (ReplicaDirac.arcT a β (φ (u, v))) * F_1v (φ (u, v))) volume 0 1 :=
    (((hJ₂.continuousOn.mul hF_hol.continuousOn).comp hφ_c.continuousOn hφ_mem).comp
      (continuousOn_const.prodMk continuousOn_id) fun v hv => ⟨hu, hv⟩).intervalIntegrable_of_Icc zero_le_one
  rw [← intervalIntegral.integral_sub hi1 hi2]
  exact intervalIntegral.integral_congr fun v _ => by
    dsimp only; rw [(hpt u v).1, (hpt u v).2.2]; unfold ReplicaDirac.arcT; ring

/-- **Original Two-Time `F₂₂` No-Open-Window Obstruction:**
for one fixed identical-factor physical source and geometric package `OG`:
1. At every mesh `k` and real time pair `(t₁, t₂)`, the rescaled finite-source two-time first-cap
   observable converges as `D₁, D₂ → ∞` (with scale ratio `→ r`) to `OG.b2CoMovingJoint k t₁ t₂`.
2. As `k → ∞`, `OG.b2CoMovingJoint k t₁ t₂ → b2CoFull t₁ t₂` via `physical_complex_arc_transfer`.
3. As `R → ∞`, `twoFactorGravReceivingB2_R → OG.b2GravFull t₁ t₂`.
4. The exact difference equals `-(4 N (1 + r²) / Z_C(β)) * (L_Δ(t₁) + L_Δ(t₂))`.
5. On EVERY nonempty open rectangle `Ioo u₁ v₁ × Ioo u₂ v₂`, `OG.b2GravFull` and `b2CoFull`
   cannot agree identically (and in fact disagree at some distinct pair `t₁ ≠ t₂`). -/
theorem original_f22_no_open_window_agreement {SpinSection : Type*}
    (OG : OriginalGravitationalData SpinSection) :
    let S := OG.Q.toPhysicalSourceSequence
    let G₀ := OG.toGravSource 0 0
    ∃ F₀_hol J_co_hol : ℂ → ℂ, ∃ b2CoFull : ℝ → ℝ → ℂ,
      DifferentiableOn ℂ F₀_hol (ReplicaDirac.arcStrip OG.a OG.β) ∧
      DifferentiableOn ℂ J_co_hol (ReplicaDirac.arcStrip OG.a OG.β) ∧
      (∀ (k : ℕ) (t₁ t₂ : ℝ) (D₁ D₂ : ℕ → ℕ),
        Tendsto D₁ atTop atTop → Tendsto D₂ atTop atTop →
        Tendsto (fun j => (S.toPhysicalData k).toFiniteHeadDensitySource.receivingScale (D₁ j) /
            (S.toPhysicalData k).toFiniteHeadDensitySource.receivingScale (D₂ j)) atTop (𝓝 OG.r) →
        let P := S.toPhysicalData k
        have haC : 0 < (OG.a : ℂ).re := by simpa using OG.ha
        let Gk := PhysicalCoMovingDensityData.physicalJointDoubleCapSource P P OG.N OG.hβ haC haC t₁ t₂
          (S.he_cont k) (S.he_cont k) (S.hEq_cont k) (S.hEq_cont k)
        Tendsto (fun j : ℕ => (((P.toFiniteHeadDensitySource.receivingScale (D₁ j) : ℝ) : ℂ) ^ 2) *
            (jointModeExpect P.I (D₁ j) P.I (D₂ j)
                (fun ω₁ ω₂ => -(4 * (OG.N : ℂ)) *
                  (ReplicaDirac.doubleCapIntegral (((OG.β / 2 : ℝ) : ℂ) + Complex.I * (t₁ : ℂ)) (OG.β : ℂ) (OG.a : ℂ) (OG.a : ℂ)
                      (fun S_arc T_arc => P.physicalTwoPointObs S_arc T_arc (D₁ j) ω₁ / P.physicalEmptyObs OG.β (D₁ j) ω₁)
                      (fun S_arc T_arc => P.physicalTwoPointObs S_arc T_arc (D₂ j) ω₂ / P.physicalEmptyObs OG.β (D₂ j) ω₂) +
                    ReplicaDirac.doubleCapIntegral (((OG.β / 2 : ℝ) : ℂ) + Complex.I * (t₂ : ℂ)) (OG.β : ℂ) (OG.a : ℂ) (OG.a : ℂ)
                      (fun S_arc T_arc => P.physicalTwoPointObs S_arc T_arc (D₁ j) ω₁ / P.physicalEmptyObs OG.β (D₁ j) ω₁)
                      (fun S_arc T_arc => P.physicalTwoPointObs S_arc T_arc (D₂ j) ω₂ / P.physicalEmptyObs OG.β (D₂ j) ω₂))) -
              Gk.f2Base))
          atTop (𝓝 (OG.b2CoMovingJoint k t₁ t₂))) ∧
      (∀ t₁ t₂ : ℝ, Tendsto (fun k => OG.b2CoMovingJoint k t₁ t₂) atTop (𝓝 (b2CoFull t₁ t₂))) ∧
      (∀ t₁ t₂ : ℝ, Tendsto (ReplicaDirac.twoFactorGravReceivingB2_R (OG.toGravSource t₁ t₂) (OG.toGravSource t₁ t₂) OG.r)
        atTop (𝓝 (OG.b2GravFull t₁ t₂))) ∧
      (∀ t₁ t₂ : ℝ,
        let H_diff : ℂ → ℂ := fun α => F₀_hol α *
          (ReplicaDirac.J_grav_full G₀ (ReplicaDirac.arcS OG.a α) (ReplicaDirac.arcT OG.a OG.β α) - J_co_hol α)
        let L_diff : ℝ → ℂ := fun t => ReplicaDirac.doubleCapIntegral (ReplicaDirac.realTimeZ OG.β t)
          (OG.β : ℂ) (OG.a : ℂ) (OG.a : ℂ) (fun S_arc _ => H_diff (S_arc - 2 * (OG.a : ℂ))) (fun _ _ => 1)
        OG.b2GravFull t₁ t₂ - b2CoFull t₁ t₂ =
          -(4 * (OG.N : ℂ) * (1 + (OG.r : ℂ) ^ 2) / (canonZ OG.Q.C OG.β : ℂ)) * (L_diff t₁ + L_diff t₂)) ∧
      (∀ {u₁ v₁ u₂ v₂ : ℝ}, u₁ < v₁ → u₂ < v₂ →
        ∃ t₁ ∈ Ioo u₁ v₁, ∃ t₂ ∈ Ioo u₂ v₂, OG.b2GravFull t₁ t₂ ≠ b2CoFull t₁ t₂) ∧
      (∀ {u₁ v₁ u₂ v₂ : ℝ}, u₁ < v₁ → u₂ < v₂ →
        ∃ t₁ ∈ Ioo u₁ v₁, ∃ t₂ ∈ Ioo u₂ v₂, t₁ ≠ t₂ ∧ OG.b2GravFull t₁ t₂ ≠ b2CoFull t₁ t₂) := by
  intro S G₀
  set B : ℝ := OG.β + 4 * OG.a
  have hB : 0 < B := by dsimp only [B]; linarith [OG.hβ, OG.ha]
  have hβB : OG.β < B := by dsimp only [B]; linarith [OG.ha]
  have hstage := prescribed_qjt_staged_collision_application OG.Q OG.hβ hB OG.hK OG.hη
    OG.hM_meas OG.hμ_fin OG.hμ_mass OG.hM_fk OG.hP₀_nn OG.hP₁_nn OG.hP_bd OG.hD_meas OG.hD_bd
    OG.hH_meas_real OG.hH_decomp G₀ rfl rfl rfl rfl OG.hF₀_real OG.hD_real OG.hZ_real OG.hH_real OG.hM_real
  let D : SharedRealAxisCollisionData :=
    { C := S.C, b₀ := S.b₀, β := OG.β, B := B, Z₀ := S.Z₀, K := OG.K, η := OG.η,
      hC := S.hC, hb₀ := S.hb₀, hβ := OG.hβ, hB := hB, hZ₀ := S.hZ₀, hK := OG.hK, hη := OG.hη,
      Z_Dir := S.Z_Dir, D_int := OG.D_int_R, P₀ := OG.P₀, P₁ := OG.P₁, M_geo := OG.M_geo_R, H_int := OG.H_int_R,
      hZ_meas := (S.hZ_cont.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi,
      hZ_bd := fun b (hb : S.b₀ < b) => S.hZ_bd b (show S.b₀ ≤ b from hb.le), hM_meas := OG.hM_meas,
      hM_wind := fun L hL S_arc T_arc hS hT hST => by
        rw [← hST]; exact abs_prim_sub_geo_from_fk S.hC S.hb₀ hL.le hS hT
          (OG.hμ_fin L hL S_arc T_arc hS hT hST) (OG.hμ_mass L hL S_arc T_arc hS hT hST) (OG.hM_fk L hL S_arc T_arc hS hT hST),
      hP₀_nn := OG.hP₀_nn, hP₁_nn := OG.hP₁_nn, hP_bd := OG.hP_bd, hD_meas := OG.hD_meas, hD_bd := OG.hD_bd,
      hH_meas := OG.hH_meas_real, hH_decomp := OG.hH_decomp }
  have hJ_real_lim : ∀ {S_arc T_arc : ℝ}, 0 < S_arc → 0 < T_arc →
      Tendsto (fun k => ((S.toPhysicalData k).toPhysicalOwnResponse OG.hβ (S.hEq_cont k) (S_arc : ℂ) (T_arc : ℂ)).ownCoeff)
        atTop (𝓝 (D.J_co_real S_arc T_arc)) := hstage.2.2.1
  have hres_rev : Tendsto (fun T : ℝ => (T : ℂ) * (ReplicaDirac.J_grav_full G₀ ((B - T : ℝ) : ℂ) (T : ℂ) -
      D.J_co_real (B - T) T)) (𝓝[>] 0) (𝓝 (D.normalizedResidue : ℂ)) := hstage.2.2.2.1
  have hres_fwd : Tendsto (fun T : ℝ => (T : ℂ) * (ReplicaDirac.J_grav_full G₀ (T : ℂ) ((B - T : ℝ) : ℂ) -
      D.J_co_real T (B - T))) (𝓝[>] 0) (𝓝 (D.normalizedResidue : ℂ)) := hstage.2.2.2.2
  rcases physical_complex_arc_transfer S OG.ha OG.hβ D hJ_real_lim with
    ⟨F₀_hol, J_co_hol, hF_hol, hJ_hol, _, _, hF_real, hJ_real, hcap_lim⟩
  let b2CoFull : ℝ → ℝ → ℂ := fun t₁ t₂ =>
    -(4 * (OG.N : ℂ) * (1 + (OG.r : ℂ) ^ 2) / (canonZ OG.Q.C OG.β : ℂ)) *
      (ReplicaDirac.doubleCapIntegral (ReplicaDirac.realTimeZ OG.β t₁) (OG.β : ℂ) (OG.a : ℂ) (OG.a : ℂ)
          (fun S_arc _ => J_co_hol (S_arc - 2 * (OG.a : ℂ)))
          (fun S_arc _ => F₀_hol (S_arc - 2 * (OG.a : ℂ))) +
       ReplicaDirac.doubleCapIntegral (ReplicaDirac.realTimeZ OG.β t₂) (OG.β : ℂ) (OG.a : ℂ) (OG.a : ℂ)
          (fun S_arc _ => J_co_hol (S_arc - 2 * (OG.a : ℂ)))
          (fun S_arc _ => F₀_hol (S_arc - 2 * (OG.a : ℂ))))
  have hF_agree : ∀ α ∈ ReplicaDirac.arcStrip OG.a OG.β,
      OG.F₀_C (ReplicaDirac.arcS OG.a α) (ReplicaDirac.arcT OG.a OG.β α) = F₀_hol α :=
    analytic_eq_on_arcStrip_of_real_interval OG.ha OG.hβ OG.hF₀_hol hF_hol fun x hx => by
      rw [show ReplicaDirac.arcS OG.a (x : ℂ) = ((2 * OG.a + x : ℝ) : ℂ) by unfold ReplicaDirac.arcS; push_cast; ring,
        show ReplicaDirac.arcT OG.a OG.β (x : ℂ) = ((2 * OG.a + OG.β - x : ℝ) : ℂ) by unfold ReplicaDirac.arcT; push_cast; ring,
        OG.hF₀_real (2 * OG.a + x) (2 * OG.a + OG.β - x) (by linarith [hx.1]) (by linarith [hx.2]), hF_real x hx]; rfl
  let H_diff : ℂ → ℂ := fun α => F₀_hol α *
    (ReplicaDirac.J_grav_full G₀ (ReplicaDirac.arcS OG.a α) (ReplicaDirac.arcT OG.a OG.β α) - J_co_hol α)
  let L_diff : ℝ → ℂ := fun t => ReplicaDirac.doubleCapIntegral (ReplicaDirac.realTimeZ OG.β t)
    (OG.β : ℂ) (OG.a : ℂ) (OG.a : ℂ) (fun S_arc _ => H_diff (S_arc - 2 * (OG.a : ℂ))) (fun _ _ => 1)
  have hH_hol : DifferentiableOn ℂ H_diff (ReplicaDirac.arcStrip OG.a OG.β) :=
    hF_hol.mul (OG.differentiableOn_J_grav_full_arcStrip.sub hJ_hol)
  have hdiff_eq : ∀ t₁ t₂ : ℝ, OG.b2GravFull t₁ t₂ - b2CoFull t₁ t₂ =
      -(4 * (OG.N : ℂ) * (1 + (OG.r : ℂ) ^ 2) / (canonZ OG.Q.C OG.β : ℂ)) * (L_diff t₁ + L_diff t₂) := fun t₁ t₂ => by
    rw [(OG.b2GravFull_eq_doubleCap t₁ t₂).2]; dsimp only [b2CoFull]; rw [← mul_sub]; congr 1
    have hsub_t : ∀ t : ℝ,
        ReplicaDirac.doubleCapIntegral (ReplicaDirac.realTimeZ OG.β t) (OG.β : ℂ) (OG.a : ℂ) (OG.a : ℂ)
            (ReplicaDirac.J_grav_full G₀) OG.F₀_C -
          ReplicaDirac.doubleCapIntegral (ReplicaDirac.realTimeZ OG.β t) (OG.β : ℂ) (OG.a : ℂ) (OG.a : ℂ)
            (fun S_arc _ => J_co_hol (S_arc - 2 * (OG.a : ℂ))) (fun S_arc _ => F₀_hol (S_arc - 2 * (OG.a : ℂ))) =
        L_diff t := fun t => by
      have hd := doubleCapIntegral_sub_eq_diff OG.ha OG.hβ t (J₁ := ReplicaDirac.J_grav_full G₀)
        (J₂ := fun S_arc _ => J_co_hol (S_arc - 2 * (OG.a : ℂ))) (F := OG.F₀_C) (F_1v := F₀_hol)
        OG.differentiableOn_J_grav_full_arcStrip
        (hJ_hol.congr fun α _ => by unfold ReplicaDirac.arcS; ring_nf) hF_hol hF_agree
      refine hd.trans ?_; dsimp only [L_diff, H_diff]; unfold ReplicaDirac.doubleCapIntegral; congr 1
      refine intervalIntegral.integral_congr fun u _ => intervalIntegral.integral_congr fun v _ => ?_
      congr 1; unfold ReplicaDirac.arcS ReplicaDirac.arcT; ring_nf
    linear_combination hsub_t t₁ + hsub_t t₂
  have hno_rect : ∀ {u₁ v₁ u₂ v₂ : ℝ}, u₁ < v₁ → u₂ < v₂ →
      ∃ t₁ ∈ Ioo u₁ v₁, ∃ t₂ ∈ Ioo u₂ v₂, OG.b2GravFull t₁ t₂ ≠ b2CoFull t₁ t₂ := by
    intro u₁ v₁ u₂ v₂ huv₁ huv₂
    by_contra h_all; push_neg at h_all
    set t₂ : ℝ := (u₂ + v₂) / 2
    have ht₂ : t₂ ∈ Ioo u₂ v₂ := by dsimp only [t₂]; exact ⟨by linarith, by linarith⟩
    have hpref_ne : -(4 * (OG.N : ℂ) * (1 + (OG.r : ℂ) ^ 2) / (canonZ OG.Q.C OG.β : ℂ)) ≠ 0 := by
      have hN0 : (OG.N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := OG.hN; omega)
      have hr1 : (1 + (OG.r : ℂ) ^ 2) ≠ 0 := by
        rw [show (1 + (OG.r : ℂ) ^ 2) = ((1 + OG.r ^ 2 : ℝ) : ℂ) by push_cast; ring]
        exact Complex.ofReal_ne_zero.mpr (by positivity)
      have hZ0 : (canonZ OG.Q.C OG.β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (canonZ_pos OG.Q.hC OG.hβ).ne'
      exact neg_ne_zero.mpr (div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hN0) hr1) hZ0)
    have hL_const : ∀ t₁ ∈ Ioo u₁ v₁, L_diff t₁ = -L_diff t₂ := fun t₁ ht₁ => by
      have heq := hdiff_eq t₁ t₂; rw [h_all t₁ ht₁ t₂ ht₂, sub_self] at heq
      have hsum0 := (mul_eq_zero.mp heq.symm).resolve_left hpref_ne
      exact eq_neg_of_add_eq_zero_left hsum0
    have hK_zero_real : ∀ t ∈ Ioo u₁ v₁,
        H_diff (ReplicaDirac.complexTimeZ OG.β (t : ℂ)) +
          H_diff ((OG.β : ℂ) - ReplicaDirac.complexTimeZ OG.β (t : ℂ)) = 0 := fun t ht => by
      have hnhds : Ioo u₁ v₁ ∈ 𝓝 t := isOpen_Ioo.mem_nhds ht
      have hd1 : deriv L_diff =ᶠ[𝓝 t] fun _ => (0 : ℂ) := by
        filter_upwards [eventually_eventually_nhds.mpr hnhds] with s hs
        have hloc : L_diff =ᶠ[𝓝 s] fun _ => -L_diff t₂ := hs.mono fun y hy => hL_const y hy
        rw [hloc.deriv_eq, deriv_const]
      have hd2 : deriv (deriv L_diff) t = 0 := by rw [hd1.deriv_eq, deriv_const]
      have hcurv := ReplicaDirac.real_second_deriv_doubleCap_eq OG.ha OG.hβ (OG.a : ℂ) (OG.a : ℂ)
        (fun S_arc _ => H_diff (S_arc - 2 * (OG.a : ℂ))) (fun _ _ => 1)
        (hH_hol.congr fun α _ => by simp only [add_sub_cancel_left, mul_one]) t
      dsimp only at hcurv
      simp only [add_sub_cancel_left, mul_one] at hcurv
      rw [ReplicaDirac.complexTimeZ_ofReal]; exact hcurv.symm.trans hd2
    have hK_hol : DifferentiableOn ℂ (fun w => H_diff (ReplicaDirac.complexTimeZ OG.β w) +
        H_diff ((OG.β : ℂ) - ReplicaDirac.complexTimeZ OG.β w)) (ReplicaDirac.timeStrip OG.a OG.β) :=
      (hH_hol.comp ((differentiableOn_const _).add ((differentiableOn_const _).mul differentiableOn_id))
        fun w hw => (ReplicaDirac.complexTimeZ_mem_arcStrip hw).1).add
      (hH_hol.comp ((differentiableOn_const _).sub ((differentiableOn_const _).add ((differentiableOn_const _).mul differentiableOn_id)))
        fun w hw => (ReplicaDirac.complexTimeZ_mem_arcStrip hw).2)
    have hK_zero_strip := ReplicaDirac.analytic_vanish_on_timeStrip_of_real_interval OG.ha OG.hβ huv₁ hK_hol hK_zero_real
    have hsum_zero_ev : ∀ᶠ (T : ℝ) in 𝓝[>] (0 : ℝ),
        (T : ℂ) * (ReplicaDirac.J_grav_full G₀ (T : ℂ) ((B - T : ℝ) : ℂ) - D.J_co_real T (B - T)) +
        (T : ℂ) * (ReplicaDirac.J_grav_full G₀ ((B - T : ℝ) : ℂ) (T : ℂ) - D.J_co_real (B - T) T) = 0 := by
      filter_upwards [Ioo_mem_nhdsGT (show 0 < OG.β / 2 + 2 * OG.a by linarith [OG.hβ, OG.ha])] with T hT
      have hT_pos : 0 < T := hT.1
      have hBT_pos : 0 < B - T := by dsimp only [B]; linarith [hT.2, OG.hβ, OG.ha]
      set w : ℂ := Complex.I * ((OG.β / 2 + 2 * OG.a - T : ℝ) : ℂ)
      have hw_mem : w ∈ ReplicaDirac.timeStrip OG.a OG.β := by
        simp only [ReplicaDirac.timeStrip, mem_setOf_eq, w, Complex.mul_im, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, Complex.ofReal_im, mul_zero, one_mul, zero_add]
        rw [abs_of_pos (by linarith [hT.2])]; linarith [hT.1]
      have hz1 : ReplicaDirac.complexTimeZ OG.β w = ((T - 2 * OG.a : ℝ) : ℂ) := by
        unfold ReplicaDirac.complexTimeZ; dsimp only [w]; push_cast
        linear_combination ((OG.β : ℂ) / 2 + 2 * (OG.a : ℂ) - (T : ℂ)) * Complex.I_sq
      have hz2 : (OG.β : ℂ) - ReplicaDirac.complexTimeZ OG.β w = ((OG.β + 2 * OG.a - T : ℝ) : ℂ) := by
        rw [hz1]; push_cast; ring
      have hKw := hK_zero_strip w hw_mem
      rw [hz2, hz1] at hKw
      have hx1_mem : T - 2 * OG.a ∈ Ioo (-2 * OG.a) (OG.β + 2 * OG.a) := ⟨by linarith, by linarith [hT.2, OG.hβ, OG.ha]⟩
      have hx2_mem : OG.β + 2 * OG.a - T ∈ Ioo (-2 * OG.a) (OG.β + 2 * OG.a) := ⟨by linarith [hT.2, OG.hβ, OG.ha], by linarith⟩
      have hS1 : ReplicaDirac.arcS OG.a ((T - 2 * OG.a : ℝ) : ℂ) = (T : ℂ) := by unfold ReplicaDirac.arcS; push_cast; ring
      have hT1 : ReplicaDirac.arcT OG.a OG.β ((T - 2 * OG.a : ℝ) : ℂ) = ((B - T : ℝ) : ℂ) := by
        unfold ReplicaDirac.arcT; dsimp only [B]; push_cast; ring
      have hS2 : ReplicaDirac.arcS OG.a ((OG.β + 2 * OG.a - T : ℝ) : ℂ) = ((B - T : ℝ) : ℂ) := by
        unfold ReplicaDirac.arcS; dsimp only [B]; push_cast; ring
      have hT2 : ReplicaDirac.arcT OG.a OG.β ((OG.β + 2 * OG.a - T : ℝ) : ℂ) = (T : ℂ) := by
        unfold ReplicaDirac.arcT; push_cast; ring
      dsimp only [H_diff] at hKw
      rw [hF_real _ hx1_mem, hF_real _ hx2_mem, hJ_real _ hx1_mem, hJ_real _ hx2_mem, hS1, hT1, hS2, hT2,
        show 2 * OG.a + (T - 2 * OG.a) = T by ring, show 2 * OG.a + OG.β - (T - 2 * OG.a) = B - T by dsimp only [B]; ring,
        show 2 * OG.a + (OG.β + 2 * OG.a - T) = B - T by dsimp only [B]; ring, show 2 * OG.a + OG.β - (OG.β + 2 * OG.a - T) = T by ring,
        diracBaseF0_symm S.hC hBT_pos hT_pos] at hKw
      have hfac : (diracBaseF0 S.C T (B - T) : ℂ) *
          ((ReplicaDirac.J_grav_full G₀ (T : ℂ) ((B - T : ℝ) : ℂ) - D.J_co_real T (B - T)) +
           (ReplicaDirac.J_grav_full G₀ ((B - T : ℝ) : ℂ) (T : ℂ) - D.J_co_real (B - T) T)) = 0 := by
        linear_combination hKw
      have hbr := (mul_eq_zero.mp hfac).resolve_left
        (Complex.ofReal_ne_zero.mpr (diracBaseF0_pos S.hC hT_pos hBT_pos).ne')
      linear_combination (T : ℂ) * hbr
    have hlim0 : Tendsto (fun T : ℝ =>
        (T : ℂ) * (ReplicaDirac.J_grav_full G₀ (T : ℂ) ((B - T : ℝ) : ℂ) - D.J_co_real T (B - T)) +
        (T : ℂ) * (ReplicaDirac.J_grav_full G₀ ((B - T : ℝ) : ℂ) (T : ℂ) - D.J_co_real (B - T) T))
        (𝓝[>] 0) (𝓝 0) := tendsto_const_nhds.congr' (hsum_zero_ev.mono fun _ h => h.symm)
    have hlim2 := hres_fwd.add hres_rev
    have h2eq := tendsto_nhds_unique hlim0 hlim2
    have hres0 : D.normalizedResidue = 0 := by
      have hre := congrArg Complex.re h2eq
      simp only [Complex.zero_re, Complex.add_re, Complex.ofReal_re] at hre; linarith
    exact (normalizedResidue_pos D hβB OG.hD_nn OG.hpatch).ne' hres0
  refine ⟨F₀_hol, J_co_hol, b2CoFull, hF_hol, hJ_hol, ?_, ?_, fun t₁ t₂ => (OG.b2GravFull_eq_doubleCap t₁ t₂).1,
    hdiff_eq, hno_rect, ?_⟩
  · intro k t₁ t₂ D₁ D₂ hD₁ hD₂ hrat P haC Gk
    exact PhysicalCoMovingDensityData.physical_joint_doubleCap_f2_tendsto P P OG.N OG.hβ haC haC t₁ t₂
      (S.he_cont k) (S.he_cont k) (S.hEq_cont k) (S.hEq_cont k) D₁ D₂ OG.r hD₁ hD₂ hrat
  · intro t₁ t₂
    have hrew : ∀ k : ℕ, OG.b2CoMovingJoint k t₁ t₂ =
        -(4 * (OG.N : ℂ) * (1 + (OG.r : ℂ) ^ 2)) *
          (ReplicaDirac.doubleCapIntegral (ReplicaDirac.realTimeZ OG.β t₁) (OG.β : ℂ) (OG.a : ℂ) (OG.a : ℂ)
              (fun S_arc T_arc => ((S.toPhysicalData k).toPhysicalOwnResponse OG.hβ (S.hEq_cont k) S_arc T_arc).ownCoeff)
              (fun S_arc T_arc => (S.toPhysicalData k).physicalFBase S_arc T_arc / (S.toPhysicalData k).physicalZBase OG.β) +
           ReplicaDirac.doubleCapIntegral (ReplicaDirac.realTimeZ OG.β t₂) (OG.β : ℂ) (OG.a : ℂ) (OG.a : ℂ)
              (fun S_arc T_arc => ((S.toPhysicalData k).toPhysicalOwnResponse OG.hβ (S.hEq_cont k) S_arc T_arc).ownCoeff)
              (fun S_arc T_arc => (S.toPhysicalData k).physicalFBase S_arc T_arc / (S.toPhysicalData k).physicalZBase OG.β)) := fun k => by
      dsimp only [OriginalGravitationalData.b2CoMovingJoint]
      have haC : 0 < (OG.a : ℂ).re := by simpa using OG.ha
      rw [b2Factor2_eq_b2Factor1_identical (S.toPhysicalData k) OG.N OG.hβ haC t₁ t₂ (S.he_cont k) (S.hEq_cont k)]
      unfold JointDoubleCapCoMovingSource.b2Factor₁ JointDoubleCapCoMovingSource.zCap
      simp only [Bool.false_eq_true, ↓reduceIte]
      dsimp only [S, PhysicalCoMovingDensityData.physicalJointDoubleCapSource, JointDoubleCapCoMovingSource.factor₁At,
        ReplicaDirac.realTimeZ, PhysicalCoMovingDensityData.toPhysicalOwnResponse]
      ring
    simp_rw [hrew]
    have hlim := ((hcap_lim t₁).add (hcap_lim t₂)).const_mul (-(4 * (OG.N : ℂ) * (1 + (OG.r : ℂ) ^ 2)))
    have hlim_eq : -(4 * (OG.N : ℂ) * (1 + (OG.r : ℂ) ^ 2)) *
        (ReplicaDirac.doubleCapIntegral (ReplicaDirac.realTimeZ OG.β t₁) (OG.β : ℂ) (OG.a : ℂ) (OG.a : ℂ)
            (fun S_arc _ => J_co_hol (S_arc - 2 * (OG.a : ℂ))) (fun S_arc _ => F₀_hol (S_arc - 2 * (OG.a : ℂ)) / (canonZ S.C OG.β : ℂ)) +
         ReplicaDirac.doubleCapIntegral (ReplicaDirac.realTimeZ OG.β t₂) (OG.β : ℂ) (OG.a : ℂ) (OG.a : ℂ)
            (fun S_arc _ => J_co_hol (S_arc - 2 * (OG.a : ℂ))) (fun S_arc _ => F₀_hol (S_arc - 2 * (OG.a : ℂ)) / (canonZ S.C OG.β : ℂ))) =
        b2CoFull t₁ t₂ := by
      dsimp only [b2CoFull]; rw [doubleCapIntegral_div_const, doubleCapIntegral_div_const]
      change -(4 * (OG.N : ℂ) * (1 + (OG.r : ℂ) ^ 2)) *
        (ReplicaDirac.doubleCapIntegral (ReplicaDirac.realTimeZ OG.β t₁) (OG.β : ℂ) (OG.a : ℂ) (OG.a : ℂ)
            (fun S_arc _ => J_co_hol (S_arc - 2 * (OG.a : ℂ))) (fun S_arc _ => F₀_hol (S_arc - 2 * (OG.a : ℂ))) / (canonZ OG.Q.C OG.β : ℂ) +
         ReplicaDirac.doubleCapIntegral (ReplicaDirac.realTimeZ OG.β t₂) (OG.β : ℂ) (OG.a : ℂ) (OG.a : ℂ)
            (fun S_arc _ => J_co_hol (S_arc - 2 * (OG.a : ℂ))) (fun S_arc _ => F₀_hol (S_arc - 2 * (OG.a : ℂ))) / (canonZ OG.Q.C OG.β : ℂ)) = _
      ring
    rwa [hlim_eq] at hlim
  · intro u₁ v₁ u₂ v₂ huv₁ huv₂
    set m₁ : ℝ := u₁ + (v₁ - u₁) / 3
    set m₂ : ℝ := u₂ + (v₂ - u₂) / 3
    by_cases hne : m₁ ≠ m₂
    · set δ : ℝ := min ((v₁ - u₁) / 4) (min ((v₂ - u₂) / 4) (|m₁ - m₂| / 3))
      have hδ : 0 < δ := lt_min (by linarith) (lt_min (by linarith) (div_pos (abs_pos.mpr (sub_ne_zero.mpr hne)) (by norm_num)))
      have hδ1 : δ ≤ (v₁ - u₁) / 4 := min_le_left _ _
      have hδ2 : δ ≤ (v₂ - u₂) / 4 := (min_le_right _ _).trans (min_le_left _ _)
      have hδ3 : δ ≤ |m₁ - m₂| / 3 := (min_le_right _ _).trans (min_le_right _ _)
      obtain ⟨t₁, ht₁, t₂, ht₂, hdis⟩ := hno_rect (show m₁ - δ < m₁ + δ by linarith) (show m₂ - δ < m₂ + δ by linarith)
      refine ⟨t₁, ⟨by linarith [ht₁.1, show m₁ = u₁ + (v₁ - u₁) / 3 from rfl], by linarith [ht₁.2, show m₁ = u₁ + (v₁ - u₁) / 3 from rfl]⟩,
              t₂, ⟨by linarith [ht₂.1, show m₂ = u₂ + (v₂ - u₂) / 3 from rfl], by linarith [ht₂.2, show m₂ = u₂ + (v₂ - u₂) / 3 from rfl]⟩, ?_, hdis⟩
      intro heq; rw [heq] at ht₁
      have h1 : |m₁ - m₂| < 2 * δ := by rw [abs_lt]; constructor <;> linarith [ht₁.1, ht₁.2, ht₂.1, ht₂.2]
      linarith
    · push_neg at hne
      set m₂' : ℝ := u₂ + 2 * (v₂ - u₂) / 3
      have hm_lt : m₁ < m₂' := by rw [hne]; dsimp only [m₂, m₂']; linarith
      set δ : ℝ := min ((v₁ - u₁) / 4) (min ((v₂ - u₂) / 4) ((m₂' - m₁) / 3))
      have hδ : 0 < δ := lt_min (by linarith) (lt_min (by linarith) (by linarith))
      have hδ1 : δ ≤ (v₁ - u₁) / 4 := min_le_left _ _
      have hδ2 : δ ≤ (v₂ - u₂) / 4 := (min_le_right _ _).trans (min_le_left _ _)
      have hδ3 : δ ≤ (m₂' - m₁) / 3 := (min_le_right _ _).trans (min_le_right _ _)
      obtain ⟨t₁, ht₁, t₂, ht₂, hdis⟩ := hno_rect (show m₁ - δ < m₁ + δ by linarith) (show m₂' - δ < m₂' + δ by linarith)
      refine ⟨t₁, ⟨by linarith [ht₁.1, show m₁ = u₁ + (v₁ - u₁) / 3 from rfl], by linarith [ht₁.2, show m₁ = u₁ + (v₁ - u₁) / 3 from rfl]⟩,
              t₂, ⟨by linarith [ht₂.1, show m₂' = u₂ + 2 * (v₂ - u₂) / 3 from rfl], by linarith [ht₂.2, show m₂' = u₂ + 2 * (v₂ - u₂) / 3 from rfl]⟩, ?_, hdis⟩
      intro heq; rw [heq] at ht₁; linarith [ht₁.2, ht₂.1]

end OriginalF22Obstruction

end SixBirdsBH.Replica.Gravitational.ReplicaCoMoving
