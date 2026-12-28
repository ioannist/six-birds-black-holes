/-
Copyright (c) 2026 Six Birds Black Hole Program. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SixBirdsBH.Replica.Gravitational.ReplicaQJTQuantile
import SixBirdsBH.Replica.Gravitational.ReplicaOriginalMismatch

/-!
# Literal Prescribed `q`-JT Source Construction and Mismatch Specialization

Completes A3.1 (Addendum 3 Item 2 / Eddy Finding 5):
1. Proves the canonical change-of-variable identity `F_C(s² / (2 C)) = ∫_0^s ρ(v) dv` and
   exact Jacobian identity `ρ(s) = (s / C) * ρ_C(s² / (2 C))`.
2. Proves `hR_lim` (`R_k(s) → s² / (2 C)` via dominated convergence on `[0, s]` and continuous
   inverse transport `F_C⁻¹`), `hR'_lim` (`R_k'(s) → s / C` via exact derivative quotient), and
   `hρ_lim` (`ρ_k(s) → ρ(s)`).
3. Constructs `literalPrescribedQJTData : PrescribedQJTData` directly from the literal
   `q`-Hermite density `qjtRawR`, profile `qjtRawH`, cutoff `qjtLCut`, canonical quantile
   `qjtECanon`, uniform envelope `qjtUniformA0`, and fixed-`k` Lipschitz bound `qjtRawGLip` —
   taking ZERO supplied scalar density, profile, quantile, cutoff, envelope, or limit fields.
4. Exports `LiteralQJTGravitationalData`, `literal_qjt_staged_collision_application`, and
   `literal_qjt_original_f22_no_open_window_agreement`, specializing the full two-time `F₂₂`
   no-open-window obstruction directly to the constructed literal `q`-JT source.
-/

noncomputable section

open scoped BigOperators
open MeasureTheory Filter Topology Set

namespace SixBirdsBH.Replica.Gravitational.ReplicaCoMoving

/-! ### Section 1: Canonical Change of Variables and Pointwise Limits -/

theorem diracRhoS_eq_mul_diracRho {C s : ℝ} (hC : 0 < C) (hs : 0 ≤ s) :
    diracRhoS s = (s / C) * diracRho C (diracEnergyS C s) := by
  unfold diracRhoS diracRho diracEnergyS
  rw [show 2 * C * (s ^ 2 / (2 * C)) = s ^ 2 by field_simp [hC.ne'], Real.sqrt_sq hs]
  field_simp [hC.ne', Real.pi_pos.ne']

theorem qjtMass_diracEnergyS_eq_integral {C s : ℝ} (hC : 0 < C) (hs : 0 ≤ s) :
    qjtMass C (diracEnergyS C s) = ∫ v in (0 : ℝ)..s, diracRhoS v := by
  set g : ℝ → ℝ := diracEnergyS C
  set g' : ℝ → ℝ := fun v => v / C
  have hgd : ∀ v ∈ uIcc (0 : ℝ) s, HasDerivAt g (g' v) v := fun v _ => by
    dsimp only [g, g', diracEnergyS]
    have h1 := ((hasDerivAt_pow 2 v).div_const (2 * C))
    convert h1 using 1
    field_simp [hC.ne']
    norm_num
    ring
  have hg'_cont : ContinuousOn g' (uIcc (0 : ℝ) s) := by dsimp only [g']; fun_prop
  have hcd : Continuous (diracRho C) := continuous_diracRho
  have hsub := intervalIntegral.integral_comp_mul_deriv' hgd hg'_cont hcd.continuousOn
  have hg0 : g 0 = 0 := by simp [g, diracEnergyS]
  rw [hg0] at hsub
  change ∫ v in (0 : ℝ)..(g s), diracRho C v = _
  rw [← hsub]
  refine intervalIntegral.integral_congr fun v hv => ?_
  rw [Set.uIcc_of_le hs] at hv
  simp only [Function.comp_apply, g, g']
  rw [diracRhoS_eq_mul_diracRho hC hv.1]
  ring

theorem eventually_mem_qjtAngle_Ioo {s : ℝ} (hs : 0 < s) :
    ∀ᶠ k : ℕ in atTop, s ∈ Ioo (0 : ℝ) (Real.pi / qjtMesh k) := by
  have ht : Tendsto (fun k : ℕ => Real.pi / qjtMesh k) atTop atTop := by
    have h1 : Tendsto (fun k : ℕ => Real.pi * ((k : ℝ) + 1)) atTop atTop :=
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop Real.pi_pos
    refine h1.congr fun k => ?_
    unfold qjtMesh PhysicalSourceSequence.mesh
    rw [one_div, div_inv_eq_mul]
  filter_upwards [ht.eventually_gt_atTop s] with k hk
  exact ⟨hs, hk⟩

/-- Dominated convergence of cumulative calibrated `q`-edge mass on `[0, s]`. -/
theorem qjtIntegral_tendsto_diracRhoS {s : ℝ} (hs : 0 < s) :
    Tendsto (fun k : ℕ => ∫ v in (0 : ℝ)..s, canonicalQEdgeDensity (qjtMesh k) v)
      atTop (𝓝 (∫ v in (0 : ℝ)..s, diracRhoS v)) := by
  have hrew : ∀ k : ℕ, ∫ v in (0 : ℝ)..s, canonicalQEdgeDensity (qjtMesh k) v =
      ∫ v in Ioo (0 : ℝ) s, canonicalQEdgeDensity (qjtMesh k) v := fun k => by
    rw [intervalIntegral.integral_of_le hs.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  have hlim_rew : ∫ v in (0 : ℝ)..s, diracRhoS v = ∫ v in Ioo (0 : ℝ) s, diracRhoS v := by
    rw [intervalIntegral.integral_of_le hs.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  simp_rw [hrew]; rw [hlim_rew]
  have hbound_int : IntegrableOn (fun v => Real.exp 2 * diracRhoS v) (Ioo 0 s) volume :=
    (((by unfold diracRhoS; fun_prop : Continuous (fun v => Real.exp 2 * diracRhoS v)).continuousOn).integrableOn_compact
      isCompact_Icc).mono_set Ioo_subset_Icc_self
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (bound := fun v => Real.exp 2 * diracRhoS v) ?_ ?_ hbound_int ?_
  · filter_upwards [eventually_mem_qjtAngle_Ioo hs] with k hk
    exact ((continuousOn_canonicalQEdgeDensity_Ioo k).mono
      (Ioo_subset_Ioo_right hk.2.le)).aestronglyMeasurable measurableSet_Ioo
  · filter_upwards [eventually_mem_qjtAngle_Ioo hs] with k hk
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
    have hv_ang : v ∈ Ioo (0 : ℝ) (Real.pi / qjtMesh k) := ⟨hv.1, hv.2.trans hk.2⟩
    have hnn : 0 ≤ canonicalQEdgeDensity (qjtMesh k) v := by
      rw [← qjtRawR_pullback_eq k hv_ang]
      have hθ0 : 0 ≤ qjtMesh k * v := mul_nonneg (qjtMesh_pos k).le hv.1.le
      have hθpi : qjtMesh k * v ≤ Real.pi := by
        have := (mul_lt_mul_of_pos_left hv_ang.2 (qjtMesh_pos k)).le
        rwa [mul_div_cancel₀ _ (qjtMesh_pos k).ne'] at this
      exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (qjtEdgeMass_pos k).le
        (qjtRawR_pos_open k (qjtAngle_mem_Ioo k hv_ang)).le)
        (qjtARaw_pos k).le) (qjtMesh_pos k).le)
        (Real.sin_nonneg_of_nonneg_of_le_pi hθ0 hθpi)
    rw [Real.norm_of_nonneg hnn]
    exact canonicalQEdgeDensity_le_exp_two (qjtMesh_pos k) (qjtMesh_le_one k) hv.1
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
    exact canonicalQEdgeDensity_tendsto_diracRhoS hv.1

/-- Pointwise convergence of the canonical quantile pullback `R_k(s) → s² / (2 C)`. -/
theorem qjtR_tendsto_diracEnergyS {C s : ℝ} (hC : 0 < C) (hs : 0 < s) :
    Tendsto (fun k : ℕ => qjtR C k s) atTop (𝓝 (diracEnergyS C s)) := by
  have hE_pos : 0 < diracEnergyS C s := by unfold diracEnergyS; positivity
  have hY_pos : 0 < qjtMass C (diracEnergyS C s) := qjtMass_pos hC hE_pos
  have hcont : ContinuousAt (qjtCanonInv C) (qjtMass C (diracEnergyS C s)) :=
    (qjtCanonInv_continuousOn hC).continuousAt
      (mem_nhds_iff.mpr ⟨Ioi 0, Ioi_subset_Ici_self, isOpen_Ioi, hY_pos⟩)
  have hcomp : Tendsto (fun k : ℕ => qjtCanonInv C (∫ v in (0 : ℝ)..s, canonicalQEdgeDensity (qjtMesh k) v))
      atTop (𝓝 (qjtCanonInv C (qjtMass C (diracEnergyS C s)))) := by
    have ht := qjtIntegral_tendsto_diracRhoS hs
    rw [← qjtMass_diracEnergyS_eq_integral hC hs.le] at ht
    exact hcont.tendsto.comp ht
  rw [qjtCanonInv_qjtMass hC hE_pos.le] at hcomp
  refine hcomp.congr' ?_
  filter_upwards [eventually_mem_qjtAngle_Ioo hs] with k hk
  have hR_nn : 0 ≤ qjtR C k s := (qjtECanon_pos_open hC k (qjtAngle_mem_Ioo k hk)).le
  rw [← qjtMass_qjtR_eq_integral hC k hk, qjtCanonInv_qjtMass hC hR_nn]

/-- Pointwise convergence of the pullback derivative `R_k'(s) → s / C`. -/
theorem deriv_qjtR_tendsto {C s : ℝ} (hC : 0 < C) (hs : 0 < s) :
    Tendsto (fun k : ℕ => deriv (qjtR C k) s) atTop (𝓝 (s / C)) := by
  have hE_pos : 0 < diracEnergyS C s := by unfold diracEnergyS; positivity
  have hden_pos : 0 < diracRho C (diracEnergyS C s) := diracRho_pos hC hE_pos
  have hnum : Tendsto (fun k : ℕ => canonicalQEdgeDensity (qjtMesh k) s) atTop (𝓝 (diracRhoS s)) :=
    canonicalQEdgeDensity_tendsto_diracRhoS hs
  have hcd : Continuous (diracRho C) := continuous_diracRho
  have hden : Tendsto (fun k : ℕ => diracRho C (qjtR C k s)) atTop (𝓝 (diracRho C (diracEnergyS C s))) :=
    (hcd.tendsto _).comp (qjtR_tendsto_diracEnergyS hC hs)
  have hquot := hnum.div hden hden_pos.ne'
  have hlim_eq : diracRhoS s / diracRho C (diracEnergyS C s) = s / C := by
    rw [diracRhoS_eq_mul_diracRho hC hs.le]
    field_simp [hden_pos.ne']
  rw [hlim_eq] at hquot
  refine hquot.congr' ?_
  filter_upwards [eventually_mem_qjtAngle_Ioo hs] with k hk
  exact (hasDerivAt_qjtR hC k hk).deriv.symm

/-- Pointwise convergence of the calibrated angle-coordinate density `ρ_k(s) → ρ(s)`. -/
theorem qjtRho_tendsto_diracRhoS {C s : ℝ} (hC : 0 < C) (hs : 0 < s) :
    Tendsto (fun k : ℕ =>
      qjtMass C (qjtLCut C k) * qjtRawR k (qjtARaw k * Real.cos (qjtMesh k * s)) *
        qjtARaw k * qjtMesh k * Real.sin (qjtMesh k * s))
      atTop (𝓝 (diracRhoS s)) := by
  refine (canonicalQEdgeDensity_tendsto_diracRhoS hs).congr' ?_
  filter_upwards [eventually_mem_qjtAngle_Ioo hs] with k hk
  rw [qjtMass_qjtLCut hC k, qjtRawR_pullback_eq k hk]

/-! ### Section 2: Literal `PrescribedQJTData` Constructor and Mismatch Specialization -/

/-- **Literal Prescribed `q`-JT Source Constructor:**
populates EVERY scalar density, profile, quantile, cutoff, envelope, Lipschitz, and limit field
of `PrescribedQJTData` with the literal `q`-Hermite law `qjtRawR`, `qjtRawH`, `qjtLCut`, `qjtECanon`,
`qjtUniformA0`, and `qjtRawGLip`. Takes ONLY the coupling `C`, collar threshold `b₀`, and Dirac
collar partition function `Z_Dir`. -/
def literalPrescribedQJTData
    (C b₀ Z₀ : ℝ) (hC : 0 < C) (hb₀ : 0 < b₀) (hZ₀ : 0 ≤ Z₀)
    (Z_Dir : ℝ → ℝ) (hZ_cont : ContinuousOn Z_Dir (Ici b₀))
    (hZ_bd : ∀ b ∈ Ici b₀, 0 ≤ Z_Dir b ∧ Z_Dir b ≤ Z₀) : PrescribedQJTData where
  C := C
  b₀ := b₀
  Z₀ := Z₀
  A₀ := qjtUniformA0 C
  hC := hC
  hb₀ := hb₀
  hZ₀ := hZ₀
  hA₀ := (qjtUniformA0_pos C).le
  Z_Dir := Z_Dir
  hZ_cont := hZ_cont
  hZ_bd := hZ_bd
  L_cut := qjtLCut C
  hL_cut := qjtLCut_pos hC
  hL_top := qjtLCut_tendsto_atTop hC
  r := qjtRawR
  h_q := qjtRawH
  e_canon := qjtECanon C
  hr_cont := fun k => (qjtRawR_continuous k).continuousOn
  hr_nonneg := fun k _ hx => qjtRawR_nonneg k hx
  hr_int_one := qjtRawR_int_one
  hr_pos_open := fun k _ hx => qjtRawR_pos_open k hx
  hr_C1 := qjtRawR_C1
  hhq_pos_open := fun k _ hx => qjtRawH_pos_open k hx
  hhq_C1 := qjtRawH_C1
  hr_fac := fun k _ hs => qjtRawR_fac k hs
  he_cont := fun k => qjtECanon_continuousOn hC k
  he_C1 := fun k => qjtECanon_C1 hC k
  he_pos_open := fun k _ hx => qjtECanon_pos_open hC k hx
  he_right_zero := fun k => qjtECanon_right_zero hC k
  he_left_Lcut := fun k => qjtECanon_left_Lcut C k
  G_lip := qjtRawGLip C
  hG_lip_nn := fun k => qjtRawGLip_nonneg C k
  he_deriv_bd := fun k _ hx => abs_deriv_qjtECanon_le hC k hx
  hR_deriv_small := fun k _ hs hs1 => abs_deriv_qjtR_small hC k hs hs1
  hR_deriv_large := fun k _ hs hs1 => abs_deriv_qjtR_large hC k hs hs1
  hρ_bd := fun k _ hs => qjtRho_le_envelope hC k hs
  hR_lim := fun _ hs => qjtR_tendsto_diracEnergyS hC hs
  hR'_lim := fun _ hs => deriv_qjtR_tendsto hC hs
  hρ_lim := fun _ hs => qjtRho_tendsto_diracRhoS hC hs

/-- **Staged Collision Application on the Literal Prescribed `q`-JT Source:**
zero supplied scalar density, profile, quantile, cutoff, envelope, Lipschitz, or limit fields. -/
theorem literal_qjt_staged_collision_application {SpinSection : Type*}
    (C b₀ Z₀ : ℝ) (hC : 0 < C) (hb₀ : 0 < b₀) (hZ₀ : 0 ≤ Z₀)
    (Z_Dir : ℝ → ℝ) (hZ_cont : ContinuousOn Z_Dir (Ici b₀))
    (hZ_bd : ∀ b ∈ Ici b₀, 0 ≤ Z_Dir b ∧ Z_Dir b ≤ Z₀)
    {β B K η : ℝ} (hβ : 0 < β) (hB : 0 < B) (hK : 0 ≤ K) (hη : 0 ≤ η)
    {D_int P₀ P₁ : ℝ → ℝ} {M_geo H_int : ℝ → ℝ → ℝ → ℝ}
    {μ_fk : ℝ → ℝ → ℝ → Measure ℝ}
    (hM_meas : ∀ S_arc T_arc : ℝ, 0 < S_arc → 0 < T_arc →
      AEStronglyMeasurable (fun b => M_geo b S_arc T_arc) (volume.restrict (Ioi b₀)))
    (hμ_fin : ∀ L ∈ Ioi b₀, ∀ S_arc T_arc : ℝ, 0 < S_arc → 0 < T_arc → S_arc + T_arc = B →
      μ_fk L S_arc T_arc (Ioo 0 L) ≠ ⊤)
    (hμ_mass : ∀ L ∈ Ioi b₀, ∀ S_arc T_arc : ℝ, 0 < S_arc → 0 < T_arc → S_arc + T_arc = B →
      (μ_fk L S_arc T_arc).real (Ioo 0 L) ≤ fkMassBound C L S_arc T_arc)
    (hM_fk : ∀ L ∈ Ioi b₀, ∀ S_arc T_arc : ℝ, 0 < S_arc → 0 < T_arc → S_arc + T_arc = B →
      M_geo L S_arc T_arc - primMarkedKernel C L S_arc T_arc =
        ∫ x in Ioo 0 L, (∑' k : ℕ, nsPairedSummand L x (k + 1)) ∂(μ_fk L S_arc T_arc))
    (hP₀_nn : ∀ L ∈ Ioi b₀, 0 ≤ P₀ L) (hP₁_nn : ∀ L ∈ Ioi b₀, 0 ≤ P₁ L)
    (hP_bd : ∀ L ∈ Ioi b₀, P₀ L + P₁ L ≤ K * ReplicaDirac.wpVolume11 L * Real.exp (η * L))
    (hD_meas : AEStronglyMeasurable D_int (volume.restrict (Ioi b₀)))
    (hD_bd : ∀ L ∈ Ioi b₀, |D_int L| ≤ P₀ L)
    (hH_meas : ∀ S_arc T_arc : ℝ, 0 < S_arc → 0 < T_arc →
      AEStronglyMeasurable (fun L => H_int L S_arc T_arc) (volume.restrict (Ioi b₀)))
    (hH_decomp : ∀ L ∈ Ioi b₀, ∀ S_arc T_arc : ℝ, 0 < S_arc → 0 < T_arc → S_arc + T_arc = B →
      |H_int L S_arc T_arc - D_int L * M_geo L S_arc T_arc| ≤ P₁ L * fkMassBound C L S_arc T_arc)
    (G : ReplicaDirac.IndependentDiracGeometricSource SpinSection)
    (hC_eq : G.C₁ = C) (hb₀_eq : G.b₀ = b₀) (hβ_eq : G.β = β) (hZ₁_eq : G.Z₁ = (canonZ C β : ℂ))
    (hF₀_eq : ∀ S_arc T_arc : ℝ, 0 < S_arc → 0 < T_arc →
      G.F₀ (S_arc : ℂ) (T_arc : ℂ) = (diracBaseF0 C S_arc T_arc : ℂ))
    (hD_eq : ∀ L ∈ Ioi b₀, G.D_int G.σ L = (D_int L : ℂ))
    (hZ_eq : ∀ b ∈ Ioi b₀, G.Z_dirac b = (Z_Dir b : ℂ))
    (hH_eq : ∀ L ∈ Ioi b₀, ∀ S_arc T_arc : ℝ, 0 < S_arc → 0 < T_arc →
      G.H_int G.σ L (S_arc : ℂ) (T_arc : ℂ) = (H_int L S_arc T_arc : ℂ))
    (hM_eq : ∀ b ∈ Ioi b₀, ∀ S_arc T_arc : ℝ, 0 < S_arc → 0 < T_arc →
      G.M_geo b (S_arc : ℂ) (T_arc : ℂ) = (M_geo b S_arc T_arc : ℂ)) :
    let Q := literalPrescribedQJTData C b₀ Z₀ hC hb₀ hZ₀ Z_Dir hZ_cont hZ_bd
    let S := Q.toPhysicalSourceSequence
    let D : SharedRealAxisCollisionData :=
      { C := S.C, b₀ := S.b₀, β := β, B := B, Z₀ := S.Z₀, K := K, η := η,
        hC := S.hC, hb₀ := S.hb₀, hβ := hβ, hB := hB, hZ₀ := S.hZ₀, hK := hK, hη := hη,
        Z_Dir := S.Z_Dir, D_int := D_int, P₀ := P₀, P₁ := P₁, M_geo := M_geo, H_int := H_int,
        hZ_meas := (S.hZ_cont.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi,
        hZ_bd := fun b (hb : S.b₀ < b) => S.hZ_bd b (show S.b₀ ≤ b from hb.le), hM_meas := hM_meas,
        hM_wind := fun L hL S_arc T_arc hS hT hST => by
          rw [← hST]; exact abs_prim_sub_geo_from_fk S.hC S.hb₀ hL.le hS hT
            (hμ_fin L hL S_arc T_arc hS hT hST) (hμ_mass L hL S_arc T_arc hS hT hST) (hM_fk L hL S_arc T_arc hS hT hST),
        hP₀_nn := hP₀_nn, hP₁_nn := hP₁_nn, hP_bd := hP_bd, hD_meas := hD_meas, hD_bd := hD_bd,
        hH_meas := hH_meas, hH_decomp := hH_decomp }
    (∀ k : ℕ, ContDiff ℝ (⊤ : ℕ∞) (S.commonCutoff k) ∧
      (∀ x ∈ Icc (-(qjtARaw k)) (qjtARaw k), 1 / ((k : ℝ) + 2) ≤ qjtECanon C k x →
        qjtECanon C k x ≤ min ((k : ℝ) + 2) (qjtLCut C k / 2) → S.commonCutoff k x = 1) ∧
      (∀ γ ∈ Icc (1 / ((k : ℝ) + 2)) ((k : ℝ) + 2), ∀ x ∈ Ioo (-(qjtARaw k)) (qjtARaw k),
        |deriv (fun u => Real.exp (-γ * qjtEq C k u)) x| ≤ S.covDerivBound k) ∧
      (∀ S_arc ∈ Icc (1 / ((k : ℝ) + 2)) ((k : ℝ) + 2), ∀ T_arc ∈ Icc (1 / ((k : ℝ) + 2)) ((k : ℝ) + 2),
        ∀ x ∈ Ioo (-(qjtARaw k)) (qjtARaw k),
        |deriv (fun u => Real.exp (-S_arc * qjtEq C k u) * deformedPartner S k T_arc u +
          Real.exp (-T_arc * qjtEq C k u) * deformedPartner S k S_arc u) x| ≤ S.covDerivBound k) ∧
      ((S.covDerivBound k) ^ 2 / 2) * ∑ n ∈ S.headIdx k, (n : ℝ) * S.modeWeight k n *
        (∫ x in (-(qjtARaw k))..(qjtARaw k), |physicalPhi (qjtARaw k) (qjtRawH k) n x| * qjtRawR k x) *
        (∫ x in (-(qjtARaw k))..(qjtARaw k), (1 - S.commonCutoff k x) * (|physicalPhi (qjtARaw k) (qjtRawH k) n x| * qjtRawR k x)) ≤
          (1 / 2 : ℝ) ^ (k + 2)) ∧
    (∀ (k : ℕ) {S_arc T_arc : ℝ}, 0 < S_arc → 0 < T_arc →
      let R := (S.toPhysicalData k).toPhysicalOwnResponse hβ (S.hEq_cont k) (S_arc : ℂ) (T_arc : ℂ)
      Tendsto (fun Dn : ℕ => ((((S.toPhysicalData k).toFiniteHeadDensitySource.receivingScale Dn : ℝ) : ℂ) ^ 2) *
          (modeExpect (S.toPhysicalData k).I Dn (fun ω => (S.toPhysicalData k).physicalTwoPointObs (S_arc : ℂ) (T_arc : ℂ) Dn ω /
            (S.toPhysicalData k).physicalEmptyObs β Dn ω) - R.A_base / R.Z_base)) atTop (𝓝 R.ownCoeff)) ∧
    (∀ {S_arc T_arc : ℝ}, 0 < S_arc → 0 < T_arc →
      Tendsto (fun k => ((S.toPhysicalData k).toPhysicalOwnResponse hβ (S.hEq_cont k) (S_arc : ℂ) (T_arc : ℂ)).ownCoeff)
        atTop (𝓝 (D.J_co_real S_arc T_arc))) ∧
    Tendsto (fun T : ℝ => (T : ℂ) * (ReplicaDirac.J_grav_full G ((B - T : ℝ) : ℂ) (T : ℂ) -
        D.J_co_real (B - T) T)) (𝓝[>] 0) (𝓝 (D.normalizedResidue : ℂ)) ∧
    Tendsto (fun T : ℝ => (T : ℂ) * (ReplicaDirac.J_grav_full G (T : ℂ) ((B - T : ℝ) : ℂ) -
        D.J_co_real T (B - T))) (𝓝[>] 0) (𝓝 (D.normalizedResidue : ℂ)) :=
  prescribed_qjt_staged_collision_application
    (literalPrescribedQJTData C b₀ Z₀ hC hb₀ hZ₀ Z_Dir hZ_cont hZ_bd)
    hβ hB hK hη hM_meas hμ_fin hμ_mass hM_fk hP₀_nn hP₁_nn hP_bd hD_meas hD_bd hH_meas hH_decomp
    G hC_eq hb₀_eq hβ_eq hZ₁_eq hF₀_eq hD_eq hZ_eq hH_eq hM_eq

/-- **Literal `q`-JT Geometric & Gravitational Operand Package:**
retains ONLY the authorized geometric/Dirac/spin-section/FK/strip operands and coupling/collar
data `(C, b₀, Z₀, Z_Dir)`. Contains ZERO scalar density, profile, quantile, cutoff, envelope,
Lipschitz, or limit fields; those are constructed unconditionally by `literalPrescribedQJTData`. -/
structure LiteralQJTGravitationalData (SpinSection : Type*) where
  (C b₀ Z₀ : ℝ)
  (hC : 0 < C) (hb₀ : 0 < b₀) (hZ₀ : 0 ≤ Z₀)
  Z_Dir : ℝ → ℝ
  hZ_cont : ContinuousOn Z_Dir (Ici b₀)
  hZ_bd : ∀ b ∈ Ici b₀, 0 ≤ Z_Dir b ∧ Z_Dir b ≤ Z₀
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
  hP₀_nn : ∀ L ∈ Ioi b₀, 0 ≤ P₀ L
  hP₁_nn : ∀ L ∈ Ioi b₀, 0 ≤ P₁ L
  hP_bd : ∀ L ∈ Ioi b₀, P₀ L + P₁ L ≤ K * ReplicaDirac.wpVolume11 L * Real.exp (η * L)
  hD_meas : AEStronglyMeasurable D_int_R (volume.restrict (Ioi b₀))
  hD_bd : ∀ L ∈ Ioi b₀, |D_int_R L| ≤ P₀ L
  hD_nn : ∀ L ∈ Ioi b₀, 0 ≤ D_int_R L
  hpatch : ∃ E ⊆ Ioi b₀, MeasurableSet E ∧ 0 < volume E ∧ ∀ L ∈ E, 0 < D_int_R L
  K_ann : ℝ
  η_ann : ℝ
  hK_ann : 0 ≤ K_ann
  hη_ann : 0 ≤ η_ann
  hZ_dirac_bound : ∀ b ∈ Ioi b₀, ‖Z_dirac_C b‖ ≤ K_ann * (1 + b) ^ 2 * Real.exp (η_ann * b)
  hZ_dirac_cont : ContinuousOn Z_dirac_C (Ici b₀)
  hF₀_real : ∀ S_arc T_arc : ℝ, 0 < S_arc → 0 < T_arc →
    F₀_C (S_arc : ℂ) (T_arc : ℂ) = (diracBaseF0 C S_arc T_arc : ℂ)
  hD_real : ∀ L ∈ Ioi b₀, D_int_C σ L = (D_int_R L : ℂ)
  hZ_real : ∀ b ∈ Ioi b₀, Z_dirac_C b = (Z_Dir b : ℂ)
  hH_real : ∀ L ∈ Ioi b₀, ∀ S_arc T_arc : ℝ, 0 < S_arc → 0 < T_arc →
    H_int_C σ L (S_arc : ℂ) (T_arc : ℂ) = (H_int_R L S_arc T_arc : ℂ)
  hM_real : ∀ b ∈ Ioi b₀, ∀ S_arc T_arc : ℝ, 0 < S_arc → 0 < T_arc →
    M_geo_C b (S_arc : ℂ) (T_arc : ℂ) = (M_geo_R b S_arc T_arc : ℂ)
  hM_meas : ∀ S_arc T_arc : ℝ, 0 < S_arc → 0 < T_arc →
    AEStronglyMeasurable (fun b => M_geo_R b S_arc T_arc) (volume.restrict (Ioi b₀))
  hμ_fin : ∀ L ∈ Ioi b₀, ∀ S_arc T_arc : ℝ, 0 < S_arc → 0 < T_arc → S_arc + T_arc = β + 4 * a →
    μ_fk L S_arc T_arc (Ioo 0 L) ≠ ⊤
  hμ_mass : ∀ L ∈ Ioi b₀, ∀ S_arc T_arc : ℝ, 0 < S_arc → 0 < T_arc → S_arc + T_arc = β + 4 * a →
    (μ_fk L S_arc T_arc).real (Ioo 0 L) ≤ fkMassBound C L S_arc T_arc
  hM_fk : ∀ L ∈ Ioi b₀, ∀ S_arc T_arc : ℝ, 0 < S_arc → 0 < T_arc → S_arc + T_arc = β + 4 * a →
    M_geo_R L S_arc T_arc - primMarkedKernel C L S_arc T_arc =
      ∫ x in Ioo 0 L, (∑' k : ℕ, nsPairedSummand L x (k + 1)) ∂(μ_fk L S_arc T_arc)
  hH_meas_real : ∀ S_arc T_arc : ℝ, 0 < S_arc → 0 < T_arc →
    AEStronglyMeasurable (fun L => H_int_R L S_arc T_arc) (volume.restrict (Ioi b₀))
  hH_decomp : ∀ L ∈ Ioi b₀, ∀ S_arc T_arc : ℝ, 0 < S_arc → 0 < T_arc → S_arc + T_arc = β + 4 * a →
    |H_int_R L S_arc T_arc - D_int_R L * M_geo_R L S_arc T_arc| ≤ P₁ L * fkMassBound C L S_arc T_arc
  hF₀_hol : DifferentiableOn ℂ (fun α => F₀_C (ReplicaDirac.arcS a α) (ReplicaDirac.arcT a β α))
    (ReplicaDirac.arcStrip a β)
  hH_hol : ∀ᵐ L ∂(volume.restrict (Ioi b₀)),
    DifferentiableOn ℂ (fun α => H_int_C σ L (ReplicaDirac.arcS a α) (ReplicaDirac.arcT a β α))
      (ReplicaDirac.arcStrip a β)
  hH_meas_strip : ∀ α ∈ ReplicaDirac.arcStrip a β,
    AEStronglyMeasurable (fun L => H_int_C σ L (ReplicaDirac.arcS a α) (ReplicaDirac.arcT a β α))
      (volume.restrict (Ioi b₀))
  hH_compact_bd : ∀ K_c : Set ℂ, IsCompact K_c → K_c ⊆ ReplicaDirac.arcStrip a β →
    ∃ τ_star > 0, ∃ M_aux ≥ 0, ∀ L ∈ Ioi b₀, ∀ α ∈ K_c,
      ‖H_int_C σ L (ReplicaDirac.arcS a α) (ReplicaDirac.arcT a β α)‖ ≤
        (M_aux * (2 * Real.sinh (L / 2)) * Real.exp (-C * L ^ 2 / (4 * τ_star))) * (P₀ L + P₁ L)
  hM_hol : ∀ b ∈ Ioi b₀,
    DifferentiableOn ℂ (fun α => M_geo_C b (ReplicaDirac.arcS a α) (ReplicaDirac.arcT a β α))
      (ReplicaDirac.arcStrip a β)
  hM_cont_strip : ContinuousOn
    (fun p : ℝ × ℂ => M_geo_C p.1 (ReplicaDirac.arcS a p.2) (ReplicaDirac.arcT a β p.2))
    (Ici b₀ ×ˢ ReplicaDirac.arcStrip a β)
  hM_compact_bd : ∀ K_c : Set ℂ, IsCompact K_c → K_c ⊆ ReplicaDirac.arcStrip a β →
    ∃ τ_ann > 0, ∃ M_ann ≥ 0, ∀ b ∈ Ioi b₀, ∀ α ∈ K_c,
      ‖M_geo_C b (ReplicaDirac.arcS a α) (ReplicaDirac.arcT a β α)‖ ≤
        M_ann * (2 * Real.sinh (b / 2)) * Real.exp (-C * b ^ 2 / (4 * τ_ann))

/-- Embeds `LiteralQJTGravitationalData` into `OriginalGravitationalData` using the constructed
literal `q`-JT source `literalPrescribedQJTData`. -/
def LiteralQJTGravitationalData.toOriginalGravitationalData {SpinSection : Type*}
    (LG : LiteralQJTGravitationalData SpinSection) : OriginalGravitationalData SpinSection where
  Q := literalPrescribedQJTData LG.C LG.b₀ LG.Z₀ LG.hC LG.hb₀ LG.hZ₀ LG.Z_Dir LG.hZ_cont LG.hZ_bd
  σ := LG.σ
  N := LG.N
  hN := LG.hN
  β := LG.β
  a := LG.a
  r := LG.r
  hβ := LG.hβ
  ha := LG.ha
  hr := LG.hr
  D_int_C := LG.D_int_C
  H_int_C := LG.H_int_C
  Z_dirac_C := LG.Z_dirac_C
  M_geo_C := LG.M_geo_C
  F₀_C := LG.F₀_C
  D_int_R := LG.D_int_R
  P₀ := LG.P₀
  P₁ := LG.P₁
  M_geo_R := LG.M_geo_R
  H_int_R := LG.H_int_R
  μ_fk := LG.μ_fk
  K := LG.K
  η := LG.η
  hK := LG.hK
  hη := LG.hη
  hP₀_nn := LG.hP₀_nn
  hP₁_nn := LG.hP₁_nn
  hP_bd := LG.hP_bd
  hD_meas := LG.hD_meas
  hD_bd := LG.hD_bd
  hD_nn := LG.hD_nn
  hpatch := LG.hpatch
  K_ann := LG.K_ann
  η_ann := LG.η_ann
  hK_ann := LG.hK_ann
  hη_ann := LG.hη_ann
  hZ_dirac_bound := LG.hZ_dirac_bound
  hZ_dirac_cont := LG.hZ_dirac_cont
  hF₀_real := LG.hF₀_real
  hD_real := LG.hD_real
  hZ_real := LG.hZ_real
  hH_real := LG.hH_real
  hM_real := LG.hM_real
  hM_meas := LG.hM_meas
  hμ_fin := LG.hμ_fin
  hμ_mass := LG.hμ_mass
  hM_fk := LG.hM_fk
  hH_meas_real := LG.hH_meas_real
  hH_decomp := LG.hH_decomp
  hF₀_hol := LG.hF₀_hol
  hH_hol := LG.hH_hol
  hH_meas_strip := LG.hH_meas_strip
  hH_compact_bd := LG.hH_compact_bd
  hM_hol := LG.hM_hol
  hM_cont_strip := LG.hM_cont_strip
  hM_compact_bd := LG.hM_compact_bd

/-- **Original Two-Time `F₂₂` No-Open-Window Obstruction on the Literal Prescribed `q`-JT Source:**
specializes `original_f22_no_open_window_agreement` directly to `literalPrescribedQJTData`,
eliminating all 30 independent scalar data and proof fields of `PrescribedQJTData`
(density, profile, quantile, cutoff, envelope, Lipschitz, and limit premises). -/
theorem literal_qjt_original_f22_no_open_window_agreement {SpinSection : Type*}
    (LG : LiteralQJTGravitationalData SpinSection) :
    let OG := LG.toOriginalGravitationalData
    let S := OG.Q.toPhysicalSourceSequence
    let G₀ := OG.toGravSource 0 0
    ∃ F₀_hol J_co_hol : ℂ → ℂ, ∃ b2CoFull : ℝ → ℝ → ℂ,
      DifferentiableOn ℂ F₀_hol (ReplicaDirac.arcStrip LG.a LG.β) ∧
      DifferentiableOn ℂ J_co_hol (ReplicaDirac.arcStrip LG.a LG.β) ∧
      (∀ (k : ℕ) (t₁ t₂ : ℝ) (D₁ D₂ : ℕ → ℕ),
        Tendsto D₁ atTop atTop → Tendsto D₂ atTop atTop →
        Tendsto (fun j => (S.toPhysicalData k).toFiniteHeadDensitySource.receivingScale (D₁ j) /
            (S.toPhysicalData k).toFiniteHeadDensitySource.receivingScale (D₂ j)) atTop (𝓝 LG.r) →
        let P := S.toPhysicalData k
        have haC : 0 < (LG.a : ℂ).re := by simpa using LG.ha
        let Gk := PhysicalCoMovingDensityData.physicalJointDoubleCapSource P P LG.N LG.hβ haC haC t₁ t₂
          (S.he_cont k) (S.he_cont k) (S.hEq_cont k) (S.hEq_cont k)
        Tendsto (fun j : ℕ => (((P.toFiniteHeadDensitySource.receivingScale (D₁ j) : ℝ) : ℂ) ^ 2) *
            (jointModeExpect P.I (D₁ j) P.I (D₂ j)
                (fun ω₁ ω₂ => -(4 * (LG.N : ℂ)) *
                  (ReplicaDirac.doubleCapIntegral (((LG.β / 2 : ℝ) : ℂ) + Complex.I * (t₁ : ℂ)) (LG.β : ℂ) (LG.a : ℂ) (LG.a : ℂ)
                      (fun S_arc T_arc => P.physicalTwoPointObs S_arc T_arc (D₁ j) ω₁ / P.physicalEmptyObs LG.β (D₁ j) ω₁)
                      (fun S_arc T_arc => P.physicalTwoPointObs S_arc T_arc (D₂ j) ω₂ / P.physicalEmptyObs LG.β (D₂ j) ω₂) +
                    ReplicaDirac.doubleCapIntegral (((LG.β / 2 : ℝ) : ℂ) + Complex.I * (t₂ : ℂ)) (LG.β : ℂ) (LG.a : ℂ) (LG.a : ℂ)
                      (fun S_arc T_arc => P.physicalTwoPointObs S_arc T_arc (D₁ j) ω₁ / P.physicalEmptyObs LG.β (D₁ j) ω₁)
                      (fun S_arc T_arc => P.physicalTwoPointObs S_arc T_arc (D₂ j) ω₂ / P.physicalEmptyObs LG.β (D₂ j) ω₂))) -
              Gk.f2Base))
          atTop (𝓝 (OG.b2CoMovingJoint k t₁ t₂))) ∧
      (∀ t₁ t₂ : ℝ, Tendsto (fun k => OG.b2CoMovingJoint k t₁ t₂) atTop (𝓝 (b2CoFull t₁ t₂))) ∧
      (∀ t₁ t₂ : ℝ, Tendsto (ReplicaDirac.twoFactorGravReceivingB2_R (OG.toGravSource t₁ t₂) (OG.toGravSource t₁ t₂) LG.r)
        atTop (𝓝 (OG.b2GravFull t₁ t₂))) ∧
      (∀ t₁ t₂ : ℝ,
        let H_diff : ℂ → ℂ := fun α => F₀_hol α *
          (ReplicaDirac.J_grav_full G₀ (ReplicaDirac.arcS LG.a α) (ReplicaDirac.arcT LG.a LG.β α) - J_co_hol α)
        let L_diff : ℝ → ℂ := fun t => ReplicaDirac.doubleCapIntegral (ReplicaDirac.realTimeZ LG.β t)
          (LG.β : ℂ) (LG.a : ℂ) (LG.a : ℂ) (fun S_arc _ => H_diff (S_arc - 2 * (LG.a : ℂ))) (fun _ _ => 1)
        OG.b2GravFull t₁ t₂ - b2CoFull t₁ t₂ =
          -(4 * (LG.N : ℂ) * (1 + (LG.r : ℂ) ^ 2) / (canonZ LG.C LG.β : ℂ)) * (L_diff t₁ + L_diff t₂)) ∧
      (∀ {u₁ v₁ u₂ v₂ : ℝ}, u₁ < v₁ → u₂ < v₂ →
        ∃ t₁ ∈ Ioo u₁ v₁, ∃ t₂ ∈ Ioo u₂ v₂, OG.b2GravFull t₁ t₂ ≠ b2CoFull t₁ t₂) ∧
      (∀ {u₁ v₁ u₂ v₂ : ℝ}, u₁ < v₁ → u₂ < v₂ →
        ∃ t₁ ∈ Ioo u₁ v₁, ∃ t₂ ∈ Ioo u₂ v₂, t₁ ≠ t₂ ∧ OG.b2GravFull t₁ t₂ ≠ b2CoFull t₁ t₂) :=
  original_f22_no_open_window_agreement LG.toOriginalGravitationalData

end SixBirdsBH.Replica.Gravitational.ReplicaCoMoving
