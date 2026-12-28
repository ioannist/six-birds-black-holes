import SixBirdsBH.Replica.Gravitational.ReplicaPhysicalCovarianceTransfer
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# End-to-End Physical Co-Moving Collision Return and Reflecting NS/FK Winding Application

Completes the physical application of the co-moving collision return:
1. `physicalFBase_tendsto_diracBaseF0`: convergence of `physicalFBase` to `diracBaseF0`.
2. `partnerOfE`, `partnerDerivOfE`, `deformedPartner`, `canonPartnerDerivS`, `canonMarkedDeriv`,
   `deformedMarkedDeriv`, `physicalLRow_mul_VRow_sum_tendsto_annularCFZ`: parametric differentiation,
   interior Ward IBP, `L²` transfer, and convergence of `∑ n, physicalLRow S T n * physicalVRow β n`
   to `annularCFZ` with `primMarkedKernel`.
3. `nsPairedSummand`, `nsPairedSummand_midpoint_eq`, `nsPairedSummand_midpoint_ne_zero`,
   `summable_ns_winding_tail`, `abs_tsum_ns_winding_tail_le`, `abs_prim_sub_geo_from_fk`:
   reflecting NS image pairing, non-vanishing midpoint witness, infinite tail domination, and
   positive FK measure integration deriving `|M_geo - primMarkedKernel| ≤ windingErrorConst * jtTrumpet`.
4. `physical_staged_collision_application`: end-to-end staged real-axis collision theorem
   discharging all five finite-head coefficient limits and the winding error bound.
-/

noncomputable section

namespace SixBirdsBH.Replica.Gravitational.ReplicaCoMoving

open Filter Topology MeasureTheory Set PhysicalSourceSequence
open scoped BigOperators

section Helpers

private lemma exp_sub_mul (p q a b : ℝ) : Real.exp (-p * a - q * b) = Real.exp (-p * a) * Real.exp (-q * b) := by
  rw [show -p * a - q * b = -p * a + -q * b by ring, Real.exp_add]

private lemma cexp_sub (p q a b : ℝ) : Complex.exp (-(p : ℂ) * (a : ℂ) - (q : ℂ) * (b : ℂ)) = ((Real.exp (-p * a - q * b) : ℝ) : ℂ) := by
  rw [show -(p : ℂ) * (a : ℂ) - (q : ℂ) * (b : ℂ) = ((-p * a - q * b : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_exp]

private lemma integrableOn_sq_exp_neg_Ioi {a : ℝ} (ha : 0 < a) : IntegrableOn (fun s : ℝ => s ^ 2 * Real.exp (-a * s ^ 2)) (Ioi 0) volume :=
  ((integrable_rpow_mul_exp_neg_mul_sq ha (by norm_num : (-1 : ℝ) < 2)).integrableOn (s := Ioi 0)).congr_fun
    (fun s _ => by rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]) measurableSet_Ioi

private lemma norm_win_deriv_le (S : PhysicalSourceSequence) (k : ℕ) {q E y : ℝ} (hE : 0 < E) (hy : y ∈ Ioc (-(S.a_raw k)) (S.a_raw k)) :
    ‖diracBareKernelDerivE S.C E (S.e_canon k y) * Real.exp (-q * S.E_q k y) * S.r k y‖ ≤ (2 * Real.pi ^ 3) * (Real.exp (-q * S.E_q k y) * S.r k y) := by
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg (S.hr_nonneg k y (Ioc_subset_Icc_self hy))]
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (abs_diracBareKernelDerivE_le S.hC hE (E' := S.e_canon k y)) (mul_nonneg (Real.exp_pos (-q * S.E_q k y)).le (S.hr_nonneg k y (Ioc_subset_Icc_self hy)))

private lemma norm_tail_deriv_le (S : PhysicalSourceSequence) {q E E' : ℝ} (hE : 0 < E) :
    ‖diracRho S.C E' * diracBareKernelDerivE S.C E E' * Real.exp (-q * E')‖ ≤ (2 * Real.pi ^ 3) * (diracRho S.C E' * Real.exp (-q * E')) := by
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (diracRho_nonneg S.hC.le), abs_of_pos (Real.exp_pos _)]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (abs_diracBareKernelDerivE_le S.hC hE (E' := E')) (diracRho_nonneg (E := E') S.hC.le)) (Real.exp_pos (-q * E')).le).trans_eq (by ring)

private lemma norm_canon_sd_le {C q s r : ℝ} (hC : 0 < C) (hr : 0 < r) :
    ‖diracRhoS r * diracBareKernelSDerivS C s r * Real.exp (-q * diracEnergyS C r)‖ ≤ (Real.pi ^ 2 / C) * (diracRhoS r * Real.exp (-q * diracEnergyS C r)) := by
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (diracRhoS_nonneg hr.le), abs_of_pos (Real.exp_pos _)]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (abs_diracBareKernelSDerivS_le hC s r) (diracRhoS_nonneg hr.le)) (Real.exp_pos (-q * diracEnergyS C r)).le).trans_eq (by ring)

private lemma cont_pull_exp (S : PhysicalSourceSequence) (k : ℕ) (p : ℝ) :
    ContinuousOn (fun r => Real.exp (-p * S.E_pull k r)) (Ioo 0 (Real.pi / mesh k)) :=
  Real.continuous_exp.comp_continuousOn ((continuousOn_const (c := -p)).mul ((S.hEq_cont k).comp
    (by fun_prop : Continuous fun r => S.a_raw k * Real.cos (mesh k * r)).continuousOn fun r _ => S.pull_cos_mem_Icc k r))

private lemma cont_pull_R (S : PhysicalSourceSequence) (k : ℕ) :
    ContinuousOn (S.R_pull k) (Ioo 0 (Real.pi / mesh k)) :=
  (S.he_cont k).comp (by fun_prop : Continuous fun r => S.a_raw k * Real.cos (mesh k * r)).continuousOn fun r _ => S.pull_cos_mem_Icc k r

private lemma cont_exp_Eq (S : PhysicalSourceSequence) (k : ℕ) (p : ℝ) :
    ContinuousOn (fun x => Real.exp (-p * S.E_q k x)) (Icc (-(S.a_raw k)) (S.a_raw k)) :=
  Real.continuous_exp.comp_continuousOn ((continuousOn_const (c := -p)).mul (S.hEq_cont k))

end Helpers

section BaseTwoPointLimit

private lemma continuousOn_win_partner (S : PhysicalSourceSequence) (k : ℕ) (p q : ℝ) :
    ContinuousOn (fun x => ∫ y in (-(S.a_raw k))..(S.a_raw k), diracBareKernel S.C (S.e_canon k x) (S.e_canon k y) * Real.exp (-p * S.E_q k x - q * S.E_q k y) * S.r k y) (Icc (-(S.a_raw k)) (S.a_raw k)) := by
  have hC := S.hC; have hle : -(S.a_raw k) ≤ S.a_raw k := by linarith [S.ha_raw k]
  simp_rw [intervalIntegral.integral_of_le hle]; rcases isCompact_Icc.exists_bound_of_continuousOn (cont_exp_Eq S k p) with ⟨M, hM⟩
  exact continuousOn_of_dominated (μ := volume.restrict (Ioc (-(S.a_raw k)) (S.a_raw k)))
    (bound := fun y => (Real.pi / (4 * S.C)) * |M| * (Real.exp (-q * S.E_q k y) * S.r k y))
    (fun x _ => (((((continuous_diracBareKernel hC).comp_continuousOn (continuousOn_const.prodMk (S.he_cont k))).mul (Real.continuous_exp.comp_continuousOn (continuousOn_const.sub ((continuousOn_const (c := q)).mul (S.hEq_cont k))))).mul (S.hr_cont k)).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
    (fun x hx => (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun y hy => by
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (diracBareKernel_pos hC _ _).le (Real.exp_pos _).le) (S.hr_nonneg k y (Ioc_subset_Icc_self hy))), exp_sub_mul]
      have h1 : Real.exp (-p * S.E_q k x) ≤ |M| := by simpa [Real.norm_of_nonneg (Real.exp_pos _).le] using (hM x hx).trans (le_abs_self M)
      linarith [mul_le_mul (diracBareKernel_le hC (S.e_canon k x) (S.e_canon k y)) (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-q * S.E_q k y)).le) (S.hr_nonneg k y (Ioc_subset_Icc_self hy))) (mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) (S.hr_nonneg k y (Ioc_subset_Icc_self hy))) (by positivity)]))
    ((((cont_exp_Eq S k q).mul (S.hr_cont k)).integrableOn_Icc.mono_set Ioc_subset_Icc_self).const_mul _)
    ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun y _ => (((continuous_diracBareKernel hC).comp_continuousOn ((S.he_cont k).prodMk continuousOn_const)).mul (Real.continuous_exp.comp_continuousOn (((continuousOn_const (c := -p)).mul (S.hEq_cont k)).sub continuousOn_const))).mul continuousOn_const))

private lemma continuousOn_tail_partner (S : PhysicalSourceSequence) (k : ℕ) {p q : ℝ} (hq : 0 < q) :
    ContinuousOn (fun x => ∫ E' in Ioi (S.L_cut k), diracRho S.C E' * diracBareKernel S.C (S.e_canon k x) E' * Real.exp (-p * S.E_q k x - q * E')) (Icc (-(S.a_raw k)) (S.a_raw k)) := by
  have hC := S.hC; rcases isCompact_Icc.exists_bound_of_continuousOn (cont_exp_Eq S k p) with ⟨M, hM⟩
  exact continuousOn_of_dominated (μ := volume.restrict (Ioi (S.L_cut k)))
    (bound := fun E' => (Real.pi / (4 * S.C)) * |M| * (diracRho S.C E' * Real.exp (-q * E')))
    (fun x _ => ((continuous_diracRho.mul ((continuous_diracBareKernel hC).comp (continuous_const.prodMk continuous_id))).mul (by fun_prop)).aestronglyMeasurable)
    (fun x hx => (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun E' _ => by
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (diracRho_nonneg hC.le) (diracBareKernel_pos hC _ _).le) (Real.exp_pos _).le), exp_sub_mul]
      have h1 : Real.exp (-p * S.E_q k x) ≤ |M| := by simpa [Real.norm_of_nonneg (Real.exp_pos _).le] using (hM x hx).trans (le_abs_self M)
      exact (mul_le_mul (mul_le_mul_of_nonneg_left (diracBareKernel_le hC (S.e_canon k x) E') (diracRho_nonneg (E := E') hC.le)) (mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-q * E')).le) (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) (mul_nonneg (diracRho_nonneg hC.le) (by positivity))).trans_eq (by ring)))
    ((integrableOn_diracRho_exp_tail hC hq (S.hL_cut k)).const_mul _)
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun E' _ => (continuousOn_const.mul ((continuous_diracBareKernel hC).comp_continuousOn ((S.he_cont k).prodMk continuousOn_const))).mul (Real.continuous_exp.comp_continuousOn (((continuousOn_const (c := -p)).mul (S.hEq_cont k)).sub continuousOn_const))))

private lemma diracPartnerQ_bounds {C q : ℝ} (hC : 0 < C) (hq : 0 < q) (s : ℝ) :
    0 ≤ diracPartnerQ C q s ∧ diracPartnerQ C q s ≤ (Real.pi / (4 * C)) * canonZ C q := by
  refine ⟨setIntegral_nonneg measurableSet_Ioi fun r hr => mul_nonneg (mul_nonneg (diracRhoS_nonneg hr.le) (diracBareKernelS_pos hC s r).le) (Real.exp_pos _).le, ?_⟩
  unfold diracPartnerQ canonZ; rw [← integral_const_mul]
  have hpt : ∀ r ∈ Ioi (0 : ℝ), diracRhoS r * diracBareKernelS C s r * Real.exp (-q * diracEnergyS C r) ≤ (Real.pi / (4 * C)) * (diracRhoS r * Real.exp (-q * diracEnergyS C r)) := fun r hr =>
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (diracBareKernelS_le hC s r) (diracRhoS_nonneg hr.le)) (Real.exp_pos _).le).trans_eq (by ring)
  exact setIntegral_mono_on (((integrableOn_diracRhoS_exp hC hq).const_mul (Real.pi / (4 * C))).mono'
    ((continuous_diracRhoS.mul ((continuous_diracBareKernelS hC).comp (continuous_const.prodMk continuous_id))).mul (by unfold diracEnergyS; fun_prop)).aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun r hr => by rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (diracRhoS_nonneg hr.le) (diracBareKernelS_pos hC s r).le) (Real.exp_pos _).le)]; exact hpt r hr)))
    ((integrableOn_diracRhoS_exp hC hq).const_mul _) measurableSet_Ioi hpt

/-- **Base Two-Point Kernel Convergence:**
`(S.toPhysicalData k).physicalFBase (S_arc : ℂ) (T_arc : ℂ) → diracBaseF0 S.C S_arc T_arc`. -/
theorem physicalFBase_tendsto_diracBaseF0 (S : PhysicalSourceSequence) {S_arc T_arc : ℝ}
    (hS : 0 < S_arc) (hT : 0 < T_arc) :
    Tendsto (fun k => (S.toPhysicalData k).physicalFBase (S_arc : ℂ) (T_arc : ℂ))
      atTop (𝓝 (diracBaseF0 S.C S_arc T_arc : ℂ)) := by
  have hC := S.hC
  have hrew_real : ∀ k : ℕ, (S.toPhysicalData k).physicalFBase (S_arc : ℂ) (T_arc : ℂ) =
      (((S.m k) ^ 2 * (∫ x in (-(S.a_raw k))..(S.a_raw k), ∫ y in (-(S.a_raw k))..(S.a_raw k),
          diracBareKernel S.C (S.e_canon k x) (S.e_canon k y) * Real.exp (-S_arc * S.E_q k x - T_arc * S.E_q k y) * S.r k x * S.r k y) +
        S.m k * (∫ x in (-(S.a_raw k))..(S.a_raw k),
          ((∫ E' in Ioi (S.L_cut k), diracRho S.C E' * diracBareKernel S.C (S.e_canon k x) E' * Real.exp (-S_arc * S.E_q k x - T_arc * E')) +
           (∫ E in Ioi (S.L_cut k), diracRho S.C E * diracBareKernel S.C E (S.e_canon k x) * Real.exp (-S_arc * E - T_arc * S.E_q k x))) * S.r k x) +
        (∫ E in Ioi (S.L_cut k), ∫ E' in Ioi (S.L_cut k),
          diracRho S.C E * diracRho S.C E' * diracBareKernel S.C E E' * Real.exp (-S_arc * E - T_arc * E')) : ℝ) : ℂ) := fun k => by
    unfold PhysicalCoMovingDensityData.physicalFBase PhysicalCoMovingDensityData.physicalKww
      PhysicalCoMovingDensityData.physicalUwt PhysicalCoMovingDensityData.physicalUtw PhysicalCoMovingDensityData.physicalAtt
    dsimp only [PhysicalSourceSequence.toPhysicalData]; simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow, cexp_sub]
    congr 1; · congr 1
               · congr 1; rw [← intervalIntegral.integral_ofReal]; refine intervalIntegral.integral_congr fun x _ => ?_
                 rw [← intervalIntegral.integral_ofReal]; exact intervalIntegral.integral_congr fun y _ => by push_cast; ring
               · congr 1; rw [← intervalIntegral.integral_ofReal]; refine intervalIntegral.integral_congr fun x _ => ?_
                 simp only [Complex.ofReal_mul, Complex.ofReal_add]; congr 1; congr 1
                 · simp_rw [← Complex.ofReal_mul]; exact integral_ofReal
                 · simp_rw [← Complex.ofReal_mul]; exact integral_ofReal
    · simp_rw [show ∀ E : ℝ, ∫ E' in Ioi (S.L_cut k), (diracRho S.C E : ℂ) * (diracRho S.C E' : ℂ) * (diracBareKernel S.C E E' : ℂ) * (Real.exp (-S_arc * E - T_arc * E') : ℂ) =
        ((∫ E' in Ioi (S.L_cut k), diracRho S.C E * diracRho S.C E' * diracBareKernel S.C E E' * Real.exp (-S_arc * E - T_arc * E') : ℝ) : ℂ) from
        fun E => by simp_rw [← Complex.ofReal_mul]; exact integral_ofReal]; exact integral_ofReal
  simp_rw [hrew_real]; refine (Complex.continuous_ofReal.tendsto _).comp ?_
  have hww : Tendsto (fun k : ℕ => (S.m k) ^ 2 * (∫ x in (-(S.a_raw k))..(S.a_raw k), ∫ y in (-(S.a_raw k))..(S.a_raw k),
      diracBareKernel S.C (S.e_canon k x) (S.e_canon k y) * Real.exp (-S_arc * S.E_q k x - T_arc * S.E_q k y) * S.r k x * S.r k y))
      atTop (𝓝 (diracBaseF0 S.C S_arc T_arc)) := by
    let μ := volume.restrict (Ioi (0 : ℝ))
    let G : ℕ → ℝ × ℝ → ℝ := fun k w => Set.indicator (Ioo (0 : ℝ) (Real.pi / mesh k) ×ˢ Ioo (0 : ℝ) (Real.pi / mesh k))
      (fun w => diracBareKernel S.C (S.R_pull k w.1) (S.R_pull k w.2) *
        (Real.exp (-S_arc * S.E_pull k w.1) * S.ρ_pull k w.1) * (Real.exp (-T_arc * S.E_pull k w.2) * S.ρ_pull k w.2)) w
    let G0 : ℝ × ℝ → ℝ := fun w =>
      diracBareKernelS S.C w.1 w.2 * (Real.exp (-S_arc * diracEnergyS S.C w.1) * diracRhoS w.1) * (Real.exp (-T_arc * diracEnergyS S.C w.2) * diracRhoS w.2)
    let Bmaj : ℝ × ℝ → ℝ := fun w => (Real.pi / (4 * S.C)) *
      ((S.A₀ * (1 + w.1) * Real.exp (-(S_arc * S.c_star) * w.1 ^ 2 + 2 * Real.pi * w.1)) *
       (S.A₀ * (1 + w.2) * Real.exp (-(T_arc * S.c_star) * w.2 ^ 2 + 2 * Real.pi * w.2)))
    have hdom : Integrable Bmaj (μ.prod μ) := ((S.integrableOn_rhoPull_majorant hS).mul_prod (S.integrableOn_rhoPull_majorant hT)).const_mul _
    have hmem : ∀ᵐ w ∂(μ.prod μ), w ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) := by
      dsimp only [μ]; rw [Measure.prod_restrict]; exact ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)
    have hG_meas : ∀ k : ℕ, AEStronglyMeasurable (G k) (μ.prod μ) := fun k => by
      have hcont : ContinuousOn (fun w : ℝ × ℝ => diracBareKernel S.C (S.R_pull k w.1) (S.R_pull k w.2) * (Real.exp (-S_arc * S.E_pull k w.1) * S.ρ_pull k w.1) * (Real.exp (-T_arc * S.E_pull k w.2) * S.ρ_pull k w.2)) (Ioo 0 (Real.pi / mesh k) ×ˢ Ioo 0 (Real.pi / mesh k)) :=
        (((continuous_diracBareKernel hC).comp_continuousOn (((cont_pull_R S k).comp continuousOn_fst fun _ h => h.1).prodMk ((cont_pull_R S k).comp continuousOn_snd fun _ h => h.2))).mul
          (((cont_pull_exp S k S_arc).comp continuousOn_fst fun _ h => h.1).mul ((S.continuousOn_pull_rho k).comp continuousOn_fst fun _ h => h.1))).mul
          (((cont_pull_exp S k T_arc).comp continuousOn_snd fun _ h => h.2).mul ((S.continuousOn_pull_rho k).comp continuousOn_snd fun _ h => h.2))
      dsimp only [μ, G]; rw [Measure.prod_restrict]; exact ((aestronglyMeasurable_indicator_iff (measurableSet_Ioo.prod measurableSet_Ioo)).mpr (hcont.aestronglyMeasurable (measurableSet_Ioo.prod measurableSet_Ioo))).mono_measure Measure.restrict_le_self
    have hG_bd : ∀ k : ℕ, ∀ᵐ w ∂(μ.prod μ), ‖G k w‖ ≤ Bmaj w := fun k => hmem.mono fun w ⟨(hw1 : 0 < w.1), (hw2 : 0 < w.2)⟩ => by
      dsimp only [G, Bmaj]
      by_cases hio : w ∈ Ioo (0 : ℝ) (Real.pi / mesh k) ×ˢ Ioo (0 : ℝ) (Real.pi / mesh k)
      · rw [Set.indicator_of_mem hio, Real.norm_of_nonneg (mul_nonneg (mul_nonneg (diracBareKernel_pos hC _ _).le
            (mul_nonneg (Real.exp_pos _).le (S.rhoPull_nonneg k hio.1))) (mul_nonneg (Real.exp_pos _).le (S.rhoPull_nonneg k hio.2)))]
        simpa only [mul_assoc] using mul_le_mul (diracBareKernel_le hC (S.R_pull k w.1) (S.R_pull k w.2))
          (mul_le_mul (S.pull_exp_rho_le k hS hio.1) (S.pull_exp_rho_le k hT hio.2)
            (mul_nonneg (Real.exp_pos _).le (S.rhoPull_nonneg k hio.2)) (by have := S.hA₀; positivity))
          (mul_nonneg (mul_nonneg (Real.exp_pos _).le (S.rhoPull_nonneg k hio.1)) (mul_nonneg (Real.exp_pos _).le (S.rhoPull_nonneg k hio.2))) (by positivity)
      · rw [Set.indicator_of_notMem hio, norm_zero]; have := S.hA₀; positivity
    have hG_lim : ∀ᵐ w ∂(μ.prod μ), Tendsto (fun k => G k w) atTop (𝓝 (G0 w)) := hmem.mono fun w ⟨(hs : 0 < w.1), (hr : 0 < w.2)⟩ => by
      have hk_lim : Tendsto ((fun p : ℝ × ℝ => diracBareKernel S.C p.1 p.2) ∘ fun k => (S.R_pull k w.1, S.R_pull k w.2)) atTop (𝓝 (diracBareKernelS S.C w.1 w.2)) := by
        rw [← diracBareKernel_pull_eq_S hC hs.le hr.le]
        exact ((continuous_diracBareKernel hC).tendsto (diracEnergyS S.C w.1, diracEnergyS S.C w.2)).comp ((S.hR_lim w.1 hs).prodMk_nhds (S.hR_lim w.2 hr))
      exact ((hk_lim.mul (((Real.continuous_exp.tendsto _).comp ((S.hE_lim w.1 hs).const_mul (-S_arc))).mul (S.hρ_lim w.1 hs))).mul
        (((Real.continuous_exp.tendsto _).comp ((S.hE_lim w.2 hr).const_mul (-T_arc))).mul (S.hρ_lim w.2 hr))).congr'
        (((ev_mem_Ioo hs).and (ev_mem_Ioo hr)).mono fun k hk => by
          dsimp only [G]; rw [Set.indicator_of_mem (show w ∈ Ioo 0 (Real.pi / mesh k) ×ˢ Ioo 0 (Real.pi / mesh k) from hk)]; rfl)
    have hrew_k : ∀ k : ℕ, (S.m k) ^ 2 * (∫ x in (-(S.a_raw k))..(S.a_raw k), ∫ y in (-(S.a_raw k))..(S.a_raw k),
        diracBareKernel S.C (S.e_canon k x) (S.e_canon k y) * Real.exp (-S_arc * S.E_q k x - T_arc * S.E_q k y) * S.r k x * S.r k y) =
        ∫ w, G k w ∂(μ.prod μ) := fun k => by
      rw [integral_prod (G k) (hdom.mono' (hG_meas k) (hG_bd k))]
      let F_x : ℝ → ℝ := fun x => S.m k * ∫ y in (-(S.a_raw k))..(S.a_raw k),
        diracBareKernel S.C (S.e_canon k x) (S.e_canon k y) * Real.exp (-S_arc * S.E_q k x - T_arc * S.E_q k y) * S.r k y
      rw [show (S.m k) ^ 2 * (∫ x in (-(S.a_raw k))..(S.a_raw k), ∫ y in (-(S.a_raw k))..(S.a_raw k),
            diracBareKernel S.C (S.e_canon k x) (S.e_canon k y) * Real.exp (-S_arc * S.E_q k x - T_arc * S.E_q k y) * S.r k x * S.r k y) =
          S.m k * ∫ x in (-(S.a_raw k))..(S.a_raw k), F_x x * S.r k x by
            rw [sq, mul_assoc, ← intervalIntegral.integral_const_mul]; congr 1; refine intervalIntegral.integral_congr fun x _ => ?_
            dsimp only [F_x]; rw [mul_assoc, ← intervalIntegral.integral_mul_const]; congr 1; exact intervalIntegral.integral_congr fun y _ => by ring,
        S.integral_window_eq_Ioi_indicator k (F := F_x) ((continuousOn_const.mul (continuousOn_win_partner S k S_arc T_arc)).mul (S.hr_cont k))]
      refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
      by_cases hs : s ∈ Ioo (0 : ℝ) (Real.pi / mesh k)
      · rw [Set.indicator_of_mem hs]; dsimp only [F_x]
        change (S.m k * ∫ y in (-(S.a_raw k))..(S.a_raw k),
          diracBareKernel S.C (S.R_pull k s) (S.e_canon k y) * Real.exp (-S_arc * S.E_pull k s - T_arc * S.E_q k y) * S.r k y) * S.ρ_pull k s = _
        rw [S.integral_window_eq_Ioi_indicator k (F := fun y => diracBareKernel S.C (S.R_pull k s) (S.e_canon k y) * Real.exp (-S_arc * S.E_pull k s - T_arc * S.E_q k y))
          ((((continuous_diracBareKernel hC).comp_continuousOn (continuousOn_const.prodMk (S.he_cont k))).mul
            (Real.continuous_exp.comp_continuousOn (continuousOn_const.sub ((continuousOn_const (c := T_arc)).mul (S.hEq_cont k))))).mul (S.hr_cont k)), ← integral_mul_const]
        refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
        by_cases hr : r ∈ Ioo (0 : ℝ) (Real.pi / mesh k)
        · dsimp only [G]; rw [Set.indicator_of_mem hr, Set.indicator_of_mem (show (s, r) ∈ Ioo 0 (Real.pi / mesh k) ×ˢ Ioo 0 (Real.pi / mesh k) from ⟨hs, hr⟩)]
          change diracBareKernel S.C (S.R_pull k s) (S.R_pull k r) * Real.exp (-S_arc * S.E_pull k s - T_arc * S.E_pull k r) * S.ρ_pull k r * S.ρ_pull k s = _
          rw [exp_sub_mul]; ring
        · dsimp only [G]; rw [Set.indicator_of_notMem hr, Set.indicator_of_notMem (fun h => hr h.2), zero_mul]
      · rw [Set.indicator_of_notMem hs]; exact (setIntegral_eq_zero_of_forall_eq_zero fun r _ => by dsimp only [G]; rw [Set.indicator_of_notMem (fun h => hs h.1)]).symm
    have hlim_eq : ∫ w, G0 w ∂(μ.prod μ) = diracBaseF0 S.C S_arc T_arc := by
      have hG0_int : Integrable G0 (μ.prod μ) :=
        (((integrableOn_diracRhoS_exp hC hS).mul_prod (integrableOn_diracRhoS_exp hC hT)).const_mul (Real.pi / (4 * S.C))).mono'
          (((continuous_diracBareKernelS hC).mul ((by unfold diracEnergyS; fun_prop : Continuous fun w : ℝ × ℝ => Real.exp (-S_arc * diracEnergyS S.C w.1)).mul
            (continuous_diracRhoS.comp continuous_fst))).mul
            ((by unfold diracEnergyS; fun_prop : Continuous fun w : ℝ × ℝ => Real.exp (-T_arc * diracEnergyS S.C w.2)).mul
              (continuous_diracRhoS.comp continuous_snd))).aestronglyMeasurable
          (hmem.mono fun w hw => by
            dsimp only [G0]; rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (diracBareKernelS_pos hC _ _).le
              (mul_nonneg (Real.exp_pos _).le (diracRhoS_nonneg hw.1.le))) (mul_nonneg (Real.exp_pos _).le (diracRhoS_nonneg hw.2.le)))]
            have hle_w := mul_le_mul_of_nonneg_right (diracBareKernelS_le hC w.1 w.2)
              (mul_nonneg (mul_nonneg (Real.exp_pos (-S_arc * diracEnergyS S.C w.1)).le (diracRhoS_nonneg hw.1.le))
                (mul_nonneg (Real.exp_pos (-T_arc * diracEnergyS S.C w.2)).le (diracRhoS_nonneg hw.2.le)))
            linarith [show diracBareKernelS S.C w.1 w.2 * (Real.exp (-S_arc * diracEnergyS S.C w.1) * diracRhoS w.1) * (Real.exp (-T_arc * diracEnergyS S.C w.2) * diracRhoS w.2) =
              diracBareKernelS S.C w.1 w.2 * (Real.exp (-S_arc * diracEnergyS S.C w.1) * diracRhoS w.1 * (Real.exp (-T_arc * diracEnergyS S.C w.2) * diracRhoS w.2)) by ring,
              show Real.pi / (4 * S.C) * (Real.exp (-S_arc * diracEnergyS S.C w.1) * diracRhoS w.1 * (Real.exp (-T_arc * diracEnergyS S.C w.2) * diracRhoS w.2)) =
              Real.pi / (4 * S.C) * (diracRhoS w.1 * Real.exp (-S_arc * diracEnergyS S.C w.1) * (diracRhoS w.2 * Real.exp (-T_arc * diracEnergyS S.C w.2))) by ring])
      rw [integral_prod G0 hG0_int]; unfold diracBaseF0 diracPartnerQ
      refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
      rw [← integral_const_mul]; exact setIntegral_congr_fun measurableSet_Ioi fun r _ => by dsimp only [G0]; ring
    simp_rw [hrew_k]; rw [← hlim_eq]; exact MeasureTheory.tendsto_integral_of_dominated_convergence Bmaj hG_meas hdom hG_bd hG_lim
  have hwt : ∀ {p q : ℝ} (hp : 0 < p) (hq : 0 < q),
      Tendsto (fun k : ℕ => S.m k * ∫ x in (-(S.a_raw k))..(S.a_raw k),
        (∫ E' in Ioi (S.L_cut k), diracRho S.C E' * diracBareKernel S.C (S.e_canon k x) E' * Real.exp (-p * S.E_q k x - q * E')) * S.r k x)
        atTop (𝓝 0) := fun {p q} hp hq => by
    set Mp := ∫ s in Ioi (0 : ℝ), S.A₀ * (1 + s) * Real.exp (-(p * S.c_star) * s ^ 2 + 2 * Real.pi * s)
    refine squeeze_zero (fun k => mul_nonneg (S.hm k).le (intervalIntegral.integral_nonneg (by linarith [S.ha_raw k]) fun x hx =>
      mul_nonneg (setIntegral_nonneg measurableSet_Ioi fun E' _ =>
        mul_nonneg (mul_nonneg (diracRho_nonneg hC.le) (diracBareKernel_pos hC _ _).le) (Real.exp_pos _).le) (S.hr_nonneg k x hx)))
      (fun k => ?_) (by simpa using (diracTail_tendsto_zero hC hq S.hL_top).const_mul ((Real.pi / (4 * S.C)) * Mp))
    set Cq := (Real.pi / (4 * S.C)) * ∫ E' in Ioi (S.L_cut k), diracRho S.C E' * Real.exp (-q * E')
    have hmono : ∫ x in (-(S.a_raw k))..(S.a_raw k),
        (∫ E' in Ioi (S.L_cut k), diracRho S.C E' * diracBareKernel S.C (S.e_canon k x) E' * Real.exp (-p * S.E_q k x - q * E')) * S.r k x ≤
        ∫ x in (-(S.a_raw k))..(S.a_raw k), Cq * (Real.exp (-p * S.E_q k x) * S.r k x) :=
      intervalIntegral.integral_mono_on (by linarith [S.ha_raw k])
        (((continuousOn_tail_partner S k (p := p) hq).mul (S.hr_cont k)).intervalIntegrable_of_Icc (by linarith [S.ha_raw k]))
        (((continuousOn_const (c := Cq)).mul ((Real.continuous_exp.comp_continuousOn ((continuousOn_const (c := -p)).mul (S.hEq_cont k))).mul (S.hr_cont k))).intervalIntegrable_of_Icc (by linarith [S.ha_raw k]))
        (fun x hx => by
          rw [show (∫ E' in Ioi (S.L_cut k), diracRho S.C E' * diracBareKernel S.C (S.e_canon k x) E' * Real.exp (-p * S.E_q k x - q * E')) =
              Real.exp (-p * S.E_q k x) * ∫ E' in Ioi (S.L_cut k), diracRho S.C E' * diracBareKernel S.C (S.e_canon k x) E' * Real.exp (-q * E') by
            rw [← integral_const_mul]; exact setIntegral_congr_fun measurableSet_Ioi fun E' _ => by rw [exp_sub_mul]; ring]
          exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (S.tail_bareKernel_integral_bounds k hq (S.e_canon k x)).2 (Real.exp_pos _).le) (S.hr_nonneg k x hx)).trans_eq (by dsimp only [Cq]; ring))
    rw [intervalIntegral.integral_const_mul] at hmono
    have hCq_nn : 0 ≤ Cq := mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioi fun E' _ => mul_nonneg (diracRho_nonneg hC.le) (Real.exp_pos _).le)
    have hrew_neg : ∫ E' in Ioi (S.L_cut k), diracRho S.C E' * Real.exp (-q * E') = ∫ E' in Ioi (S.L_cut k), diracRho S.C E' * Real.exp (-(q * E')) :=
      setIntegral_congr_fun measurableSet_Ioi fun _ _ => by ring_nf
    exact ((mul_le_mul_of_nonneg_left hmono (S.hm k).le).trans_eq (by ring)).trans
      ((mul_le_mul_of_nonneg_left (S.win_exp_le k hp) hCq_nn).trans_eq (by dsimp only [Cq]; rw [hrew_neg]; ring))
  have hcross : Tendsto (fun k : ℕ => S.m k * (∫ x in (-(S.a_raw k))..(S.a_raw k),
      ((∫ E' in Ioi (S.L_cut k), diracRho S.C E' * diracBareKernel S.C (S.e_canon k x) E' * Real.exp (-S_arc * S.E_q k x - T_arc * E')) +
       (∫ E in Ioi (S.L_cut k), diracRho S.C E * diracBareKernel S.C E (S.e_canon k x) * Real.exp (-S_arc * E - T_arc * S.E_q k x))) * S.r k x))
      atTop (𝓝 0) := by
    have hadd := (hwt hS hT).add (hwt hT hS); rw [add_zero] at hadd
    refine hadd.congr fun k => ?_
    have hswap : ∀ x, (∫ E in Ioi (S.L_cut k), diracRho S.C E * diracBareKernel S.C E (S.e_canon k x) * Real.exp (-S_arc * E - T_arc * S.E_q k x)) =
        ∫ E in Ioi (S.L_cut k), diracRho S.C E * diracBareKernel S.C (S.e_canon k x) E * Real.exp (-T_arc * S.E_q k x - S_arc * E) := fun x =>
      setIntegral_congr_fun measurableSet_Ioi fun E _ => by rw [diracBareKernel_symm, show -S_arc * E - T_arc * S.E_q k x = -T_arc * S.E_q k x - S_arc * E by ring]
    simp_rw [hswap, add_mul, ← mul_add]; congr 1
    exact (intervalIntegral.integral_add
      (((continuousOn_tail_partner S k (p := S_arc) hT).mul (S.hr_cont k)).intervalIntegrable_of_Icc (by linarith [S.ha_raw k]))
      (((continuousOn_tail_partner S k (p := T_arc) hS).mul (S.hr_cont k)).intervalIntegrable_of_Icc (by linarith [S.ha_raw k]))).symm
  have htt : Tendsto (fun k : ℕ => ∫ E in Ioi (S.L_cut k), ∫ E' in Ioi (S.L_cut k),
      diracRho S.C E * diracRho S.C E' * diracBareKernel S.C E E' * Real.exp (-S_arc * E - T_arc * E')) atTop (𝓝 0) := by
    refine squeeze_zero (fun k => setIntegral_nonneg measurableSet_Ioi fun E _ =>
      setIntegral_nonneg measurableSet_Ioi fun E' _ => mul_nonneg (mul_nonneg (mul_nonneg (diracRho_nonneg hC.le) (diracRho_nonneg hC.le))
        (diracBareKernel_pos hC _ _).le) (Real.exp_pos _).le) (fun k => ?_)
      (by simpa using ((diracTail_tendsto_zero hC hS S.hL_top).mul (diracTail_tendsto_zero hC hT S.hL_top)).const_mul (Real.pi / (4 * S.C)))
    have hpt : ∀ E ∈ Ioi (S.L_cut k), (∫ E' in Ioi (S.L_cut k), diracRho S.C E * diracRho S.C E' * diracBareKernel S.C E E' * Real.exp (-S_arc * E - T_arc * E')) ≤
        ((Real.pi / (4 * S.C)) * ∫ E' in Ioi (S.L_cut k), diracRho S.C E' * Real.exp (-T_arc * E')) * (diracRho S.C E * Real.exp (-S_arc * E)) := fun E _ => by
      rw [show (∫ E' in Ioi (S.L_cut k), diracRho S.C E * diracRho S.C E' * diracBareKernel S.C E E' * Real.exp (-S_arc * E - T_arc * E')) =
          (diracRho S.C E * Real.exp (-S_arc * E)) * ∫ E' in Ioi (S.L_cut k), diracRho S.C E' * diracBareKernel S.C E E' * Real.exp (-T_arc * E') by
        rw [← integral_const_mul]; exact setIntegral_congr_fun measurableSet_Ioi fun E' _ => by rw [exp_sub_mul]; ring]
      exact (mul_le_mul_of_nonneg_left (S.tail_bareKernel_integral_bounds k hT E).2 (mul_nonneg (diracRho_nonneg hC.le) (Real.exp_pos _).le)).trans_eq (by ring)
    have hdom_E := (integrableOn_diracRho_exp_tail hC hS (S.hL_cut k)).const_mul ((Real.pi / (4 * S.C)) * ∫ E' in Ioi (S.L_cut k), diracRho S.C E' * Real.exp (-T_arc * E'))
    have hmeas_E : AEStronglyMeasurable (fun E => ∫ E' in Ioi (S.L_cut k), diracRho S.C E * diracRho S.C E' * diracBareKernel S.C E E' * Real.exp (-S_arc * E - T_arc * E'))
        (volume.restrict (Ioi (S.L_cut k))) :=
      (((continuous_diracRho.comp continuous_fst).mul (continuous_diracRho.comp continuous_snd)).mul (continuous_diracBareKernel hC) |>.mul
        (by fun_prop : Continuous fun w : ℝ × ℝ => Real.exp (-S_arc * w.1 - T_arc * w.2))).aestronglyMeasurable.integral_prod_right'
    have hle_I := setIntegral_mono_on (hdom_E.mono' hmeas_E ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun E hE => by
      rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Ioi fun E' _ =>
        mul_nonneg (mul_nonneg (mul_nonneg (diracRho_nonneg hC.le) (diracRho_nonneg hC.le)) (diracBareKernel_pos hC _ _).le) (Real.exp_pos _).le)]; exact hpt E hE)))
      hdom_E measurableSet_Ioi hpt
    rw [integral_const_mul] at hle_I
    exact hle_I.trans_eq (by
      rw [show (∫ E in Ioi (S.L_cut k), diracRho S.C E * Real.exp (-S_arc * E)) = ∫ E in Ioi (S.L_cut k), diracRho S.C E * Real.exp (-(S_arc * E)) from
            setIntegral_congr_fun measurableSet_Ioi fun _ _ => by ring_nf,
        show (∫ E in Ioi (S.L_cut k), diracRho S.C E * Real.exp (-T_arc * E)) = ∫ E in Ioi (S.L_cut k), diracRho S.C E * Real.exp (-(T_arc * E)) from
            setIntegral_congr_fun measurableSet_Ioi fun _ _ => by ring_nf]; ring)
  simpa using (hww.add hcross).add htt

end BaseTwoPointLimit

section MarkedCovarianceLimit

/-- Energy-parameterized deformed partner `P_{k, q}(E)`, its derivative `P'_{k, q}(E)`, and marked derivatives. -/
def partnerOfE (S : PhysicalSourceSequence) (k : ℕ) (q E : ℝ) : ℝ :=
  S.m k * (∫ y in (-(S.a_raw k))..(S.a_raw k), diracBareKernel S.C E (S.e_canon k y) * Real.exp (-q * S.E_q k y) * S.r k y) +
    ∫ E' in Ioi (S.L_cut k), diracRho S.C E' * diracBareKernel S.C E E' * Real.exp (-q * E')

def partnerDerivOfE (S : PhysicalSourceSequence) (k : ℕ) (q E : ℝ) : ℝ :=
  S.m k * (∫ y in (-(S.a_raw k))..(S.a_raw k), diracBareKernelDerivE S.C E (S.e_canon k y) * Real.exp (-q * S.E_q k y) * S.r k y) +
    ∫ E' in Ioi (S.L_cut k), diracRho S.C E' * diracBareKernelDerivE S.C E E' * Real.exp (-q * E')

def deformedPartner (S : PhysicalSourceSequence) (k : ℕ) (q x : ℝ) : ℝ := partnerOfE S k q (S.e_canon k x)

def canonPartnerDerivS (C q s : ℝ) : ℝ :=
  ∫ r in Ioi (0 : ℝ), diracRhoS r * diracBareKernelSDerivS C s r * Real.exp (-q * diracEnergyS C r)

def canonMarkedDeriv (C p q s : ℝ) : ℝ :=
  canonHeatDeriv C p s * diracPartnerQ C q s + Real.exp (-p * diracEnergyS C s) * canonPartnerDerivS C q s

def deformedMarkedDeriv (S : PhysicalSourceSequence) (k : ℕ) (p q s : ℝ) : ℝ :=
  if s ∈ Ioo (0 : ℝ) (Real.pi / mesh k) then
    S.commonCutoff k (S.a_raw k * Real.cos (mesh k * s)) *
      deriv (fun u => Real.exp (-p * S.E_q k u) * deformedPartner S k q u) (S.a_raw k * Real.cos (mesh k * s)) *
      (-(S.a_raw k * mesh k * Real.sin (mesh k * s)))
  else 0

private lemma partnerDeriv_meas_bd (S : PhysicalSourceSequence) (k : ℕ) {q E : ℝ} (hE : 0 < E) :
    IntegrableOn (fun y => Real.exp (-q * S.E_q k y) * S.r k y) (Ioc (-(S.a_raw k)) (S.a_raw k)) volume ∧
    AEStronglyMeasurable (fun y => diracBareKernelDerivE S.C E (S.e_canon k y) * Real.exp (-q * S.E_q k y) * S.r k y) (volume.restrict (Ioc (-(S.a_raw k)) (S.a_raw k))) ∧
    AEStronglyMeasurable (fun E' => diracRho S.C E' * diracBareKernelDerivE S.C E E' * Real.exp (-q * E')) (volume.restrict (Ioi (S.L_cut k))) :=
  ⟨((cont_exp_Eq S k q).mul (S.hr_cont k)).integrableOn_Icc.mono_set Ioc_subset_Icc_self,
   (((((continuousOn_diracBareKernelDerivE S.hC).comp (continuousOn_const.prodMk (S.he_cont k)) fun _ _ => ⟨hE, trivial⟩).mul (cont_exp_Eq S k q)).mul (S.hr_cont k)).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc,
   ((continuous_diracRho.continuousOn.mul ((continuousOn_diracBareKernelDerivE S.hC).comp (continuousOn_const.prodMk continuousOn_id) fun _ _ => ⟨hE, trivial⟩)).mul (by fun_prop : Continuous fun E' => Real.exp (-q * E')).continuousOn).aestronglyMeasurable measurableSet_Ioi⟩

lemma hasDerivAt_partnerOfE (S : PhysicalSourceSequence) (k : ℕ) {q E₀ : ℝ} (hq : 0 < q) (hE₀ : 0 < E₀) :
    HasDerivAt (partnerOfE S k q) (partnerDerivOfE S k q E₀) E₀ := by
  have hC := S.hC; have hle : -(S.a_raw k) ≤ S.a_raw k := by linarith [S.ha_raw k]
  have hmb := partnerDeriv_meas_bd S k (q := q) hE₀
  have hker_m : ∀ E : ℝ, AEStronglyMeasurable (fun y => diracBareKernel S.C E (S.e_canon k y) * Real.exp (-q * S.E_q k y) * S.r k y) (volume.restrict (Ioc (-(S.a_raw k)) (S.a_raw k))) := fun E =>
    (((((continuous_diracBareKernel hC).comp_continuousOn (continuousOn_const.prodMk (S.he_cont k))).mul (cont_exp_Eq S k q)).mul (S.hr_cont k)).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hd_win : HasDerivAt (fun E => ∫ y in (-(S.a_raw k))..(S.a_raw k), diracBareKernel S.C E (S.e_canon k y) * Real.exp (-q * S.E_q k y) * S.r k y) (∫ y in (-(S.a_raw k))..(S.a_raw k), diracBareKernelDerivE S.C E₀ (S.e_canon k y) * Real.exp (-q * S.E_q k y) * S.r k y) E₀ := by
    simp_rw [intervalIntegral.integral_of_le hle]
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioc (-(S.a_raw k)) (S.a_raw k)))
      (F := fun E y => diracBareKernel S.C E (S.e_canon k y) * Real.exp (-q * S.E_q k y) * S.r k y) (F' := fun E y => diracBareKernelDerivE S.C E (S.e_canon k y) * Real.exp (-q * S.E_q k y) * S.r k y)
      (bound := fun y => (2 * Real.pi ^ 3) * (Real.exp (-q * S.E_q k y) * S.r k y)) (Ioi_mem_nhds hE₀) (Eventually.of_forall hker_m)
      ((hmb.1.const_mul (Real.pi / (4 * S.C))).mono' (hker_m E₀) ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun y hy => by
        rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (diracBareKernel_pos hC _ _).le (Real.exp_pos _).le) (S.hr_nonneg k y (Ioc_subset_Icc_self hy)))]
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (diracBareKernel_le hC E₀ (S.e_canon k y)) (mul_nonneg (Real.exp_pos (-q * S.E_q k y)).le (S.hr_nonneg k y (Ioc_subset_Icc_self hy))))))
      hmb.2.1 ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun y hy E hE => norm_win_deriv_le S k hE hy))
      (hmb.1.const_mul (2 * Real.pi ^ 3)) (Eventually.of_forall fun y E hE => ((hasDerivAt_diracBareKernel_left hC hE).mul_const _).mul_const _)).2
  have hd_tail : HasDerivAt (fun E => ∫ E' in Ioi (S.L_cut k), diracRho S.C E' * diracBareKernel S.C E E' * Real.exp (-q * E')) (∫ E' in Ioi (S.L_cut k), diracRho S.C E' * diracBareKernelDerivE S.C E₀ E' * Real.exp (-q * E')) E₀ :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi (S.L_cut k)))
      (F := fun E E' => diracRho S.C E' * diracBareKernel S.C E E' * Real.exp (-q * E')) (F' := fun E E' => diracRho S.C E' * diracBareKernelDerivE S.C E E' * Real.exp (-q * E'))
      (bound := fun E' => (2 * Real.pi ^ 3) * (diracRho S.C E' * Real.exp (-q * E'))) (Ioi_mem_nhds hE₀)
      (Eventually.of_forall fun E => ((continuous_diracRho.mul ((continuous_diracBareKernel hC).comp (continuous_const.prodMk continuous_id))).mul (by fun_prop)).aestronglyMeasurable)
      (((integrableOn_diracRho_exp_tail hC hq (S.hL_cut k)).const_mul (Real.pi / (4 * S.C))).mono' ((continuous_diracRho.mul ((continuous_diracBareKernel hC).comp (continuous_const.prodMk continuous_id))).mul (by fun_prop)).aestronglyMeasurable
        ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun E' _ => by
          rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (diracRho_nonneg hC.le) (diracBareKernel_pos hC _ _).le) (Real.exp_pos _).le)]
          exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (diracBareKernel_le hC E₀ E') (diracRho_nonneg (E := E') hC.le)) (Real.exp_pos (-q * E')).le).trans_eq (by ring))))
      hmb.2.2 ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun E' _ E hE => norm_tail_deriv_le S hE))
      ((integrableOn_diracRho_exp_tail hC hq (S.hL_cut k)).const_mul (2 * Real.pi ^ 3)) (Eventually.of_forall fun E' E hE => (((hasDerivAt_diracBareKernel_left hC hE).const_mul _).mul_const _))).2
  exact (hd_win.const_mul (S.m k)).add hd_tail

private lemma continuousOn_partnerDerivOfE (S : PhysicalSourceSequence) (k : ℕ) {q : ℝ} (hq : 0 < q) : ContinuousOn (partnerDerivOfE S k q) (Ioi 0) := by
  have hC := S.hC; have hle : -(S.a_raw k) ≤ S.a_raw k := by linarith [S.ha_raw k]
  have hc_win : ContinuousOn (fun E => ∫ y in (-(S.a_raw k))..(S.a_raw k), diracBareKernelDerivE S.C E (S.e_canon k y) * Real.exp (-q * S.E_q k y) * S.r k y) (Ioi 0) := by
    simp_rw [intervalIntegral.integral_of_le hle]
    exact continuousOn_of_dominated (μ := volume.restrict (Ioc (-(S.a_raw k)) (S.a_raw k))) (bound := fun y => (2 * Real.pi ^ 3) * (Real.exp (-q * S.E_q k y) * S.r k y))
      (fun E hE => (partnerDeriv_meas_bd S k (q := q) hE).2.1) (fun E hE => (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun y hy => norm_win_deriv_le S k hE hy))
      ((partnerDeriv_meas_bd S k (q := q) one_pos).1.const_mul (2 * Real.pi ^ 3)) (Eventually.of_forall fun y => (((continuousOn_diracBareKernelDerivE hC).comp (continuousOn_id.prodMk continuousOn_const) fun _ h => ⟨h, trivial⟩).mul continuousOn_const).mul continuousOn_const)
  have hc_tail : ContinuousOn (fun E => ∫ E' in Ioi (S.L_cut k), diracRho S.C E' * diracBareKernelDerivE S.C E E' * Real.exp (-q * E')) (Ioi 0) :=
    continuousOn_of_dominated (μ := volume.restrict (Ioi (S.L_cut k))) (bound := fun E' => (2 * Real.pi ^ 3) * (diracRho S.C E' * Real.exp (-q * E')))
      (fun E hE => (partnerDeriv_meas_bd S k (q := q) hE).2.2) (fun E hE => (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun E' _ => norm_tail_deriv_le S hE))
      ((integrableOn_diracRho_exp_tail hC hq (S.hL_cut k)).const_mul (2 * Real.pi ^ 3)) (Eventually.of_forall fun E' => (continuousOn_const.mul ((continuousOn_diracBareKernelDerivE hC).comp (continuousOn_id.prodMk continuousOn_const) fun _ h => ⟨h, trivial⟩)).mul continuousOn_const)
  exact (continuousOn_const.mul hc_win).add hc_tail

private lemma exp_partner_deriv_on_Icc (S : PhysicalSourceSequence) (k : ℕ) {p q a b : ℝ} (hq : 0 < q) (hsub : Icc a b ⊆ Ioo (-(S.a_raw k)) (S.a_raw k)) :
    (∀ x ∈ Icc a b, HasDerivAt (fun u => Real.exp (-p * S.E_q k u) * deformedPartner S k q u) (deriv (fun u => Real.exp (-p * S.E_q k u) * deformedPartner S k q u) x) x) ∧
    ContinuousOn (deriv (fun u => Real.exp (-p * S.E_q k u) * deformedPartner S k q u)) (Icc a b) := by
  have hd : ∀ x ∈ Icc a b, HasDerivAt (fun u => Real.exp (-p * S.E_q k u) * deformedPartner S k q u)
      (Real.exp (-p * S.E_q k x) * (-p * deriv (S.E_q k) x) * deformedPartner S k q x + Real.exp (-p * S.E_q k x) * (partnerDerivOfE S k q (S.e_canon k x) * deriv (S.e_canon k) x)) x := fun x hx =>
    (((((S.hEq_C1 k).differentiableOn (by norm_num) x (hsub hx)).differentiableAt (isOpen_Ioo.mem_nhds (hsub hx)) |>.hasDerivAt).const_mul (-p)).exp).mul
      ((hasDerivAt_partnerOfE S k hq (S.he_pos_open k x (hsub hx))).comp x (((S.he_C1 k).differentiableOn (by norm_num) x (hsub hx)).differentiableAt (isOpen_Ioo.mem_nhds (hsub hx)) |>.hasDerivAt))
  have hP_c : ContinuousOn (deformedPartner S k q) (Icc a b) := fun x hx => ((hasDerivAt_partnerOfE S k hq (S.he_pos_open k x (hsub hx))).comp x (((S.he_C1 k).differentiableOn (by norm_num) x (hsub hx)).differentiableAt (isOpen_Ioo.mem_nhds (hsub hx)) |>.hasDerivAt)).continuousAt.continuousWithinAt
  have hE_c : ContinuousOn (fun x => Real.exp (-p * S.E_q k x)) (Icc a b) := (cont_exp_Eq S k p).mono fun x hx => ⟨(hsub hx).1.le, (hsub hx).2.le⟩
  exact ⟨fun x hx => (hd x hx).differentiableAt.hasDerivAt, (((hE_c.mul (continuousOn_const.mul (((S.hEq_C1 k).continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl).mono hsub))).mul hP_c).add
    (hE_c.mul (((continuousOn_partnerDerivOfE S k hq).comp ((S.he_cont k).mono fun x hx => ⟨(hsub hx).1.le, (hsub hx).2.le⟩) fun x hx => S.he_pos_open k x (hsub hx)).mul (((S.he_C1 k).continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl).mono hsub)))).congr fun x hx => (hd x hx).deriv⟩

lemma partnerOfE_and_deriv_bounds (S : PhysicalSourceSequence) (k : ℕ) {q E : ℝ} (hq : 0 < q) (hE : 0 < E) :
    0 ≤ partnerOfE S k q E ∧
    partnerOfE S k q E ≤ (Real.pi / (4 * S.C)) * ((∫ s in Ioi (0 : ℝ), S.A₀ * (1 + s) * Real.exp (-(q * S.c_star) * s ^ 2 + 2 * Real.pi * s)) + ∫ E' in Ioi (0 : ℝ), diracRho S.C E' * Real.exp (-q * E')) ∧
    |partnerDerivOfE S k q E| ≤ (2 * Real.pi ^ 3) * ((∫ s in Ioi (0 : ℝ), S.A₀ * (1 + s) * Real.exp (-(q * S.c_star) * s ^ 2 + 2 * Real.pi * s)) + ∫ E' in Ioi (0 : ℝ), diracRho S.C E' * Real.exp (-q * E')) := by
  have hC := S.hC; have hle : -(S.a_raw k) ≤ S.a_raw k := by linarith [S.ha_raw k]
  have hmb := partnerDeriv_meas_bd S k (q := q) hE; have hwin_le := S.win_exp_le k hq
  have htail_le : ∫ E' in Ioi (S.L_cut k), diracRho S.C E' * Real.exp (-q * E') ≤ ∫ E' in Ioi (0 : ℝ), diracRho S.C E' * Real.exp (-q * E') :=
    setIntegral_mono_set (integrableOn_diracRho_exp_Ioi hC hq) (Eventually.of_forall fun _ => mul_nonneg (diracRho_nonneg hC.le) (Real.exp_pos _).le) (Eventually.of_forall fun _ h => lt_trans (S.hL_cut k) h)
  refine ⟨add_nonneg (mul_nonneg (S.hm k).le (intervalIntegral.integral_nonneg hle fun y hy => mul_nonneg (mul_nonneg (diracBareKernel_pos hC _ _).le (Real.exp_pos _).le) (S.hr_nonneg k y hy))) (S.tail_bareKernel_integral_bounds k hq E).1, ?_, ?_⟩
  · have hw1 : ∫ y in (-(S.a_raw k))..(S.a_raw k), diracBareKernel S.C E (S.e_canon k y) * Real.exp (-q * S.E_q k y) * S.r k y ≤ (Real.pi / (4 * S.C)) * ∫ y in (-(S.a_raw k))..(S.a_raw k), Real.exp (-q * S.E_q k y) * S.r k y := by
      rw [← intervalIntegral.integral_const_mul]; exact intervalIntegral.integral_mono_on hle
        ((((continuous_diracBareKernel hC).comp_continuousOn (continuousOn_const.prodMk (S.he_cont k))).mul (cont_exp_Eq S k q)).mul (S.hr_cont k) |>.intervalIntegrable_of_Icc hle)
        ((continuousOn_const.mul ((cont_exp_Eq S k q).mul (S.hr_cont k))).intervalIntegrable_of_Icc hle)
        fun y hy => by simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (diracBareKernel_le hC E (S.e_canon k y)) (mul_nonneg (Real.exp_pos (-q * S.E_q k y)).le (S.hr_nonneg k y hy))
    unfold partnerOfE; linarith [mul_le_mul_of_nonneg_left hw1 (S.hm k).le, (S.tail_bareKernel_integral_bounds k hq E).2, mul_le_mul_of_nonneg_left (add_le_add hwin_le htail_le) (show 0 ≤ Real.pi / (4 * S.C) by positivity)]
  · unfold partnerDerivOfE
    have h1 : |∫ y in (-(S.a_raw k))..(S.a_raw k), diracBareKernelDerivE S.C E (S.e_canon k y) * Real.exp (-q * S.E_q k y) * S.r k y| ≤ (2 * Real.pi ^ 3) * ∫ y in (-(S.a_raw k))..(S.a_raw k), Real.exp (-q * S.E_q k y) * S.r k y := by
      rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle, ← integral_const_mul, ← Real.norm_eq_abs]
      exact (norm_integral_le_integral_norm _).trans (setIntegral_mono_on ((hmb.1.const_mul (2 * Real.pi ^ 3)).mono' hmb.2.1 ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun y hy => norm_win_deriv_le S k hE hy))).norm (hmb.1.const_mul _) measurableSet_Ioc fun y hy => norm_win_deriv_le S k hE hy)
    have h2 : |∫ E' in Ioi (S.L_cut k), diracRho S.C E' * diracBareKernelDerivE S.C E E' * Real.exp (-q * E')| ≤ (2 * Real.pi ^ 3) * ∫ E' in Ioi (S.L_cut k), diracRho S.C E' * Real.exp (-q * E') := by
      rw [← integral_const_mul, ← Real.norm_eq_abs]
      exact (norm_integral_le_integral_norm _).trans (setIntegral_mono_on (((integrableOn_diracRho_exp_tail hC hq (S.hL_cut k)).const_mul (2 * Real.pi ^ 3)).mono' hmb.2.2 ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun _ _ => norm_tail_deriv_le S hE))).norm ((integrableOn_diracRho_exp_tail hC hq (S.hL_cut k)).const_mul _) measurableSet_Ioi fun _ _ => norm_tail_deriv_le S hE)
    have h1' : |S.m k * ∫ y in (-(S.a_raw k))..(S.a_raw k), diracBareKernelDerivE S.C E (S.e_canon k y) * Real.exp (-q * S.E_q k y) * S.r k y| ≤ S.m k * ((2 * Real.pi ^ 3) * ∫ y in (-(S.a_raw k))..(S.a_raw k), Real.exp (-q * S.E_q k y) * S.r k y) := by rw [abs_mul, abs_of_pos (S.hm k)]; exact mul_le_mul_of_nonneg_left h1 (S.hm k).le
    linarith [(abs_add_le _ _).trans (add_le_add h1' h2), mul_le_mul_of_nonneg_left (add_le_add hwin_le htail_le) (by positivity : 0 ≤ 2 * Real.pi ^ 3)]

private lemma partnerOfE_tendsto_diracPartnerQ (S : PhysicalSourceSequence) {q s : ℝ} (hq : 0 < q) (hs : 0 < s) :
    Tendsto (fun k => partnerOfE S k q (S.R_pull k s)) atTop (𝓝 (diracPartnerQ S.C q s)) := by
  have hC := S.hC; let Bq : ℝ → ℝ := fun r => (Real.pi / (4 * S.C)) * (S.A₀ * (1 + r) * Real.exp (-(q * S.c_star) * r ^ 2 + 2 * Real.pi * r))
  have hwin : Tendsto (fun k => S.m k * ∫ y in (-(S.a_raw k))..(S.a_raw k), diracBareKernel S.C (S.R_pull k s) (S.e_canon k y) * Real.exp (-q * S.E_q k y) * S.r k y) atTop (𝓝 (diracPartnerQ S.C q s)) := by
    have hrew : ∀ k : ℕ, S.m k * ∫ y in (-(S.a_raw k))..(S.a_raw k), diracBareKernel S.C (S.R_pull k s) (S.e_canon k y) * Real.exp (-q * S.E_q k y) * S.r k y =
        ∫ r in Ioi (0 : ℝ), Set.indicator (Ioo 0 (Real.pi / mesh k)) (fun r => diracBareKernel S.C (S.R_pull k s) (S.R_pull k r) * (Real.exp (-q * S.E_pull k r) * S.ρ_pull k r)) r := fun k => by
      rw [S.integral_window_eq_Ioi_indicator k (F := fun y => diracBareKernel S.C (S.R_pull k s) (S.e_canon k y) * Real.exp (-q * S.E_q k y)) ((((continuous_diracBareKernel hC).comp_continuousOn (continuousOn_const.prodMk (S.he_cont k))).mul (cont_exp_Eq S k q)).mul (S.hr_cont k))]
      exact setIntegral_congr_fun measurableSet_Ioi fun r _ => by by_cases h : r ∈ Ioo 0 (Real.pi / mesh k) <;> simp [h, mul_assoc]; rfl
    simp_rw [hrew]; unfold diracPartnerQ
    refine MeasureTheory.tendsto_integral_of_dominated_convergence Bq (fun k => ((aestronglyMeasurable_indicator_iff measurableSet_Ioo).mpr ((((continuous_diracBareKernel hC).comp_continuousOn (continuousOn_const.prodMk (cont_pull_R S k))).mul ((cont_pull_exp S k q).mul (S.continuousOn_pull_rho k))).aestronglyMeasurable measurableSet_Ioo)).mono_measure Measure.restrict_le_self)
      ((S.integrableOn_rhoPull_majorant hq).const_mul (Real.pi / (4 * S.C)))
      (fun k => (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun r (hr : 0 < r) => by
        dsimp only [Bq]; by_cases hio : r ∈ Ioo (0 : ℝ) (Real.pi / mesh k)
        · rw [Set.indicator_of_mem hio, Real.norm_of_nonneg (mul_nonneg (diracBareKernel_pos hC _ _).le (mul_nonneg (Real.exp_pos _).le (S.rhoPull_nonneg k hio)))]
          exact mul_le_mul (diracBareKernel_le hC _ _) (S.pull_exp_rho_le k hq hio) (mul_nonneg (Real.exp_pos _).le (S.rhoPull_nonneg k hio)) (by positivity)
        · rw [Set.indicator_of_notMem hio, norm_zero]; have := S.hA₀; positivity)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
    have hk_lim : Tendsto ((fun p : ℝ × ℝ => diracBareKernel S.C p.1 p.2) ∘ fun k => (S.R_pull k s, S.R_pull k r)) atTop (𝓝 (diracBareKernelS S.C s r)) := by
      rw [← diracBareKernel_pull_eq_S hC hs.le hr.le]
      exact ((continuous_diracBareKernel hC).tendsto (diracEnergyS S.C s, diracEnergyS S.C r)).comp ((S.hR_lim s hs).prodMk_nhds (S.hR_lim r hr))
    exact ((hk_lim.mul (((Real.continuous_exp.tendsto _).comp ((S.hE_lim r hr).const_mul (-q))).mul (S.hρ_lim r hr))).congr' ((ev_mem_Ioo hr).mono fun k hk => (Set.indicator_of_mem hk _).symm)).trans (le_of_eq (by congr 1; ring))
  have htail : Tendsto (fun k => ∫ E' in Ioi (S.L_cut k), diracRho S.C E' * diracBareKernel S.C (S.R_pull k s) E' * Real.exp (-q * E')) atTop (𝓝 0) :=
    squeeze_zero (fun k => (S.tail_bareKernel_integral_bounds k hq _).1) (fun k => (S.tail_bareKernel_integral_bounds k hq _).2) (by simpa using (diracTail_tendsto_zero hC hq S.hL_top).const_mul (Real.pi / (4 * S.C)))
  simpa [partnerOfE] using hwin.add htail

private lemma partnerDerivOfE_mul_R'_tendsto (S : PhysicalSourceSequence) {q s : ℝ} (hq : 0 < q) (hs : 0 < s) :
    Tendsto (fun k => partnerDerivOfE S k q (S.R_pull k s) * deriv (S.R_pull k) s) atTop (𝓝 (canonPartnerDerivS S.C q s)) := by
  have hC := S.hC; have hE_pos : 0 < diracEnergyS S.C s := by unfold diracEnergyS; positivity
  have hR_pos_ev : ∀ᶠ k : ℕ in atTop, 0 < S.R_pull k s := (S.hR_lim s hs).eventually (Ioi_mem_nhds hE_pos)
  let Bq : ℝ → ℝ := fun r => (2 * Real.pi ^ 3) * (S.A₀ * (1 + r) * Real.exp (-(q * S.c_star) * r ^ 2 + 2 * Real.pi * r))
  have hwin : Tendsto (fun k => S.m k * ∫ y in (-(S.a_raw k))..(S.a_raw k), diracBareKernelDerivE S.C (S.R_pull k s) (S.e_canon k y) * Real.exp (-q * S.E_q k y) * S.r k y)
      atTop (𝓝 (∫ r in Ioi (0 : ℝ), diracRhoS r * diracBareKernelDerivE S.C (diracEnergyS S.C s) (diracEnergyS S.C r) * Real.exp (-q * diracEnergyS S.C r))) := by
    have hrew : ∀ᶠ k : ℕ in atTop, S.m k * ∫ y in (-(S.a_raw k))..(S.a_raw k), diracBareKernelDerivE S.C (S.R_pull k s) (S.e_canon k y) * Real.exp (-q * S.E_q k y) * S.r k y =
        ∫ r in Ioi (0 : ℝ), Set.indicator (Ioo 0 (Real.pi / mesh k)) (fun r => diracBareKernelDerivE S.C (S.R_pull k s) (S.R_pull k r) * (Real.exp (-q * S.E_pull k r) * S.ρ_pull k r)) r :=
      hR_pos_ev.mono fun k hk => by
        rw [S.integral_window_eq_Ioi_indicator k (F := fun y => diracBareKernelDerivE S.C (S.R_pull k s) (S.e_canon k y) * Real.exp (-q * S.E_q k y))
          (((((continuousOn_diracBareKernelDerivE hC).comp (continuousOn_const.prodMk (S.he_cont k)) fun _ _ => ⟨hk, trivial⟩).mul (cont_exp_Eq S k q))).mul (S.hr_cont k))]
        exact setIntegral_congr_fun measurableSet_Ioi fun r _ => by by_cases h : r ∈ Ioo 0 (Real.pi / mesh k) <;> simp [h, mul_assoc]; rfl
    refine Tendsto.congr' (hrew.mono fun _ h => h.symm) (MeasureTheory.tendsto_integral_filter_of_dominated_convergence Bq
      (Eventually.of_forall fun k => by
        have hc_d : ContinuousOn (fun r => diracBareKernelDerivE S.C (S.R_pull k s) (S.R_pull k r)) (Ioo 0 (Real.pi / mesh k)) := by
          unfold diracBareKernelDerivE; exact continuousOn_const.div (((continuousOn_const.add ((continuous_diracX S.C).comp_continuousOn (cont_pull_R S k))).pow 2)) fun r _ => (sq_pos_of_pos (add_pos (diracX_pos S.C _) (diracX_pos S.C _))).ne'
        exact ((aestronglyMeasurable_indicator_iff measurableSet_Ioo).mpr ((hc_d.mul ((cont_pull_exp S k q).mul (S.continuousOn_pull_rho k))).aestronglyMeasurable measurableSet_Ioo)).mono_measure Measure.restrict_le_self)
      (hR_pos_ev.mono fun k hk => (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun r (hr : 0 < r) => by
        dsimp only [Bq]; by_cases hio : r ∈ Ioo (0 : ℝ) (Real.pi / mesh k)
        · rw [Set.indicator_of_mem hio, Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (S.rhoPull_nonneg k hio))]
          exact mul_le_mul (abs_diracBareKernelDerivE_le hC hk) (S.pull_exp_rho_le k hq hio) (mul_nonneg (Real.exp_pos _).le (S.rhoPull_nonneg k hio)) (by positivity)
        · rw [Set.indicator_of_notMem hio, norm_zero]; have := S.hA₀; positivity))
      ((S.integrableOn_rhoPull_majorant hq).const_mul (2 * Real.pi ^ 3)) ?_)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
    have hd_lim : Tendsto ((fun p : ℝ × ℝ => diracBareKernelDerivE S.C p.1 p.2) ∘ fun k => (S.R_pull k s, S.R_pull k r)) atTop (𝓝 (diracBareKernelDerivE S.C (diracEnergyS S.C s) (diracEnergyS S.C r))) :=
      ((continuousOn_diracBareKernelDerivE hC).continuousAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds (show (diracEnergyS S.C s, diracEnergyS S.C r) ∈ Ioi (0 : ℝ) ×ˢ univ from ⟨hE_pos, trivial⟩))).tendsto.comp ((S.hR_lim s hs).prodMk_nhds (S.hR_lim r hr))
    exact ((hd_lim.mul (((Real.continuous_exp.tendsto _).comp ((S.hE_lim r hr).const_mul (-q))).mul (S.hρ_lim r hr))).congr' ((ev_mem_Ioo hr).mono fun k hk => (Set.indicator_of_mem hk _).symm)).trans (le_of_eq (by congr 1; ring))
  have htail : Tendsto (fun k => ∫ E' in Ioi (S.L_cut k), diracRho S.C E' * diracBareKernelDerivE S.C (S.R_pull k s) E' * Real.exp (-q * E')) atTop (𝓝 0) :=
    squeeze_zero_norm' (hR_pos_ev.mono fun k hk => (norm_integral_le_integral_norm _).trans <| (setIntegral_mono_on (((integrableOn_diracRho_exp_tail hC hq (S.hL_cut k)).const_mul (2 * Real.pi ^ 3)).mono'
      (partnerDeriv_meas_bd S k (q := q) hk).2.2 ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun _ _ => norm_tail_deriv_le S hk))).norm ((integrableOn_diracRho_exp_tail hC hq (S.hL_cut k)).const_mul _) measurableSet_Ioi fun _ _ => norm_tail_deriv_le S hk).trans_eq (integral_const_mul _ _))
      (by simpa using (diracTail_tendsto_zero hC hq S.hL_top).const_mul (2 * Real.pi ^ 3))
  have htot : Tendsto (fun k => partnerDerivOfE S k q (S.R_pull k s)) atTop (𝓝 (∫ r in Ioi (0 : ℝ), diracRhoS r * diracBareKernelDerivE S.C (diracEnergyS S.C s) (diracEnergyS S.C r) * Real.exp (-q * diracEnergyS S.C r))) := by simpa [partnerDerivOfE] using hwin.add htail
  refine (htot.mul (S.hR'_lim s hs)).trans (le_of_eq ?_); congr 1; unfold canonPartnerDerivS; rw [← integral_mul_const]
  exact setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) => by rw [← diracBareKernelDerivE_mul_jac hC hs hr.le]; ring

private lemma deformedMarkedDeriv_eq_chain (S : PhysicalSourceSequence) (k : ℕ) {p q s : ℝ}
    (hq : 0 < q) (hs : s ∈ Ioo (0 : ℝ) (Real.pi / mesh k)) :
    deformedMarkedDeriv S k p q s =
      S.commonCutoff k (S.a_raw k * Real.cos (mesh k * s)) *
        (Real.exp (-p * S.E_pull k s) * (-p * deriv (S.E_pull k) s) * partnerOfE S k q (S.R_pull k s) +
         Real.exp (-p * S.E_pull k s) * (partnerDerivOfE S k q (S.R_pull k s) * deriv (S.R_pull k) s)) := by
  set x : ℝ := S.a_raw k * Real.cos (mesh k * s); have hx_open := S.pull_mem_Ioo k hs
  have hxE := ((S.hEq_C1 k).differentiableOn (by norm_num) x hx_open).differentiableAt (isOpen_Ioo.mem_nhds hx_open) |>.hasDerivAt
  have hxR := ((S.he_C1 k).differentiableOn (by norm_num) x hx_open).differentiableAt (isOpen_Ioo.mem_nhds hx_open) |>.hasDerivAt
  have hprod_d : HasDerivAt (fun u => Real.exp (-p * S.E_q k u) * deformedPartner S k q u)
      (Real.exp (-p * S.E_q k x) * (-p * deriv (S.E_q k) x) * deformedPartner S k q x +
       Real.exp (-p * S.E_q k x) * (partnerDerivOfE S k q (S.e_canon k x) * deriv (S.e_canon k) x)) x :=
    ((hxE.const_mul (-p)).exp).mul ((hasDerivAt_partnerOfE S k hq (S.he_pos_open k x hx_open)).comp x hxR)
  have hcos_d : HasDerivAt (fun t => S.a_raw k * Real.cos (mesh k * t)) (-(S.a_raw k * mesh k * Real.sin (mesh k * s))) s := by
    convert ((Real.hasDerivAt_cos (mesh k * s)).comp s (by simpa using (hasDerivAt_id s).const_mul (mesh k))).const_mul (S.a_raw k) using 1; ring
  have hE_der : deriv (S.E_pull k) s = deriv (S.E_q k) x * (-(S.a_raw k * mesh k * Real.sin (mesh k * s))) := (hxE.comp s hcos_d).deriv
  have hR_der : deriv (S.R_pull k) s = deriv (S.e_canon k) x * (-(S.a_raw k * mesh k * Real.sin (mesh k * s))) := (hxR.comp s hcos_d).deriv
  unfold deformedMarkedDeriv; rw [if_pos hs, hprod_d.deriv]
  change S.commonCutoff k x * (Real.exp (-p * S.E_pull k s) * (-p * deriv (S.E_q k) x) * partnerOfE S k q (S.R_pull k s) +
      Real.exp (-p * S.E_pull k s) * (partnerDerivOfE S k q (S.R_pull k s) * deriv (S.e_canon k) x)) * (-(S.a_raw k * mesh k * Real.sin (mesh k * s))) = _
  rw [hE_der, hR_der]; ring

private lemma deformedMarkedDeriv_continuousOn (S : PhysicalSourceSequence) (k : ℕ) {p q : ℝ} (hq : 0 < q) : ContinuousOn (deformedMarkedDeriv S k p q) (Icc 0 (Real.pi / mesh k)) := by
  have hspec := S.commonCutoff_spec k; set a_lo := -(S.a_raw k) + S.commonWidth k; set a_hi := S.a_raw k - S.commonWidth k
  have hder_c := (exp_partner_deriv_on_Icc S k (p := p) (a := a_lo) (b := a_hi) hq (fun x hx => ⟨by linarith [hx.1, hspec.1], by linarith [hx.2, hspec.1]⟩)).2
  set H_x : ℝ → ℝ := fun x => S.commonCutoff k x * (if x ∈ Icc a_lo a_hi then deriv (fun u => Real.exp (-p * S.E_q k u) * deformedPartner S k q u) x else 0)
  have hH_c : ContinuousOn H_x (Icc (-(S.a_raw k)) (S.a_raw k)) := by
    have h1 : ContinuousOn H_x (Icc a_lo a_hi) := (hspec.2.2.1.continuous.continuousOn.mul hder_c).congr fun x hx => by dsimp only [H_x]; rw [if_pos hx]; rfl
    have h2 : ContinuousOn H_x (Icc (-(S.a_raw k)) a_lo) := continuousOn_const.congr fun x hx => by dsimp only [H_x]; rw [hspec.2.2.2.2.1 x (Or.inl hx.2), zero_mul]
    have h3 : ContinuousOn H_x (Icc a_hi (S.a_raw k)) := continuousOn_const.congr fun x hx => by dsimp only [H_x]; rw [hspec.2.2.2.2.1 x (Or.inr hx.1), zero_mul]
    have h12 : ContinuousOn H_x (Icc (-(S.a_raw k)) a_hi) := by rw [(Set.Icc_union_Icc_eq_Icc (by linarith [hspec.1] : -(S.a_raw k) ≤ a_lo) (by linarith [hspec.1, hspec.2.1] : a_lo ≤ a_hi)).symm]; exact h2.union_of_isClosed h1 isClosed_Icc isClosed_Icc
    rw [(Set.Icc_union_Icc_eq_Icc (by linarith [hspec.1, hspec.2.1] : -(S.a_raw k) ≤ a_hi) (by linarith [hspec.1] : a_hi ≤ S.a_raw k)).symm]; exact h12.union_of_isClosed h3 isClosed_Icc isClosed_Icc
  refine ((hH_c.comp (by fun_prop : Continuous fun s => S.a_raw k * Real.cos (mesh k * s)).continuousOn fun s _ => S.pull_cos_mem_Icc k s).mul (by fun_prop : Continuous fun s => -(S.a_raw k * mesh k * Real.sin (mesh k * s))).continuousOn).congr fun s hs => ?_
  unfold deformedMarkedDeriv; dsimp only [Pi.mul_apply, Function.comp_apply, H_x]
  by_cases hio : s ∈ Ioo (0 : ℝ) (Real.pi / mesh k)
  · rw [if_pos hio]; by_cases hb : S.a_raw k * Real.cos (mesh k * s) ∈ Icc a_lo a_hi
    · rw [if_pos hb]
    · rw [if_neg hb]; rw [Set.mem_Icc, not_and_or] at hb; rw [hspec.2.2.2.2.1 _ (hb.elim (fun h => Or.inl (le_of_not_ge h)) (fun h => Or.inr (le_of_not_ge h)))]; ring
  · rw [if_neg hio]; rw [Set.mem_Ioo, not_and_or] at hio
    have hsin0 : Real.sin (mesh k * s) = 0 := hio.elim (fun h => by rw [le_antisymm (le_of_not_gt h) hs.1, mul_zero, Real.sin_zero]) (fun h => by rw [le_antisymm hs.2 (le_of_not_gt h), mul_div_cancel₀ _ (mesh_pos k).ne', Real.sin_pi])
    simp [hsin0]

private lemma canonMarkedDeriv_props {C p q : ℝ} (hC : 0 < C) (hp : 0 < p) (hq : 0 < q) :
    Continuous (canonMarkedDeriv C p q) ∧ IntegrableOn (canonMarkedDeriv C p q) (Ioi 0) volume ∧
    IntegrableOn (fun s => (canonMarkedDeriv C p q s) ^ 2) (Ioi 0) volume ∧
    ∀ b : ℝ, sineTransform (canonMarkedDeriv C p q) b = -Real.sqrt (2 / Real.pi) * b * ∫ s in Ioi (0 : ℝ), Real.cos (b * s) * (Real.exp (-p * diracEnergyS C s) * diracPartnerQ C q s) := by
  have hQ_bd := diracPartnerQ_bounds hC hq
  have hc_sd : Continuous (fun w : ℝ × ℝ => diracBareKernelSDerivS C w.1 w.2) := by
    unfold diracBareKernelSDerivS; exact (continuous_const.mul (Real.continuous_sinh.comp (continuous_const.mul continuous_fst))).neg.div (continuous_const.mul (((Real.continuous_cosh.comp (continuous_const.mul continuous_fst)).add (Real.continuous_cosh.comp (continuous_const.mul continuous_snd))).pow 2)) fun w => (mul_pos hC (sq_pos_of_pos (add_pos (Real.cosh_pos _) (Real.cosh_pos _)))).ne'
  have hQ_d : ∀ s : ℝ, HasDerivAt (diracPartnerQ C q) (canonPartnerDerivS C q s) s := fun s =>
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi 0))
      (F := fun t r => diracRhoS r * diracBareKernelS C t r * Real.exp (-q * diracEnergyS C r)) (F' := fun t r => diracRhoS r * diracBareKernelSDerivS C t r * Real.exp (-q * diracEnergyS C r))
      (bound := fun r => (Real.pi ^ 2 / C) * (diracRhoS r * Real.exp (-q * diracEnergyS C r))) (s := univ) univ_mem
      (Eventually.of_forall fun t => ((continuous_diracRhoS.mul ((continuous_diracBareKernelS hC).comp (continuous_const.prodMk continuous_id))).mul (by unfold diracEnergyS; fun_prop)).aestronglyMeasurable)
      (((integrableOn_diracRhoS_exp hC hq).const_mul (Real.pi / (4 * C))).mono' ((continuous_diracRhoS.mul ((continuous_diracBareKernelS hC).comp (continuous_const.prodMk continuous_id))).mul (by unfold diracEnergyS; fun_prop)).aestronglyMeasurable
        ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun r hr => by
          rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (diracRhoS_nonneg hr.le) (diracBareKernelS_pos hC _ _).le) (Real.exp_pos _).le)]
          exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (diracBareKernelS_le hC s r) (diracRhoS_nonneg hr.le)) (Real.exp_pos (-q * diracEnergyS C r)).le).trans_eq (by ring))))
      ((continuous_diracRhoS.mul (hc_sd.comp (continuous_const.prodMk continuous_id))).mul (by unfold diracEnergyS; fun_prop)).aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun r hr t _ => norm_canon_sd_le hC hr))
      ((integrableOn_diracRhoS_exp hC hq).const_mul (Real.pi ^ 2 / C)) (Eventually.of_forall fun r t _ => ((hasDerivAt_diracBareKernelS_left hC t r).const_mul _).mul_const _)).2
  have hQ'_c : Continuous (canonPartnerDerivS C q) :=
    continuous_of_dominated (μ := volume.restrict (Ioi 0)) (fun s => ((continuous_diracRhoS.mul (hc_sd.comp (continuous_const.prodMk continuous_id))).mul (by unfold diracEnergyS; fun_prop)).aestronglyMeasurable)
      (fun s => (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun r hr => norm_canon_sd_le hC hr)) ((integrableOn_diracRhoS_exp hC hq).const_mul (Real.pi ^ 2 / C))
      (Eventually.of_forall fun r => (continuous_const.mul (hc_sd.comp (continuous_id.prodMk continuous_const))).mul continuous_const)
  have hQ'_bd : ∀ s : ℝ, |canonPartnerDerivS C q s| ≤ (Real.pi ^ 2 / C) * canonZ C q := fun s => by
    unfold canonPartnerDerivS canonZ; rw [← integral_const_mul, ← Real.norm_eq_abs]
    exact (norm_integral_le_integral_norm _).trans (setIntegral_mono_on (((integrableOn_diracRhoS_exp hC hq).const_mul (Real.pi ^ 2 / C)).mono'
      ((continuous_diracRhoS.mul (hc_sd.comp (continuous_const.prodMk continuous_id))).mul (by unfold diracEnergyS; fun_prop)).aestronglyMeasurable ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun r hr => norm_canon_sd_le hC hr))).norm
      ((integrableOn_diracRhoS_exp hC hq).const_mul _) measurableSet_Ioi fun r hr => norm_canon_sd_le hC hr)
  have hc_m : Continuous (canonMarkedDeriv C p q) := ((by unfold canonHeatDeriv diracEnergyS; fun_prop : Continuous (canonHeatDeriv C p)).mul (continuous_iff_continuousAt.mpr fun s => (hQ_d s).continuousAt)).add ((by unfold diracEnergyS; fun_prop : Continuous fun s => Real.exp (-p * diracEnergyS C s)).mul hQ'_c)
  have hL1 : IntegrableOn (canonMarkedDeriv C p q) (Ioi 0) volume :=
    (((integrableOn_canonHeatDeriv hC hp).abs.const_mul ((Real.pi / (4 * C)) * canonZ C q)).mono' ((by unfold canonHeatDeriv diracEnergyS; fun_prop : Continuous _).mul (continuous_iff_continuousAt.mpr fun s => (hQ_d s).continuousAt)).aestronglyMeasurable
      (Eventually.of_forall fun s => by dsimp only [Pi.mul_apply]; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hQ_bd s).1]; exact (mul_le_mul_of_nonneg_left (hQ_bd s).2 (abs_nonneg (canonHeatDeriv C p s))).trans_eq (by ring))).add
    (((integrable_exp_neg_mul_sq (show 0 < p / (2 * C) by positivity)).integrableOn.const_mul ((Real.pi ^ 2 / C) * canonZ C q)).mono' ((by unfold diracEnergyS; fun_prop : Continuous _).mul hQ'_c).aestronglyMeasurable
      (Eventually.of_forall fun s => by rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), show -(p / (2 * C)) * s ^ 2 = -p * diracEnergyS C s by unfold diracEnergyS; ring]; exact (mul_le_mul_of_nonneg_left (hQ'_bd s) (Real.exp_pos (-p * diracEnergyS C s)).le).trans_eq (by ring)))
  have hL2 : IntegrableOn (fun s => (canonMarkedDeriv C p q s) ^ 2) (Ioi 0) volume := by
    have ha : 0 < p / C := by positivity
    set K := (p / C) * ((Real.pi / (4 * C)) * canonZ C q) + (Real.pi ^ 2 / C) * canonZ C q
    refine (((((integrable_exp_neg_mul_sq ha).integrableOn (s := Ioi 0)).const_mul 2).add ((integrableOn_sq_exp_neg_Ioi ha).const_mul 2)).const_mul (K ^ 2)).mono' (hc_m.pow 2).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s); rw [Real.norm_of_nonneg (sq_nonneg _)]
    have habs : |canonMarkedDeriv C p q s| ≤ K * (1 + s) * Real.exp (-(p / (2 * C)) * s ^ 2) := by
      unfold canonMarkedDeriv canonHeatDeriv diracEnergyS
      have h1 : |-(p * s / C) * Real.exp (-p * (s ^ 2 / (2 * C))) * diracPartnerQ C q s| ≤ ((p / C) * ((Real.pi / (4 * C)) * canonZ C q)) * s * Real.exp (-(p / (2 * C)) * s ^ 2) := by
        rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by positivity), abs_of_pos (Real.exp_pos _), abs_of_nonneg (hQ_bd s).1, show -p * (s ^ 2 / (2 * C)) = -(p / (2 * C)) * s ^ 2 by ring]
        exact (mul_le_mul_of_nonneg_left (hQ_bd s).2 (mul_nonneg (show 0 ≤ p * s / C by positivity) (Real.exp_pos (-(p / (2 * C)) * s ^ 2)).le)).trans_eq (by ring)
      have h2 : |Real.exp (-p * (s ^ 2 / (2 * C))) * canonPartnerDerivS C q s| ≤ ((Real.pi ^ 2 / C) * canonZ C q) * Real.exp (-(p / (2 * C)) * s ^ 2) := by
        rw [abs_mul, abs_of_pos (Real.exp_pos _), show -p * (s ^ 2 / (2 * C)) = -(p / (2 * C)) * s ^ 2 by ring]; exact (mul_le_mul_of_nonneg_left (hQ'_bd s) (Real.exp_pos (-(p / (2 * C)) * s ^ 2)).le).trans_eq (by ring)
      have hZ := (canonZ_pos hC hq).le
      exact ((abs_add_le _ _).trans (add_le_add h1 h2)).trans ((by ring : _ = ((p / C) * ((Real.pi / (4 * C)) * canonZ C q) * s + (Real.pi ^ 2 / C) * canonZ C q) * Real.exp (-(p / (2 * C)) * s ^ 2)).le.trans
        (mul_le_mul_of_nonneg_right (by dsimp only [K]; nlinarith [show 0 ≤ (p / C) * ((Real.pi / (4 * C)) * canonZ C q) by positivity, show 0 ≤ (Real.pi ^ 2 / C) * canonZ C q by positivity]) (Real.exp_pos _).le))
    rw [← sq_abs]; have hsq1 := pow_le_pow_left₀ (abs_nonneg _) habs 2
    rw [mul_pow, mul_pow, sq (Real.exp _), ← Real.exp_add, show -(p / (2 * C)) * s ^ 2 + -(p / (2 * C)) * s ^ 2 = -(p / C) * s ^ 2 by ring] at hsq1; dsimp only [Pi.add_apply]; nlinarith [sq_nonneg (1 - s), sq_nonneg K, Real.exp_pos (-(p / C) * s ^ 2)]
  refine ⟨hc_m, hL1, hL2, fun b => ?_⟩; unfold sineTransform
  have hf_d : ∀ s ≥ 0, HasDerivAt (fun t => Real.exp (-p * diracEnergyS C t) * diracPartnerQ C q t) (canonMarkedDeriv C p q s) s := fun s _ => by
    have h1 : HasDerivAt (fun t => Real.exp (-p * diracEnergyS C t)) (canonHeatDeriv C p s) s := by
      unfold diracEnergyS canonHeatDeriv
      have h0 : HasDerivAt (fun t : ℝ => -p * (t ^ 2 / (2 * C))) (-(p * s / C)) s := by convert (((hasDerivAt_pow 2 s).div_const (2 * C)).const_mul (-p)) using 1; field_simp [hC.ne']; ring
      convert h0.exp using 1; unfold diracEnergyS; ring
    exact h1.mul (hQ_d s)
  have hf_L1 : IntegrableOn (fun s => Real.exp (-p * diracEnergyS C s) * diracPartnerQ C q s) (Ioi 0) volume :=
    ((integrable_exp_neg_mul_sq (show 0 < p / (2 * C) by positivity)).integrableOn.const_mul ((Real.pi / (4 * C)) * canonZ C q)).mono' ((by unfold diracEnergyS; fun_prop : Continuous _).mul (continuous_iff_continuousAt.mpr fun s => (hQ_d s).continuousAt)).aestronglyMeasurable
      (Eventually.of_forall fun s => by rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (hQ_bd s).1), show -(p / (2 * C)) * s ^ 2 = -p * diracEnergyS C s by unfold diracEnergyS; ring]; exact (mul_le_mul_of_nonneg_left (hQ_bd s).2 (Real.exp_pos (-p * diracEnergyS C s)).le).trans_eq (by ring))
  have hf_zero : Tendsto (fun s => Real.exp (-p * diracEnergyS C s) * diracPartnerQ C q s) atTop (𝓝 0) :=
    squeeze_zero (fun s => mul_nonneg (Real.exp_pos _).le (hQ_bd s).1) (fun s => (mul_le_mul_of_nonneg_left (hQ_bd s).2 (Real.exp_pos _).le).trans_eq (mul_comm _ _))
      (by simpa using (Real.tendsto_exp_atBot.comp ((tendsto_neg_atTop_atBot.comp ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).const_mul_atTop (show 0 < p / (2 * C) by positivity))).congr fun s => by dsimp only [Function.comp_apply]; unfold diracEnergyS; ring)).const_mul ((Real.pi / (4 * C)) * canonZ C q))
  rw [halfline_sin_ibp hf_d hf_L1 hL1 hf_zero]; ring

private lemma deformedMarkedDeriv_L2_tendsto (S : PhysicalSourceSequence) {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    Tendsto (fun k => ∫ s in (0 : ℝ)..(Real.pi / mesh k), (deformedMarkedDeriv S k p q s - canonMarkedDeriv S.C p q s) ^ 2) atTop (𝓝 0) := by
  have hC := S.hC
  set Zq : ℝ := (∫ s in Ioi (0 : ℝ), S.A₀ * (1 + s) * Real.exp (-(q * S.c_star) * s ^ 2 + 2 * Real.pi * s)) + ∫ E' in Ioi (0 : ℝ), diracRho S.C E' * Real.exp (-q * E')
  have hZq_nn : 0 ≤ Zq := add_nonneg (setIntegral_nonneg measurableSet_Ioi fun s (hs : 0 < s) => by have := S.hA₀; positivity) (setIntegral_nonneg measurableSet_Ioi fun _ _ => mul_nonneg (diracRho_nonneg hC.le) (Real.exp_pos _).le)
  set α : ℝ := p * S.c_star; have hα : 0 < α := by have := S.hc_star; positivity
  set M₀ : ℝ := (p / S.C) * ((Real.pi / (4 * S.C)) * Zq) + 2 * (2 * Real.pi ^ 3) * Zq * S.A₀; have hM₀_nn : 0 ≤ M₀ := by have := S.hA₀; positivity
  have hdom_sq : IntegrableOn (fun s : ℝ => 4 * M₀ ^ 2 * (s ^ 2 * Real.exp (-2 * α * s ^ 2) + Real.exp (-2 * α * s ^ 2 + (4 * Real.pi + 2) * s))) (Ioi 0) volume := by
    have h1 := (integrableOn_sq_exp_neg_Ioi (show 0 < 2 * α by positivity)).congr_fun (fun s _ => by rw [show -(2 * α) * s ^ 2 = -2 * α * s ^ 2 by ring]) measurableSet_Ioi
    have h2 : IntegrableOn (fun s : ℝ => Real.exp (-2 * α * s ^ 2 + (4 * Real.pi + 2) * s)) (Ioi 0) volume := by
      refine ((integrable_exp_neg_mul_sq hα).integrableOn.const_mul (Real.exp ((2 * Real.pi + 1) ^ 2 / α))).mono' (by fun_prop : Continuous _).aestronglyMeasurable (Eventually.of_forall fun s => ?_)
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]; refine Real.exp_le_exp.mpr ?_; have hsq : 0 ≤ α * (s - (2 * Real.pi + 1) / α) ^ 2 := mul_nonneg hα.le (sq_nonneg _); field_simp [hα.ne'] at hsq ⊢; nlinarith
    exact (h1.add h2).const_mul (4 * M₀ ^ 2)
  let Bdom : ℝ → ℝ := fun s => 2 * (4 * M₀ ^ 2 * (s ^ 2 * Real.exp (-2 * α * s ^ 2) + Real.exp (-2 * α * s ^ 2 + (4 * Real.pi + 2) * s))) + 2 * (canonMarkedDeriv S.C p q s) ^ 2
  have hdom : IntegrableOn Bdom (Ioi 0) volume := (hdom_sq.const_mul 2).add ((canonMarkedDeriv_props hC hp hq).2.2.1.const_mul 2)
  have hbd_pt : ∀ k : ℕ, ∀ s ∈ Ioi (0 : ℝ), ‖(deformedMarkedDeriv S k p q s - canonMarkedDeriv S.C p q s) ^ 2‖ ≤ Bdom s := fun k s (hs : 0 < s) => by
    rw [Real.norm_of_nonneg (sq_nonneg _)]; dsimp only [Bdom]
    have h1 : (deformedMarkedDeriv S k p q s) ^ 2 ≤ 4 * M₀ ^ 2 * (s ^ 2 * Real.exp (-2 * α * s ^ 2) + Real.exp (-2 * α * s ^ 2 + (4 * Real.pi + 2) * s)) := by
      by_cases hio : s ∈ Ioo (0 : ℝ) (Real.pi / mesh k)
      · have hχ := (S.commonCutoff_spec k).2.2.2.1 (S.a_raw k * Real.cos (mesh k * s))
        have hP : 0 ≤ partnerOfE S k q (S.R_pull k s) ∧ partnerOfE S k q (S.R_pull k s) ≤ (Real.pi / (4 * S.C)) * Zq ∧ |partnerDerivOfE S k q (S.R_pull k s)| ≤ (2 * Real.pi ^ 3) * Zq := partnerOfE_and_deriv_bounds S k hq (S.he_pos_open k _ (S.pull_mem_Ioo k hio))
        have he : Real.exp (-p * S.E_pull k s) ≤ Real.exp (-α * s ^ 2) := Real.exp_le_exp.mpr (by have h := mul_le_mul_of_nonneg_left (S.hE_lb k s hio) hp.le; change p * (S.c_star * s ^ 2) ≤ p * S.E_pull k s at h; dsimp only [α]; linarith)
        have habs : |deformedMarkedDeriv S k p q s| ≤ M₀ * (s + Real.exp ((2 * Real.pi + 1) * s)) * Real.exp (-α * s ^ 2) := by
          rw [deformedMarkedDeriv_eq_chain S k hq hio, abs_mul, abs_of_nonneg hχ.1]; refine (mul_le_of_le_one_left (abs_nonneg _) hχ.2).trans ((abs_add_le _ _).trans ?_)
          have ht1 : |Real.exp (-p * S.E_pull k s) * (-p * deriv (S.E_pull k) s) * partnerOfE S k q (S.R_pull k s)| ≤ ((p / S.C) * ((Real.pi / (4 * S.C)) * Zq)) * s * Real.exp (-α * s ^ 2) := by
            rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_mul, abs_neg, abs_of_pos hp, abs_of_nonneg hP.1]
            exact (mul_le_mul (mul_le_mul he (mul_le_mul_of_nonneg_left (S.hE_deriv_bd k s hio) hp.le) (by positivity) (Real.exp_pos _).le) hP.2.1 hP.1 (by positivity)).trans_eq (by ring)
          have ht2 : |Real.exp (-p * S.E_pull k s) * (partnerDerivOfE S k q (S.R_pull k s) * deriv (S.R_pull k) s)| ≤ (2 * (2 * Real.pi ^ 3) * Zq * S.A₀) * (s + Real.exp ((2 * Real.pi + 1) * s)) * Real.exp (-α * s ^ 2) := by
            rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_mul]
            have h2a := mul_le_mul he (mul_le_mul hP.2.2 ((S.hR_deriv_bd k s hio).trans (rStar_le_exp S.hA₀ hs.le)) (abs_nonneg _) (by positivity)) (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (Real.exp_pos _).le
            have h2b := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (show Real.exp ((2 * Real.pi + 1) * s) ≤ s + Real.exp ((2 * Real.pi + 1) * s) by linarith) (show 0 ≤ 2 * (2 * Real.pi ^ 3) * Zq * S.A₀ by have := S.hA₀; positivity)) (Real.exp_pos (-α * s ^ 2)).le
            exact ((show Real.exp (-p * S.E_pull k s) * (|partnerDerivOfE S k q (S.R_pull k s)| * |deriv (S.R_pull k) s|) ≤ Real.exp (-α * s ^ 2) * (2 * Real.pi ^ 3 * Zq * (2 * S.A₀ * Real.exp ((2 * Real.pi + 1) * s))) from h2a).trans_eq (by ring)).trans h2b
          have hle_s := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (show s ≤ s + Real.exp ((2 * Real.pi + 1) * s) by linarith [Real.exp_pos ((2 * Real.pi + 1) * s)]) (show 0 ≤ (p / S.C) * ((Real.pi / (4 * S.C)) * Zq) by positivity)) (Real.exp_pos (-α * s ^ 2)).le
          exact ((add_le_add ht1 ht2).trans (add_le_add hle_s le_rfl)).trans_eq (by dsimp only [M₀]; ring)
        rw [← sq_abs]; have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
        rw [mul_pow, mul_pow, sq (Real.exp (-α * s ^ 2)), ← Real.exp_add, show -α * s ^ 2 + -α * s ^ 2 = -2 * α * s ^ 2 by ring] at hsq
        have he2 : (Real.exp ((2 * Real.pi + 1) * s)) ^ 2 = Real.exp ((4 * Real.pi + 2) * s) := by rw [sq, ← Real.exp_add]; congr 1; ring
        have hstep1 := hsq.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (show (s + Real.exp ((2 * Real.pi + 1) * s)) ^ 2 ≤ 2 * (s ^ 2 + Real.exp ((4 * Real.pi + 2) * s)) by nlinarith [sq_nonneg (s - Real.exp ((2 * Real.pi + 1) * s))]) (sq_nonneg _)) (Real.exp_pos _).le)
        rw [show M₀ ^ 2 * (2 * (s ^ 2 + Real.exp ((4 * Real.pi + 2) * s))) * Real.exp (-2 * α * s ^ 2) = 2 * M₀ ^ 2 * (s ^ 2 * Real.exp (-2 * α * s ^ 2) + Real.exp (-2 * α * s ^ 2 + (4 * Real.pi + 2) * s)) by rw [← show Real.exp ((4 * Real.pi + 2) * s) * Real.exp (-2 * α * s ^ 2) = Real.exp (-2 * α * s ^ 2 + (4 * Real.pi + 2) * s) by rw [← Real.exp_add]; congr 1; ring]; ring] at hstep1
        exact hstep1.trans (by nlinarith [sq_nonneg M₀, Real.exp_pos (-2 * α * s ^ 2), Real.exp_pos (-2 * α * s ^ 2 + (4 * Real.pi + 2) * s)])
      · unfold deformedMarkedDeriv; rw [if_neg hio, zero_pow two_ne_zero]; positivity
    nlinarith [sq_nonneg (deformedMarkedDeriv S k p q s + canonMarkedDeriv S.C p q s)]
  have hmeas_k : ∀ k : ℕ, AEStronglyMeasurable (fun s => (deformedMarkedDeriv S k p q s - canonMarkedDeriv S.C p q s) ^ 2) (volume.restrict (Ioi 0)) := fun k => by
    have heq : deformedMarkedDeriv S k p q = Set.indicator (Ioo 0 (Real.pi / mesh k)) (deformedMarkedDeriv S k p q) := by
      ext s; by_cases h : s ∈ Ioo 0 (Real.pi / mesh k)
      · exact (Set.indicator_of_mem h _).symm
      · rw [Set.indicator_of_notMem h]; unfold deformedMarkedDeriv; rw [if_neg h]
    have hm : AEStronglyMeasurable (deformedMarkedDeriv S k p q) (volume.restrict (Ioi 0)) := by
      rw [heq]; exact ((aestronglyMeasurable_indicator_iff measurableSet_Ioo).mpr (((deformedMarkedDeriv_continuousOn S k hq).mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)).mono_measure Measure.restrict_le_self
    exact (hm.sub (canonMarkedDeriv_props hC hp hq).1.aestronglyMeasurable).pow 2
  have hIoi : Tendsto (fun k => ∫ s in Ioi (0 : ℝ), (deformedMarkedDeriv S k p q s - canonMarkedDeriv S.C p q s) ^ 2) atTop (𝓝 0) := by
    simpa using MeasureTheory.tendsto_integral_of_dominated_convergence (f := fun _ => (0 : ℝ)) Bdom hmeas_k hdom (fun k => (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall (hbd_pt k)))
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
          have hχ : Tendsto (fun k => S.commonCutoff k (S.a_raw k * Real.cos (mesh k * s))) atTop (𝓝 1) := tendsto_const_nhds.congr' ((S.commonCutoff_eventually_one hs).mono fun _ h => h.symm)
          have hE_exp := (Real.continuous_exp.tendsto _).comp ((S.hE_lim s hs).const_mul (-p))
          have hpt : Tendsto (fun k => deformedMarkedDeriv S k p q s) atTop (𝓝 (canonMarkedDeriv S.C p q s)) :=
            ((hχ.mul (((hE_exp.mul ((S.hE'_lim s hs).const_mul (-p))).mul (partnerOfE_tendsto_diracPartnerQ S hq hs)).add (hE_exp.mul (partnerDerivOfE_mul_R'_tendsto S hq hs)))).congr' ((ev_mem_Ioo hs).mono fun k hk => (deformedMarkedDeriv_eq_chain S k hq hk).symm)).trans (le_of_eq (by congr 1; unfold canonMarkedDeriv canonHeatDeriv; ring))
          simpa using (hpt.sub (tendsto_const_nhds (x := canonMarkedDeriv S.C p q s))).pow 2)
  refine squeeze_zero (fun k => intervalIntegral.integral_nonneg (div_nonneg Real.pi_pos.le (mesh_pos k).le) fun _ _ => sq_nonneg _) ?_ hIoi
  intro k; rw [intervalIntegral.integral_of_le (div_nonneg Real.pi_pos.le (mesh_pos k).le)]
  exact setIntegral_mono_set (hdom.mono' (hmeas_k k) ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall (hbd_pt k)))) (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall fun _ h => h.1)

private lemma physicalLRow_eq_finiteSineCoeff (S : PhysicalSourceSequence) (k : ℕ) {S_arc T_arc : ℝ} (hS : 0 < S_arc) (hT : 0 < T_arc) (n : (S.toPhysicalData k).I) :
    (S.toPhysicalData k).physicalLRow (S_arc : ℂ) (T_arc : ℂ) n =
      ((-(1 / Real.pi) * Real.sqrt (Real.pi / 2) * Real.sqrt (S.modeWeight k n.1 / (mesh k * (n.1 : ℝ))) *
        (finiteSineCoeff (mesh k) n.1 (deformedMarkedDeriv S k S_arc T_arc) + finiteSineCoeff (mesh k) n.1 (deformedMarkedDeriv S k T_arc S_arc)) : ℝ) : ℂ) := by
  let P := S.toPhysicalData k; have hm := mesh_pos k; have hpiℓ : 0 ≤ Real.pi / mesh k := div_nonneg Real.pi_pos.le hm.le; have hle : -P.a_raw ≤ P.a_raw := by linarith [P.ha_raw]
  have hsub : Icc P.a_lo P.a_hi ⊆ Ioo (-P.a_raw) P.a_raw := fun x hx => ⟨lt_of_lt_of_le P.ha_lo hx.1, lt_of_le_of_lt hx.2 P.ha_hi⟩
  have hhq_ne : ∀ s ∈ Ioo (0 : ℝ) (Real.pi / mesh k), P.h_q (P.a_raw * Real.cos (mesh k * s)) ≠ 0 := fun s hs => (S.hhq_pos_open k _ (S.pull_mem_Ioo k hs)).ne'
  have hqr_c : ContinuousOn (fun x => physicalQn P.a_raw P.r P.h_q P.χ n.1 x * P.r x) (Icc (-P.a_raw) P.a_raw) := (P.physicalQn_continuousOn (P.hI_pos n.1 n.2)).mul P.hr_cont
  have hL_real : P.physicalLRow (S_arc : ℂ) (T_arc : ℂ) n = ((modeAmplitude P.W n.1 * (∫ x in (-P.a_raw)..P.a_raw, (Real.exp (-S_arc * P.E_q x) * deformedPartner S k T_arc x + Real.exp (-T_arc * P.E_q x) * deformedPartner S k S_arc x) * (physicalQn P.a_raw P.r P.h_q P.χ n.1 x * P.r x)) : ℝ) : ℂ) := by
    let qr : ℝ → ℝ := fun x => physicalQn P.a_raw P.r P.h_q P.χ n.1 x * P.r x
    have hswap_ww : ∫ x in (-P.a_raw)..P.a_raw, ∫ y in (-P.a_raw)..P.a_raw, diracBareKernel P.C (P.e_canon x) (P.e_canon y) * Real.exp (-S_arc * P.E_q x - T_arc * P.E_q y) * P.r x * qr y =
        ∫ x in (-P.a_raw)..P.a_raw, ∫ y in (-P.a_raw)..P.a_raw, diracBareKernel P.C (P.e_canon x) (P.e_canon y) * Real.exp (-T_arc * P.E_q x - S_arc * P.E_q y) * qr x * P.r y := by
      simp_rw [intervalIntegral.integral_of_le hle]
      have hK_c : ContinuousOn (fun w : ℝ × ℝ => diracBareKernel P.C (P.e_canon w.1) (P.e_canon w.2) * Real.exp (-S_arc * P.E_q w.1 - T_arc * P.E_q w.2)) (Icc (-P.a_raw) P.a_raw ×ˢ Icc (-P.a_raw) P.a_raw) :=
        ((continuous_diracBareKernel P.hC).comp_continuousOn (((S.he_cont k).comp continuousOn_fst fun _ h => h.1).prodMk ((S.he_cont k).comp continuousOn_snd fun _ h => h.2))).mul (Real.continuous_exp.comp_continuousOn (((continuousOn_const (c := -S_arc)).mul ((S.hEq_cont k).comp continuousOn_fst fun _ h => h.1)).sub ((continuousOn_const (c := T_arc)).mul ((S.hEq_cont k).comp continuousOn_snd fun _ h => h.2))))
      have hFub : Integrable (fun w : ℝ × ℝ => diracBareKernel P.C (P.e_canon w.1) (P.e_canon w.2) * Real.exp (-S_arc * P.E_q w.1 - T_arc * P.E_q w.2) * P.r w.1 * qr w.2) ((volume.restrict (Ioc (-P.a_raw) P.a_raw)).prod (volume.restrict (Ioc (-P.a_raw) P.a_raw))) := by
        rw [Measure.prod_restrict]; exact ((hK_c.mul (P.hr_cont.comp continuousOn_fst fun _ h => h.1)).mul (hqr_c.comp continuousOn_snd fun _ h => h.2)).integrableOn_compact (isCompact_Icc.prod isCompact_Icc) |>.mono_set (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
      rw [MeasureTheory.integral_integral_swap hFub]; exact setIntegral_congr_fun measurableSet_Ioc fun x _ => setIntegral_congr_fun measurableSet_Ioc fun y _ => by rw [diracBareKernel_symm, show -S_arc * P.E_q y - T_arc * P.E_q x = -T_arc * P.E_q x - S_arc * P.E_q y by ring]; ring
    unfold PhysicalCoMovingDensityData.physicalLRow PhysicalCoMovingDensityData.physicalKww PhysicalCoMovingDensityData.physicalUwt PhysicalCoMovingDensityData.physicalUtw
    rw [Complex.ofReal_mul]; congr 1
    have hrew_c : (P.m : ℂ) * (∫ x in (-P.a_raw)..P.a_raw, ∫ y in (-P.a_raw)..P.a_raw, ((diracBareKernel P.C (P.e_canon x) (P.e_canon y) : ℝ) : ℂ) * Complex.exp (-(S_arc : ℂ) * (P.E_q x : ℂ) - (T_arc : ℂ) * (P.E_q y : ℂ)) * ((qr x : ℝ) : ℂ) * (P.r y : ℂ)) +
      (P.m : ℂ) * (∫ x in (-P.a_raw)..P.a_raw, ∫ y in (-P.a_raw)..P.a_raw, ((diracBareKernel P.C (P.e_canon x) (P.e_canon y) : ℝ) : ℂ) * Complex.exp (-(S_arc : ℂ) * (P.E_q x : ℂ) - (T_arc : ℂ) * (P.E_q y : ℂ)) * (P.r x : ℂ) * ((qr y : ℝ) : ℂ)) +
      ∫ x in (-P.a_raw)..P.a_raw, ((∫ E' in Ioi P.L_cut, ((diracRho P.C E' * diracBareKernel P.C (P.e_canon x) E' : ℝ) : ℂ) * Complex.exp (-(S_arc : ℂ) * (P.E_q x : ℂ) - (T_arc : ℂ) * (E' : ℂ))) + (∫ E in Ioi P.L_cut, ((diracRho P.C E * diracBareKernel P.C E (P.e_canon x) : ℝ) : ℂ) * Complex.exp (-(S_arc : ℂ) * (E : ℂ) - (T_arc : ℂ) * (P.E_q x : ℂ)))) * ((qr x : ℝ) : ℂ) =
      ((P.m * (∫ x in (-P.a_raw)..P.a_raw, ∫ y in (-P.a_raw)..P.a_raw, diracBareKernel P.C (P.e_canon x) (P.e_canon y) * Real.exp (-S_arc * P.E_q x - T_arc * P.E_q y) * qr x * P.r y) +
        P.m * (∫ x in (-P.a_raw)..P.a_raw, ∫ y in (-P.a_raw)..P.a_raw, diracBareKernel P.C (P.e_canon x) (P.e_canon y) * Real.exp (-S_arc * P.E_q x - T_arc * P.E_q y) * P.r x * qr y) +
        ∫ x in (-P.a_raw)..P.a_raw, ((∫ E' in Ioi P.L_cut, diracRho P.C E' * diracBareKernel P.C (P.e_canon x) E' * Real.exp (-S_arc * P.E_q x - T_arc * E')) + (∫ E in Ioi P.L_cut, diracRho P.C E * diracBareKernel P.C (P.e_canon x) E * Real.exp (-T_arc * P.E_q x - S_arc * E))) * qr x : ℝ) : ℂ) := by
      simp only [Complex.ofReal_add, Complex.ofReal_mul, cexp_sub]
      congr 1; · congr 1
                 · congr 1; rw [← intervalIntegral.integral_ofReal]; refine intervalIntegral.integral_congr fun x _ => ?_; rw [← intervalIntegral.integral_ofReal]; exact intervalIntegral.integral_congr fun y _ => by push_cast; ring
                 · congr 1; rw [← intervalIntegral.integral_ofReal]; refine intervalIntegral.integral_congr fun x _ => ?_; rw [← intervalIntegral.integral_ofReal]; exact intervalIntegral.integral_congr fun y _ => by push_cast; ring
      · rw [← intervalIntegral.integral_ofReal]; refine intervalIntegral.integral_congr fun x _ => ?_; simp only [Complex.ofReal_mul, Complex.ofReal_add]; congr 1; congr 1
        · simp_rw [← Complex.ofReal_mul]; exact integral_ofReal
        · simp_rw [← Complex.ofReal_mul]; exact (integral_ofReal (f := fun E => diracRho P.C E * diracBareKernel P.C E (P.e_canon x) * Real.exp (-S_arc * E - T_arc * P.E_q x))).trans (congrArg Complex.ofReal (setIntegral_congr_fun measurableSet_Ioi fun E _ => by rw [diracBareKernel_symm, show -S_arc * E - T_arc * P.E_q x = -T_arc * P.E_q x - S_arc * E by ring]))
    rw [hrew_c, hswap_ww]; congr 1
    have hi_w : ∀ {p q : ℝ}, IntervalIntegrable (fun x => (P.m * ∫ y in (-P.a_raw)..P.a_raw, diracBareKernel P.C (P.e_canon x) (P.e_canon y) * Real.exp (-p * P.E_q x - q * P.E_q y) * P.r y) * qr x) volume (-P.a_raw) P.a_raw := fun {p q} => ((continuousOn_const.mul (continuousOn_win_partner S k p q)).mul hqr_c).intervalIntegrable_of_Icc hle
    have hi_t : IntervalIntegrable (fun x => ((∫ E' in Ioi P.L_cut, diracRho P.C E' * diracBareKernel P.C (P.e_canon x) E' * Real.exp (-S_arc * P.E_q x - T_arc * E')) + (∫ E in Ioi P.L_cut, diracRho P.C E * diracBareKernel P.C (P.e_canon x) E * Real.exp (-T_arc * P.E_q x - S_arc * E))) * qr x) volume (-P.a_raw) P.a_raw := (((continuousOn_tail_partner S k (p := S_arc) hT).add (continuousOn_tail_partner S k (p := T_arc) hS)).mul hqr_c).intervalIntegrable_of_Icc hle
    have hrew1 : ∀ {p q : ℝ}, P.m * (∫ x in (-P.a_raw)..P.a_raw, ∫ y in (-P.a_raw)..P.a_raw, diracBareKernel P.C (P.e_canon x) (P.e_canon y) * Real.exp (-p * P.E_q x - q * P.E_q y) * qr x * P.r y) = ∫ x in (-P.a_raw)..P.a_raw, (P.m * ∫ y in (-P.a_raw)..P.a_raw, diracBareKernel P.C (P.e_canon x) (P.e_canon y) * Real.exp (-p * P.E_q x - q * P.E_q y) * P.r y) * qr x := fun {p q} => by rw [← intervalIntegral.integral_const_mul]; refine intervalIntegral.integral_congr fun x _ => ?_; rw [mul_assoc, ← intervalIntegral.integral_mul_const]; congr 1; exact intervalIntegral.integral_congr fun y _ => by ring
    rw [hrew1, hrew1, ← intervalIntegral.integral_add hi_w hi_w, ← intervalIntegral.integral_add (hi_w.add hi_w) hi_t]; refine intervalIntegral.integral_congr fun x _ => ?_; unfold deformedPartner partnerOfE; dsimp only [P, PhysicalSourceSequence.toPhysicalData, qr]
    have hpw : ∀ {p q : ℝ}, ∫ y in (-(S.a_raw k))..(S.a_raw k), diracBareKernel S.C (S.e_canon k x) (S.e_canon k y) * Real.exp (-p * S.E_q k x - q * S.E_q k y) * S.r k y = Real.exp (-p * S.E_q k x) * ∫ y in (-(S.a_raw k))..(S.a_raw k), diracBareKernel S.C (S.e_canon k x) (S.e_canon k y) * Real.exp (-q * S.E_q k y) * S.r k y := fun {p q} => by rw [← intervalIntegral.integral_const_mul]; exact intervalIntegral.integral_congr fun y _ => by rw [exp_sub_mul]; ring
    have hpt : ∀ {p q : ℝ}, ∫ E' in Ioi (S.L_cut k), diracRho S.C E' * diracBareKernel S.C (S.e_canon k x) E' * Real.exp (-p * S.E_q k x - q * E') = Real.exp (-p * S.E_q k x) * ∫ E' in Ioi (S.L_cut k), diracRho S.C E' * diracBareKernel S.C (S.e_canon k x) E' * Real.exp (-q * E') := fun {p q} => by rw [← integral_const_mul]; exact setIntegral_congr_fun measurableSet_Ioi fun E' _ => by rw [exp_sub_mul]; ring
    rw [hpw, hpw, hpt, hpt]; ring
  rw [hL_real]; congr 1
  have hterm : ∀ {p q : ℝ} (hq : 0 < q), modeAmplitude P.W n.1 * (∫ x in (-P.a_raw)..P.a_raw, (Real.exp (-p * P.E_q x) * deformedPartner S k q x) * (physicalQn P.a_raw P.r P.h_q P.χ n.1 x * P.r x)) = -(1 / Real.pi) * Real.sqrt (Real.pi / 2) * Real.sqrt (S.modeWeight k n.1 / (mesh k * (n.1 : ℝ))) * finiteSineCoeff (mesh k) n.1 (deformedMarkedDeriv S k p q) := fun {p q} hq => by
    have ⟨hfd, hfdc⟩ := exp_partner_deriv_on_Icc S k (p := p) hq hsub
    have hibp := P.physical_signed_row_interior hm (S.modeWeight_bounds k n.1).1 (S.hr_fac k) hhq_ne hfd hfdc (n := n)
    change modeAmplitude P.W n.1 * (∫ x in (-P.a_raw)..P.a_raw, (Real.exp (-p * S.E_q k x) * deformedPartner S k q x) * (physicalQn P.a_raw P.r P.h_q P.χ n.1 x * P.r x)) = _; rw [hibp]
    have hint : ∫ s in (0 : ℝ)..(Real.pi / mesh k), P.χ (P.a_raw * Real.cos (mesh k * s)) * Real.sin (mesh k * (n.1 : ℝ) * s) * ((if P.a_raw * Real.cos (mesh k * s) ∈ Icc P.a_lo P.a_hi then deriv (fun u => Real.exp (-p * S.E_q k u) * deformedPartner S k q u) (P.a_raw * Real.cos (mesh k * s)) else 0) * (-(P.a_raw * mesh k * Real.sin (mesh k * s)))) = ∫ s in (0 : ℝ)..(Real.pi / mesh k), Real.sin (mesh k * (n.1 : ℝ) * s) * deformedMarkedDeriv S k p q s := by
      rw [intervalIntegral.integral_of_le hpiℓ, intervalIntegral.integral_of_le hpiℓ, MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_; unfold deformedMarkedDeriv; rw [if_pos hs]
      by_cases hb : P.a_raw * Real.cos (mesh k * s) ∈ Icc P.a_lo P.a_hi
      · rw [if_pos hb]; dsimp only [P, PhysicalSourceSequence.toPhysicalData]; ring
      · rw [if_neg hb]; have hχ0 := P.hχ_supp _ (fun h => hb ⟨h.1.le, h.2.le⟩); dsimp only [P, PhysicalSourceSequence.toPhysicalData] at hχ0 ⊢; rw [hχ0]; ring
    rw [hint]; unfold finiteSineCoeff; dsimp only [P, PhysicalSourceSequence.toPhysicalData]
    have hn_pos : (0 : ℝ) < (n.1 : ℝ) := by exact_mod_cast (S.headIdx_mem_bounds k n.2).1
    have hsq : Real.sqrt (Real.pi / 2) * Real.sqrt (S.modeWeight k n.1 / (mesh k * (n.1 : ℝ))) * Real.sqrt (2 * mesh k / Real.pi) = Real.sqrt (mesh k * S.modeWeight k n.1 / (mesh k * (n.1 : ℝ))) := by
      rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by have := (S.modeWeight_bounds k n.1).1; positivity)]; congr 1; field_simp [Real.pi_pos.ne', hm.ne', hn_pos.ne']
    rw [show -(1 / Real.pi) * Real.sqrt (Real.pi / 2) * Real.sqrt (S.modeWeight k n.1 / (mesh k * (n.1 : ℝ))) * (Real.sqrt (2 * mesh k / Real.pi) * ∫ s in (0 : ℝ)..(Real.pi / mesh k), Real.sin (mesh k * (n.1 : ℝ) * s) * deformedMarkedDeriv S k p q s) = -(1 / Real.pi) * (Real.sqrt (Real.pi / 2) * Real.sqrt (S.modeWeight k n.1 / (mesh k * (n.1 : ℝ))) * Real.sqrt (2 * mesh k / Real.pi)) * ∫ s in (0 : ℝ)..(Real.pi / mesh k), Real.sin (mesh k * (n.1 : ℝ) * s) * deformedMarkedDeriv S k p q s by ring, hsq]
  have hpi_int : ∀ {p q : ℝ} (hq : 0 < q), IntervalIntegrable (fun x => (Real.exp (-p * P.E_q x) * deformedPartner S k q x) * (physicalQn P.a_raw P.r P.h_q P.χ n.1 x * P.r x)) volume (-P.a_raw) P.a_raw := fun {p q} hq =>
    (((cont_exp_Eq S k p).mul ((continuousOn_const.mul ((continuousOn_win_partner S k 0 q).congr fun x _ => intervalIntegral.integral_congr fun y _ => by simp)).add ((continuousOn_tail_partner S k (p := 0) hq).congr fun x _ => setIntegral_congr_fun measurableSet_Ioi fun E' _ => by simp))).mul hqr_c).intervalIntegrable_of_Icc hle
  simp_rw [add_mul]; rw [intervalIntegral.integral_add (hpi_int hT) (hpi_int hS), mul_add, hterm hT, hterm hS]; ring

/-- **Marked/Empty Annular Covariance Convergence:**
`∑ n, (S.toPhysicalData k).physicalLRow S T n * (S.toPhysicalData k).physicalVRow β n → annularCFZ S.C S.b₀ β S.Z_Dir (primMarkedKernel S.C) S T`. -/
theorem physicalLRow_mul_VRow_sum_tendsto_annularCFZ (S : PhysicalSourceSequence) {β S_arc T_arc : ℝ} (hβ : 0 < β) (hS : 0 < S_arc) (hT : 0 < T_arc) :
    Tendsto (fun k => ∑ n : (S.toPhysicalData k).I, (S.toPhysicalData k).physicalLRow (S_arc : ℂ) (T_arc : ℂ) n * (S.toPhysicalData k).physicalVRow β n)
      atTop (𝓝 (annularCFZ S.C S.b₀ β S.Z_Dir (primMarkedKernel S.C) S_arc T_arc : ℂ)) := by
  have hsum_eq : ∀ k : ℕ, ∑ n : (S.toPhysicalData k).I, (S.toPhysicalData k).physicalLRow (S_arc : ℂ) (T_arc : ℂ) n * (S.toPhysicalData k).physicalVRow β n =
      (((1 / Real.pi ^ 2) * (weightedSineBilinear (mesh k) (S.headIdx k) (S.modeWeight k) (deformedMarkedDeriv S k S_arc T_arc) (deformedHeatDeriv S k β) +
        weightedSineBilinear (mesh k) (S.headIdx k) (S.modeWeight k) (deformedMarkedDeriv S k T_arc S_arc) (deformedHeatDeriv S k β)) : ℝ) : ℂ) := fun k => by
    have hpt : ∀ n : (S.toPhysicalData k).I, (S.toPhysicalData k).physicalLRow (S_arc : ℂ) (T_arc : ℂ) n * (S.toPhysicalData k).physicalVRow β n =
        (((1 / Real.pi ^ 2) * ((Real.pi / 2) * ((S.modeWeight k n.1 / (mesh k * (n.1 : ℝ))) * finiteSineCoeff (mesh k) n.1 (deformedMarkedDeriv S k S_arc T_arc) * finiteSineCoeff (mesh k) n.1 (deformedHeatDeriv S k β)) +
          (Real.pi / 2) * ((S.modeWeight k n.1 / (mesh k * (n.1 : ℝ))) * finiteSineCoeff (mesh k) n.1 (deformedMarkedDeriv S k T_arc S_arc) * finiteSineCoeff (mesh k) n.1 (deformedHeatDeriv S k β))) : ℝ) : ℂ) := fun n => by
      rw [physicalLRow_eq_finiteSineCoeff S k hS hT n, physicalVRow_eq_finiteSineCoeff S k n, ← Complex.ofReal_mul]; congr 1
      have hW := (S.modeWeight_bounds k n.1).1; have hbn : 0 < mesh k * (n.1 : ℝ) := S.hb₀.trans_le (S.headIdx_mem_bounds k n.2).2.1
      linear_combination (1 / Real.pi ^ 2) * (S.modeWeight k n.1 / (mesh k * (n.1 : ℝ))) * (finiteSineCoeff (mesh k) n.1 (deformedMarkedDeriv S k S_arc T_arc) + finiteSineCoeff (mesh k) n.1 (deformedMarkedDeriv S k T_arc S_arc)) * finiteSineCoeff (mesh k) n.1 (deformedHeatDeriv S k β) * Real.mul_self_sqrt (show 0 ≤ Real.pi / 2 by positivity) +
        (1 / Real.pi ^ 2) * (Real.sqrt (Real.pi / 2) * Real.sqrt (Real.pi / 2)) * (finiteSineCoeff (mesh k) n.1 (deformedMarkedDeriv S k S_arc T_arc) + finiteSineCoeff (mesh k) n.1 (deformedMarkedDeriv S k T_arc S_arc)) * finiteSineCoeff (mesh k) n.1 (deformedHeatDeriv S k β) * Real.mul_self_sqrt (div_nonneg hW hbn.le)
    rw [Finset.sum_congr rfl fun n _ => hpt n, ← Complex.ofReal_sum]; congr 1; unfold weightedSineBilinear; rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_coe_sort (S.headIdx k) (fun m => (1 / Real.pi ^ 2) * ((Real.pi / 2) * ((S.modeWeight k m / (mesh k * (m : ℝ))) * finiteSineCoeff (mesh k) m (deformedMarkedDeriv S k S_arc T_arc) * finiteSineCoeff (mesh k) m (deformedHeatDeriv S k β)) + (Real.pi / 2) * ((S.modeWeight k m / (mesh k * (m : ℝ))) * finiteSineCoeff (mesh k) m (deformedMarkedDeriv S k T_arc S_arc) * finiteSineCoeff (mesh k) m (deformedHeatDeriv S k β))))
  simp_rw [hsum_eq]; refine (Complex.continuous_ofReal.tendsto _).comp ?_
  have hL2_heat : IntegrableOn (fun s => (canonHeatDeriv S.C β s) ^ 2) (Ioi 0) volume := by
    have h1 : IntegrableOn (fun s : ℝ => (β / S.C) ^ 2 * (s ^ 2 * Real.exp (-(β / S.C) * s ^ 2))) (Ioi 0) volume :=
      (integrableOn_sq_exp_neg_Ioi (show 0 < β / S.C by have := S.hC; positivity)).const_mul ((β / S.C) ^ 2)
    exact h1.congr_fun (fun s _ => by unfold canonHeatDeriv diracEnergyS; rw [mul_pow, neg_sq, sq (Real.exp _), ← Real.exp_add, show -β * (s ^ 2 / (2 * S.C)) + -β * (s ^ 2 / (2 * S.C)) = -(β / S.C) * s ^ 2 by field_simp [S.hC.ne']; ring]; ring) measurableSet_Ioi
  have hp1 := canonMarkedDeriv_props S.hC hS hT; have hp2 := canonMarkedDeriv_props S.hC hT hS
  have hlim1 := weightedSineBilinear_headIdx_tendsto S (fun k => deformedMarkedDeriv_continuousOn S k hT) (fun k => deformedHeatDeriv_continuousOn S k β) hp1.1 (by unfold canonHeatDeriv diracEnergyS; fun_prop) hp1.2.1 (integrableOn_canonHeatDeriv S.hC hβ) hp1.2.2.1 hL2_heat (deformedMarkedDeriv_L2_tendsto S hS hT) (deformedHeatDeriv_L2_tendsto S hβ)
  have hlim2 := weightedSineBilinear_headIdx_tendsto S (fun k => deformedMarkedDeriv_continuousOn S k hS) (fun k => deformedHeatDeriv_continuousOn S k β) hp2.1 (by unfold canonHeatDeriv diracEnergyS; fun_prop) hp2.2.1 (integrableOn_canonHeatDeriv S.hC hβ) hp2.2.2.1 hL2_heat (deformedMarkedDeriv_L2_tendsto S hT hS) (deformedHeatDeriv_L2_tendsto S hβ)
  refine ((hlim1.add hlim2).const_mul (1 / Real.pi ^ 2)).trans (le_of_eq ?_); congr 1
  have hst_cont : ∀ {h : ℝ → ℝ}, IntegrableOn h (Ioi 0) volume → Continuous (sineTransform h) := fun {h} hh =>
    continuous_const.mul (continuous_of_dominated (μ := volume.restrict (Ioi 0)) (bound := fun s => ‖h s‖) (fun b => (Real.continuous_sin.comp (continuous_const.mul continuous_id)).aestronglyMeasurable.mul hh.aestronglyMeasurable)
      (fun b => Eventually.of_forall fun s => by dsimp only; rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]; exact mul_le_of_le_one_left (abs_nonneg (h s)) (Real.abs_sin_le_one _)) hh.norm (Eventually.of_forall fun s => (Real.continuous_sin.comp (continuous_id.mul continuous_const)).mul continuous_const))
  have hpair_int : ∀ {p q : ℝ} (hp : 0 < p) (hq : 0 < q), IntegrableOn (fun b => S.Z_Dir b / b * sineTransform (canonMarkedDeriv S.C p q) b * sineTransform (canonHeatDeriv S.C β) b) (Ioi S.b₀) volume := fun {p q} hp hq => by
    have hL1 := (canonMarkedDeriv_props S.hC hp hq).2.1
    set K := S.Z₀ * (Real.sqrt (2 / Real.pi) * (∫ s in Ioi (0 : ℝ), ‖canonMarkedDeriv S.C p q s‖)) * (Real.sqrt (2 * Real.pi) * Real.sqrt (S.C / (2 * Real.pi * β)))
    refine (((integrable_exp_neg_mul_sq (show 0 < S.C / (2 * β) by have := S.hC; positivity)).integrableOn.mono_set (Ioi_subset_Ioi S.hb₀.le)).const_mul K).mono'
      (((((S.hZ_cont.mono Ioi_subset_Ici_self).div continuousOn_id fun b hb => (S.hb₀.trans hb).ne').aestronglyMeasurable measurableSet_Ioi).mul (hst_cont hL1).aestronglyMeasurable).mul (hst_cont (integrableOn_canonHeatDeriv S.hC hβ)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with b (hb : S.b₀ < b); have hZ := S.hZ_bd b (show b ∈ Ici S.b₀ from hb.le); have hb0 := S.hb₀.trans hb
    have hst_bd : |sineTransform (canonMarkedDeriv S.C p q) b| ≤ Real.sqrt (2 / Real.pi) * ∫ s in Ioi (0 : ℝ), ‖canonMarkedDeriv S.C p q s‖ := by
      unfold sineTransform; rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), ← Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans (setIntegral_mono_on ?_ hL1.norm measurableSet_Ioi fun s _ => ?_)) (Real.sqrt_nonneg _)
      · exact (hL1.norm.mono' ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).aestronglyMeasurable.mul hL1.aestronglyMeasurable) (Eventually.of_forall fun s => by dsimp only [Pi.mul_apply, Function.comp_apply]; rw [Real.norm_eq_abs, abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _))).norm
      · rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)
    have hjt_nn : 0 ≤ ReplicaDirac.jtTrumpet S.C β b := by unfold ReplicaDirac.jtTrumpet; positivity
    rw [sineTransform_canonHeatDeriv S.hC hβ b, Real.norm_eq_abs, abs_mul, abs_mul, abs_div, abs_of_nonneg hZ.1, abs_of_pos hb0, abs_mul, abs_mul, abs_neg, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos hb0, abs_of_nonneg hjt_nn,
      show S.Z_Dir b / b * |sineTransform (canonMarkedDeriv S.C p q) b| * (Real.sqrt (2 * Real.pi) * b * ReplicaDirac.jtTrumpet S.C β b) = S.Z_Dir b * |sineTransform (canonMarkedDeriv S.C p q) b| * (Real.sqrt (2 * Real.pi) * ReplicaDirac.jtTrumpet S.C β b) by field_simp [hb0.ne']]
    unfold ReplicaDirac.jtTrumpet
    exact (mul_le_mul (mul_le_mul hZ.2 hst_bd (abs_nonneg _) S.hZ₀) (le_refl (Real.sqrt (2 * Real.pi) * (Real.sqrt (S.C / (2 * Real.pi * β)) * Real.exp (-S.C * b ^ 2 / (2 * β))))) (by positivity) (mul_nonneg S.hZ₀ (mul_nonneg (Real.sqrt_nonneg _) (setIntegral_nonneg measurableSet_Ioi fun _ _ => norm_nonneg _)))).trans_eq (by dsimp only [K]; rw [show -S.C * b ^ 2 / (2 * β) = -(S.C / (2 * β)) * b ^ 2 by ring]; ring)
  rw [← mul_add, ← integral_add (hpair_int hS hT) (hpair_int hT hS), ← mul_assoc, ← integral_const_mul]; unfold annularCFZ; refine setIntegral_congr_fun measurableSet_Ioi fun b (hb : S.b₀ < b) => ?_
  rw [hp1.2.2.2 b, hp2.2.2.2 b, sineTransform_canonHeatDeriv S.hC hβ b, ← markedCosTransform_eq_primMarkedKernel S.hC hS hT b]
  have hint_pair : ∀ {p q : ℝ} (hp : 0 < p) (hq : 0 < q), IntegrableOn (fun s => Real.cos (b * s) * (Real.exp (-p * diracEnergyS S.C s) * diracPartnerQ S.C q s)) (Ioi 0) volume := fun {p q} hp hq => by
    have hc_prod : Continuous (fun w : ℝ × ℝ => diracRhoS w.2 * diracBareKernelS S.C w.1 w.2 * Real.exp (-q * diracEnergyS S.C w.2)) := ((continuous_diracRhoS.comp continuous_snd).mul (continuous_diracBareKernelS S.hC)).mul (by unfold diracEnergyS; fun_prop)
    refine ((integrable_exp_neg_mul_sq (show 0 < p / (2 * S.C) by have := S.hC; positivity)).integrableOn.const_mul ((Real.pi / (4 * S.C)) * canonZ S.C q)).mono' (((Real.continuous_cos.comp (continuous_const.mul continuous_id)).aestronglyMeasurable).mul ((by unfold diracEnergyS; fun_prop : Continuous _).aestronglyMeasurable.mul hc_prod.aestronglyMeasurable.integral_prod_right')) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s _; have hQ := diracPartnerQ_bounds S.hC hq s; rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg hQ.1]
    exact ((mul_le_of_le_one_left (mul_nonneg (Real.exp_pos _).le hQ.1) (Real.abs_cos_le_one _)).trans (mul_le_mul_of_nonneg_left hQ.2 (Real.exp_pos _).le)).trans_eq (by unfold diracEnergyS; rw [show -(p / (2 * S.C)) * s ^ 2 = -p * (s ^ 2 / (2 * S.C)) by ring]; ring)
  rw [show (fun s => Real.cos (b * s) * (Real.exp (-S_arc * diracEnergyS S.C s) * diracPartnerQ S.C T_arc s + Real.exp (-T_arc * diracEnergyS S.C s) * diracPartnerQ S.C S_arc s)) = fun s => Real.cos (b * s) * (Real.exp (-S_arc * diracEnergyS S.C s) * diracPartnerQ S.C T_arc s) + Real.cos (b * s) * (Real.exp (-T_arc * diracEnergyS S.C s) * diracPartnerQ S.C S_arc s) by ext s; ring, integral_add (hint_pair hS hT) (hint_pair hT hS)]
  have hsq : Real.sqrt (2 / Real.pi) * Real.sqrt (2 * Real.pi) = 2 := by rw [← Real.sqrt_mul (by positivity), show 2 / Real.pi * (2 * Real.pi) = 4 by field_simp [Real.pi_pos.ne']; norm_num]; norm_num
  have hb_ne : b ≠ 0 := (S.hb₀.trans hb).ne'
  set I1 := ∫ s in Ioi (0 : ℝ), Real.cos (b * s) * (Real.exp (-S_arc * diracEnergyS S.C s) * diracPartnerQ S.C T_arc s); set I2 := ∫ s in Ioi (0 : ℝ), Real.cos (b * s) * (Real.exp (-T_arc * diracEnergyS S.C s) * diracPartnerQ S.C S_arc s)
  calc 1 / Real.pi ^ 2 * (Real.pi / 2) * (S.Z_Dir b / b * (-Real.sqrt (2 / Real.pi) * b * I1) * (-Real.sqrt (2 * Real.pi) * b * ReplicaDirac.jtTrumpet S.C β b) + S.Z_Dir b / b * (-Real.sqrt (2 / Real.pi) * b * I2) * (-Real.sqrt (2 * Real.pi) * b * ReplicaDirac.jtTrumpet S.C β b))
      = (Real.sqrt (2 / Real.pi) * Real.sqrt (2 * Real.pi)) / 2 * (b * S.Z_Dir b * ReplicaDirac.jtTrumpet S.C β b * (1 / Real.pi * (I1 + I2))) := by field_simp [Real.pi_pos.ne', hb_ne]
    _ = _ := by rw [hsq]; ring

end MarkedCovarianceLimit

section ReflectingNSAndFK

/-- Paired `k`-th reflecting NS winding image contribution `(-1)^k (G_vac(x + k L) + G_vac((k + 1) L - x))`. -/
def nsPairedSummand (L x : ℝ) (k : ℕ) : ℝ :=
  (-1 : ℝ) ^ k * gVac (x + (k : ℝ) * L) + (-1 : ℝ) ^ k * gVac ((k : ℝ) * L + (L - x))

/-- Midpoint identity `nsPairedSummand L (L/2) k = 2 (-1)^k G_vac((k + 1/2) L)`. -/
theorem nsPairedSummand_midpoint_eq (L : ℝ) (k : ℕ) :
    nsPairedSummand L (L / 2) k = 2 * (-1 : ℝ) ^ k * gVac (((k : ℝ) + 1 / 2) * L) := by
  unfold nsPairedSummand; rw [show L / 2 + (k : ℝ) * L = ((k : ℝ) + 1 / 2) * L by ring, show (k : ℝ) * L + (L - L / 2) = ((k : ℝ) + 1 / 2) * L by ring]; ring

/-- Non-vanishing midpoint witness: for every `L > 0` and `k : ℕ`, `nsPairedSummand L (L / 2) k ≠ 0`. -/
theorem nsPairedSummand_midpoint_ne_zero {L : ℝ} (hL : 0 < L) (k : ℕ) :
    nsPairedSummand L (L / 2) k ≠ 0 := by
  rw [nsPairedSummand_midpoint_eq]
  have hg : 0 < gVac (((k : ℝ) + 1 / 2) * L) := by unfold gVac; exact div_pos one_pos (mul_pos (by positivity) (Real.sinh_pos_iff.mpr (by positivity)))
  exact mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero k (by norm_num))) hg.ne'

/-- Summability of the reflecting NS winding tail `k ↦ nsPairedSummand L x (k + 1)`. -/
theorem summable_ns_winding_tail {b₀ L x : ℝ} (hb₀ : 0 < b₀) (hL : b₀ ≤ L) (hx0 : 0 < x) (hxL : x < L) :
    Summable (fun k : ℕ => nsPairedSummand L x (k + 1)) := by
  have hL0 : 0 < L := lt_of_lt_of_le hb₀ hL
  have h1m_b : 0 < 1 - Real.exp (-b₀) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hr_lt : Real.exp (-L / 2) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hgeom : Summable (fun k : ℕ => (1 / (Real.pi * (1 - Real.exp (-b₀)))) * (Real.exp (-L / 2)) ^ (k + 1)) :=
    ((summable_geometric_of_lt_one (Real.exp_pos _).le hr_lt).comp_injective Nat.succ_injective).mul_left _
  refine Summable.of_norm_bounded hgeom fun k => ?_
  have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
  have hbd : ∀ u : ℝ, L ≤ u → gVac u ≤ (1 / (2 * Real.pi * (1 - Real.exp (-b₀)))) * Real.exp (-u / 2) := fun u hu => by
    have hu0 : 0 < u := lt_of_lt_of_le hL0 hu
    have hsh : (1 - Real.exp (-b₀)) * Real.exp (u / 2) / 2 ≤ Real.sinh (u / 2) := by
      rw [Real.sinh_eq]
      have h3 : Real.exp (-u / 2) ≤ Real.exp (-b₀) * Real.exp (u / 2) := by
        rw [show Real.exp (-u / 2) = Real.exp (-u) * Real.exp (u / 2) by rw [← Real.exp_add]; congr 1; ring]
        exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le
      linarith [show Real.exp (-(u / 2)) = Real.exp (-u / 2) by congr 1; ring]
    unfold gVac
    refine (div_le_div_of_nonneg_left zero_le_one (by positivity) (mul_le_mul_of_nonneg_left hsh (by positivity))).trans_eq ?_
    rw [show 1 / (4 * Real.pi * ((1 - Real.exp (-b₀)) * Real.exp (u / 2) / 2)) =
      (1 / (2 * Real.pi * (1 - Real.exp (-b₀)))) * (1 / Real.exp (u / 2)) by field_simp [Real.pi_pos.ne', h1m_b.ne', (Real.exp_pos (u / 2)).ne']; norm_num]
    congr 1; rw [div_eq_iff (Real.exp_pos (u / 2)).ne', mul_comm, ← Real.exp_add, show u / 2 + -u / 2 = 0 by ring, Real.exp_zero]
  have hterm : ∀ u : ℝ, ((k + 1 : ℕ) : ℝ) * L ≤ u → |(-1 : ℝ) ^ (k + 1) * gVac u| ≤ (1 / (2 * Real.pi * (1 - Real.exp (-b₀)))) * (Real.exp (-L / 2)) ^ (k + 1) := fun u hu => by
    have hpos : 0 < gVac u := by unfold gVac; exact div_pos one_pos (mul_pos (by positivity) (Real.sinh_pos_iff.mpr (by nlinarith)))
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos hpos]
    exact (hbd u (by nlinarith)).trans (mul_le_mul_of_nonneg_left (by rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.mpr (by nlinarith)) (by positivity))
  rw [Real.norm_eq_abs]; unfold nsPairedSummand
  exact ((abs_add_le _ _).trans (add_le_add (hterm _ (by nlinarith)) (hterm _ (by nlinarith)))).trans_eq (by field_simp [Real.pi_pos.ne', h1m_b.ne']; ring)

/-- Infinite reflecting NS winding tail bound `|∑' k, nsPairedSummand L x (k + 1)| ≤ d₀(b₀) e^{-L/2}`. -/
theorem abs_tsum_ns_winding_tail_le {b₀ L x : ℝ} (hb₀ : 0 < b₀) (hL : b₀ ≤ L) (hx0 : 0 < x) (hxL : x < L) :
    |∑' k : ℕ, nsPairedSummand L x (k + 1)| ≤ nsImageTailBound b₀ * Real.exp (-L / 2) := by
  refine le_of_tendsto (summable_ns_winding_tail hb₀ hL hx0 hxL).hasSum.tendsto_sum_nat.abs (Eventually.of_forall fun K => ?_)
  have hIcc : ∑ k ∈ Finset.range K, nsPairedSummand L x (k + 1) =
      ∑ k ∈ Finset.Icc 1 K, ((-1 : ℝ) ^ k * gVac (x + (k : ℝ) * L) + (-1 : ℝ) ^ k * gVac ((k : ℝ) * L + (L - x))) := by
    induction K with
    | zero => simp
    | succ m ih =>
      have hI : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [Finset.sum_range_succ, hI, Finset.sum_insert (by simp), ih, add_comm]; rfl
  rw [hIcc]; exact ns_winding_tail_sum_le hb₀ hL hx0 hxL K

/-- Positive FK boundary-particle measure integration: derives
`|M_geo - primMarkedKernel C L S T| ≤ windingErrorConst C b₀ (S + T) * jtTrumpet C (S + T) L`. -/
theorem abs_prim_sub_geo_from_fk {C b₀ L S T M_geo : ℝ} {μ_fk : Measure ℝ}
    (hC : 0 < C) (hb₀ : 0 < b₀) (hL : b₀ ≤ L) (hS : 0 < S) (hT : 0 < T)
    (hμ_fin : μ_fk (Ioo 0 L) ≠ ⊤) (hμ_mass : μ_fk.real (Ioo 0 L) ≤ fkMassBound C L S T)
    (hM_eq : M_geo - primMarkedKernel C L S T = ∫ x in Ioo 0 L, (∑' k : ℕ, nsPairedSummand L x (k + 1)) ∂μ_fk) :
    |M_geo - primMarkedKernel C L S T| ≤ windingErrorConst C b₀ (S + T) * ReplicaDirac.jtTrumpet C (S + T) L := by
  have hL0 : 0 < L := lt_of_lt_of_le hb₀ hL
  rw [abs_sub_comm]; refine abs_prim_sub_geo_le hC hb₀ hL0 hS hT hμ_mass ?_; rw [abs_sub_comm, hM_eq, ← Real.norm_eq_abs]
  let g_k : ℕ → ℝ → ℝ := fun k x => nsPairedSummand L x (k + 1)
  have hmeas_k : ∀ k : ℕ, AEStronglyMeasurable (g_k k) (μ_fk.restrict (Ioo 0 L)) := fun k => by
    have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hc_g : ContinuousOn (g_k k) (Ioo (0 : ℝ) L) := by
      unfold g_k nsPairedSummand gVac
      refine (continuousOn_const.mul (continuousOn_const.div (by fun_prop : Continuous fun x : ℝ => 4 * Real.pi * Real.sinh ((x + ((k + 1 : ℕ) : ℝ) * L) / 2)).continuousOn
        fun x hx => (mul_pos (by positivity) (Real.sinh_pos_iff.mpr (by nlinarith [hx.1]))).ne')).add
        (continuousOn_const.mul (continuousOn_const.div (by fun_prop : Continuous fun x : ℝ => 4 * Real.pi * Real.sinh ((((k + 1 : ℕ) : ℝ) * L + (L - x)) / 2)).continuousOn
        fun x hx => (mul_pos (by positivity) (Real.sinh_pos_iff.mpr (by nlinarith [hx.2]))).ne'))
    exact hc_g.aestronglyMeasurable measurableSet_Ioo
  have hmeas : AEStronglyMeasurable (fun x => ∑' k : ℕ, nsPairedSummand L x (k + 1)) (μ_fk.restrict (Ioo 0 L)) :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun N => Finset.aestronglyMeasurable_sum (Finset.range N) fun k _ => hmeas_k k)
      ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun x hx => by
        simp_rw [Finset.sum_apply]; exact (summable_ns_winding_tail hb₀ hL hx.1 hx.2).hasSum.tendsto_sum_nat))
  have hint_c : IntegrableOn (fun _ : ℝ => nsImageTailBound b₀ * Real.exp (-L / 2)) (Ioo 0 L) μ_fk := integrableOn_const (hs := hμ_fin)
  have hint_f : IntegrableOn (fun x => ∑' k : ℕ, nsPairedSummand L x (k + 1)) (Ioo 0 L) μ_fk :=
    hint_c.mono' hmeas ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun x hx => by rw [Real.norm_eq_abs]; exact abs_tsum_ns_winding_tail_le hb₀ hL hx.1 hx.2))
  calc ‖∫ x in Ioo 0 L, (∑' k : ℕ, nsPairedSummand L x (k + 1)) ∂μ_fk‖
      ≤ ∫ x in Ioo 0 L, ‖∑' k : ℕ, nsPairedSummand L x (k + 1)‖ ∂μ_fk := norm_integral_le_integral_norm _
    _ ≤ ∫ _ in Ioo 0 L, nsImageTailBound b₀ * Real.exp (-L / 2) ∂μ_fk :=
        setIntegral_mono_on hint_f.norm hint_c measurableSet_Ioo fun x hx => by rw [Real.norm_eq_abs]; exact abs_tsum_ns_winding_tail_le hb₀ hL hx.1 hx.2
    _ = nsImageTailBound b₀ * Real.exp (-L / 2) * μ_fk.real (Ioo 0 L) := by rw [setIntegral_const, smul_eq_mul, mul_comm]

end ReflectingNSAndFK

section EndToEndApplication

variable {SpinSection : Type*}

/-- **End-to-End Physical Staged Collision Application:**
from a single `PhysicalSourceSequence S` together with positive reflecting-NS/FK winding measures
`μ_fk`, thick-moduli handle data `(D_int, H_int, P₀, P₁)`, and a matching full-domain gravitational
source `G` on positive real arcs (with all five finite-head coefficient limits and the uniform
winding error bound derived internally):
1. (Stage 1, `D → ∞` at fixed `k` and `(S, T)`) the finite-head own ratio converges to `ownCoeff`;
2. (Stage 2, `k → ∞` at fixed `(S, T)`) `ownCoeff` converges to `J_co_real S T`;
3. (Stage 3, `T ↓ 0` in both ordered orientations `(B - T, T)` and `(T, B - T)`)
   `T (J_grav_full G - J_co_real)` converges to the normalized handle residue. -/
theorem physical_staged_collision_application
    (S : PhysicalSourceSequence)
    {β B K η : ℝ} (hβ : 0 < β) (hB : 0 < B) (hK : 0 ≤ K) (hη : 0 ≤ η)
    {D_int P₀ P₁ : ℝ → ℝ} {M_geo H_int : ℝ → ℝ → ℝ → ℝ} {μ_fk : ℝ → ℝ → ℝ → Measure ℝ}
    (hM_meas : ∀ S_arc T_arc : ℝ, 0 < S_arc → 0 < T_arc → AEStronglyMeasurable (fun b => M_geo b S_arc T_arc) (volume.restrict (Ioi S.b₀)))
    (hμ_fin : ∀ L ∈ Ioi S.b₀, ∀ S_arc T_arc : ℝ, 0 < S_arc → 0 < T_arc → S_arc + T_arc = B → μ_fk L S_arc T_arc (Ioo 0 L) ≠ ⊤)
    (hμ_mass : ∀ L ∈ Ioi S.b₀, ∀ S_arc T_arc : ℝ, 0 < S_arc → 0 < T_arc → S_arc + T_arc = B →
      (μ_fk L S_arc T_arc).real (Ioo 0 L) ≤ fkMassBound S.C L S_arc T_arc)
    (hM_fk : ∀ L ∈ Ioi S.b₀, ∀ S_arc T_arc : ℝ, 0 < S_arc → 0 < T_arc → S_arc + T_arc = B →
      M_geo L S_arc T_arc - primMarkedKernel S.C L S_arc T_arc =
        ∫ x in Ioo 0 L, (∑' k : ℕ, nsPairedSummand L x (k + 1)) ∂(μ_fk L S_arc T_arc))
    (hP₀_nn : ∀ L ∈ Ioi S.b₀, 0 ≤ P₀ L) (hP₁_nn : ∀ L ∈ Ioi S.b₀, 0 ≤ P₁ L)
    (hP_bd : ∀ L ∈ Ioi S.b₀, P₀ L + P₁ L ≤ K * ReplicaDirac.wpVolume11 L * Real.exp (η * L))
    (hD_meas : AEStronglyMeasurable D_int (volume.restrict (Ioi S.b₀)))
    (hD_bd : ∀ L ∈ Ioi S.b₀, |D_int L| ≤ P₀ L)
    (hH_meas : ∀ S_arc T_arc : ℝ, 0 < S_arc → 0 < T_arc → AEStronglyMeasurable (fun L => H_int L S_arc T_arc) (volume.restrict (Ioi S.b₀)))
    (hH_decomp : ∀ L ∈ Ioi S.b₀, ∀ S_arc T_arc : ℝ, 0 < S_arc → 0 < T_arc → S_arc + T_arc = B →
      |H_int L S_arc T_arc - D_int L * M_geo L S_arc T_arc| ≤ P₁ L * fkMassBound S.C L S_arc T_arc)
    (G : ReplicaDirac.IndependentDiracGeometricSource SpinSection)
    (hC_eq : G.C₁ = S.C) (hb₀_eq : G.b₀ = S.b₀) (hβ_eq : G.β = β) (hZ₁_eq : G.Z₁ = (canonZ S.C β : ℂ))
    (hF₀_eq : ∀ S_arc T_arc : ℝ, 0 < S_arc → 0 < T_arc → G.F₀ (S_arc : ℂ) (T_arc : ℂ) = (diracBaseF0 S.C S_arc T_arc : ℂ))
    (hD_eq : ∀ L ∈ Ioi S.b₀, G.D_int G.σ L = (D_int L : ℂ))
    (hZ_eq : ∀ b ∈ Ioi S.b₀, G.Z_dirac b = (S.Z_Dir b : ℂ))
    (hH_eq : ∀ L ∈ Ioi S.b₀, ∀ S_arc T_arc : ℝ, 0 < S_arc → 0 < T_arc → G.H_int G.σ L (S_arc : ℂ) (T_arc : ℂ) = (H_int L S_arc T_arc : ℂ))
    (hM_eq : ∀ b ∈ Ioi S.b₀, ∀ S_arc T_arc : ℝ, 0 < S_arc → 0 < T_arc → G.M_geo b (S_arc : ℂ) (T_arc : ℂ) = (M_geo b S_arc T_arc : ℂ)) :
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
        D.J_co_real T (B - T))) (𝓝[>] 0) (𝓝 (D.normalizedResidue : ℂ)) := by
  intro D
  have hMatch : GeometricConsumerMatch D G := ⟨hC_eq, hb₀_eq, hβ_eq, hZ₁_eq, hF₀_eq, hD_eq, hZ_eq, hH_eq, hM_eq⟩
  exact staged_physical_collision_return D G hMatch S.toPhysicalData S.he_cont S.hEq_cont
    (S.physicalZBase_tendsto_canonZ hβ)
    (fun S_arc T_arc hS hT => physicalFBase_tendsto_diracBaseF0 S hS hT)
    (fun S_arc T_arc hS hT => physicalQMat_sum_tendsto_featureMean S hS hT)
    (fun S_arc T_arc hS hT => physicalLRow_mul_VRow_sum_tendsto_annularCFZ S hβ hS hT)
    (physicalVRow_sq_sum_tendsto_annularCZZPair S hβ)

end EndToEndApplication

end SixBirdsBH.Replica.Gravitational.ReplicaCoMoving
