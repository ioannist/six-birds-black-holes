import SixBirdsBH.Replica.Gravitational.ReplicaThermalStrictness
import SixBirdsBH.Replica.Gravitational.ReplicaDoubleCapPrimitive

/-!
# Complex Arc Transfer for Physical Co-Moving Receiving Functionals

Establishes local uniform holomorphic convergence of the finite-head physical co-moving source
on the positive-arc strip `U = {α ∈ ℂ : -2 a < Re α < β + 2 a}` via `vitali_on_arcStrip`:

1. `Eq_nonneg_on_Icc`, `featC`, `featRow`, `featMass`, and `laplace_fubini_prod`:
   unified Laplace factorization of `physicalFBase`, `physicalLRow`, and `physicalQMat` (retaining
   the deterministic tail `physicalAtt`, cross blocks `physicalUwt`/`physicalUtw`, and common
   cutoff `S.commonCutoff k`), yielding holomorphy (`differentiableOn_physicalRows_arcStrip`) and
   the `k`-uniform bound `norm_physicalFBase_uniform_le`.
2. `physical_signed_row_interior_complex`, `finiteSineCoeffC`, `weightedSineBilinearC`,
   `norm_weightedSineBilinearC_le`, `deformedFeatureDerivC`, and `norm_sum_featRow_mul_le`:
   complex interior Ward integration by parts, uniform Bessel operator norm, and a unified
   feature-row bilinear bound discharging `norm_physicalQMat_sum_uniform_le` and
   `norm_physicalLRow_VRow_sum_uniform_le`.
3. `physical_complex_arc_transfer`:
   Vitali local uniform holomorphic convergence of `F_k → F₀_hol` and `J_k → J_co_hol` on
   `arcStrip a β`, agreement with `diracBaseF0` and `D.J_co_real` on `Ioo (-2 a) (β + 2 a)`,
   and literal `ReplicaDirac.doubleCapIntegral` convergence at every real physical time `t : ℝ`.
-/

noncomputable section

namespace SixBirdsBH.Replica.Gravitational.ReplicaCoMoving

open Filter Topology MeasureTheory Set Metric PhysicalSourceSequence
open scoped BigOperators

/-! ### Section 1: Nonnegativity, Laplace Features, and Unified Factorization -/

section LaplaceAndHolomorphy

lemma Eq_nonneg_on_Icc (S : PhysicalSourceSequence) (k : ℕ) {x : ℝ}
    (hx : x ∈ Icc (-(S.a_raw k)) (S.a_raw k)) : 0 ≤ S.E_q k x := by
  have hioo : ∀ y ∈ Ioo (-(S.a_raw k)) (S.a_raw k), 0 ≤ S.E_q k y := fun y hy => by
    have ha := S.ha_raw k; have hm := mesh_pos k
    have hdiv : y / S.a_raw k ∈ Ioo (-1 : ℝ) 1 := ⟨(lt_div_iff₀ ha).mpr (by linarith [hy.1]), (div_lt_iff₀ ha).mpr (by linarith [hy.2])⟩
    set s : ℝ := Real.arccos (y / S.a_raw k) / mesh k
    have hcos : S.a_raw k * Real.cos (mesh k * s) = y := by
      dsimp only [s]; rw [mul_div_cancel₀ _ hm.ne', Real.cos_arccos hdiv.1.le hdiv.2.le, mul_div_cancel₀ _ ha.ne']
    have hlb := S.hE_lb k s ⟨div_pos (Real.arccos_pos.mpr hdiv.2) hm, div_lt_div_of_pos_right (Real.arccos_lt_pi.mpr hdiv.1) hm⟩
    unfold mesh at hcos; rw [hcos] at hlb; exact le_trans (by have := S.hc_star; positivity) hlb
  have hcl : x ∈ closure (Ioo (-(S.a_raw k)) (S.a_raw k)) := by rw [closure_Ioo (by linarith [S.ha_raw k])]; exact hx
  rcases mem_closure_iff_seq_limit.mp hcl with ⟨u, hu_mem, hu_lim⟩
  exact ge_of_tendsto' (((S.hEq_cont k) x hx).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu_lim
    (Eventually.of_forall fun n => Ioo_subset_Icc_self (hu_mem n)))) fun n => hioo (u n) (hu_mem n)

/-- Complex Laplace feature function, feature row, and feature mass. -/
def featC (S : PhysicalSourceSequence) (k : ℕ) (z : ℂ) (γ : ℝ) (x : ℝ) : ℂ :=
  ((Real.exp (-γ * diracX S.C (S.e_canon k x)) : ℝ) : ℂ) * Complex.exp (-z * (S.E_q k x : ℂ))

def featRow (S : PhysicalSourceSequence) (k : ℕ) (z : ℂ) (γ : ℝ) (n : (S.toPhysicalData k).I) : ℂ :=
  let P := S.toPhysicalData k
  ((modeAmplitude P.W n.1 : ℝ) : ℂ) *
    ∫ x in (-P.a_raw)..P.a_raw, featC S k z γ x * ((physicalQn P.a_raw P.r P.h_q P.χ n.1 x * P.r x : ℝ) : ℂ)

private def featTail (S : PhysicalSourceSequence) (k : ℕ) (z : ℂ) (γ : ℝ) : ℂ :=
  ∫ E in Ioi (S.L_cut k), ((diracRho S.C E * Real.exp (-γ * diracX S.C E) : ℝ) : ℂ) * Complex.exp (-z * (E : ℂ))

def featMass (S : PhysicalSourceSequence) (k : ℕ) (z : ℂ) (γ : ℝ) : ℂ :=
  let P := S.toPhysicalData k
  (P.m : ℂ) * (∫ y in (-P.a_raw)..P.a_raw, featC S k z γ y * (P.r y : ℂ)) + featTail S k z γ

private lemma physicalZBase_re_eq (S : PhysicalSourceSequence) (k : ℕ) (p : ℝ) :
    ((S.toPhysicalData k).physicalZBase p).re =
      (S.toPhysicalData k).m * (∫ x in (-(S.a_raw k))..(S.a_raw k), Real.exp (-p * S.E_q k x) * S.r k x) +
        ∫ E in Ioi (S.L_cut k), diracRho S.C E * Real.exp (-p * E) := by
  unfold PhysicalCoMovingDensityData.physicalZBase FiniteHeadDensitySource.scalarTrace
  rw [Complex.ofReal_re]; congr 1; congr 1; refine intervalIntegral.integral_congr fun x _ => ?_
  rw [(S.toPhysicalData k).toFiniteHeadDensitySource.perturbedDensity_small_D
    (S.toPhysicalData k).toFiniteHeadDensitySource.one_le_activeThreshold]; rfl

private lemma norm_featC_le (S : PhysicalSourceSequence) (k : ℕ) {p γ x : ℝ} {z : ℂ} (hγ : 0 ≤ γ) (hz : p ≤ z.re)
    (hx : x ∈ Icc (-(S.a_raw k)) (S.a_raw k)) : ‖featC S k z γ x‖ ≤ Real.exp (-γ) * Real.exp (-p * S.E_q k x) := by
  unfold featC; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_mul (Real.exp_le_exp.mpr (by nlinarith [one_le_diracX S.C (S.e_canon k x)]))
    (ReplicaDirac.norm_cexp_neg_le hz (Eq_nonneg_on_Icc S k hx)) (norm_nonneg _) (Real.exp_pos _).le

private lemma continuousOn_featC (S : PhysicalSourceSequence) (k : ℕ) (z : ℂ) (γ : ℝ) :
    ContinuousOn (featC S k z γ) (Icc (-(S.a_raw k)) (S.a_raw k)) :=
  (Complex.continuous_ofReal.comp_continuousOn (Real.continuous_exp.comp_continuousOn
    (continuousOn_const.mul ((continuous_diracX S.C).comp_continuousOn (S.he_cont k))))).mul
    (Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn (S.hEq_cont k))))

private lemma featTail_pt_le (S : PhysicalSourceSequence) (k : ℕ) {p γ E : ℝ} {z : ℂ} (hγ : 0 ≤ γ) (hz : p ≤ z.re) (hE : E ∈ Ioi (S.L_cut k)) :
    ‖((diracRho S.C E * Real.exp (-γ * diracX S.C E) : ℝ) : ℂ) * Complex.exp (-z * (E : ℂ))‖ ≤ Real.exp (-γ) * (diracRho S.C E * Real.exp (-p * E)) := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (diracRho_nonneg S.hC.le) (Real.exp_pos _).le)]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (show -γ * diracX S.C E ≤ -γ by nlinarith [one_le_diracX S.C E])) (diracRho_nonneg S.hC.le))
    (ReplicaDirac.norm_cexp_neg_le hz (le_of_lt (lt_trans (S.hL_cut k) hE))) (norm_nonneg _) (mul_nonneg (diracRho_nonneg S.hC.le) (Real.exp_pos _).le)).trans_eq (by ring)

private lemma featTail_meas (S : PhysicalSourceSequence) (z : ℂ) (γ : ℝ) :
    Continuous (fun E : ℝ => ((diracRho S.C E * Real.exp (-γ * diracX S.C E) : ℝ) : ℂ) * Complex.exp (-z * (E : ℂ))) :=
  (Complex.continuous_ofReal.comp ((by unfold diracRho; fun_prop : Continuous _).mul
    (Real.continuous_exp.comp (continuous_const.mul (continuous_diracX S.C))))).mul (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))

private lemma norm_featTail_le (S : PhysicalSourceSequence) (k : ℕ) {p γ : ℝ} {z : ℂ} (hp : 0 < p) (hγ : 0 ≤ γ) (hz : p ≤ z.re) :
    ‖featTail S k z γ‖ ≤ Real.exp (-γ) * ∫ E in Ioi (S.L_cut k), diracRho S.C E * Real.exp (-p * E) := by
  have hdom := (integrableOn_diracRho_exp_tail S.hC hp (S.hL_cut k)).const_mul (Real.exp (-γ))
  have hpt : ∀ E ∈ Ioi (S.L_cut k), _ := fun E hE => featTail_pt_le S k hγ hz hE
  refine (norm_integral_le_integral_norm _).trans <| (setIntegral_mono_on
    (hdom.mono' (featTail_meas S z γ).aestronglyMeasurable ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall hpt))).norm
    hdom measurableSet_Ioi hpt).trans_eq (integral_const_mul _ _)

private lemma continuousOn_featTail_Ioi (S : PhysicalSourceSequence) (k : ℕ) {p : ℝ} {z : ℂ} (hp : 0 < p) (hz : p ≤ z.re) :
    ContinuousOn (fun γ => featTail S k z γ) (Ioi 0) :=
  continuousOn_of_dominated (μ := volume.restrict (Ioi (S.L_cut k))) (bound := fun E => diracRho S.C E * Real.exp (-p * E))
    (fun γ _ => (featTail_meas S z γ).aestronglyMeasurable)
    (fun γ (hγ : 0 < γ) => (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun E hE =>
      (featTail_pt_le S k hγ.le hz hE).trans (by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr (by linarith : -γ ≤ 0)) (mul_nonneg (diracRho_nonneg S.hC.le) (Real.exp_pos _).le))))
    (integrableOn_diracRho_exp_tail S.hC hp (S.hL_cut k))
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun E _ =>
      ((Complex.continuous_ofReal.comp (continuous_const.mul (Real.continuous_exp.comp (continuous_id.neg.mul continuous_const)))).mul continuous_const).continuousOn))

private lemma featInt_Ioi_ok (S : PhysicalSourceSequence) (k : ℕ) {g : ℝ → ℂ} (hg : ContinuousOn g (Icc (-(S.a_raw k)) (S.a_raw k))) :
    ∃ C₁, 0 ≤ C₁ ∧ ∀ {z : ℂ}, 0 ≤ z.re → ContinuousOn (fun γ => ∫ x in (-(S.a_raw k))..(S.a_raw k), featC S k z γ x * g x) (Ioi 0) ∧
      ∀ γ ∈ Ioi (0 : ℝ), ‖∫ x in (-(S.a_raw k))..(S.a_raw k), featC S k z γ x * g x‖ ≤ C₁ * Real.exp (-γ) := by
  have hle : -(S.a_raw k) ≤ S.a_raw k := by linarith [S.ha_raw k]
  obtain ⟨Mg, hMg⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  set M := max Mg 0; have hM : 0 ≤ M := le_max_right _ _
  refine ⟨2 * S.a_raw k * M, by have := S.ha_raw k; positivity, fun {z} hz => ⟨?_, fun γ (hγ : 0 < γ) => ?_⟩⟩
  · refine (continuousOn_of_dominated (μ := volume.restrict (Ioc (-(S.a_raw k)) (S.a_raw k))) (F := fun γ x => featC S k z γ x * g x) (bound := fun _ => M)
      (fun γ _ => (((continuousOn_featC S k z γ).mul hg).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
      (fun γ (hγ : 0 < γ) => (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun x hx => by
        change ‖featC S k z γ x * g x‖ ≤ M; rw [norm_mul]
        have hf : ‖featC S k z γ x‖ ≤ 1 := (by simpa using norm_featC_le S k (p := 0) hγ.le hz (Ioc_subset_Icc_self hx) : ‖featC S k z γ x‖ ≤ Real.exp (-γ)).trans (Real.exp_le_one_iff.mpr (by linarith))
        simpa only [one_mul] using mul_le_mul hf ((hMg x (Ioc_subset_Icc_self hx)).trans (le_max_left Mg 0)) (norm_nonneg _) zero_le_one))
      (integrableOn_const (hs := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne))
      ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun x _ =>
        (((Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_id.neg.mul continuous_const))).mul continuous_const).mul continuous_const).continuousOn))).congr
      fun _ _ => intervalIntegral.integral_of_le hle
  · have hi := intervalIntegral.norm_integral_le_of_norm_le_const (a := -(S.a_raw k)) (b := S.a_raw k) (f := fun x => featC S k z γ x * g x) (C := Real.exp (-γ) * M) fun x hx => by
      rw [Set.uIoc_of_le hle] at hx; have hxc := Ioc_subset_Icc_self hx; rw [norm_mul]
      exact mul_le_mul (by simpa using norm_featC_le S k (p := 0) hγ.le hz hxc) ((hMg x hxc).trans (le_max_left Mg 0)) (norm_nonneg _) (Real.exp_pos _).le
    rw [show |S.a_raw k - -(S.a_raw k)| = 2 * S.a_raw k by rw [sub_neg_eq_add, abs_of_pos (by linarith [S.ha_raw k])]; ring] at hi; exact hi.trans_eq (by ring)

private lemma featRow_Ioi_ok (S : PhysicalSourceSequence) (k : ℕ) (n : (S.toPhysicalData k).I) :
    ∃ Cn, 0 ≤ Cn ∧ ∀ {z : ℂ}, 0 ≤ z.re → ContinuousOn (fun γ => featRow S k z γ n) (Ioi 0) ∧ ∀ γ ∈ Ioi (0 : ℝ), ‖featRow S k z γ n‖ ≤ Cn * Real.exp (-γ) := by
  have hqr : ContinuousOn (fun x => ((physicalQn (S.toPhysicalData k).a_raw (S.toPhysicalData k).r (S.toPhysicalData k).h_q (S.toPhysicalData k).χ n.1 x * (S.toPhysicalData k).r x : ℝ) : ℂ)) (Icc (-(S.a_raw k)) (S.a_raw k)) :=
    Complex.continuous_ofReal.comp_continuousOn (((S.toPhysicalData k).physicalQn_continuousOn ((S.toPhysicalData k).hI_pos n.1 n.2)).mul (S.toPhysicalData k).hr_cont)
  rcases featInt_Ioi_ok S k hqr with ⟨C1, hC1, hok⟩
  refine ⟨|modeAmplitude (S.toPhysicalData k).W n.1| * C1, by positivity, fun {z} hz => ⟨continuousOn_const.mul (hok hz).1, fun γ hγ => ?_⟩⟩
  unfold featRow; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]; exact (mul_le_mul_of_nonneg_left ((hok hz).2 γ hγ) (abs_nonneg _)).trans_eq (by ring)

private lemma norm_featMass_le (S : PhysicalSourceSequence) (k : ℕ) {p γ : ℝ} {z : ℂ} (hp : 0 < p) (hγ : 0 ≤ γ) (hz : p ≤ z.re) :
    ‖featMass S k z γ‖ ≤ Real.exp (-γ) * ((S.toPhysicalData k).physicalZBase p).re := by
  have hle : -(S.a_raw k) ≤ S.a_raw k := by linarith [S.ha_raw k]
  have h1 : ‖∫ y in (-(S.a_raw k))..(S.a_raw k), featC S k z γ y * (S.r k y : ℂ)‖ ≤ Real.exp (-γ) * ∫ y in (-(S.a_raw k))..(S.a_raw k), Real.exp (-p * S.E_q k y) * S.r k y := by
    have hcont := (continuousOn_featC S k z γ).mul (Complex.continuous_ofReal.comp_continuousOn (S.hr_cont k))
    have hwin : IntervalIntegrable (fun y => Real.exp (-p * S.E_q k y) * S.r k y) volume (-(S.a_raw k)) (S.a_raw k) :=
      ((Real.continuous_exp.comp_continuousOn (continuousOn_const.mul (S.hEq_cont k))).mul (S.hr_cont k)).intervalIntegrable_of_Icc hle
    refine (intervalIntegral.norm_integral_le_integral_norm hle).trans <| (intervalIntegral.integral_mono_on hle (hcont.norm.intervalIntegrable_of_Icc (μ := volume) hle) (hwin.const_mul _) fun y hy => ?_).trans_eq (intervalIntegral.integral_const_mul _ _)
    dsimp only [Pi.mul_apply, Function.comp_apply]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (S.hr_nonneg k y hy)]; exact (mul_le_mul_of_nonneg_right (norm_featC_le S k hγ hz hy) (S.hr_nonneg k y hy)).trans_eq (by ring)
  unfold featMass; rw [physicalZBase_re_eq]; refine (norm_add_le _ _).trans ?_; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (S.toPhysicalData k).hm.le]
  exact (add_le_add (mul_le_mul_of_nonneg_left h1 (S.toPhysicalData k).hm.le) (norm_featTail_le S k hp hγ hz)).trans_eq (by ring)

private lemma continuousOn_featMass_Ioi (S : PhysicalSourceSequence) (k : ℕ) {p : ℝ} {z : ℂ} (hp : 0 < p) (hz : p ≤ z.re) :
    ContinuousOn (fun γ => featMass S k z γ) (Ioi 0) :=
  (continuousOn_const.mul ((featInt_Ioi_ok S k (g := fun y => (S.r k y : ℂ)) (Complex.continuous_ofReal.comp_continuousOn (S.hr_cont k))).choose_spec.2 (hp.le.trans hz)).1).add (continuousOn_featTail_Ioi S k hp hz)

/-- **Generic Laplace Fubini Factorization for `diracBareKernel`.** -/
private lemma laplace_fubini_prod {C : ℝ} (hC : 0 < C) {μ₁ μ₂ : Measure ℝ} [SFinite μ₁] [SFinite μ₂]
    {e₁ e₂ : ℝ → ℝ} {g₁ g₂ : ℝ → ℂ} {B₁ B₂ : ℝ → ℝ}
    (he₁ : AEStronglyMeasurable e₁ μ₁) (he₂ : AEStronglyMeasurable e₂ μ₂)
    (hg₁ : AEStronglyMeasurable g₁ μ₁) (hg₂ : AEStronglyMeasurable g₂ μ₂)
    (hB₁ : Integrable B₁ μ₁) (hB₂ : Integrable B₂ μ₂)
    (hbd₁ : ∀ᵐ x ∂μ₁, ‖g₁ x‖ ≤ B₁ x) (hbd₂ : ∀ᵐ y ∂μ₂, ‖g₂ y‖ ≤ B₂ y) :
    ∫ x, ∫ y, ((diracBareKernel C (e₁ x) (e₂ y) : ℝ) : ℂ) * g₁ x * g₂ y ∂μ₂ ∂μ₁ =
      ((Real.pi / (2 * C) : ℝ) : ℂ) * ∫ γ in Ioi (0 : ℝ),
        (∫ x, ((Real.exp (-γ * diracX C (e₁ x)) : ℝ) : ℂ) * g₁ x ∂μ₁) *
        (∫ y, ((Real.exp (-γ * diracX C (e₂ y)) : ℝ) : ℂ) * g₂ y ∂μ₂) := by
  set μ_γ := volume.restrict (Ioi (0 : ℝ))
  let F : ℝ → ℝ × ℝ → ℂ := fun γ xy =>
    (((Real.exp (-γ * diracX C (e₁ xy.1)) : ℝ) : ℂ) * g₁ xy.1) *
    (((Real.exp (-γ * diracX C (e₂ xy.2)) : ℝ) : ℂ) * g₂ xy.2)
  have hF_meas : AEStronglyMeasurable (Function.uncurry F) (μ_γ.prod (μ₁.prod μ₂)) := by
    have hγm : AEStronglyMeasurable (fun q : ℝ × (ℝ × ℝ) => q.1) (μ_γ.prod (μ₁.prod μ₂)) := continuous_fst.aestronglyMeasurable
    exact ((Complex.continuous_ofReal.comp_aestronglyMeasurable
      (Real.continuous_exp.comp_aestronglyMeasurable (hγm.neg.mul ((continuous_diracX C).comp_aestronglyMeasurable ((he₁.comp_fst (ν := μ₂)).comp_snd (μ := μ_γ)))))).mul
      ((hg₁.comp_fst (ν := μ₂)).comp_snd (μ := μ_γ))).mul
      ((Complex.continuous_ofReal.comp_aestronglyMeasurable
        (Real.continuous_exp.comp_aestronglyMeasurable (hγm.neg.mul ((continuous_diracX C).comp_aestronglyMeasurable ((he₂.comp_snd (μ := μ₁)).comp_snd (μ := μ_γ)))))).mul
        ((hg₂.comp_snd (μ := μ₁)).comp_snd (μ := μ_γ)))
  have hF_int : Integrable (Function.uncurry F) (μ_γ.prod (μ₁.prod μ₂)) := by
    refine ((integrableOn_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0) 0).mul_prod (hB₁.mul_prod hB₂)).mono' hF_meas ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi),
      Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_fst.ae hbd₁),
      Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_snd.ae hbd₂)] with q hγ h1 h2
    have hγ0 : 0 < q.1 := hγ
    dsimp only [Function.uncurry, F]; rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (Real.exp_pos _).le]
    have he1 : Real.exp (-q.1 * diracX C (e₁ q.2.1)) ≤ Real.exp (-q.1) := Real.exp_le_exp.mpr (by nlinarith [one_le_diracX C (e₁ q.2.1)])
    have he2 : Real.exp (-q.1 * diracX C (e₂ q.2.2)) ≤ Real.exp (-q.1) := Real.exp_le_exp.mpr (by nlinarith [one_le_diracX C (e₂ q.2.2)])
    exact (mul_le_mul (mul_le_mul he1 h1 (norm_nonneg _) (Real.exp_pos _).le) (mul_le_mul he2 h2 (norm_nonneg _) (Real.exp_pos _).le)
      (mul_nonneg (Real.exp_pos _).le (norm_nonneg _)) (mul_nonneg (Real.exp_pos _).le ((norm_nonneg _).trans h1))).trans_eq
      (by rw [show Real.exp (-q.1) * B₁ q.2.1 * (Real.exp (-q.1) * B₂ q.2.2) = (Real.exp (-q.1) * Real.exp (-q.1)) * (B₁ q.2.1 * B₂ q.2.2) by ring, ← Real.exp_add]; congr 2; ring)
  rw [setIntegral_congr_fun measurableSet_Ioi fun γ _ => (integral_prod_mul _ _).symm, integral_integral_swap hF_int, ← integral_const_mul]
  have hinner : ∀ xy : ℝ × ℝ, ((Real.pi / (2 * C) : ℝ) : ℂ) * ∫ γ, F γ xy ∂μ_γ =
      ((diracBareKernel C (e₁ xy.1) (e₂ xy.2) : ℝ) : ℂ) * g₁ xy.1 * g₂ xy.2 := fun xy => by
    have hfac : (fun γ => F γ xy) = fun γ => (g₁ xy.1 * g₂ xy.2) * ((Real.exp (-γ * diracX C (e₁ xy.1)) * Real.exp (-γ * diracX C (e₂ xy.2)) : ℝ) : ℂ) := by
      ext γ; dsimp only [F]; push_cast; ring
    have hreal : (∫ γ, ((Real.exp (-γ * diracX C (e₁ xy.1)) * Real.exp (-γ * diracX C (e₂ xy.2)) : ℝ) : ℂ) ∂μ_γ) =
        ((∫ γ, Real.exp (-γ * diracX C (e₁ xy.1)) * Real.exp (-γ * diracX C (e₂ xy.2)) ∂μ_γ : ℝ) : ℂ) := integral_ofReal
    rw [hfac, integral_const_mul, hreal, ← laplace_diracBareKernel_repr (E := e₁ xy.1) (E' := e₂ xy.2) hC]; push_cast; ring
  rw [integral_congr_ae (Eventually.of_forall hinner), integral_prod _
    ((hF_int.swap.integral_prod_left.const_mul ((Real.pi / (2 * C) : ℝ) : ℂ)).congr (Eventually.of_forall hinner))]

private lemma win_fubini_data (S : PhysicalSourceSequence) (k : ℕ) {z : ℂ} {f : ℝ → ℂ}
    (hz : 0 < z.re) (hf : ContinuousOn f (Icc (-(S.a_raw k)) (S.a_raw k))) :
    ∃ M : ℝ, AEStronglyMeasurable (fun x => Complex.exp (-z * (S.E_q k x : ℂ)) * f x) (volume.restrict (Ioc (-(S.a_raw k)) (S.a_raw k))) ∧
      Integrable (fun _ : ℝ => M) (volume.restrict (Ioc (-(S.a_raw k)) (S.a_raw k))) ∧
      ∀ᵐ x ∂(volume.restrict (Ioc (-(S.a_raw k)) (S.a_raw k))), ‖Complex.exp (-z * (S.E_q k x : ℂ)) * f x‖ ≤ M := by
  obtain ⟨Mf, hMf⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  refine ⟨max Mf 0,
    ((((Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn (S.hEq_cont k)))).mul hf).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc),
    integrableOn_const (hs := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne),
    (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun x hx => by
      rw [norm_mul]; have hxc := Ioc_subset_Icc_self hx
      simpa only [one_mul] using mul_le_mul ((ReplicaDirac.norm_cexp_neg_le (p := 0) hz.le (Eq_nonneg_on_Icc S k hxc)).trans (by simp))
        ((hMf x hxc).trans (le_max_left Mf 0)) (norm_nonneg _) zero_le_one)⟩

private lemma tail_fubini_data (S : PhysicalSourceSequence) (k : ℕ) {z : ℂ} (hz : 0 < z.re) :
    AEStronglyMeasurable (fun E : ℝ => (diracRho S.C E : ℂ) * Complex.exp (-z * (E : ℂ))) (volume.restrict (Ioi (S.L_cut k))) ∧
    Integrable (fun E : ℝ => diracRho S.C E * Real.exp (-z.re * E)) (volume.restrict (Ioi (S.L_cut k))) ∧
    ∀ᵐ E ∂(volume.restrict (Ioi (S.L_cut k))), ‖(diracRho S.C E : ℂ) * Complex.exp (-z * (E : ℂ))‖ ≤ diracRho S.C E * Real.exp (-z.re * E) :=
  ⟨((Complex.continuous_ofReal.comp (by unfold diracRho; fun_prop : Continuous _)).mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))).aestronglyMeasurable,
    integrableOn_diracRho_exp_tail S.hC hz (S.hL_cut k),
    (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun E (hE : S.L_cut k < E) => by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (diracRho_nonneg S.hC.le)]
      exact mul_le_mul_of_nonneg_left (ReplicaDirac.norm_cexp_neg_le le_rfl (le_of_lt (lt_trans (S.hL_cut k) hE))) (diracRho_nonneg S.hC.le))⟩

private lemma block_eq_laplace (S : PhysicalSourceSequence) (k : ℕ)
    {S_arc T_arc : ℂ} (hS : 0 < S_arc.re) (hT : 0 < T_arc.re) :
    (∀ {f g : ℝ → ℂ}, ContinuousOn f (Icc (-(S.a_raw k)) (S.a_raw k)) → ContinuousOn g (Icc (-(S.a_raw k)) (S.a_raw k)) →
      ∫ x in (-(S.a_raw k))..(S.a_raw k), ∫ y in (-(S.a_raw k))..(S.a_raw k), (S.toPhysicalData k).physicalKww S_arc T_arc x y * f x * g y =
        ((Real.pi / (2 * S.C) : ℝ) : ℂ) * ∫ γ in Ioi (0 : ℝ),
          (∫ x in (-(S.a_raw k))..(S.a_raw k), featC S k S_arc γ x * f x) * (∫ y in (-(S.a_raw k))..(S.a_raw k), featC S k T_arc γ y * g y)) ∧
    (∀ {f : ℝ → ℂ}, ContinuousOn f (Icc (-(S.a_raw k)) (S.a_raw k)) →
      ∫ x in (-(S.a_raw k))..(S.a_raw k), (S.toPhysicalData k).physicalUwt S_arc T_arc x * f x =
        ((Real.pi / (2 * S.C) : ℝ) : ℂ) * ∫ γ in Ioi (0 : ℝ),
          (∫ x in (-(S.a_raw k))..(S.a_raw k), featC S k S_arc γ x * f x) * featTail S k T_arc γ) ∧
    (S.toPhysicalData k).physicalAtt S_arc T_arc =
      ((Real.pi / (2 * S.C) : ℝ) : ℂ) * ∫ γ in Ioi (0 : ℝ), featTail S k S_arc γ * featTail S k T_arc γ := by
  have hle : -(S.a_raw k) ≤ S.a_raw k := by linarith [S.ha_raw k]
  have he_m : AEStronglyMeasurable (S.e_canon k) (volume.restrict (Ioc (-(S.a_raw k)) (S.a_raw k))) :=
    ((S.he_cont k).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  rcases tail_fubini_data S k hS with ⟨htS_m, htS_i, htS_b⟩; rcases tail_fubini_data S k hT with ⟨htT_m, htT_i, htT_b⟩
  refine ⟨fun {f g} hf hg => ?_, fun {f} hf => ?_, ?_⟩
  · rcases win_fubini_data S k hS hf with ⟨_, hf_m, hf_i, hf_b⟩; rcases win_fubini_data S k hT hg with ⟨_, hg_m, hg_i, hg_b⟩
    have hL : (∫ x in (-(S.a_raw k))..(S.a_raw k), ∫ y in (-(S.a_raw k))..(S.a_raw k), (S.toPhysicalData k).physicalKww S_arc T_arc x y * f x * g y) =
        ∫ x in Ioc (-(S.a_raw k)) (S.a_raw k), ∫ y in Ioc (-(S.a_raw k)) (S.a_raw k), ((diracBareKernel S.C (S.e_canon k x) (S.e_canon k y) : ℝ) : ℂ) * (Complex.exp (-S_arc * (S.E_q k x : ℂ)) * f x) * (Complex.exp (-T_arc * (S.E_q k y : ℂ)) * g y) := by
      rw [intervalIntegral.integral_of_le hle]; refine setIntegral_congr_fun measurableSet_Ioc fun x _ => ?_
      rw [intervalIntegral.integral_of_le hle]; refine setIntegral_congr_fun measurableSet_Ioc fun y _ => ?_; unfold PhysicalCoMovingDensityData.physicalKww
      change ((diracBareKernel S.C (S.e_canon k x) (S.e_canon k y) : ℝ) : ℂ) * Complex.exp (-S_arc * (S.E_q k x : ℂ) - T_arc * (S.E_q k y : ℂ)) * f x * g y = _
      rw [show -S_arc * (S.E_q k x : ℂ) - T_arc * (S.E_q k y : ℂ) = -S_arc * (S.E_q k x : ℂ) + -T_arc * (S.E_q k y : ℂ) by ring, Complex.exp_add]; ring
    rw [hL, laplace_fubini_prod S.hC he_m he_m hf_m hg_m hf_i hg_i hf_b hg_b]; congr 1
    exact setIntegral_congr_fun measurableSet_Ioi fun γ _ => by rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle]; congr 1 <;> exact setIntegral_congr_fun measurableSet_Ioc fun _ _ => by unfold featC; ring
  · rcases win_fubini_data S k hS hf with ⟨_, hf_m, hf_i, hf_b⟩
    have h1 := laplace_fubini_prod S.hC he_m continuous_id.aestronglyMeasurable hf_m htT_m hf_i htT_i hf_b htT_b; dsimp only [id_eq] at h1
    have hL : (∫ x in (-(S.a_raw k))..(S.a_raw k), (S.toPhysicalData k).physicalUwt S_arc T_arc x * f x) =
        ∫ x in Ioc (-(S.a_raw k)) (S.a_raw k), ∫ E in Ioi (S.L_cut k), ((diracBareKernel S.C (S.e_canon k x) E : ℝ) : ℂ) * (Complex.exp (-S_arc * (S.E_q k x : ℂ)) * f x) * ((diracRho S.C E : ℂ) * Complex.exp (-T_arc * (E : ℂ))) := by
      rw [intervalIntegral.integral_of_le hle]; refine setIntegral_congr_fun measurableSet_Ioc fun x _ => ?_
      unfold PhysicalCoMovingDensityData.physicalUwt; rw [← integral_mul_const]; refine setIntegral_congr_fun measurableSet_Ioi fun E _ => ?_
      change ((diracRho S.C E * diracBareKernel S.C (S.e_canon k x) E : ℝ) : ℂ) * Complex.exp (-S_arc * (S.E_q k x : ℂ) - T_arc * (E : ℂ)) * f x = _
      rw [show -S_arc * (S.E_q k x : ℂ) - T_arc * (E : ℂ) = -S_arc * (S.E_q k x : ℂ) + -T_arc * (E : ℂ) by ring, Complex.exp_add]; push_cast; ring
    rw [hL, h1]; congr 1; exact setIntegral_congr_fun measurableSet_Ioi fun γ _ => by
      rw [intervalIntegral.integral_of_le hle]; unfold featTail; congr 1
      · exact setIntegral_congr_fun measurableSet_Ioc fun _ _ => by unfold featC; ring
      · exact setIntegral_congr_fun measurableSet_Ioi fun _ _ => by push_cast; ring
  · have h1 := laplace_fubini_prod S.hC continuous_id.aestronglyMeasurable continuous_id.aestronglyMeasurable htS_m htT_m htS_i htT_i htS_b htT_b; dsimp only [id_eq] at h1
    have hL : (S.toPhysicalData k).physicalAtt S_arc T_arc = ∫ E₁ in Ioi (S.L_cut k), ∫ E₂ in Ioi (S.L_cut k),
        ((diracBareKernel S.C E₁ E₂ : ℝ) : ℂ) * ((diracRho S.C E₁ : ℂ) * Complex.exp (-S_arc * (E₁ : ℂ))) * ((diracRho S.C E₂ : ℂ) * Complex.exp (-T_arc * (E₂ : ℂ))) :=
      setIntegral_congr_fun measurableSet_Ioi fun E₁ _ => setIntegral_congr_fun measurableSet_Ioi fun E₂ _ => by
        change ((diracRho S.C E₁ * diracRho S.C E₂ * diracBareKernel S.C E₁ E₂ : ℝ) : ℂ) * Complex.exp (-S_arc * (E₁ : ℂ) - T_arc * (E₂ : ℂ)) = _
        rw [show -S_arc * (E₁ : ℂ) - T_arc * (E₂ : ℂ) = -S_arc * (E₁ : ℂ) + -T_arc * (E₂ : ℂ) by ring, Complex.exp_add]; push_cast; ring
    rw [hL, h1]; congr 1; exact setIntegral_congr_fun measurableSet_Ioi fun γ _ => by unfold featTail; congr 1 <;> exact setIntegral_congr_fun measurableSet_Ioi fun _ _ => by push_cast; ring

private lemma integrableOn_mul_exp_neg {f₁ f₂ : ℝ → ℂ} {C₁ C₂ : ℝ}
    (h1 : ContinuousOn f₁ (Ioi 0)) (h2 : ContinuousOn f₂ (Ioi 0)) (hC1 : 0 ≤ C₁)
    (hb1 : ∀ γ ∈ Ioi (0 : ℝ), ‖f₁ γ‖ ≤ C₁ * Real.exp (-γ)) (hb2 : ∀ γ ∈ Ioi (0 : ℝ), ‖f₂ γ‖ ≤ C₂ * Real.exp (-γ)) :
    IntegrableOn (fun γ => f₁ γ * f₂ γ) (Ioi 0) volume :=
  ((integrableOn_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0) 0).const_mul (C₁ * C₂)).mono'
    ((h1.mul h2).aestronglyMeasurable measurableSet_Ioi)
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun γ hγ => by
      rw [norm_mul]
      exact (mul_le_mul (hb1 γ hγ) (hb2 γ hγ) (norm_nonneg _) (mul_nonneg hC1 (Real.exp_pos _).le)).trans_eq
        (by rw [show (C₁ * Real.exp (-γ)) * (C₂ * Real.exp (-γ)) = C₁ * C₂ * (Real.exp (-γ) * Real.exp (-γ)) by ring, ← Real.exp_add]; congr 2; ring)))

private lemma integral_lin4 {μ : Measure ℝ} {c₁ c₂ c₃ c₄ : ℂ} {f₁ f₂ f₃ f₄ : ℝ → ℂ} (h1 : Integrable f₁ μ) (h2 : Integrable f₂ μ) (h3 : Integrable f₃ μ) (h4 : Integrable f₄ μ) :
    (c₁ * (∫ x, f₁ x ∂μ) + c₂ * (∫ x, f₂ x ∂μ)) + (c₃ * (∫ x, f₃ x ∂μ) + c₄ * (∫ x, f₄ x ∂μ)) = ∫ x, (c₁ * f₁ x + c₂ * f₂ x + (c₃ * f₃ x + c₄ * f₄ x)) ∂μ := by
  have i1 := h1.const_mul c₁; have i2 := h2.const_mul c₂; have i3 := h3.const_mul c₃; have i4 := h4.const_mul c₄
  have i12 : Integrable (fun x => c₁ * f₁ x + c₂ * f₂ x) μ := i1.add i2; have i34 : Integrable (fun x => c₃ * f₃ x + c₄ * f₄ x) μ := i3.add i4
  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul, ← integral_add i1 i2, ← integral_add i3 i4, ← integral_add i12 i34]

/-- Exact Laplace factorization of `physicalFBase`, `physicalLRow`, and `physicalQMat`. -/
private lemma physicalRows_eq_laplace (S : PhysicalSourceSequence) (k : ℕ)
    {S_arc T_arc : ℂ} (hS : 0 < S_arc.re) (hT : 0 < T_arc.re) :
    let P := S.toPhysicalData k
    P.physicalFBase S_arc T_arc =
      ((Real.pi / (2 * S.C) : ℝ) : ℂ) * ∫ γ in Ioi (0 : ℝ), featMass S k S_arc γ * featMass S k T_arc γ ∧
    (∀ n : P.I, P.physicalLRow S_arc T_arc n =
      ((Real.pi / (2 * S.C) : ℝ) : ℂ) * ∫ γ in Ioi (0 : ℝ),
        (featRow S k S_arc γ n * featMass S k T_arc γ + featRow S k T_arc γ n * featMass S k S_arc γ)) ∧
    (∀ n m : P.I, P.physicalQMat S_arc T_arc n m =
      ((Real.pi / (2 * S.C) : ℝ) : ℂ) * ∫ γ in Ioi (0 : ℝ), featRow S k S_arc γ n * featRow S k T_arc γ m) := by
  intro P; have hle : -(S.a_raw k) ≤ S.a_raw k := by linarith [S.ha_raw k]
  have hrC : ContinuousOn (fun x => (S.r k x : ℂ)) (Icc (-(S.a_raw k)) (S.a_raw k)) := Complex.continuous_ofReal.comp_continuousOn (S.hr_cont k)
  have hqrC : ∀ n : P.I, ContinuousOn (fun x => ((physicalQn P.a_raw P.r P.h_q P.χ n.1 x * P.r x : ℝ) : ℂ)) (Icc (-(S.a_raw k)) (S.a_raw k)) :=
    fun n => Complex.continuous_ofReal.comp_continuousOn ((P.physicalQn_continuousOn (P.hI_pos n.1 n.2)).mul P.hr_cont)
  have hTS_b : ∀ γ ∈ Ioi (0 : ℝ), ‖featTail S k S_arc γ‖ ≤ (∫ E in Ioi (S.L_cut k), diracRho S.C E * Real.exp (-S_arc.re * E)) * Real.exp (-γ) :=
    fun γ hγ => (norm_featTail_le S k hS hγ.le le_rfl).trans_eq (mul_comm _ _)
  have hTT_b : ∀ γ ∈ Ioi (0 : ℝ), ‖featTail S k T_arc γ‖ ≤ (∫ E in Ioi (S.L_cut k), diracRho S.C E * Real.exp (-T_arc.re * E)) * Real.exp (-γ) :=
    fun γ hγ => (norm_featTail_le S k hT hγ.le le_rfl).trans_eq (mul_comm _ _)
  have hUwt_c := (P.continuousOn_physicalUwt hT isCompact_singleton (fun _ h => by rw [h]) (S.he_cont k) (S.hEq_cont k)).comp
    ((continuousOn_const (c := (S_arc, T_arc))).prodMk continuousOn_id) fun x hx => ⟨rfl, hx⟩
  have hUtw_c := (P.continuousOn_physicalUtw hS isCompact_singleton (fun _ h => by rw [h]) (S.he_cont k) (S.hEq_cont k)).comp
    ((continuousOn_const (c := (S_arc, T_arc))).prodMk continuousOn_id) fun x hx => ⟨rfl, hx⟩
  have hcross_split : ∀ {f : ℝ → ℂ}, ContinuousOn f (Icc (-(S.a_raw k)) (S.a_raw k)) →
      ∫ x in (-(S.a_raw k))..(S.a_raw k), (P.physicalUwt S_arc T_arc x + P.physicalUtw S_arc T_arc x) * f x =
        (∫ x in (-(S.a_raw k))..(S.a_raw k), P.physicalUwt S_arc T_arc x * f x) +
        (∫ x in (-(S.a_raw k))..(S.a_raw k), P.physicalUwt T_arc S_arc x * f x) := fun {f} hf => by
    simp_rw [P.physicalUtw_eq_physicalUwt_swap, add_mul]
    exact intervalIntegral.integral_add ((hUwt_c.mul hf).intervalIntegrable_of_Icc hle)
      (((hUtw_c.congr fun x _ => (P.physicalUtw_eq_physicalUwt_swap S_arc T_arc x).symm).mul hf).intervalIntegrable_of_Icc hle)
  rcases block_eq_laplace S k hS hT with ⟨hww, hwt, hatt⟩; rcases block_eq_laplace S k hT hS with ⟨_, htw, _⟩
  rcases featInt_Ioi_ok S k hrC with ⟨CWr, hCWr, hWr⟩; have hWSr := hWr hS.le; have hWTr := hWr hT.le
  refine ⟨?_, fun n => ?_, fun n m => ?_⟩
  · unfold PhysicalCoMovingDensityData.physicalFBase
    change (P.m : ℂ) ^ 2 * (∫ x in (-(S.a_raw k))..(S.a_raw k), ∫ y in (-(S.a_raw k))..(S.a_raw k), P.physicalKww S_arc T_arc x y * (S.r k x : ℂ) * (S.r k y : ℂ)) +
        (P.m : ℂ) * (∫ x in (-(S.a_raw k))..(S.a_raw k), (P.physicalUwt S_arc T_arc x + P.physicalUtw S_arc T_arc x) * (S.r k x : ℂ)) + P.physicalAtt S_arc T_arc = _
    rw [hcross_split hrC, hww hrC hrC, hwt hrC, htw hrC, hatt]
    have i1 := integrableOn_mul_exp_neg hWSr.1 hWTr.1 hCWr hWSr.2 hWTr.2
    have i2 := integrableOn_mul_exp_neg hWSr.1 (continuousOn_featTail_Ioi S k hT le_rfl) hCWr hWSr.2 hTT_b
    have i3 := integrableOn_mul_exp_neg hWTr.1 (continuousOn_featTail_Ioi S k hS le_rfl) hCWr hWTr.2 hTS_b
    have i4 := integrableOn_mul_exp_neg (continuousOn_featTail_Ioi S k hS le_rfl) (continuousOn_featTail_Ioi S k hT le_rfl)
      (setIntegral_nonneg measurableSet_Ioi fun _ _ => mul_nonneg (diracRho_nonneg S.hC.le) (Real.exp_pos _).le) hTS_b hTT_b
    rw [show ∀ a b c d : ℂ, (P.m : ℂ) ^ 2 * (((Real.pi / (2 * S.C) : ℝ) : ℂ) * a) + (P.m : ℂ) * (((Real.pi / (2 * S.C) : ℝ) : ℂ) * b + ((Real.pi / (2 * S.C) : ℝ) : ℂ) * c) + ((Real.pi / (2 * S.C) : ℝ) : ℂ) * d =
      ((Real.pi / (2 * S.C) : ℝ) : ℂ) * (((P.m : ℂ) ^ 2 * a + (P.m : ℂ) * b) + ((P.m : ℂ) * c + 1 * d)) by intros; ring]
    congr 1; rw [integral_lin4 i1 i2 i3 i4]; exact setIntegral_congr_fun measurableSet_Ioi fun γ _ => by unfold featMass; dsimp only [P, PhysicalSourceSequence.toPhysicalData]; ring
  · rcases featInt_Ioi_ok S k (hqrC n) with ⟨CWq, hCWq, hWq⟩; have hWSq := hWq hS.le; have hWTq := hWq hT.le
    unfold PhysicalCoMovingDensityData.physicalLRow; set c_n : ℂ := ((modeAmplitude P.W n.1 : ℝ) : ℂ)
    change c_n * ((P.m : ℂ) * (∫ x in (-(S.a_raw k))..(S.a_raw k), ∫ y in (-(S.a_raw k))..(S.a_raw k), P.physicalKww S_arc T_arc x y * ((physicalQn P.a_raw P.r P.h_q P.χ n.1 x * P.r x : ℝ) : ℂ) * (S.r k y : ℂ)) +
      (P.m : ℂ) * (∫ x in (-(S.a_raw k))..(S.a_raw k), ∫ y in (-(S.a_raw k))..(S.a_raw k), P.physicalKww S_arc T_arc x y * (S.r k x : ℂ) * ((physicalQn P.a_raw P.r P.h_q P.χ n.1 y * P.r y : ℝ) : ℂ)) +
      ∫ x in (-(S.a_raw k))..(S.a_raw k), (P.physicalUwt S_arc T_arc x + P.physicalUtw S_arc T_arc x) * ((physicalQn P.a_raw P.r P.h_q P.χ n.1 x * P.r x : ℝ) : ℂ)) = _
    rw [hcross_split (hqrC n), hww (hqrC n) hrC, hww hrC (hqrC n), hwt (hqrC n), htw (hqrC n)]
    have i1 := integrableOn_mul_exp_neg hWSq.1 hWTr.1 hCWq hWSq.2 hWTr.2
    have i2 := integrableOn_mul_exp_neg hWSr.1 hWTq.1 hCWr hWSr.2 hWTq.2
    have i3 := integrableOn_mul_exp_neg hWSq.1 (continuousOn_featTail_Ioi S k hT le_rfl) hCWq hWSq.2 hTT_b
    have i4 := integrableOn_mul_exp_neg hWTq.1 (continuousOn_featTail_Ioi S k hS le_rfl) hCWq hWTq.2 hTS_b
    rw [show ∀ a b c d : ℂ, c_n * ((P.m : ℂ) * (((Real.pi / (2 * S.C) : ℝ) : ℂ) * a) + (P.m : ℂ) * (((Real.pi / (2 * S.C) : ℝ) : ℂ) * b) + (((Real.pi / (2 * S.C) : ℝ) : ℂ) * c + ((Real.pi / (2 * S.C) : ℝ) : ℂ) * d)) =
      ((Real.pi / (2 * S.C) : ℝ) : ℂ) * (((c_n * (P.m : ℂ)) * a + (c_n * (P.m : ℂ)) * b) + (c_n * c + c_n * d)) by intros; ring]
    congr 1; rw [integral_lin4 i1 i2 i3 i4]; exact setIntegral_congr_fun measurableSet_Ioi fun γ _ => by
      unfold featRow featMass; dsimp only [c_n, P, PhysicalSourceSequence.toPhysicalData]; ring
  · unfold PhysicalCoMovingDensityData.physicalQMat
    change (((modeAmplitude P.W n.1 : ℝ) : ℂ) * ((modeAmplitude P.W m.1 : ℝ) : ℂ)) *
        (∫ x in (-(S.a_raw k))..(S.a_raw k), ∫ y in (-(S.a_raw k))..(S.a_raw k), P.physicalKww S_arc T_arc x y *
          ((physicalQn P.a_raw P.r P.h_q P.χ n.1 x * P.r x : ℝ) : ℂ) * ((physicalQn P.a_raw P.r P.h_q P.χ m.1 y * P.r y : ℝ) : ℂ)) = _
    rw [hww (hqrC n) (hqrC m), ← mul_assoc, mul_comm (((modeAmplitude P.W n.1 : ℝ) : ℂ) * ((modeAmplitude P.W m.1 : ℝ) : ℂ)), mul_assoc, ← integral_const_mul]
    congr 1; exact setIntegral_congr_fun measurableSet_Ioi fun γ _ => by unfold featRow; dsimp only [P, PhysicalSourceSequence.toPhysicalData]; ring

/-- **Finite-Head Physical Holomorphy on `arcStrip a β`.** -/
theorem differentiableOn_physicalRows_arcStrip (S : PhysicalSourceSequence) (k : ℕ) {a β : ℝ} (hβ : 0 < β) :
    let P := S.toPhysicalData k
    DifferentiableOn ℂ (fun α => P.physicalFBase (ReplicaDirac.arcS a α) (ReplicaDirac.arcT a β α)) (ReplicaDirac.arcStrip a β) ∧
    (∀ n : P.I, DifferentiableOn ℂ (fun α => P.physicalLRow (ReplicaDirac.arcS a α) (ReplicaDirac.arcT a β α) n) (ReplicaDirac.arcStrip a β)) ∧
    (∀ n m : P.I, DifferentiableOn ℂ (fun α => P.physicalQMat (ReplicaDirac.arcS a α) (ReplicaDirac.arcT a β α) n m) (ReplicaDirac.arcStrip a β)) ∧
    DifferentiableOn ℂ (fun α => (P.toPhysicalOwnResponse hβ (S.hEq_cont k) (ReplicaDirac.arcS a α) (ReplicaDirac.arcT a β α)).ownCoeff)
      (ReplicaDirac.arcStrip a β) := by
  intro P; have hopen := ReplicaDirac.isOpen_arcStrip a β; have hle : -(S.a_raw k) ≤ S.a_raw k := by linarith [S.ha_raw k]
  have hS_hol : DifferentiableOn ℂ (ReplicaDirac.arcS a) (ReplicaDirac.arcStrip a β) := (differentiableOn_const _).add differentiableOn_id
  have hT_hol : DifferentiableOn ℂ (ReplicaDirac.arcT a β) (ReplicaDirac.arcStrip a β) := (differentiableOn_const _).sub differentiableOn_id
  have hS_pos : ∀ α ∈ ReplicaDirac.arcStrip a β, 0 < (ReplicaDirac.arcS a α).re := fun α hα => by rw [ReplicaDirac.arcS_re]; simp only [ReplicaDirac.arcStrip, mem_setOf_eq] at hα; linarith [hα.1]
  have hT_pos : ∀ α ∈ ReplicaDirac.arcStrip a β, 0 < (ReplicaDirac.arcT a β α).re := fun α hα => by rw [ReplicaDirac.arcT_re]; simp only [ReplicaDirac.arcStrip, mem_setOf_eq] at hα; linarith [hα.2]
  have hol_win : ∀ {φ : ℂ → ℂ} {g : ℝ → ℂ} (γ : ℝ), 0 < γ → DifferentiableOn ℂ φ (ReplicaDirac.arcStrip a β) →
      (∀ α ∈ ReplicaDirac.arcStrip a β, 0 < (φ α).re) → ContinuousOn g (Icc (-(S.a_raw k)) (S.a_raw k)) →
      DifferentiableOn ℂ (fun α => ∫ x in (-(S.a_raw k))..(S.a_raw k), featC S k (φ α) γ x * g x) (ReplicaDirac.arcStrip a β) := fun {φ g} γ hγ hφ hφp hg => by
    obtain ⟨Mg, hMg⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
    refine (ReplicaDirac.differentiableOn_integral_of_hol_dominated (μ := volume.restrict (Ioc (-(S.a_raw k)) (S.a_raw k))) hopen
      ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun x _ =>
        ((differentiableOn_const _).mul ((hφ.neg.mul (differentiableOn_const _)).cexp)).mul (differentiableOn_const _)))
      (fun α _ => (((continuousOn_featC S k (φ α) γ).mul hg).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
      (fun c _ r _ hsub => ⟨fun _ => max Mg 0, integrableOn_const (hs := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne),
        (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun x hx => ⟨le_max_right Mg 0, fun α hα => by
          change ‖featC S k (φ α) γ x * g x‖ ≤ max Mg 0; rw [norm_mul]
          have hf : ‖featC S k (φ α) γ x‖ ≤ 1 := (by simpa using norm_featC_le S k (p := 0) hγ.le (hφp α (hsub hα)).le (Ioc_subset_Icc_self hx) :
            ‖featC S k (φ α) γ x‖ ≤ Real.exp (-γ)).trans (Real.exp_le_one_iff.mpr (by linarith))
          simpa only [one_mul] using mul_le_mul hf ((hMg x (Ioc_subset_Icc_self hx)).trans (le_max_left Mg 0)) (norm_nonneg _) zero_le_one⟩)⟩)).congr
      fun _ _ => intervalIntegral.integral_of_le hle
  have hol_featMass : ∀ {φ : ℂ → ℂ} (γ : ℝ), 0 < γ → DifferentiableOn ℂ φ (ReplicaDirac.arcStrip a β) →
      (∀ α ∈ ReplicaDirac.arcStrip a β, 0 < (φ α).re) →
      (∀ K : Set ℂ, IsCompact K → K ⊆ ReplicaDirac.arcStrip a β → ∃ p > 0, ∀ α ∈ K, p ≤ (φ α).re) →
      DifferentiableOn ℂ (fun α => featMass S k (φ α) γ) (ReplicaDirac.arcStrip a β) := fun {φ} γ hγ hφ hφp hφc =>
    ((differentiableOn_const _).mul (hol_win γ hγ hφ hφp (Complex.continuous_ofReal.comp_continuousOn (S.hr_cont k)))).add <|
      ReplicaDirac.differentiableOn_integral_of_hol_dominated (μ := volume.restrict (Ioi (S.L_cut k))) hopen
        (Eventually.of_forall fun E => (differentiableOn_const _).mul ((hφ.neg.mul (differentiableOn_const _)).cexp))
        (fun α _ => (featTail_meas S (φ α) γ).aestronglyMeasurable)
        (fun c _ r _ hsub => by
          obtain ⟨p, hp, hpc⟩ := hφc (closedBall c r) (isCompact_closedBall c r) hsub
          exact ⟨fun E => diracRho S.C E * Real.exp (-p * E), integrableOn_diracRho_exp_tail S.hC hp (S.hL_cut k),
            (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun E hE =>
              ⟨mul_nonneg (diracRho_nonneg S.hC.le) (Real.exp_pos _).le, fun α hα =>
                (featTail_pt_le S k hγ.le (hpc α hα) hE).trans (by
                  simpa only [one_mul] using mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr (by linarith : -γ ≤ 0))
                    (mul_nonneg (diracRho_nonneg S.hC.le) (Real.exp_pos _).le))⟩)⟩)
  have hSc : ∀ K, IsCompact K → K ⊆ ReplicaDirac.arcStrip a β → ∃ p > 0, ∀ α ∈ K, p ≤ (ReplicaDirac.arcS a α).re := fun K hK hKs => by
    obtain ⟨p, _, hp, _, hpm⟩ := ReplicaDirac.compact_arcStrip_bounds hK hKs; exact ⟨p, hp, fun α hα => (hpm α hα).1⟩
  have hTc : ∀ K, IsCompact K → K ⊆ ReplicaDirac.arcStrip a β → ∃ p > 0, ∀ α ∈ K, p ≤ (ReplicaDirac.arcT a β α).re := fun K hK hKs => by
    obtain ⟨p, _, hp, _, hpm⟩ := ReplicaDirac.compact_arcStrip_bounds hK hKs; exact ⟨p, hp, fun α hα => (hpm α hα).2.1⟩
  have hol_featRow : ∀ (n : P.I) (γ : ℝ), 0 < γ →
      DifferentiableOn ℂ (fun α => featRow S k (ReplicaDirac.arcS a α) γ n) (ReplicaDirac.arcStrip a β) ∧
      DifferentiableOn ℂ (fun α => featRow S k (ReplicaDirac.arcT a β α) γ n) (ReplicaDirac.arcStrip a β) := fun n γ hγ =>
    have hqr : ContinuousOn (fun x => ((physicalQn P.a_raw P.r P.h_q P.χ n.1 x * P.r x : ℝ) : ℂ)) (Icc (-(S.a_raw k)) (S.a_raw k)) :=
      Complex.continuous_ofReal.comp_continuousOn ((P.physicalQn_continuousOn (P.hI_pos n.1 n.2)).mul P.hr_cont)
    ⟨(differentiableOn_const _).mul (hol_win γ hγ hS_hol hS_pos hqr), (differentiableOn_const _).mul (hol_win γ hγ hT_hol hT_pos hqr)⟩
  have hol_laplace : ∀ {F : ℂ → ℝ → ℂ},
      (∀ γ ∈ Ioi (0 : ℝ), DifferentiableOn ℂ (fun α => F α γ) (ReplicaDirac.arcStrip a β)) →
      (∀ α ∈ ReplicaDirac.arcStrip a β, ContinuousOn (F α) (Ioi 0)) →
      (∀ p > 0, ∃ B ≥ 0, ∀ α ∈ ReplicaDirac.arcStrip a β, p ≤ (ReplicaDirac.arcS a α).re → p ≤ (ReplicaDirac.arcT a β α).re →
        ∀ γ ∈ Ioi (0 : ℝ), ‖F α γ‖ ≤ B * Real.exp (-2 * γ)) →
      DifferentiableOn ℂ (fun α => ((Real.pi / (2 * S.C) : ℝ) : ℂ) * ∫ γ in Ioi (0 : ℝ), F α γ) (ReplicaDirac.arcStrip a β) :=
    fun {F} hF_h hF_c hF_b => (differentiableOn_const _).mul <|
      ReplicaDirac.differentiableOn_integral_of_hol_dominated (μ := volume.restrict (Ioi (0 : ℝ))) hopen
        ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall hF_h)) (fun α hα => (hF_c α hα).aestronglyMeasurable measurableSet_Ioi)
        (fun c _ r _ hsub => by
          obtain ⟨p, _, hp, _, hpm⟩ := ReplicaDirac.compact_arcStrip_bounds (isCompact_closedBall c r) hsub
          obtain ⟨B, hB_nn, hB⟩ := hF_b p hp
          exact ⟨fun γ => B * Real.exp (-2 * γ), (integrableOn_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0) 0).const_mul B,
            (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun γ hγ =>
              ⟨mul_nonneg hB_nn (Real.exp_pos _).le, fun α hα => hB α (hsub hα) (hpm α hα).1 (hpm α hα).2.1 γ hγ⟩)⟩)
  have he2 : ∀ γ : ℝ, Real.exp (-γ) * Real.exp (-γ) = Real.exp (-2 * γ) := fun γ => by rw [← Real.exp_add]; congr 1; ring
  have hF_hol : DifferentiableOn ℂ (fun α => P.physicalFBase (ReplicaDirac.arcS a α) (ReplicaDirac.arcT a β α)) (ReplicaDirac.arcStrip a β) :=
    (hol_laplace (F := fun α γ => featMass S k (ReplicaDirac.arcS a α) γ * featMass S k (ReplicaDirac.arcT a β α) γ)
      (fun γ hγ => (hol_featMass γ hγ hS_hol hS_pos hSc).mul (hol_featMass γ hγ hT_hol hT_pos hTc))
      (fun α hα => (continuousOn_featMass_Ioi S k (hS_pos α hα) le_rfl).mul (continuousOn_featMass_Ioi S k (hT_pos α hα) le_rfl))
      (fun p hp => ⟨((P.physicalZBase p).re) ^ 2, sq_nonneg _, fun α _ hSr hTr γ hγ => by
        rw [norm_mul]; exact (mul_le_mul (norm_featMass_le S k hp hγ.le hSr) (norm_featMass_le S k hp hγ.le hTr) (norm_nonneg _)
          (mul_nonneg (Real.exp_pos _).le (P.physical_emptyPartition_pos hp (S.hEq_cont k)).le)).trans_eq (by rw [← he2]; ring)⟩)).congr
      fun α hα => (physicalRows_eq_laplace S k (hS_pos α hα) (hT_pos α hα)).1
  have hL_hol : ∀ n : P.I, DifferentiableOn ℂ (fun α => P.physicalLRow (ReplicaDirac.arcS a α) (ReplicaDirac.arcT a β α) n) (ReplicaDirac.arcStrip a β) := fun n => by
    obtain ⟨Cn, hCn, hfrn⟩ := featRow_Ioi_ok S k n
    exact (hol_laplace (F := fun α γ => featRow S k (ReplicaDirac.arcS a α) γ n * featMass S k (ReplicaDirac.arcT a β α) γ + featRow S k (ReplicaDirac.arcT a β α) γ n * featMass S k (ReplicaDirac.arcS a α) γ)
      (fun γ hγ => ((hol_featRow n γ hγ).1.mul (hol_featMass γ hγ hT_hol hT_pos hTc)).add ((hol_featRow n γ hγ).2.mul (hol_featMass γ hγ hS_hol hS_pos hSc)))
      (fun α hα => ((hfrn (hS_pos α hα).le).1.mul (continuousOn_featMass_Ioi S k (hT_pos α hα) le_rfl)).add ((hfrn (hT_pos α hα).le).1.mul (continuousOn_featMass_Ioi S k (hS_pos α hα) le_rfl)))
      (fun p hp => ⟨2 * Cn * (P.physicalZBase p).re, by have := (P.physical_emptyPartition_pos hp (S.hEq_cont k)).le; positivity, fun α _ hSr hTr γ hγ => by
        refine (norm_add_le _ _).trans ?_; rw [norm_mul, norm_mul]
        have h1 := mul_le_mul ((hfrn (hp.le.trans hSr)).2 γ hγ) (norm_featMass_le S k hp hγ.le hTr) (norm_nonneg _) (by positivity)
        have h2 := mul_le_mul ((hfrn (hp.le.trans hTr)).2 γ hγ) (norm_featMass_le S k hp hγ.le hSr) (norm_nonneg _) (by positivity)
        linarith [show Cn * Real.exp (-γ) * (Real.exp (-γ) * (P.physicalZBase p).re) = Cn * (P.physicalZBase p).re * Real.exp (-2 * γ) by rw [← he2]; ring]⟩)).congr
      fun α hα => (physicalRows_eq_laplace S k (hS_pos α hα) (hT_pos α hα)).2.1 n
  have hQ_hol : ∀ n m : P.I, DifferentiableOn ℂ (fun α => P.physicalQMat (ReplicaDirac.arcS a α) (ReplicaDirac.arcT a β α) n m) (ReplicaDirac.arcStrip a β) := fun n m => by
    obtain ⟨Cn, hCn, hfrn⟩ := featRow_Ioi_ok S k n; obtain ⟨Cm, hCm, hfrm⟩ := featRow_Ioi_ok S k m
    exact (hol_laplace (F := fun α γ => featRow S k (ReplicaDirac.arcS a α) γ n * featRow S k (ReplicaDirac.arcT a β α) γ m)
      (fun γ hγ => (hol_featRow n γ hγ).1.mul (hol_featRow m γ hγ).2) (fun α hα => (hfrn (hS_pos α hα).le).1.mul (hfrm (hT_pos α hα).le).1)
      (fun p hp => ⟨Cn * Cm, by positivity, fun α _ hSr hTr γ hγ => by rw [norm_mul]; exact (mul_le_mul ((hfrn (hp.le.trans hSr)).2 γ hγ) ((hfrm (hp.le.trans hTr)).2 γ hγ) (norm_nonneg _) (by positivity)).trans_eq (by rw [← he2]; ring)⟩)).congr
      fun α hα => (physicalRows_eq_laplace S k (hS_pos α hα) (hT_pos α hα)).2.2 n m
  have hJ_hol : DifferentiableOn ℂ (fun α => (P.toPhysicalOwnResponse hβ (S.hEq_cont k) (ReplicaDirac.arcS a α) (ReplicaDirac.arcT a β α)).ownCoeff) (ReplicaDirac.arcStrip a β) := by
    have heq : (fun α => (P.toPhysicalOwnResponse hβ (S.hEq_cont k) (ReplicaDirac.arcS a α) (ReplicaDirac.arcT a β α)).ownCoeff) =
        fun α => (∑ n : P.I, P.physicalQMat (ReplicaDirac.arcS a α) (ReplicaDirac.arcT a β α) n n) / P.physicalZBase β -
          (∑ n : P.I, P.physicalLRow (ReplicaDirac.arcS a α) (ReplicaDirac.arcT a β α) n * P.physicalVRow β n) / P.physicalZBase β ^ 2 +
          P.physicalFBase (ReplicaDirac.arcS a α) (ReplicaDirac.arcT a β α) * (∑ n : P.I, P.physicalVRow β n ^ 2) / P.physicalZBase β ^ 3 := by
      ext α; exact (P.toPhysicalOwnResponse hβ (S.hEq_cont k) (ReplicaDirac.arcS a α) (ReplicaDirac.arcT a β α)).ownCoeff_eq
    rw [heq]; exact (((DifferentiableOn.fun_sum fun n _ => hQ_hol n n).div_const _).sub ((DifferentiableOn.fun_sum fun n _ => (hL_hol n).mul (differentiableOn_const _)).div_const _)).add ((hF_hol.mul (differentiableOn_const _)).div_const _)
  exact ⟨hF_hol, hL_hol, hQ_hol, hJ_hol⟩

/-- Uniform compact bound on `physicalFBase` in terms of `physicalZBase p`. -/
lemma norm_physicalFBase_uniform_le (S : PhysicalSourceSequence) {p : ℝ} (hp : 0 < p) :
    ∀ (k : ℕ) {S_arc T_arc : ℂ}, p ≤ S_arc.re → p ≤ T_arc.re →
      ‖(S.toPhysicalData k).physicalFBase S_arc T_arc‖ ≤ (Real.pi / (4 * S.C)) * (((S.toPhysicalData k).physicalZBase p).re) ^ 2 := by
  intro k S_arc T_arc hS hT; set P := S.toPhysicalData k
  rw [(physicalRows_eq_laplace S k (lt_of_lt_of_le hp hS) (lt_of_lt_of_le hp hT)).1, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by have := S.hC; positivity)]
  have hZnn := (P.physical_emptyPartition_pos hp (S.hEq_cont k)).le
  have hdom : IntegrableOn (fun γ => ((P.physicalZBase p).re) ^ 2 * Real.exp (-2 * γ)) (Ioi 0) volume :=
    (integrableOn_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0) 0).const_mul _
  have hpt : ∀ γ ∈ Ioi (0 : ℝ), ‖featMass S k S_arc γ * featMass S k T_arc γ‖ ≤ ((P.physicalZBase p).re) ^ 2 * Real.exp (-2 * γ) := fun γ hγ => by
    rw [norm_mul]; exact (mul_le_mul (norm_featMass_le S k hp hγ.le hS) (norm_featMass_le S k hp hγ.le hT) (norm_nonneg _) (by positivity)).trans_eq
      (by rw [show (Real.exp (-γ) * (P.physicalZBase p).re) * (Real.exp (-γ) * (P.physicalZBase p).re) = ((P.physicalZBase p).re) ^ 2 * (Real.exp (-γ) * Real.exp (-γ)) by ring, ← Real.exp_add]; congr 2; ring)
  have hint := hdom.mono' (((continuousOn_featMass_Ioi S k hp hS).mul (continuousOn_featMass_Ioi S k hp hT)).aestronglyMeasurable measurableSet_Ioi)
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall hpt))
  have hle_int : ‖∫ γ in Ioi (0 : ℝ), featMass S k S_arc γ * featMass S k T_arc γ‖ ≤ (1 / 2 : ℝ) * ((P.physicalZBase p).re) ^ 2 := by
    refine (norm_integral_le_integral_norm _).trans <| (setIntegral_mono_on hint.norm hdom measurableSet_Ioi hpt).trans_eq ?_
    rw [integral_const_mul, integral_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0) (0 : ℝ)]; simp; ring
  exact (mul_le_mul_of_nonneg_left hle_int (by have := S.hC; positivity)).trans_eq (by ring)

end LaplaceAndHolomorphy

/-! ### Section 2: Complex Interior Ward IBP, Uniform Bessel Norm, and Feature-Row Bounds -/

section ComplexFeatureBilinear

private lemma continuousOn_cutoff_mul_ite {a_raw a_lo a_hi : ℝ} {χ : ℝ → ℝ} {g : ℝ → ℂ}
    (h1 : -a_raw ≤ a_lo) (h2 : a_lo ≤ a_hi) (h3 : a_hi ≤ a_raw)
    (hχ_c : Continuous χ) (hχ_s : ∀ x, x ≤ a_lo ∨ a_hi ≤ x → χ x = 0) (hg : ContinuousOn g (Icc a_lo a_hi)) :
    ContinuousOn (fun x => (χ x : ℂ) * if x ∈ Icc a_lo a_hi then g x else 0) (Icc (-a_raw) a_raw) := by
  let H : ℝ → ℂ := fun x => (χ x : ℂ) * if x ∈ Icc a_lo a_hi then g x else 0
  have c1 : ContinuousOn H (Icc a_lo a_hi) := ((Complex.continuous_ofReal.comp hχ_c).continuousOn.mul hg).congr fun x hx => by
    dsimp only [H, Function.comp_apply, Pi.mul_apply]; rw [if_pos hx]
  have c2 : ContinuousOn H (Icc (-a_raw) a_lo) := (continuousOn_const (c := (0 : ℂ))).congr fun x hx => by
    dsimp only [H]; rw [hχ_s x (Or.inl hx.2)]; simp
  have c3 : ContinuousOn H (Icc a_hi a_raw) := (continuousOn_const (c := (0 : ℂ))).congr fun x hx => by
    dsimp only [H]; rw [hχ_s x (Or.inr hx.1)]; simp
  have c12 : ContinuousOn H (Icc (-a_raw) a_hi) := by rw [(Set.Icc_union_Icc_eq_Icc h1 h2).symm]; exact c2.union_of_isClosed c1 isClosed_Icc isClosed_Icc
  rw [(Set.Icc_union_Icc_eq_Icc (h1.trans h2) h3).symm]; exact c12.union_of_isClosed c3 isClosed_Icc isClosed_Icc

lemma physical_signed_row_interior_complex (P : PhysicalCoMovingDensityData)
    {ℓ : ℝ} {n : P.I} (hℓ : 0 < ℓ) (hW : 0 ≤ P.W n.1)
    (hr_fac : ∀ s ∈ Ioo (0 : ℝ) (Real.pi / ℓ),
      P.r (P.a_raw * Real.cos (ℓ * s)) = (P.a_raw / (2 * Real.pi)) * P.h_q (P.a_raw * Real.cos (ℓ * s)) * Real.sin (ℓ * s))
    (hhq_ne : ∀ s ∈ Ioo (0 : ℝ) (Real.pi / ℓ), P.h_q (P.a_raw * Real.cos (ℓ * s)) ≠ 0)
    {f f' : ℝ → ℂ} (hf_cont : ContinuousOn f (Icc (-P.a_raw) P.a_raw))
    (hf : ∀ x ∈ Icc P.a_lo P.a_hi, HasDerivAt f (f' x) x) (hf'_cont : ContinuousOn f' (Icc P.a_lo P.a_hi)) :
    let b_n : ℝ := ℓ * (n.1 : ℝ)
    let f'_ext : ℝ → ℂ := fun x => if x ∈ Icc P.a_lo P.a_hi then f' x else 0
    ((modeAmplitude P.W n.1 : ℝ) : ℂ) *
        (∫ x in (-P.a_raw)..P.a_raw, f x * ((physicalQn P.a_raw P.r P.h_q P.χ n.1 x * P.r x : ℝ) : ℂ)) =
      ((-(1 / Real.pi) * Real.sqrt (ℓ * P.W n.1 / b_n) : ℝ) : ℂ) *
        ∫ s in (0 : ℝ)..(Real.pi / ℓ),
          ((P.χ (P.a_raw * Real.cos (ℓ * s)) * Real.sin (b_n * s) : ℝ) : ℂ) *
            (f'_ext (P.a_raw * Real.cos (ℓ * s)) * ((-(P.a_raw * ℓ * Real.sin (ℓ * s)) : ℝ) : ℂ)) := by
  intro b_n f'_ext; have hle : -P.a_raw ≤ P.a_raw := by linarith [P.ha_raw]
  have hre := P.physical_signed_row_interior (n := n) (f := fun x => (f x).re) (f' := fun x => (f' x).re) hℓ hW hr_fac hhq_ne
    (fun x hx => Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (hf x hx)) (Complex.continuous_re.comp_continuousOn hf'_cont)
  have him := P.physical_signed_row_interior (n := n) (f := fun x => (f x).im) (f' := fun x => (f' x).im) hℓ hW hr_fac hhq_ne
    (fun x hx => Complex.imCLM.hasFDerivAt.comp_hasDerivAt x (hf x hx)) (Complex.continuous_im.comp_continuousOn hf'_cont)
  have hint_L : IntervalIntegrable (fun x => f x * ((physicalQn P.a_raw P.r P.h_q P.χ n.1 x * P.r x : ℝ) : ℂ)) volume (-P.a_raw) P.a_raw :=
    (hf_cont.mul (Complex.continuous_ofReal.comp_continuousOn ((P.physicalQn_continuousOn (P.hI_pos n.1 n.2)).mul P.hr_cont))).intervalIntegrable_of_Icc hle
  have hGx_c := continuousOn_cutoff_mul_ite (a_raw := P.a_raw) P.ha_lo.le P.ha_lo_hi.le P.ha_hi.le P.hχ_C1.continuous
    (fun x hx => P.hχ_supp x fun h => by rcases hx with h1 | h2 <;> linarith [h.1, h.2]) hf'_cont
  have hRHS_cont : ContinuousOn (fun s => ((P.χ (P.a_raw * Real.cos (ℓ * s)) * Real.sin (b_n * s) : ℝ) : ℂ) *
      (f'_ext (P.a_raw * Real.cos (ℓ * s)) * ((-(P.a_raw * ℓ * Real.sin (ℓ * s)) : ℝ) : ℂ))) (Icc 0 (Real.pi / ℓ)) :=
    (((hGx_c.comp (by fun_prop : Continuous fun s => P.a_raw * Real.cos (ℓ * s)).continuousOn fun s _ => by
      have hc := Real.abs_cos_le_one (ℓ * s); rw [abs_le] at hc; exact ⟨by nlinarith [P.ha_raw], by nlinarith [P.ha_raw]⟩).mul
      (Complex.continuous_ofReal.comp (by fun_prop : Continuous fun s => Real.sin (b_n * s))).continuousOn).mul
      (Complex.continuous_ofReal.comp (by fun_prop : Continuous fun s => -(P.a_raw * ℓ * Real.sin (ℓ * s)))).continuousOn).congr
      fun s _ => by dsimp only [f'_ext, Function.comp_apply, Pi.mul_apply]; rw [Complex.ofReal_mul]; ring
  have hint_R : IntervalIntegrable _ volume 0 (Real.pi / ℓ) := hRHS_cont.intervalIntegrable_of_Icc (div_nonneg Real.pi_pos.le hℓ.le)
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [← Complex.reCLM_apply, ← Complex.reCLM.intervalIntegral_comp_comm hint_L, ← Complex.reCLM_apply, ← Complex.reCLM.intervalIntegral_comp_comm hint_R]
    convert hre using 2
    · exact intervalIntegral.integral_congr fun x _ => by simp only [Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    · exact intervalIntegral.integral_congr fun s _ => by
        dsimp only [f'_ext, b_n]; split_ifs <;> simp only [Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, sub_zero, Complex.zero_re]
  · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    rw [← Complex.imCLM_apply, ← Complex.imCLM.intervalIntegral_comp_comm hint_L, ← Complex.imCLM_apply, ← Complex.imCLM.intervalIntegral_comp_comm hint_R]
    convert him using 2
    · exact intervalIntegral.integral_congr fun x _ => by simp only [Complex.imCLM_apply, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]
    · exact intervalIntegral.integral_congr fun s _ => by
        dsimp only [f'_ext, b_n]; split_ifs <;> simp only [Complex.imCLM_apply, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, add_zero, zero_add, Complex.zero_im]

def finiteSineCoeffC (ℓ : ℝ) (n : ℕ) (f : ℝ → ℂ) : ℂ :=
  ((Real.sqrt (2 * ℓ / Real.pi) : ℝ) : ℂ) * ∫ s in (0 : ℝ)..(Real.pi / ℓ), ((Real.sin (ℓ * (n : ℝ) * s) : ℝ) : ℂ) * f s

def weightedSineBilinearC (ℓ : ℝ) (I : Finset ℕ) (W : ℕ → ℝ) (f g : ℝ → ℂ) : ℂ :=
  ((Real.pi / 2 : ℝ) : ℂ) * ∑ n ∈ I, ((W n / (ℓ * (n : ℝ)) : ℝ) : ℂ) * finiteSineCoeffC ℓ n f * finiteSineCoeffC ℓ n g

lemma finiteSineCoeffC_re_im {ℓ : ℝ} (hℓ : 0 < ℓ) (n : ℕ) {f : ℝ → ℂ} (hf : ContinuousOn f (Icc 0 (Real.pi / ℓ))) :
    finiteSineCoeffC ℓ n f = (finiteSineCoeff ℓ n (fun s => (f s).re) : ℂ) + Complex.I * (finiteSineCoeff ℓ n (fun s => (f s).im) : ℂ) := by
  have hint : IntervalIntegrable (fun s => ((Real.sin (ℓ * (n : ℝ) * s) : ℝ) : ℂ) * f s) volume 0 (Real.pi / ℓ) :=
    ((Complex.continuous_ofReal.comp (by fun_prop : Continuous _)).continuousOn.mul hf).intervalIntegrable_of_Icc (div_nonneg Real.pi_pos.le hℓ.le)
  apply Complex.ext <;> unfold finiteSineCoeffC finiteSineCoeff
  · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero]
    rw [← Complex.reCLM_apply, ← Complex.reCLM.intervalIntegral_comp_comm hint]; congr 1
    exact intervalIntegral.integral_congr fun s _ => by simp only [Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, zero_mul, mul_zero, add_zero, zero_add, one_mul]
    rw [← Complex.imCLM_apply, ← Complex.imCLM.intervalIntegral_comp_comm hint]; congr 1
    exact intervalIntegral.integral_congr fun s _ => by simp only [Complex.imCLM_apply, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]

lemma norm_weightedSineBilinearC_le {ℓ L_b Z₀ : ℝ} {I : Finset ℕ} {W : ℕ → ℝ} {f g : ℝ → ℂ}
    (hℓ : 0 < ℓ) (hLb : 0 < L_b) (hZ₀ : 0 ≤ Z₀)
    (hI_pos : ∀ n ∈ I, 1 ≤ n) (hI_lb : ∀ n ∈ I, L_b ≤ ℓ * (n : ℝ)) (hW_bd : ∀ n ∈ I, 0 ≤ W n ∧ W n ≤ Z₀)
    (hf : ContinuousOn f (Icc 0 (Real.pi / ℓ))) (hg : ContinuousOn g (Icc 0 (Real.pi / ℓ))) :
    ‖weightedSineBilinearC ℓ I W f g‖ ≤
      (2 * Real.pi * Z₀ / L_b) * Real.sqrt (∫ s in (0 : ℝ)..(Real.pi / ℓ), ‖f s‖ ^ 2) * Real.sqrt (∫ s in (0 : ℝ)..(Real.pi / ℓ), ‖g s‖ ^ 2) := by
  have hpiℓ : 0 ≤ Real.pi / ℓ := div_nonneg Real.pi_pos.le hℓ.le
  set fr : ℝ → ℝ := fun s => (f s).re; set fi : ℝ → ℝ := fun s => (f s).im
  set gr : ℝ → ℝ := fun s => (g s).re; set gi : ℝ → ℝ := fun s => (g s).im
  have hsplit : weightedSineBilinearC ℓ I W f g = ((weightedSineBilinear ℓ I W fr gr - weightedSineBilinear ℓ I W fi gi : ℝ) : ℂ) +
      Complex.I * ((weightedSineBilinear ℓ I W fr gi + weightedSineBilinear ℓ I W fi gr : ℝ) : ℂ) := by
    unfold weightedSineBilinearC weightedSineBilinear; have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    have hsum : ∑ n ∈ I, ((W n / (ℓ * (n : ℝ)) : ℝ) : ℂ) * finiteSineCoeffC ℓ n f * finiteSineCoeffC ℓ n g =
        (∑ n ∈ I, ((W n / (ℓ * (n : ℝ)) : ℝ) : ℂ) * (finiteSineCoeff ℓ n fr : ℂ) * (finiteSineCoeff ℓ n gr : ℂ) -
         ∑ n ∈ I, ((W n / (ℓ * (n : ℝ)) : ℝ) : ℂ) * (finiteSineCoeff ℓ n fi : ℂ) * (finiteSineCoeff ℓ n gi : ℂ)) +
        Complex.I * (∑ n ∈ I, ((W n / (ℓ * (n : ℝ)) : ℝ) : ℂ) * (finiteSineCoeff ℓ n fr : ℂ) * (finiteSineCoeff ℓ n gi : ℂ) +
         ∑ n ∈ I, ((W n / (ℓ * (n : ℝ)) : ℝ) : ℂ) * (finiteSineCoeff ℓ n fi : ℂ) * (finiteSineCoeff ℓ n gr : ℂ)) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n _ => by rw [finiteSineCoeffC_re_im hℓ n hf, finiteSineCoeffC_re_im hℓ n hg]; linear_combination ((W n / (ℓ * (n : ℝ)) : ℝ) : ℂ) * (finiteSineCoeff ℓ n fi : ℂ) * (finiteSineCoeff ℓ n gi : ℂ) * hI2
    rw [hsum]; push_cast; ring
  have hnorm_le : ‖weightedSineBilinearC ℓ I W f g‖ ≤ |weightedSineBilinear ℓ I W fr gr| + |weightedSineBilinear ℓ I W fi gi| + |weightedSineBilinear ℓ I W fr gi| + |weightedSineBilinear ℓ I W fi gr| := by
    rw [hsplit]; have h1 := norm_add_le ((weightedSineBilinear ℓ I W fr gr - weightedSineBilinear ℓ I W fi gi : ℝ) : ℂ) (Complex.I * ((weightedSineBilinear ℓ I W fr gi + weightedSineBilinear ℓ I W fi gr : ℝ) : ℂ))
    rw [Complex.norm_real, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs] at h1
    linarith [abs_sub (weightedSineBilinear ℓ I W fr gr) (weightedSineBilinear ℓ I W fi gi), abs_add_le (weightedSineBilinear ℓ I W fr gi) (weightedSineBilinear ℓ I W fi gr)]
  set C₀ : ℝ := Real.pi * Z₀ / (2 * L_b)
  have hbi : ∀ {p q : ℝ → ℝ}, ContinuousOn p (Icc 0 (Real.pi / ℓ)) → ContinuousOn q (Icc 0 (Real.pi / ℓ)) → (∀ s, |p s| ≤ ‖f s‖) → (∀ s, |q s| ≤ ‖g s‖) →
      |weightedSineBilinear ℓ I W p q| ≤ C₀ * Real.sqrt (∫ s in (0 : ℝ)..(Real.pi / ℓ), ‖f s‖ ^ 2) * Real.sqrt (∫ s in (0 : ℝ)..(Real.pi / ℓ), ‖g s‖ ^ 2) := fun {p q} hp hq hpf hqg =>
    (abs_weightedSineBilinear_le hℓ hLb hZ₀ hI_pos hI_lb hW_bd hp hq).trans <|
      mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (intervalIntegral.integral_mono_on hpiℓ ((hp.pow 2).intervalIntegrable_of_Icc hpiℓ) ((hf.norm.pow 2).intervalIntegrable_of_Icc hpiℓ) fun s _ => by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hpf s) 2)) (by positivity))
        (Real.sqrt_le_sqrt (intervalIntegral.integral_mono_on hpiℓ ((hq.pow 2).intervalIntegrable_of_Icc hpiℓ) ((hg.norm.pow 2).intervalIntegrable_of_Icc hpiℓ) fun s _ => by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hqg s) 2)) (Real.sqrt_nonneg _) (by positivity)
  have hfr : ContinuousOn fr (Icc 0 (Real.pi / ℓ)) := Complex.continuous_re.comp_continuousOn hf; have hfi : ContinuousOn fi (Icc 0 (Real.pi / ℓ)) := Complex.continuous_im.comp_continuousOn hf
  have hgr : ContinuousOn gr (Icc 0 (Real.pi / ℓ)) := Complex.continuous_re.comp_continuousOn hg; have hgi : ContinuousOn gi (Icc 0 (Real.pi / ℓ)) := Complex.continuous_im.comp_continuousOn hg
  linarith [hnorm_le, hbi hfr hgr (fun s => Complex.abs_re_le_norm (f s)) (fun s => Complex.abs_re_le_norm (g s)),
    hbi hfi hgi (fun s => Complex.abs_im_le_norm (f s)) (fun s => Complex.abs_im_le_norm (g s)),
    hbi hfr hgi (fun s => Complex.abs_re_le_norm (f s)) (fun s => Complex.abs_im_le_norm (g s)),
    hbi hfi hgr (fun s => Complex.abs_im_le_norm (f s)) (fun s => Complex.abs_re_le_norm (g s)),
    show 4 * (C₀ * Real.sqrt (∫ s in (0 : ℝ)..(Real.pi / ℓ), ‖f s‖ ^ 2) * Real.sqrt (∫ s in (0 : ℝ)..(Real.pi / ℓ), ‖g s‖ ^ 2)) = (2 * Real.pi * Z₀ / L_b) * Real.sqrt (∫ s in (0 : ℝ)..(Real.pi / ℓ), ‖f s‖ ^ 2) * Real.sqrt (∫ s in (0 : ℝ)..(Real.pi / ℓ), ‖g s‖ ^ 2) by dsimp only [C₀]; ring]

/-- Zero-extended complex deformed feature `s`-derivative on `(0, π/mesh k)`. -/
def deformedFeatureDerivC (S : PhysicalSourceSequence) (k : ℕ) (γ : ℝ) (z : ℂ) (s : ℝ) : ℂ :=
  if s ∈ Ioo (0 : ℝ) (Real.pi / mesh k) then
    let x := S.a_raw k * Real.cos (mesh k * s)
    (S.commonCutoff k x : ℂ) * (featC S k z γ x *
      (((-γ * (2 * Real.pi * Real.sinh (2 * Real.pi * Real.sqrt (2 * S.C * S.e_canon k x)) *
        (S.C / Real.sqrt (2 * S.C * S.e_canon k x)) * deriv (S.e_canon k) x) : ℝ) : ℂ) -
       z * ((deriv (S.E_q k) x : ℝ) : ℂ))) * ((-(S.a_raw k * mesh k * Real.sin (mesh k * s)) : ℝ) : ℂ)
  else 0

private lemma cos_mem_Ioo_aRaw (S : PhysicalSourceSequence) (k : ℕ) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) (Real.pi / mesh k)) :
    S.a_raw k * Real.cos (mesh k * s) ∈ Ioo (-(S.a_raw k)) (S.a_raw k) := by
  have hm := mesh_pos k
  have hsin_pos : 0 < Real.sin (mesh k * s) := Real.sin_pos_of_pos_of_lt_pi (mul_pos hm hs.1)
    (by have := mul_lt_mul_of_pos_left hs.2 hm; rwa [mul_div_cancel₀ _ hm.ne'] at this)
  have hcos_lt : |Real.cos (mesh k * s)| < 1 := by rw [abs_lt]; constructor <;> nlinarith [Real.sin_sq_add_cos_sq (mesh k * s), sq_pos_of_pos hsin_pos]
  rw [abs_lt] at hcos_lt; exact ⟨by nlinarith [S.ha_raw k], by nlinarith [S.ha_raw k]⟩

private lemma hasDerivAt_featC (S : PhysicalSourceSequence) (k : ℕ) (γ : ℝ) (z : ℂ)
    {x : ℝ} (hx : x ∈ Ioo (-(S.a_raw k)) (S.a_raw k)) :
    HasDerivAt (featC S k z γ)
      (featC S k z γ x * (((-γ * (2 * Real.pi * Real.sinh (2 * Real.pi * Real.sqrt (2 * S.C * S.e_canon k x)) *
        (S.C / Real.sqrt (2 * S.C * S.e_canon k x)) * deriv (S.e_canon k) x) : ℝ) : ℂ) - z * ((deriv (S.E_q k) x : ℝ) : ℂ))) x := by
  have hxe := ((S.he_C1 k).differentiableOn (by norm_num) x hx).differentiableAt (isOpen_Ioo.mem_nhds hx) |>.hasDerivAt
  have hxE := ((S.hEq_C1 k).differentiableOn (by norm_num) x hx).differentiableAt (isOpen_Ioo.mem_nhds hx) |>.hasDerivAt
  convert (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x ((((hasDerivAt_diracX S.hC (S.he_pos_open k x hx)).comp x hxe).const_mul (-γ)).exp)).mul
    ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hxE).const_mul (-z)).cexp using 1
  dsimp only [Function.comp_apply, Complex.ofRealCLM_apply]; unfold featC; push_cast; ring

private lemma continuousOn_featC_deriv (S : PhysicalSourceSequence) (k : ℕ) (γ : ℝ) (z : ℂ)
    {a_lo a_hi : ℝ} (hsub : Icc a_lo a_hi ⊆ Ioo (-(S.a_raw k)) (S.a_raw k)) :
    ContinuousOn (fun x => featC S k z γ x *
      (((-γ * (2 * Real.pi * Real.sinh (2 * Real.pi * Real.sqrt (2 * S.C * S.e_canon k x)) *
        (S.C / Real.sqrt (2 * S.C * S.e_canon k x)) * deriv (S.e_canon k) x) : ℝ) : ℂ) - z * ((deriv (S.E_q k) x : ℝ) : ℂ))) (Icc a_lo a_hi) := by
  have hsq_c : ContinuousOn (fun x => Real.sqrt (2 * S.C * S.e_canon k x)) (Icc a_lo a_hi) :=
    Real.continuous_sqrt.comp_continuousOn ((continuousOn_const (c := 2 * S.C)).mul ((S.he_cont k).mono fun x hx => ⟨(hsub hx).1.le, (hsub hx).2.le⟩))
  have hsq_ne : ∀ x ∈ Icc a_lo a_hi, Real.sqrt (2 * S.C * S.e_canon k x) ≠ 0 := fun x hx =>
    (Real.sqrt_pos.mpr (mul_pos (mul_pos two_pos S.hC) (S.he_pos_open k x (hsub hx)))).ne'
  exact ((continuousOn_featC S k z γ).mono fun x hx => ⟨(hsub hx).1.le, (hsub hx).2.le⟩).mul
    ((Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.mul (((continuousOn_const.mul (Real.continuous_sinh.comp_continuousOn
      (continuousOn_const.mul hsq_c))).mul (continuousOn_const.div hsq_c hsq_ne)).mul (((S.he_C1 k).continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl).mono hsub)))).sub
      (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn (((S.hEq_C1 k).continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl).mono hsub))))

private lemma continuousOn_deformedFeatureDerivC (S : PhysicalSourceSequence) (k : ℕ) (γ : ℝ) (z : ℂ) :
    ContinuousOn (deformedFeatureDerivC S k γ z) (Icc 0 (Real.pi / mesh k)) := by
  have hspec := S.commonCutoff_spec k
  set a_lo := -(S.a_raw k) + S.commonWidth k; set a_hi := S.a_raw k - S.commonWidth k
  have hsub : Icc a_lo a_hi ⊆ Ioo (-(S.a_raw k)) (S.a_raw k) := fun x hx => ⟨by linarith [hx.1, hspec.1], by linarith [hx.2, hspec.1]⟩
  have hHx_c := continuousOn_cutoff_mul_ite (a_raw := S.a_raw k) (by linarith [hspec.1]) (by linarith [hspec.1, hspec.2.1]) (by linarith [hspec.1])
    hspec.2.2.1.continuous hspec.2.2.2.2.1 (continuousOn_featC_deriv S k γ z hsub)
  refine ((hHx_c.comp (by fun_prop : Continuous fun s => S.a_raw k * Real.cos (mesh k * s)).continuousOn fun s _ => by
      have hc := Real.abs_cos_le_one (mesh k * s); rw [abs_le] at hc; exact ⟨by nlinarith [S.ha_raw k], by nlinarith [S.ha_raw k]⟩).mul
    (Complex.continuous_ofReal.comp (by fun_prop : Continuous fun s => -(S.a_raw k * mesh k * Real.sin (mesh k * s)))).continuousOn).congr fun s hs => ?_
  unfold deformedFeatureDerivC; dsimp only [Function.comp_apply, Pi.mul_apply]
  by_cases hio : s ∈ Ioo (0 : ℝ) (Real.pi / mesh k)
  · rw [if_pos hio]
    by_cases hband : S.a_raw k * Real.cos (mesh k * s) ∈ Icc a_lo a_hi
    · rw [if_pos hband]
    · rw [if_neg hband]
      have hout : S.a_raw k * Real.cos (mesh k * s) ≤ a_lo ∨ a_hi ≤ S.a_raw k * Real.cos (mesh k * s) := by
        rw [Set.mem_Icc, not_and_or] at hband; rcases hband with h | h <;> [exact Or.inl (le_of_not_ge h); exact Or.inr (le_of_not_ge h)]
      rw [hspec.2.2.2.2.1 _ hout]; simp
  · rw [if_neg hio]
    have hsin0 : Real.sin (mesh k * s) = 0 := by
      rw [Set.mem_Ioo, not_and_or] at hio; rcases hio with h | h
      · simp [le_antisymm (le_of_not_gt h) hs.1]
      · rw [le_antisymm hs.2 (le_of_not_gt h), mul_div_cancel₀ _ (mesh_pos k).ne', Real.sin_pi]
    simp [hsin0]

private lemma norm_deformedFeatureDerivC_le (S : PhysicalSourceSequence) (k : ℕ) {γ p M s : ℝ} {z : ℂ}
    (hγ : 0 ≤ γ) (hp : 0 < p) (hpM : p ≤ M) (hz_re : p ≤ z.re) (hz_norm : ‖z‖ ≤ M) (hs : 0 < s) :
    ‖deformedFeatureDerivC S k γ z s‖ ≤ (M / p) * deformedFeatureMajorant S p γ s := by
  by_cases hio : s ∈ Ioo (0 : ℝ) (Real.pi / mesh k)
  · unfold deformedFeatureDerivC; rw [if_pos hio]
    set x := S.a_raw k * Real.cos (mesh k * s); have hx_open := cos_mem_Ioo_aRaw S k hio
    have hcos_d : HasDerivAt (fun t => S.a_raw k * Real.cos (mesh k * t)) (-(S.a_raw k * mesh k * Real.sin (mesh k * s))) s := by
      convert ((Real.hasDerivAt_cos (mesh k * s)).comp s (by simpa using (hasDerivAt_id s).const_mul (mesh k))).const_mul (S.a_raw k) using 1; ring
    have hR_der : deriv (S.R_pull k) s = deriv (S.e_canon k) x * (-(S.a_raw k * mesh k * Real.sin (mesh k * s))) :=
      ((((S.he_C1 k).differentiableOn (by norm_num) x hx_open).differentiableAt (isOpen_Ioo.mem_nhds hx_open) |>.hasDerivAt).comp s hcos_d).deriv
    have hE_der : deriv (S.E_pull k) s = deriv (S.E_q k) x * (-(S.a_raw k * mesh k * Real.sin (mesh k * s))) :=
      ((((S.hEq_C1 k).differentiableOn (by norm_num) x hx_open).differentiableAt (isOpen_Ioo.mem_nhds hx_open) |>.hasDerivAt).comp s hcos_d).deriv
    have hrew : (S.commonCutoff k x : ℂ) * (featC S k z γ x * (((-γ * (2 * Real.pi * Real.sinh (2 * Real.pi * Real.sqrt (2 * S.C * S.e_canon k x)) *
          (S.C / Real.sqrt (2 * S.C * S.e_canon k x)) * deriv (S.e_canon k) x) : ℝ) : ℂ) - z * ((deriv (S.E_q k) x : ℝ) : ℂ))) * ((-(S.a_raw k * mesh k * Real.sin (mesh k * s)) : ℝ) : ℂ) =
        (S.commonCutoff k x : ℂ) * featC S k z γ x * (((-γ * (2 * Real.pi * Real.sinh (2 * Real.pi * Real.sqrt (2 * S.C * S.R_pull k s)) *
          (S.C / Real.sqrt (2 * S.C * S.R_pull k s)) * deriv (S.R_pull k) s) : ℝ) : ℂ) - z * ((deriv (S.E_pull k) s : ℝ) : ℂ)) := by
      rw [hR_der, hE_der]; unfold PhysicalSourceSequence.R_pull; dsimp only [x]; push_cast; ring
    rw [hrew, norm_mul, norm_mul, Complex.norm_real]
    have hχ_bd := (S.commonCutoff_spec k).2.2.2.1 x; rw [Real.norm_of_nonneg hχ_bd.1]; have hX_ge1 := one_le_diracX S.C (S.R_pull k s)
    have hX'_bd := diracX_deriv_div_le S.hC (show 0 < S.R_pull k s from S.he_pos_open k x hx_open)
    have hE_lb := S.hE_lb k s hio; have hR'_bd : |deriv (S.R_pull k) s| ≤ rStar S.A₀ s := S.hR_deriv_bd k s hio; have hE'_bd : |deriv (S.E_pull k) s| ≤ s / S.C := S.hE_deriv_bd k s hio
    have hγX_exp : γ * diracX S.C (S.R_pull k s) * Real.exp (-γ * diracX S.C (S.R_pull k s)) ≤ 2 * Real.exp (-1) * Real.exp (-γ / 2) := by
      set t := γ * diracX S.C (S.R_pull k s)
      have hte : t * Real.exp (-t / 2) ≤ 2 * Real.exp (-1) := by
        have h2 := mul_le_mul_of_nonneg_right (show t / 2 ≤ Real.exp (t / 2 - 1) by linarith [Real.add_one_le_exp (t / 2 - 1)]) (Real.exp_pos (-t / 2)).le
        rw [← Real.exp_add, show t / 2 - 1 + -t / 2 = -1 by ring] at h2; linarith
      rw [show -γ * diracX S.C (S.R_pull k s) = -t by dsimp only [t]; ring, show Real.exp (-t) = Real.exp (-t / 2) * Real.exp (-t / 2) by rw [← Real.exp_add]; congr 1; ring, ← mul_assoc]
      exact mul_le_mul hte (Real.exp_le_exp.mpr (by dsimp only [t]; nlinarith)) (Real.exp_pos _).le (by positivity)
    have hfeat_norm : ‖featC S k z γ x‖ ≤ Real.exp (-γ * diracX S.C (S.R_pull k s)) * Real.exp (-p * S.c_star * s ^ 2) := by
      unfold featC; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_mul_of_nonneg_left ((ReplicaDirac.norm_cexp_neg_le hz_re (le_trans (by have := S.hc_star; positivity) hE_lb)).trans (Real.exp_le_exp.mpr (by nlinarith))) (Real.exp_pos _).le
    have htri : ‖((-γ * (2 * Real.pi * Real.sinh (2 * Real.pi * Real.sqrt (2 * S.C * S.R_pull k s)) * (S.C / Real.sqrt (2 * S.C * S.R_pull k s)) * deriv (S.R_pull k) s) : ℝ) : ℂ) - z * ((deriv (S.E_pull k) s : ℝ) : ℂ)‖ ≤
        γ * (4 * Real.pi ^ 2 * S.C * diracX S.C (S.R_pull k s)) * rStar S.A₀ s + M * (s / S.C) := by
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_nonneg hγ, abs_of_nonneg hX'_bd.1]
        exact (mul_le_mul_of_nonneg_left (mul_le_mul hX'_bd.2 hR'_bd (abs_nonneg _) (by have := S.hC; positivity)) hγ).trans_eq (by ring)
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]; exact mul_le_mul hz_norm hE'_bd (abs_nonneg _) (hp.le.trans hpM)
    have hMp : 1 ≤ M / p := (one_le_div hp).mpr hpM
    calc S.commonCutoff k x * ‖featC S k z γ x‖ * ‖_‖
        ≤ 1 * (Real.exp (-γ * diracX S.C (S.R_pull k s)) * Real.exp (-p * S.c_star * s ^ 2)) *
            (γ * (4 * Real.pi ^ 2 * S.C * diracX S.C (S.R_pull k s)) * rStar S.A₀ s + M * (s / S.C)) :=
          mul_le_mul (mul_le_mul hχ_bd.2 hfeat_norm (norm_nonneg _) zero_le_one) htri (norm_nonneg _) (by positivity)
      _ = Real.exp (-p * S.c_star * s ^ 2) * ((4 * Real.pi ^ 2 * S.C) * (γ * diracX S.C (S.R_pull k s) * Real.exp (-γ * diracX S.C (S.R_pull k s))) * rStar S.A₀ s +
            Real.exp (-γ * diracX S.C (S.R_pull k s)) * (M * (s / S.C))) := by ring
      _ ≤ Real.exp (-p * S.c_star * s ^ 2) * ((4 * Real.pi ^ 2 * S.C) * (2 * Real.exp (-1) * Real.exp (-γ / 2)) * rStar S.A₀ s + Real.exp (-γ / 2) * (M * (s / S.C))) :=
          mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hγX_exp (by have := S.hC; positivity)) (rStar_nonneg S.hA₀ hs.le))
            (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith)) (by have := S.hC; have := hp.le.trans hpM; positivity))) (Real.exp_pos _).le
      _ = Real.exp (-γ / 2) * Real.exp (-p * S.c_star * s ^ 2) * (8 * Real.pi ^ 2 * S.C * Real.exp (-1) * rStar S.A₀ s + M * (s / S.C)) := by ring
      _ ≤ Real.exp (-γ / 2) * Real.exp (-p * S.c_star * s ^ 2) * ((M / p) * (8 * Real.pi ^ 2 * S.C * Real.exp (-1) * rStar S.A₀ s) + (M / p) * (p * (s / S.C))) :=
          mul_le_mul_of_nonneg_left (add_le_add (le_mul_of_one_le_left (by have := S.hC; have := rStar_nonneg S.hA₀ hs.le; positivity) hMp)
            (le_of_eq (by field_simp [hp.ne']))) (by positivity)
      _ = (M / p) * deformedFeatureMajorant S p γ s := by unfold deformedFeatureMajorant; ring
  · unfold deformedFeatureDerivC; rw [if_neg hio, norm_zero]
    exact mul_nonneg (div_nonneg (hp.le.trans hpM) hp.le) (deformedFeatureMajorant_nonneg S hp.le hs.le)

private lemma featRow_eq_sineCoeff (S : PhysicalSourceSequence) (k : ℕ) (z : ℂ) (γ : ℝ) (n : (S.toPhysicalData k).I) :
    featRow S k z γ n =
      ((-(1 / Real.pi) * Real.sqrt (Real.pi / 2) * Real.sqrt (S.modeWeight k n.1 / (mesh k * (n.1 : ℝ))) : ℝ) : ℂ) *
        finiteSineCoeffC (mesh k) n.1 (deformedFeatureDerivC S k γ z) := by
  let P := S.toPhysicalData k; have hm := mesh_pos k; have hpiℓ : 0 ≤ Real.pi / mesh k := div_nonneg Real.pi_pos.le hm.le
  have hhq_ne : ∀ s ∈ Ioo (0 : ℝ) (Real.pi / mesh k), P.h_q (P.a_raw * Real.cos (mesh k * s)) ≠ 0 :=
    fun s hs => (S.hhq_pos_open k _ (cos_mem_Ioo_aRaw S k hs)).ne'
  have hsub : Icc P.a_lo P.a_hi ⊆ Ioo (-(S.a_raw k)) (S.a_raw k) := fun x hx =>
    ⟨lt_of_lt_of_le (show -(S.a_raw k) < P.a_lo from P.ha_lo) hx.1, lt_of_le_of_lt hx.2 (show P.a_hi < S.a_raw k from P.ha_hi)⟩
  have hrow := physical_signed_row_interior_complex P (n := n) hm (S.modeWeight_bounds k n.1).1 (S.hr_fac k) hhq_ne
    (continuousOn_featC S k z γ) (fun x hx => hasDerivAt_featC S k γ z (hsub hx)) (continuousOn_featC_deriv S k γ z hsub)
  change ((modeAmplitude P.W n.1 : ℝ) : ℂ) *
      (∫ x in (-P.a_raw)..P.a_raw, featC S k z γ x * ((physicalQn P.a_raw P.r P.h_q P.χ n.1 x * P.r x : ℝ) : ℂ)) = _
  rw [hrow]
  have hint_eq : ∫ s in (0 : ℝ)..(Real.pi / mesh k),
      ((P.χ (P.a_raw * Real.cos (mesh k * s)) * Real.sin (mesh k * (n.1 : ℝ) * s) : ℝ) : ℂ) *
        ((if P.a_raw * Real.cos (mesh k * s) ∈ Icc P.a_lo P.a_hi then featC S k z γ (P.a_raw * Real.cos (mesh k * s)) *
          (((-γ * (2 * Real.pi * Real.sinh (2 * Real.pi * Real.sqrt (2 * S.C * S.e_canon k (P.a_raw * Real.cos (mesh k * s)))) *
            (S.C / Real.sqrt (2 * S.C * S.e_canon k (P.a_raw * Real.cos (mesh k * s)))) * deriv (S.e_canon k) (P.a_raw * Real.cos (mesh k * s))) : ℝ) : ℂ) -
           z * ((deriv (S.E_q k) (P.a_raw * Real.cos (mesh k * s)) : ℝ) : ℂ)) else 0) * ((-(P.a_raw * mesh k * Real.sin (mesh k * s)) : ℝ) : ℂ)) =
      ∫ s in (0 : ℝ)..(Real.pi / mesh k), ((Real.sin (mesh k * (n.1 : ℝ) * s) : ℝ) : ℂ) * deformedFeatureDerivC S k γ z s := by
    rw [intervalIntegral.integral_of_le hpiℓ, intervalIntegral.integral_of_le hpiℓ, MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_; unfold deformedFeatureDerivC; rw [if_pos hs]
    by_cases hb : P.a_raw * Real.cos (mesh k * s) ∈ Icc P.a_lo P.a_hi
    · rw [if_pos hb]; dsimp only [P, PhysicalSourceSequence.toPhysicalData]; push_cast; ring
    · rw [if_neg hb]; have hχ0 := P.hχ_supp _ (fun h => hb ⟨h.1.le, h.2.le⟩); dsimp only [P, PhysicalSourceSequence.toPhysicalData] at hχ0 ⊢; rw [hχ0]; simp
  rw [hint_eq]; unfold finiteSineCoeffC; rw [← mul_assoc]; congr 1; rw [← Complex.ofReal_mul]; congr 1
  have hW_nn := (S.modeWeight_bounds k n.1).1; have hbn_pos : 0 < mesh k * (n.1 : ℝ) := mul_pos hm (by exact_mod_cast P.hI_pos n.1 n.2)
  have hsq_eq : Real.sqrt (mesh k * S.modeWeight k n.1 / (mesh k * (n.1 : ℝ))) =
      Real.sqrt (Real.pi / 2) * Real.sqrt (S.modeWeight k n.1 / (mesh k * (n.1 : ℝ))) * Real.sqrt (2 * mesh k / Real.pi) := by
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]; congr 1; field_simp [Real.pi_pos.ne', hm.ne', hbn_pos.ne']
  dsimp only [P, PhysicalSourceSequence.toPhysicalData]; rw [hsq_eq]; ring

/-- **Unified Complex Feature-Row Bilinear Bound.** -/
lemma norm_sum_featRow_mul_le (S : PhysicalSourceSequence) {p M : ℝ} (hp : 0 < p) (hpM : p ≤ M) :
    ∃ C_bil : ℝ, 0 ≤ C_bil ∧ ∀ (k : ℕ) {γ₁ γ₂ : ℝ} {z₁ z₂ : ℂ}, 0 ≤ γ₁ → 0 ≤ γ₂ → p ≤ z₁.re → p ≤ z₂.re → ‖z₁‖ ≤ M → ‖z₂‖ ≤ M →
      ‖∑ n : (S.toPhysicalData k).I, featRow S k z₁ γ₁ n * featRow S k z₂ γ₂ n‖ ≤ C_bil * Real.exp (-(γ₁ + γ₂) / 2) := by
  obtain ⟨C_s, hCs_nn, hMs⟩ := integrableOn_sq_deformedFeatureMajorant S hp
  refine ⟨(2 * S.Z₀ / (Real.pi * S.b₀)) * (M / p) ^ 2 * C_s, by have := S.hZ₀; have := S.hb₀; have := hp.le.trans hpM; positivity,
    fun k γ₁ γ₂ z₁ z₂ hγ₁ hγ₂ hz₁_re hz₂_re hz₁_n hz₂_n => ?_⟩
  have hm := mesh_pos k; have hpiℓ : 0 ≤ Real.pi / mesh k := div_nonneg Real.pi_pos.le hm.le
  have hsum_eq : ∑ n : (S.toPhysicalData k).I, featRow S k z₁ γ₁ n * featRow S k z₂ γ₂ n =
      ((1 / Real.pi ^ 2 : ℝ) : ℂ) * weightedSineBilinearC (mesh k) (S.headIdx k) (S.modeWeight k) (deformedFeatureDerivC S k γ₁ z₁) (deformedFeatureDerivC S k γ₂ z₂) := by
    let term : ℕ → ℂ := fun n =>
      ((-(1 / Real.pi) * Real.sqrt (Real.pi / 2) * Real.sqrt (S.modeWeight k n / (mesh k * (n : ℝ))) : ℝ) : ℂ) * finiteSineCoeffC (mesh k) n (deformedFeatureDerivC S k γ₁ z₁) *
      (((-(1 / Real.pi) * Real.sqrt (Real.pi / 2) * Real.sqrt (S.modeWeight k n / (mesh k * (n : ℝ))) : ℝ) : ℂ) * finiteSineCoeffC (mesh k) n (deformedFeatureDerivC S k γ₂ z₂))
    rw [show ∑ n : (S.toPhysicalData k).I, featRow S k z₁ γ₁ n * featRow S k z₂ γ₂ n = ∑ n ∈ S.headIdx k, term n by simp_rw [featRow_eq_sineCoeff]; exact Finset.sum_coe_sort (S.headIdx k) term]
    unfold weightedSineBilinearC; rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun n hn => ?_
    have hW_nn := (S.modeWeight_bounds k n).1; have hbn_pos : 0 < mesh k * (n : ℝ) := mul_pos hm (by exact_mod_cast (S.headIdx_mem_bounds k hn).1)
    have hcoeff : ((-(1 / Real.pi) * Real.sqrt (Real.pi / 2) * Real.sqrt (S.modeWeight k n / (mesh k * (n : ℝ))) : ℝ) : ℂ) *
        ((-(1 / Real.pi) * Real.sqrt (Real.pi / 2) * Real.sqrt (S.modeWeight k n / (mesh k * (n : ℝ))) : ℝ) : ℂ) =
        ((1 / Real.pi ^ 2 : ℝ) : ℂ) * ((Real.pi / 2 : ℝ) : ℂ) * ((S.modeWeight k n / (mesh k * (n : ℝ)) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul]; congr 1
      calc _ = (1 / Real.pi ^ 2) * (Real.sqrt (Real.pi / 2) * Real.sqrt (Real.pi / 2)) * (Real.sqrt (S.modeWeight k n / (mesh k * (n : ℝ))) * Real.sqrt (S.modeWeight k n / (mesh k * (n : ℝ)))) := by ring
        _ = _ := by rw [Real.mul_self_sqrt (by positivity), Real.mul_self_sqrt (div_nonneg hW_nn hbn_pos.le)]
    dsimp only [term]; linear_combination finiteSineCoeffC (mesh k) n (deformedFeatureDerivC S k γ₁ z₁) * finiteSineCoeffC (mesh k) n (deformedFeatureDerivC S k γ₂ z₂) * hcoeff
  have hL2 : ∀ {γ : ℝ} {z : ℂ}, 0 ≤ γ → p ≤ z.re → ‖z‖ ≤ M →
      Real.sqrt (∫ s in (0 : ℝ)..(Real.pi / mesh k), ‖deformedFeatureDerivC S k γ z s‖ ^ 2) ≤ (M / p) * Real.sqrt C_s * Real.exp (-γ / 2) := fun {γ z} hγ hz_r hz_n => by
    rw [intervalIntegral.integral_of_le hpiℓ]
    have hint_c : IntegrableOn (fun s => ‖deformedFeatureDerivC S k γ z s‖ ^ 2) (Ioc 0 (Real.pi / mesh k)) volume := (((continuousOn_deformedFeatureDerivC S k γ z).norm.pow 2).integrableOn_Icc).mono_set Ioc_subset_Icc_self
    have hdom : IntegrableOn (fun s => (M / p) ^ 2 * (deformedFeatureMajorant S p γ s) ^ 2) (Ioi 0) volume := (hMs γ).1.const_mul ((M / p) ^ 2)
    have hle1 : ∫ s in Ioc 0 (Real.pi / mesh k), ‖deformedFeatureDerivC S k γ z s‖ ^ 2 ≤ (M / p) ^ 2 * (C_s * Real.exp (-γ)) :=
      (setIntegral_mono_on hint_c (hdom.mono_set Ioc_subset_Ioi_self) measurableSet_Ioc fun s hs => (pow_le_pow_left₀ (norm_nonneg _) (norm_deformedFeatureDerivC_le S k hγ hp hpM hz_r hz_n hs.1) 2).trans_eq (by ring)).trans <|
      (setIntegral_mono_set hdom (Eventually.of_forall fun _ => by positivity) (Eventually.of_forall fun _ h => h.1)).trans <| by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left (hMs γ).2 (by positivity)
    refine (Real.sqrt_le_sqrt hle1).trans_eq ?_
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (div_nonneg (hp.le.trans hpM) hp.le), Real.sqrt_mul hCs_nn,
      show Real.exp (-γ) = Real.exp (-γ / 2) ^ 2 by rw [sq, ← Real.exp_add]; congr 1; ring, Real.sqrt_sq (Real.exp_pos _).le, mul_assoc]
  rw [hsum_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hb := norm_weightedSineBilinearC_le hm S.hb₀ S.hZ₀ (fun n hn => (S.headIdx_mem_bounds k hn).1) (fun n hn => (S.headIdx_mem_bounds k hn).2.1)
    (fun n _ => S.modeWeight_bounds k n) (continuousOn_deformedFeatureDerivC S k γ₁ z₁) (continuousOn_deformedFeatureDerivC S k γ₂ z₂)
  calc (1 / Real.pi ^ 2) * ‖weightedSineBilinearC (mesh k) (S.headIdx k) (S.modeWeight k) (deformedFeatureDerivC S k γ₁ z₁) (deformedFeatureDerivC S k γ₂ z₂)‖
      ≤ (1 / Real.pi ^ 2) * ((2 * Real.pi * S.Z₀ / S.b₀) * ((M / p) * Real.sqrt C_s * Real.exp (-γ₁ / 2)) * ((M / p) * Real.sqrt C_s * Real.exp (-γ₂ / 2))) :=
        mul_le_mul_of_nonneg_left (hb.trans (mul_le_mul (mul_le_mul_of_nonneg_left (hL2 hγ₁ hz₁_re hz₁_n) (by have := S.hZ₀; have := S.hb₀; positivity))
          (hL2 hγ₂ hz₂_re hz₂_n) (Real.sqrt_nonneg _) (by have := S.hZ₀; have := S.hb₀; have := hp.le.trans hpM; positivity))) (by positivity)
    _ = (2 * S.Z₀ / (Real.pi * S.b₀)) * (M / p) ^ 2 * (Real.sqrt C_s * Real.sqrt C_s) * (Real.exp (-γ₁ / 2) * Real.exp (-γ₂ / 2)) := by field_simp [Real.pi_pos.ne']
    _ = (2 * S.Z₀ / (Real.pi * S.b₀)) * (M / p) ^ 2 * C_s * Real.exp (-(γ₁ + γ₂) / 2) := by rw [Real.mul_self_sqrt hCs_nn, ← Real.exp_add, show -γ₁ / 2 + -γ₂ / 2 = -(γ₁ + γ₂) / 2 by ring]

/-- **Uniform Complex `∑ Q_{n,n}` Bound on Compact Subsets of `arcStrip`.** -/
lemma norm_physicalQMat_sum_uniform_le (S : PhysicalSourceSequence) {p M : ℝ} (hp : 0 < p) (hpM : p ≤ M) :
    ∃ C_Q : ℝ, 0 ≤ C_Q ∧ ∀ (k : ℕ) {S_arc T_arc : ℂ}, p ≤ S_arc.re → p ≤ T_arc.re → ‖S_arc‖ ≤ M → ‖T_arc‖ ≤ M →
      ‖∑ n : (S.toPhysicalData k).I, (S.toPhysicalData k).physicalQMat S_arc T_arc n n‖ ≤ C_Q := by
  obtain ⟨C_bil, hCb_nn, hCb⟩ := norm_sum_featRow_mul_le S hp hpM
  refine ⟨(Real.pi / (2 * S.C)) * C_bil, by have := S.hC; positivity, fun k S_arc T_arc hSr hTr hSn hTn => ?_⟩
  set P := S.toPhysicalData k; have hdiag := (physicalRows_eq_laplace S k (lt_of_lt_of_le hp hSr) (lt_of_lt_of_le hp hTr)).2.2
  have hint_n : ∀ n : P.I, IntegrableOn (fun γ => featRow S k S_arc γ n * featRow S k T_arc γ n) (Ioi 0) volume := fun n => by
    rcases featRow_Ioi_ok S k n with ⟨Cn, hCn, hok⟩; exact integrableOn_mul_exp_neg (hok (hp.le.trans hSr)).1 (hok (hp.le.trans hTr)).1 hCn (hok (hp.le.trans hSr)).2 (hok (hp.le.trans hTr)).2
  rw [Finset.sum_congr rfl fun n _ => hdiag n n, ← Finset.mul_sum, ← integral_finset_sum _ fun n _ => hint_n n, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by have := S.hC; positivity)]
  have hdom : IntegrableOn (fun γ : ℝ => C_bil * Real.exp (-γ)) (Ioi 0) volume := by simpa [neg_one_mul] using (integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0).const_mul C_bil
  refine mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans <| (setIntegral_mono_on (integrable_finset_sum _ fun n _ => hint_n n).norm hdom measurableSet_Ioi
    fun γ (hγ : 0 < γ) => by simpa [show -(γ + γ) / 2 = -γ by ring] using hCb k hγ.le hγ.le hSr hTr hSn hTn).trans_eq ?_) (by have := S.hC; positivity)
  rw [integral_const_mul, show (∫ γ in Ioi (0 : ℝ), Real.exp (-γ)) = 1 by simpa [neg_one_mul] using integral_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) (0 : ℝ), mul_one]

/-- **Uniform Complex `∑ L_n V_n` Bound on Compact Subsets of `arcStrip`.** -/
lemma norm_physicalLRow_VRow_sum_uniform_le (S : PhysicalSourceSequence) {β p M : ℝ} (hβ : 0 < β) (hp : 0 < p) (hpM : p ≤ M) :
    ∃ C_L : ℝ, 0 ≤ C_L ∧ ∀ (k : ℕ) {S_arc T_arc : ℂ}, p ≤ S_arc.re → p ≤ T_arc.re → ‖S_arc‖ ≤ M → ‖T_arc‖ ≤ M →
      ‖∑ n : (S.toPhysicalData k).I, (S.toPhysicalData k).physicalLRow S_arc T_arc n * (S.toPhysicalData k).physicalVRow β n‖ ≤ C_L * ((S.toPhysicalData k).physicalZBase p).re := by
  set p' := min p β; have hp' : 0 < p' := lt_min hp hβ; set M' := max M β; have hp'M' : p' ≤ M' := (min_le_left p β).trans (hpM.trans (le_max_left M β))
  obtain ⟨C_bil, hCb_nn, hCb⟩ := norm_sum_featRow_mul_le S hp' hp'M'
  refine ⟨(2 * Real.pi / (3 * S.C)) * C_bil, by have := S.hC; positivity, fun k S_arc T_arc hSr hTr hSn hTn => ?_⟩
  set P := S.toPhysicalData k; have hZ_nn := (P.physical_emptyPartition_pos hp (S.hEq_cont k)).le
  have hV_eq : ∀ n : P.I, P.physicalVRow β n = featRow S k (β : ℂ) 0 n := fun n => by
    unfold PhysicalCoMovingDensityData.physicalVRow FiniteHeadDensitySource.scaledLinearRow featRow featC
    rw [Complex.ofReal_mul]; congr 1; rw [← intervalIntegral.integral_ofReal]
    exact intervalIntegral.integral_congr fun x _ => by dsimp only [P, PhysicalSourceSequence.toPhysicalData, PhysicalCoMovingDensityData.toFiniteHeadDensitySource]; simp [Complex.ofReal_exp]
  have hL_eq := (physicalRows_eq_laplace S k (lt_of_lt_of_le hp hSr) (lt_of_lt_of_le hp hTr)).2.1
  have hint_n : ∀ n : P.I, IntegrableOn (fun γ => (featRow S k S_arc γ n * featMass S k T_arc γ + featRow S k T_arc γ n * featMass S k S_arc γ) * featRow S k (β : ℂ) 0 n) (Ioi 0) volume := fun n => by
    rcases featRow_Ioi_ok S k n with ⟨Cn, hCn, hok⟩
    exact ((integrableOn_mul_exp_neg (hok (hp.le.trans hSr)).1 (continuousOn_featMass_Ioi S k hp hTr) hCn (hok (hp.le.trans hSr)).2 fun γ hγ => (norm_featMass_le S k hp hγ.le hTr).trans_eq (mul_comm _ _)).add
      (integrableOn_mul_exp_neg (hok (hp.le.trans hTr)).1 (continuousOn_featMass_Ioi S k hp hSr) hCn (hok (hp.le.trans hTr)).2 fun γ hγ => (norm_featMass_le S k hp hγ.le hSr).trans_eq (mul_comm _ _))).mul_const _
  have hsum_rew : ∑ n : P.I, P.physicalLRow S_arc T_arc n * P.physicalVRow β n = ((Real.pi / (2 * S.C) : ℝ) : ℂ) * ∫ γ in Ioi (0 : ℝ),
      (featMass S k T_arc γ * (∑ n : P.I, featRow S k S_arc γ n * featRow S k (β : ℂ) 0 n) + featMass S k S_arc γ * (∑ n : P.I, featRow S k T_arc γ n * featRow S k (β : ℂ) 0 n)) := by
    rw [Finset.sum_congr rfl fun n _ => by rw [hL_eq n, hV_eq n, mul_assoc, ← integral_mul_const], ← Finset.mul_sum, ← integral_finset_sum _ fun n _ => hint_n n]
    congr 1; refine setIntegral_congr_fun measurableSet_Ioi fun γ _ => ?_; simp_rw [add_mul, Finset.sum_add_distrib, Finset.mul_sum]; congr 1 <;> exact Finset.sum_congr rfl fun n _ => by ring
  rw [hsum_rew, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by have := S.hC; positivity)]
  have hdom : IntegrableOn (fun γ : ℝ => 2 * (P.physicalZBase p).re * C_bil * Real.exp (-(3 / 2 : ℝ) * γ)) (Ioi 0) volume := (integrableOn_exp_mul_Ioi (by norm_num : -(3 / 2 : ℝ) < 0) 0).const_mul _
  have hint_sum : IntegrableOn (fun γ => featMass S k T_arc γ * (∑ n : P.I, featRow S k S_arc γ n * featRow S k (β : ℂ) 0 n) + featMass S k S_arc γ * (∑ n : P.I, featRow S k T_arc γ n * featRow S k (β : ℂ) 0 n)) (Ioi 0) volume :=
    (integrable_finset_sum _ fun n _ => hint_n n).congr (Eventually.of_forall fun γ => by simp_rw [add_mul, Finset.sum_add_distrib, Finset.mul_sum]; congr 1 <;> exact Finset.sum_congr rfl fun n _ => by ring)
  have hle_int : ‖∫ γ in Ioi (0 : ℝ), (featMass S k T_arc γ * (∑ n : P.I, featRow S k S_arc γ n * featRow S k (β : ℂ) 0 n) +
      featMass S k S_arc γ * (∑ n : P.I, featRow S k T_arc γ n * featRow S k (β : ℂ) 0 n))‖ ≤ (4 / 3 : ℝ) * (P.physicalZBase p).re * C_bil := by
    refine (norm_integral_le_integral_norm _).trans <| (setIntegral_mono_on hint_sum.norm hdom measurableSet_Ioi fun γ (hγ : 0 < γ) => ?_).trans_eq ?_
    · refine (norm_add_le _ _).trans ?_; rw [norm_mul, norm_mul]
      have hβ_re : p' ≤ ((β : ℂ)).re := by simp [p']
      have hβ_n : ‖(β : ℂ)‖ ≤ M' := by rw [Complex.norm_real, Real.norm_of_nonneg hβ.le]; exact le_max_right M β
      have h1 := mul_le_mul (norm_featMass_le S k hp hγ.le hTr) (hCb k hγ.le le_rfl ((min_le_left p β).trans hSr) hβ_re (hSn.trans (le_max_left M β)) hβ_n) (norm_nonneg _) (by positivity)
      have h2 := mul_le_mul (norm_featMass_le S k hp hγ.le hSr) (hCb k hγ.le le_rfl ((min_le_left p β).trans hTr) hβ_re (hTn.trans (le_max_left M β)) hβ_n) (norm_nonneg _) (by positivity)
      have he3 : Real.exp (-γ) * Real.exp (-(γ + 0) / 2) = Real.exp (-(3 / 2 : ℝ) * γ) := by rw [← Real.exp_add]; congr 1; ring
      linarith [show Real.exp (-γ) * (P.physicalZBase p).re * (C_bil * Real.exp (-(γ + 0) / 2)) = (P.physicalZBase p).re * C_bil * Real.exp (-(3 / 2 : ℝ) * γ) by rw [← he3]; ring]
    · rw [integral_const_mul, integral_exp_mul_Ioi (by norm_num : -(3 / 2 : ℝ) < 0) (0 : ℝ)]; simp only [mul_zero, Real.exp_zero]; ring
  exact (mul_le_mul_of_nonneg_left hle_int (by have := S.hC; positivity)).trans_eq (by ring)

end ComplexFeatureBilinear

/-! ### Section 3: Vitali Complex Arc Transfer and Double-Cap Convergence -/

section VitaliComplexTransfer

private lemma physicalZBase_norm_lower_bound (S : PhysicalSourceSequence) {β : ℝ} (hβ : 0 < β) :
    ∃ z_min : ℝ, 0 < z_min ∧ ∀ k : ℕ, z_min ≤ ‖(S.toPhysicalData k).physicalZBase β‖ := by
  have hZ_re : Tendsto (fun k => ((S.toPhysicalData k).physicalZBase β).re) atTop (𝓝 (canonZ S.C β)) := by simpa using Complex.continuous_re.tendsto _ |>.comp (S.physicalZBase_tendsto_canonZ hβ)
  have hZ_pos := canonZ_pos S.hC hβ; obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hZ_re) (canonZ S.C β / 2) (half_pos hZ_pos)
  let S_fin : Finset ℝ := (Finset.range (N + 1)).image (fun k => ((S.toPhysicalData k).physicalZBase β).re) ∪ {canonZ S.C β / 2}
  have hne : S_fin.Nonempty := ⟨canonZ S.C β / 2, Finset.mem_union_right _ (Finset.mem_singleton_self _)⟩
  refine ⟨S_fin.min' hne, (Finset.lt_min'_iff _ _).mpr fun y hy => ?_, fun k => (?_ : S_fin.min' hne ≤ ((S.toPhysicalData k).physicalZBase β).re).trans (Complex.re_le_norm _)⟩
  · rcases Finset.mem_union.mp hy with hy1 | hy2
    · rcases Finset.mem_image.mp hy1 with ⟨j, _, rfl⟩; exact (S.toPhysicalData j).physical_emptyPartition_pos hβ (S.hEq_cont j)
    · rw [Finset.mem_singleton.mp hy2]; exact half_pos hZ_pos
  · by_cases hk : k ≤ N
    · exact Finset.min'_le _ _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le hk), rfl⟩))
    · have hdist := hN k (le_of_not_ge hk); rw [Real.dist_eq, abs_lt] at hdist; exact (Finset.min'_le _ _ (Finset.mem_union_right _ (Finset.mem_singleton_self _))).trans (by linarith [hdist.1])

private lemma norm_ownCoeff_compact_bound (S : PhysicalSourceSequence) {β p z_min M_Z M_V C_Q C_L : ℝ}
    (hβ : 0 < β) (hp : 0 < p) (hz : 0 < z_min) (hMZ : 0 ≤ M_Z) (hCQ : 0 ≤ C_Q) (hCL : 0 ≤ C_L) (k : ℕ) {S_arc T_arc : ℂ}
    (hSr : p ≤ S_arc.re) (hTr : p ≤ T_arc.re)
    (hZ : z_min ≤ ‖(S.toPhysicalData k).physicalZBase β‖) (hZp : ((S.toPhysicalData k).physicalZBase p).re ≤ M_Z)
    (hV : ‖∑ n : (S.toPhysicalData k).I, (S.toPhysicalData k).physicalVRow β n ^ 2‖ ≤ M_V)
    (hQb : ‖∑ n : (S.toPhysicalData k).I, (S.toPhysicalData k).physicalQMat S_arc T_arc n n‖ ≤ C_Q)
    (hLb : ‖∑ n : (S.toPhysicalData k).I, (S.toPhysicalData k).physicalLRow S_arc T_arc n * (S.toPhysicalData k).physicalVRow β n‖ ≤ C_L * ((S.toPhysicalData k).physicalZBase p).re) :
    ‖((S.toPhysicalData k).toPhysicalOwnResponse hβ (S.hEq_cont k) S_arc T_arc).ownCoeff‖ ≤
      C_Q / z_min + (C_L * M_Z) / z_min ^ 2 + ((Real.pi / (4 * S.C)) * M_Z ^ 2 * M_V) / z_min ^ 3 := by
  set P := S.toPhysicalData k
  rw [(P.toPhysicalOwnResponse hβ (S.hEq_cont k) S_arc T_arc).ownCoeff_eq]; dsimp only [PhysicalCoMovingDensityData.toPhysicalOwnResponse]
  have h1 : ‖(∑ n : P.I, P.physicalQMat S_arc T_arc n n) / P.physicalZBase β‖ ≤ C_Q / z_min := by rw [norm_div]; exact div_le_div₀ hCQ hQb hz hZ
  have h2 : ‖(∑ n : P.I, P.physicalLRow S_arc T_arc n * P.physicalVRow β n) / P.physicalZBase β ^ 2‖ ≤ (C_L * M_Z) / z_min ^ 2 := by
    rw [norm_div, norm_pow]; exact div_le_div₀ (mul_nonneg hCL hMZ) (hLb.trans (mul_le_mul_of_nonneg_left hZp hCL)) (sq_pos_of_pos hz) (pow_le_pow_left₀ hz.le hZ 2)
  have h3 : ‖P.physicalFBase S_arc T_arc * (∑ n : P.I, P.physicalVRow β n ^ 2) / P.physicalZBase β ^ 3‖ ≤ ((Real.pi / (4 * S.C)) * M_Z ^ 2 * M_V) / z_min ^ 3 := by
    rw [norm_div, norm_mul, norm_pow]
    have hF := (norm_physicalFBase_uniform_le S hp k hSr hTr).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (P.physical_emptyPartition_pos hp (S.hEq_cont k)).le hZp 2) (by have := S.hC; positivity))
    exact div_le_div₀ (by have := S.hC; have := (norm_nonneg _).trans hV; positivity) (mul_le_mul hF hV (norm_nonneg _) (by have := S.hC; positivity)) (pow_pos hz 3) (pow_le_pow_left₀ hz.le hZ 3)
  exact ((norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)).trans (add_le_add (add_le_add h1 h2) h3)

private lemma physicalFBase_vitali_arcStrip (S : PhysicalSourceSequence) {a β : ℝ} (ha : 0 < a) (hβ : 0 < β) :
    ∃ F₀_hol : ℂ → ℂ, DifferentiableOn ℂ F₀_hol (ReplicaDirac.arcStrip a β) ∧
      TendstoLocallyUniformlyOn (fun k α => (S.toPhysicalData k).physicalFBase (ReplicaDirac.arcS a α) (ReplicaDirac.arcT a β α)) F₀_hol atTop (ReplicaDirac.arcStrip a β) ∧
      ∀ x ∈ Ioo (-2 * a) (β + 2 * a), F₀_hol (x : ℂ) = (diracBaseF0 S.C (2 * a + x) (2 * a + β - x) : ℂ) :=
  ReplicaDirac.vitali_on_arcStrip ha hβ
    (fun k => (differentiableOn_physicalRows_arcStrip S k hβ).1)
    (fun K hK hK_sub => by
      obtain ⟨p, _, hp, _, hpm⟩ := ReplicaDirac.compact_arcStrip_bounds hK hK_sub
      obtain ⟨M_Z, _, hMZ⟩ := ReplicaDirac.exists_upper_bound_of_tendsto (by simpa using Complex.continuous_re.tendsto _ |>.comp (S.physicalZBase_tendsto_canonZ hp))
      exact ⟨(Real.pi / (4 * S.C)) * M_Z ^ 2, fun k α hα => (norm_physicalFBase_uniform_le S hp k (hpm α hα).1 (hpm α hα).2.1).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ((S.toPhysicalData k).physical_emptyPartition_pos hp (S.hEq_cont k)).le (hMZ k) 2) (by have := S.hC; positivity))⟩)
    (fun x hx => (physicalFBase_tendsto_diracBaseF0 S (by linarith [hx.1]) (by linarith [hx.2])).congr fun k => by
      rw [show ReplicaDirac.arcS a (x : ℂ) = ((2 * a + x : ℝ) : ℂ) by unfold ReplicaDirac.arcS; push_cast; ring,
        show ReplicaDirac.arcT a β (x : ℂ) = ((2 * a + β - x : ℝ) : ℂ) by unfold ReplicaDirac.arcT; push_cast; ring])

private lemma physicalOwnCoeff_vitali_arcStrip (S : PhysicalSourceSequence) {a β : ℝ} (ha : 0 < a) (hβ : 0 < β) (D : SharedRealAxisCollisionData)
    (hJ_real_lim : ∀ {S_arc T_arc : ℝ}, 0 < S_arc → 0 < T_arc →
      Tendsto (fun k => ((S.toPhysicalData k).toPhysicalOwnResponse hβ (S.hEq_cont k) (S_arc : ℂ) (T_arc : ℂ)).ownCoeff) atTop (𝓝 (D.J_co_real S_arc T_arc))) :
    ∃ J_co_hol : ℂ → ℂ, DifferentiableOn ℂ J_co_hol (ReplicaDirac.arcStrip a β) ∧
      TendstoLocallyUniformlyOn (fun k α => ((S.toPhysicalData k).toPhysicalOwnResponse hβ (S.hEq_cont k) (ReplicaDirac.arcS a α) (ReplicaDirac.arcT a β α)).ownCoeff) J_co_hol atTop (ReplicaDirac.arcStrip a β) ∧
      ∀ x ∈ Ioo (-2 * a) (β + 2 * a), J_co_hol (x : ℂ) = D.J_co_real (2 * a + x) (2 * a + β - x) := by
  obtain ⟨z_min, hz_min, hZ_norm_lb⟩ := physicalZBase_norm_lower_bound S hβ
  obtain ⟨M_V', _, hV_unif⟩ := ReplicaDirac.exists_upper_bound_of_tendsto (physicalVRow_sq_sum_tendsto_annularCZZPair S hβ).norm
  exact ReplicaDirac.vitali_on_arcStrip ha hβ
    (fun k => (differentiableOn_physicalRows_arcStrip S k hβ).2.2.2)
    (fun K hK hK_sub => by
      obtain ⟨p, M, hp, hpM, hpm⟩ := ReplicaDirac.compact_arcStrip_bounds hK hK_sub
      obtain ⟨M_Z, hMZ_nn, hMZ⟩ := ReplicaDirac.exists_upper_bound_of_tendsto (by simpa using Complex.continuous_re.tendsto _ |>.comp (S.physicalZBase_tendsto_canonZ hp))
      obtain ⟨C_Q, hCQ_nn, hCQ⟩ := norm_physicalQMat_sum_uniform_le S hp hpM
      obtain ⟨C_L, hCL_nn, hCL⟩ := norm_physicalLRow_VRow_sum_uniform_le S hβ hp hpM
      exact ⟨C_Q / z_min + (C_L * M_Z) / z_min ^ 2 + ((Real.pi / (4 * S.C)) * M_Z ^ 2 * M_V') / z_min ^ 3, fun k α hα =>
        norm_ownCoeff_compact_bound S hβ hp hz_min hMZ_nn hCQ_nn hCL_nn k (hpm α hα).1 (hpm α hα).2.1
          (hZ_norm_lb k) (hMZ k) (hV_unif k) (hCQ k (hpm α hα).1 (hpm α hα).2.1 (hpm α hα).2.2.1 (hpm α hα).2.2.2)
          (hCL k (hpm α hα).1 (hpm α hα).2.1 (hpm α hα).2.2.1 (hpm α hα).2.2.2)⟩)
    (fun x hx => (hJ_real_lim (by linarith [hx.1]) (by linarith [hx.2])).congr fun k => by
      rw [show ReplicaDirac.arcS a (x : ℂ) = ((2 * a + x : ℝ) : ℂ) by unfold ReplicaDirac.arcS; push_cast; ring,
        show ReplicaDirac.arcT a β (x : ℂ) = ((2 * a + β - x : ℝ) : ℂ) by unfold ReplicaDirac.arcT; push_cast; ring])

/-- **Physical Complex Arc Transfer (`F_k → F₀_hol` and `J_k → J_co_hol` on `arcStrip a β`):**
lifts the accepted real-axis physical limits to locally uniform holomorphic convergence on
`arcStrip a β` via `vitali_on_arcStrip`, and passes through literal `ReplicaDirac.doubleCapIntegral`
at every real physical time `t : ℝ`. -/
theorem physical_complex_arc_transfer (S : PhysicalSourceSequence)
    {a β : ℝ} (ha : 0 < a) (hβ : 0 < β) (D : SharedRealAxisCollisionData)
    (hJ_real_lim : ∀ {S_arc T_arc : ℝ}, 0 < S_arc → 0 < T_arc →
      Tendsto (fun k => ((S.toPhysicalData k).toPhysicalOwnResponse hβ (S.hEq_cont k) (S_arc : ℂ) (T_arc : ℂ)).ownCoeff)
        atTop (𝓝 (D.J_co_real S_arc T_arc))) :
    ∃ F₀_hol J_co_hol : ℂ → ℂ,
      DifferentiableOn ℂ F₀_hol (ReplicaDirac.arcStrip a β) ∧
      DifferentiableOn ℂ J_co_hol (ReplicaDirac.arcStrip a β) ∧
      TendstoLocallyUniformlyOn (fun k α => (S.toPhysicalData k).physicalFBase (ReplicaDirac.arcS a α) (ReplicaDirac.arcT a β α))
        F₀_hol atTop (ReplicaDirac.arcStrip a β) ∧
      TendstoLocallyUniformlyOn (fun k α => ((S.toPhysicalData k).toPhysicalOwnResponse hβ (S.hEq_cont k) (ReplicaDirac.arcS a α) (ReplicaDirac.arcT a β α)).ownCoeff)
        J_co_hol atTop (ReplicaDirac.arcStrip a β) ∧
      (∀ x ∈ Ioo (-2 * a) (β + 2 * a), F₀_hol (x : ℂ) = (diracBaseF0 S.C (2 * a + x) (2 * a + β - x) : ℂ)) ∧
      (∀ x ∈ Ioo (-2 * a) (β + 2 * a), J_co_hol (x : ℂ) = D.J_co_real (2 * a + x) (2 * a + β - x)) ∧
      (∀ t : ℝ,
        Tendsto (fun k : ℕ => ReplicaDirac.doubleCapIntegral (ReplicaDirac.realTimeZ β t) (β : ℂ) (a : ℂ) (a : ℂ)
            (fun S_arc T_arc => ((S.toPhysicalData k).toPhysicalOwnResponse hβ (S.hEq_cont k) S_arc T_arc).ownCoeff)
            (fun S_arc T_arc => (S.toPhysicalData k).physicalFBase S_arc T_arc / (S.toPhysicalData k).physicalZBase β))
          atTop
          (𝓝 (ReplicaDirac.doubleCapIntegral (ReplicaDirac.realTimeZ β t) (β : ℂ) (a : ℂ) (a : ℂ)
            (fun S_arc _ => J_co_hol (S_arc - 2 * (a : ℂ)))
            (fun S_arc _ => F₀_hol (S_arc - 2 * (a : ℂ)) / (canonZ S.C β : ℂ))))) := by
  rcases physicalFBase_vitali_arcStrip S ha hβ with ⟨F₀_hol, hF_hol, hF_loc, hF_real⟩
  rcases physicalOwnCoeff_vitali_arcStrip S ha hβ D hJ_real_lim with ⟨J_co_hol, hJ_hol, hJ_loc, hJ_real⟩
  refine ⟨F₀_hol, J_co_hol, hF_hol, hJ_hol, hF_loc, hJ_loc, hF_real, hJ_real, fun t => ?_⟩
  have hF_div_loc : TendstoLocallyUniformlyOn
      (fun k α => (S.toPhysicalData k).physicalFBase (ReplicaDirac.arcS a α) (ReplicaDirac.arcT a β α) / (S.toPhysicalData k).physicalZBase β)
      (fun α => F₀_hol α / (canonZ S.C β : ℂ)) atTop (ReplicaDirac.arcStrip a β) := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact (ReplicaDirac.isOpen_arcStrip a β)]
    intro K hK_sub hK_comp
    have hZinv : TendstoUniformlyOn (fun k (_ : ℂ) => ((S.toPhysicalData k).physicalZBase β)⁻¹) (fun _ => (canonZ S.C β : ℂ)⁻¹) atTop K := by
      rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
      filter_upwards [eventually_atTop.mpr (Metric.tendsto_atTop.mp ((S.physicalZBase_tendsto_canonZ hβ).inv₀
        (Complex.ofReal_ne_zero.mpr (canonZ_pos S.hC hβ).ne')) ε hε)] with k hk _ _
      rw [dist_comm]; exact hk
    simpa only [div_eq_mul_inv] using ReplicaDirac.tendstoUniformlyOn_mul_compact hK_comp (hF_hol.continuousOn.mono hK_sub) continuousOn_const
      ((tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK_comp).mp (hF_loc.mono hK_sub)) hZinv
  exact ReplicaDirac.doubleCapIntegral_tendsto_of_tendstoLocallyUniformlyOn
    (J_k := fun k S_arc T_arc => ((S.toPhysicalData k).toPhysicalOwnResponse hβ (S.hEq_cont k) S_arc T_arc).ownCoeff)
    (F_k := fun k S_arc T_arc => (S.toPhysicalData k).physicalFBase S_arc T_arc / (S.toPhysicalData k).physicalZBase β)
    (J_lim := J_co_hol) (F_lim := fun α => F₀_hol α / (canonZ S.C β : ℂ)) ha hβ t
    (fun k => (differentiableOn_physicalRows_arcStrip S k hβ).2.2.2.continuousOn)
    (fun k => (differentiableOn_physicalRows_arcStrip S k hβ).1.continuousOn.div_const _)
    hJ_hol.continuousOn (hF_hol.continuousOn.div_const _) hJ_loc hF_div_loc

end VitaliComplexTransfer

end SixBirdsBH.Replica.Gravitational.ReplicaCoMoving
