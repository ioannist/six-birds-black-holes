import SixBirdsBH.Replica.Gravitational.PacketPhysicalDisk
import SixBirdsBH.Replica.Gravitational.PacketLaplaceJets
import SixBirdsBH.Replica.Gravitational.PacketPhysicalAnnulus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Limiting Contour Interface, Oscillatory Pricing, and Coefficient Transfer

Proves `oscillatory_ibp3_bound` (3-IBP on `[1, 2]` with `Ξ' = π * disk > 0`),
`expect_eq_diag_kernel_integral` (from `NativeLimitingDpp.hμ_laplace` via Fredholm expansion
and monotone convergence), the oracle-free `LimitingContourInterface`, coefficient identification
(`physicalHandleCoeff`, `physicalAnnulusCoeff`, order-0/2 mean / order-1 covariance parity), and
uniform raw mean (`O(κ⁻³)`), variance (`O(κ⁻²)`), and third-cumulant (`O(κ⁻¹)`) expansions.
-/

noncomputable section

namespace SixBirdsBH.Replica.Gravitational.PacketEuler

open MeasureTheory Set Filter Real
open SixBirdsBH.Replica.Gravitational
open SixBirdsBH.Replica.Gravitational.CanonicalPacketFrame
open SixBirdsBH.Replica.Gravitational.CanonicalPacketTilt
open SixBirdsBH.Replica.Gravitational.PacketNative
open SixBirdsBH.Replica.Gravitational.PacketBG
open SixBirdsBH.Replica.Gravitational.PacketWard
open SixBirdsBH.Replica.Gravitational.BohrBeyRigidity
open SixBirdsBH.Replica.Gravitational.BohrThermalEmissionContinuumReturn
open scoped Topology BigOperators ENNReal

set_option maxHeartbeats 1600000

/-! ### Section 1: Exponential Absorption and Nonstationary 3-IBP on `[1, 2]` -/

section OscillatoryIBP

/-- Elementary exponential-to-power absorption: `exp (-c * κ) ≤ (m! / c ^ m) * κ⁻¹ ^ m`. -/
theorem exp_neg_le_inv_pow {c κ : ℝ} (hc : 0 < c) (hκ : 0 < κ) (m : ℕ) :
    Real.exp (-c * κ) ≤ ((m.factorial : ℝ) / c ^ m) * κ⁻¹ ^ m := by
  have hmul : (c * κ) ^ m ≤ (m.factorial : ℝ) * Real.exp (c * κ) := by
    linarith [(div_le_iff₀ (by positivity : (0 : ℝ) < m.factorial)).mp
      (Real.pow_div_factorial_le_exp (c * κ) (mul_nonneg hc.le hκ.le) m)]
  have h2 : (c * κ) ^ m * Real.exp (-c * κ) ≤ (m.factorial : ℝ) :=
    (mul_le_mul_of_nonneg_right hmul (Real.exp_pos _).le).trans_eq (by rw [mul_assoc, ← Real.exp_add]; simp)
  rw [mul_pow] at h2
  have h3 : Real.exp (-c * κ) ≤ (m.factorial : ℝ) / (c ^ m * κ ^ m) :=
    (le_div_iff₀ (mul_pos (pow_pos hc m) (pow_pos hκ m))).mpr (by linarith)
  refine h3.trans_eq ?_; rw [inv_pow]; field_simp [(pow_pos hc m).ne', (pow_pos hκ m).ne']

/-- Physical cumulative phase `Ξ(E) = ∫ t in 1..E, π * disk t` with `Ξ'(E) = π * disk E > 0`. -/
def phaseXi (E : ℝ) : ℝ :=
  ∫ t in (1 : ℝ)..E, Real.pi * disk t

/-- Reciprocal phase derivative `ϕ(E) = (π * disk E : ℂ)⁻¹` used in integration by parts. -/
def invPhaseDeriv (E : ℝ) : ℂ :=
  ((Real.pi * disk E : ℝ) : ℂ)⁻¹

private theorem disk_pos_of_pos {E : ℝ} (hE : 0 < E) : 0 < disk E := by
  unfold disk
  exact div_pos (Real.sinh_pos_iff.mpr (by positivity)) (by positivity)

private theorem disk_contDiffOn_Ioi : ContDiffOn ℝ ⊤ disk (Ioi (0 : ℝ)) := by
  unfold disk
  have hsqrt : ContDiffOn ℝ ⊤ (fun E : ℝ => Real.sqrt (2 * E)) (Ioi (0 : ℝ)) :=
    ContDiffOn.sqrt ((contDiff_const.mul contDiff_id).contDiffOn) fun E hE => by
      have : (0 : ℝ) < E := hE; positivity
  exact (Real.contDiff_sinh.comp_contDiffOn (contDiffOn_const.mul hsqrt)).div_const _

private theorem invPhaseDeriv_contDiffOn : ContDiffOn ℝ 3 invPhaseDeriv (Ioo (1 / 2 : ℝ) 3) := by
  have hsub : Ioo (1 / 2 : ℝ) 3 ⊆ Ioi (0 : ℝ) := fun E hE => by
    show (0 : ℝ) < E; linarith [hE.1]
  have hre : ContDiffOn ℝ 3 (fun E : ℝ => Real.pi * disk E) (Ioo (1 / 2 : ℝ) 3) :=
    contDiffOn_const.mul ((disk_contDiffOn_Ioi.mono hsub).of_le le_top)
  exact (Complex.ofRealCLM.contDiff.comp_contDiffOn hre).inv fun E hE =>
    Complex.ofReal_ne_zero.mpr (mul_pos Real.pi_pos (disk_pos_of_pos (hsub hE))).ne'

private theorem hasDerivAt_phaseXi {E : ℝ} :
    HasDerivAt phaseXi (Real.pi * disk E) E := by
  have hcont : Continuous (fun t : ℝ => Real.pi * disk t) := by unfold disk; fun_prop
  exact intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 1 E)
    (hcont.stronglyMeasurableAtFilter volume (𝓝 E)) hcont.continuousAt

/-- One integration-by-parts differential operator `D_op g = deriv (invPhaseDeriv * g)`. -/
def ibpOp (g : ℝ → ℂ) (E : ℝ) : ℂ :=
  deriv (fun u => invPhaseDeriv u * g u) E

private theorem contDiffOn_iteratedDeriv_Ioo {f : ℝ → ℂ} {n : ℕ}
    (hf : ContDiffOn ℝ n f (Ioo (1 / 2 : ℝ) 3)) :
    ∀ k ≤ n, ContDiffOn ℝ (n - k : ℕ) (iteratedDeriv k f) (Ioo (1 / 2 : ℝ) 3) := by
  intro k
  induction k with
  | zero => intro _; simpa [iteratedDeriv_zero] using hf
  | succ k ih =>
    intro hk
    have hprev := ih (Nat.le_of_succ_le hk)
    rw [iteratedDeriv_succ]
    have h1 : ContDiffOn ℝ ((n - (k + 1) : ℕ) + 1 : ℕ) (iteratedDeriv k f) (Ioo (1 / 2 : ℝ) 3) :=
      hprev.of_le (by exact_mod_cast (by omega : n - (k + 1) + 1 ≤ n - k))
    exact h1.deriv_of_isOpen isOpen_Ioo (by norm_cast)

private theorem contDiffOn_ibpOp {g : ℝ → ℂ} {n : ℕ} (hn : n ≤ 2)
    (hg : ContDiffOn ℝ (n + 1 : ℕ) g (Ioo (1 / 2 : ℝ) 3)) :
    ContDiffOn ℝ n (ibpOp g) (Ioo (1 / 2 : ℝ) 3) :=
  ((invPhaseDeriv_contDiffOn.of_le (by exact_mod_cast (by omega : n + 1 ≤ 3))).mul hg).deriv_of_isOpen
    isOpen_Ioo (by norm_cast)

private theorem ibpOp_eq_zero_off_Icc {g : ℝ → ℂ}
    (hsupp : ∀ E ∈ Ioo (1 / 2 : ℝ) 3, E ∉ Icc (1 : ℝ) 2 → g E = 0) :
    ∀ E ∈ Ioo (1 / 2 : ℝ) 3, E ∉ Icc (1 : ℝ) 2 → ibpOp g E = 0 := fun E hE hnot => by
  have hev : (fun u => invPhaseDeriv u * g u) =ᶠ[𝓝 E] fun _ => (0 : ℂ) := by
    filter_upwards [(isOpen_Ioo.sdiff isClosed_Icc).mem_nhds ⟨hE, hnot⟩] with u hu
    rw [hsupp u hu.1 hu.2, mul_zero]
  rw [ibpOp, hev.deriv_eq, deriv_const]

private theorem vanish_at_endpoints {g : ℝ → ℂ}
    (hcont : ContinuousOn g (Ioo (1 / 2 : ℝ) 3))
    (hsupp : ∀ E ∈ Ioo (1 / 2 : ℝ) 3, E ∉ Icc (1 : ℝ) 2 → g E = 0) :
    g 1 = 0 ∧ g 2 = 0 := by
  have hvan : ∀ (x₀ dir : ℝ), x₀ ∈ Ioo (1 / 2 : ℝ) 3 →
      (∀ m : ℕ, x₀ + dir / ((m : ℝ) + 4) ∈ Ioo (1 / 2 : ℝ) 3 ∧ x₀ + dir / ((m : ℝ) + 4) ∉ Icc (1 : ℝ) 2) →
      g x₀ = 0 := fun x₀ dir hx₀ hseq => by
    have h0 : Tendsto (fun m : ℕ => dir / ((m : ℝ) + 4)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right atTop 4 tendsto_natCast_atTop_atTop)
    have hlim : Tendsto (fun m : ℕ => g (x₀ + dir / ((m : ℝ) + 4))) atTop (𝓝 (g x₀)) :=
      ((hcont x₀ hx₀).continuousAt (isOpen_Ioo.mem_nhds hx₀)).tendsto.comp
        (by simpa only [add_zero] using (tendsto_const_nhds (x := x₀)).add h0)
    simp_rw [fun m => hsupp _ (hseq m).1 (hseq m).2] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  refine ⟨hvan 1 (-1) (by norm_num) fun m => ?_, hvan 2 1 (by norm_num) fun m => ?_⟩ <;>
    have hd : 1 / ((m : ℝ) + 4) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) m]) <;>
    have hp : 0 < 1 / ((m : ℝ) + 4) := by positivity
  · rw [neg_div]; exact ⟨⟨by linarith, by linarith⟩, fun hm => by linarith [hm.1]⟩
  · exact ⟨⟨by linarith, by linarith⟩, fun hm => by linarith [hm.2]⟩

private theorem ibp_step {κ σ : ℝ} (hκ : 0 < κ) (hσ : σ ≠ 0) {g : ℝ → ℂ}
    (hg : ContDiffOn ℝ 1 g (Ioo (1 / 2 : ℝ) 3))
    (hsupp : ∀ E ∈ Ioo (1 / 2 : ℝ) 3, E ∉ Icc (1 : ℝ) 2 → g E = 0) :
    (∫ E in (1 : ℝ)..2, g E * Complex.exp ((2 * σ * κ * phaseXi E : ℝ) * Complex.I)) =
      -((2 * (σ : ℂ) * (κ : ℂ) * Complex.I)⁻¹ *
        ∫ E in (1 : ℝ)..2, ibpOp g E * Complex.exp ((2 * σ * κ * phaseXi E : ℝ) * Complex.I)) := by
  let c : ℂ := 2 * (σ : ℂ) * (κ : ℂ) * Complex.I
  have hc_ne : c ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr hσ))
      (Complex.ofReal_ne_zero.mpr hκ.ne')) Complex.I_ne_zero
  let u : ℝ → ℂ := fun E => invPhaseDeriv E * g E
  let v : ℝ → ℂ := fun E => Complex.exp ((2 * σ * κ * phaseXi E : ℝ) * Complex.I)
  have hu_cd : ContDiffOn ℝ 1 u (Ioo (1 / 2 : ℝ) 3) :=
    (invPhaseDeriv_contDiffOn.of_le (by norm_num)).mul hg
  have hsub : uIcc (1 : ℝ) 2 ⊆ Ioo (1 / 2 : ℝ) 3 := by
    rw [uIcc_of_le (by norm_num)]; intro E hE; exact ⟨by linarith [hE.1], by linarith [hE.2]⟩
  have hu_deriv : ∀ E ∈ uIcc (1 : ℝ) 2, HasDerivAt u (ibpOp g E) E := fun E hE =>
    ((hu_cd.differentiableOn one_ne_zero E (hsub hE)).differentiableAt
      (isOpen_Ioo.mem_nhds (hsub hE))).hasDerivAt
  have hv_deriv : ∀ E ∈ uIcc (1 : ℝ) 2,
      HasDerivAt v (c * ((Real.pi * disk E : ℝ) : ℂ) * v E) E := fun E _ => by
    have h1 := (((hasDerivAt_phaseXi (E := E)).const_mul (2 * σ * κ)).ofReal_comp.mul_const Complex.I).cexp
    dsimp only [v, c]; convert h1 using 1; push_cast; ring
  have hu'_int : IntervalIntegrable (ibpOp g) volume 1 2 :=
    ((contDiffOn_ibpOp (by omega) hg).continuousOn.mono hsub).intervalIntegrable
  have hv'_int : IntervalIntegrable (fun E => c * ((Real.pi * disk E : ℝ) : ℂ) * v E) volume 1 2 := by
    have hd : ContinuousOn disk (Ioo (1 / 2 : ℝ) 3) :=
      disk_contDiffOn_Ioi.continuousOn.mono fun E hE => by show (0 : ℝ) < E; linarith [hE.1]
    have hxi : ContinuousOn phaseXi (Ioo (1 / 2 : ℝ) 3) := fun E _ =>
      hasDerivAt_phaseXi.continuousAt.continuousWithinAt
    have hv : ContinuousOn v (Ioo (1 / 2 : ℝ) 3) :=
      Complex.continuous_exp.comp_continuousOn
        ((Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.mul hxi)).mul continuousOn_const)
    exact (((continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.mul hd))).mul hv).mono hsub).intervalIntegrable
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu_deriv hv_deriv hu'_int hv'_int
  have hend := vanish_at_endpoints hg.continuousOn hsupp
  rw [show u 1 = 0 by simp [u, hend.1], show u 2 = 0 by simp [u, hend.2], zero_mul, zero_mul, sub_self, zero_sub] at hibp
  have hrew : (∫ E in (1 : ℝ)..2, u E * (c * ((Real.pi * disk E : ℝ) : ℂ) * v E)) =
      c * ∫ E in (1 : ℝ)..2, g E * v E := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun E hE => ?_
    have hne : ((Real.pi * disk E : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (mul_pos Real.pi_pos (disk_pos_of_pos (by linarith [(hsub hE).1]))).ne'
    dsimp only [u, invPhaseDeriv]; field_simp [hne]
  rw [hrew] at hibp
  have hmul := congrArg (fun z => c⁻¹ * z) hibp
  dsimp only at hmul
  rw [← mul_assoc, inv_mul_cancel₀ hc_ne, one_mul, mul_neg] at hmul
  exact hmul

private theorem norm_iteratedDeriv_mul_le_on_Icc {f g : ℝ → ℂ} {n : ℕ} {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hf : ContDiffOn ℝ n f (Ioo (1 / 2 : ℝ) 3)) (hg : ContDiffOn ℝ n g (Ioo (1 / 2 : ℝ) 3))
    (hf_bd : ∀ E ∈ Icc (1 : ℝ) 2, ∀ k ≤ n, ‖iteratedDeriv k f E‖ ≤ A)
    (hg_bd : ∀ E ∈ Icc (1 : ℝ) 2, ∀ k ≤ n, ‖iteratedDeriv k g E‖ ≤ B) :
    ∀ E ∈ Icc (1 : ℝ) 2, ∀ k ≤ n, ‖iteratedDeriv k (f * g) E‖ ≤ (2 : ℝ) ^ n * A * B := by
  intro E hE k hk
  have hmem : E ∈ Ioo (1 / 2 : ℝ) 3 := ⟨by linarith [hE.1], by linarith [hE.2]⟩
  rw [iteratedDeriv_mul ((hf.contDiffAt (isOpen_Ioo.mem_nhds hmem)).of_le (by exact_mod_cast hk))
    ((hg.contDiffAt (isOpen_Ioo.mem_nhds hmem)).of_le (by exact_mod_cast hk))]
  calc ‖∑ j ∈ Finset.range (k + 1), (k.choose j : ℂ) * iteratedDeriv j f E * iteratedDeriv (k - j) g E‖
      ≤ ∑ j ∈ Finset.range (k + 1), ‖(k.choose j : ℂ) * iteratedDeriv j f E * iteratedDeriv (k - j) g E‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * (A * B) := Finset.sum_le_sum fun j hj => by
        have hjle : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [norm_mul, norm_mul, Complex.norm_natCast]
        calc (k.choose j : ℝ) * ‖iteratedDeriv j f E‖ * ‖iteratedDeriv (k - j) g E‖
            = (k.choose j : ℝ) * (‖iteratedDeriv j f E‖ * ‖iteratedDeriv (k - j) g E‖) := by ring
          _ ≤ (k.choose j : ℝ) * (A * B) := mul_le_mul_of_nonneg_left
              (mul_le_mul (hf_bd E hE j (hjle.trans hk)) (hg_bd E hE (k - j) ((Nat.sub_le k j).trans hk))
                (norm_nonneg _) hA) (Nat.cast_nonneg _)
    _ = ((∑ j ∈ Finset.range (k + 1), k.choose j : ℕ) : ℝ) * (A * B) := by rw [← Finset.sum_mul, Nat.cast_sum]
    _ = (2 : ℝ) ^ k * (A * B) := by rw [Nat.sum_range_choose]; push_cast; rfl
    _ ≤ (2 : ℝ) ^ n * (A * B) := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hk) (mul_nonneg hA hB)
    _ = (2 : ℝ) ^ n * A * B := by ring

private theorem exists_c3_bound_on_Icc {f : ℝ → ℂ} (hf : ContDiffOn ℝ 3 f (Ioo (1 / 2 : ℝ) 3)) :
    ∃ M, 0 ≤ M ∧ ∀ E ∈ Icc (1 : ℝ) 2, ∀ k ≤ 3, ‖iteratedDeriv k f E‖ ≤ M := by
  have hsub : Icc (1 : ℝ) 2 ⊆ Ioo (1 / 2 : ℝ) 3 := fun E hE => ⟨by linarith [hE.1], by linarith [hE.2]⟩
  have hbd : ∀ k : Fin 4, ∃ M_k : ℝ, ∀ E ∈ Icc (1 : ℝ) 2, ‖iteratedDeriv k.val f E‖ ≤ M_k := fun k =>
    isCompact_Icc.exists_bound_of_continuousOn
      ((contDiffOn_iteratedDeriv_Ioo hf k.val (Nat.le_of_lt_succ k.isLt)).continuousOn.mono hsub)
  choose Mk hMk using hbd
  refine ⟨max 0 (Finset.univ.sup' ⟨0, Finset.mem_univ _⟩ Mk), le_max_left _ _, fun E hE k hk =>
    (hMk ⟨k, Nat.lt_succ_of_le hk⟩ E hE).trans
      ((Finset.le_sup' Mk (Finset.mem_univ ⟨k, Nat.lt_succ_of_le hk⟩)).trans (le_max_right _ _))⟩

/-- **Nonstationary 3-IBP Oscillatory Bound on `[1, 2]`.** -/
theorem oscillatory_ibp3_bound {w : ℝ → ℝ} (hw : ContDiff ℝ 3 w)
    (hsupp : ∀ E ∉ Icc (1 : ℝ) 2, w E = 0) {B_T : ℝ} (hBT : 0 ≤ B_T) :
    ∃ C, 0 ≤ C ∧ ∀ {κ σ : ℝ}, 1 ≤ κ → |σ| = 1 → ∀ {T : ℝ → ℂ},
      ContDiffOn ℝ 3 T (Ioo (1 / 2 : ℝ) 3) →
      (∀ E ∈ Icc (1 : ℝ) 2, ∀ k ≤ 3, ‖iteratedDeriv k T E‖ ≤ B_T) →
      ‖∫ E in (1 : ℝ)..2, ((w E : ℂ) * T E) * Complex.exp ((2 * σ * κ * phaseXi E : ℝ) * Complex.I)‖ ≤
        C * κ⁻¹ ^ 3 := by
  have hwC : ContDiffOn ℝ 3 (fun E : ℝ => (w E : ℂ)) (Ioo (1 / 2 : ℝ) 3) :=
    (Complex.ofRealCLM.contDiff.comp hw).contDiffOn
  obtain ⟨Mw, hMw, hMw_bd⟩ := exists_c3_bound_on_Icc hwC
  obtain ⟨Mφ, hMφ, hMφ_bd⟩ := exists_c3_bound_on_Icc invPhaseDeriv_contDiffOn
  let C : ℝ := 512 * Mφ ^ 3 * Mw * B_T
  refine ⟨C, by positivity, fun {κ σ} hκ hσ {T} hT hT_bd => ?_⟩
  have hκ_pos : 0 < κ := lt_of_lt_of_le zero_lt_one hκ
  have hσ_ne : σ ≠ 0 := fun h0 => by rw [h0, abs_zero] at hσ; norm_num at hσ
  let g0 : ℝ → ℂ := fun E => (w E : ℂ) * T E
  let g1 : ℝ → ℂ := ibpOp g0
  let g2 : ℝ → ℂ := ibpOp g1
  let g3 : ℝ → ℂ := ibpOp g2
  have hg0_cd : ContDiffOn ℝ 3 g0 (Ioo (1 / 2 : ℝ) 3) := hwC.mul hT
  have hg0_supp : ∀ E ∈ Ioo (1 / 2 : ℝ) 3, E ∉ Icc (1 : ℝ) 2 → g0 E = 0 := fun E _ hnot => by simp [g0, hsupp E hnot]
  have hg1_cd : ContDiffOn ℝ 2 g1 (Ioo (1 / 2 : ℝ) 3) := contDiffOn_ibpOp (n := 2) (by omega) hg0_cd
  have hg1_supp := ibpOp_eq_zero_off_Icc hg0_supp
  have hg2_cd : ContDiffOn ℝ 1 g2 (Ioo (1 / 2 : ℝ) 3) := contDiffOn_ibpOp (n := 1) (by omega) hg1_cd
  have hg2_supp := ibpOp_eq_zero_off_Icc hg1_supp
  have hg0_bd : ∀ E ∈ Icc (1 : ℝ) 2, ∀ k ≤ 3, ‖iteratedDeriv k g0 E‖ ≤ (2 : ℝ) ^ 3 * Mw * B_T :=
    norm_iteratedDeriv_mul_le_on_Icc hMw hBT hwC hT hMw_bd hT_bd
  have hderiv_step : ∀ {f : ℝ → ℂ} {m : ℕ} {A : ℝ}, m ≤ 2 → 0 ≤ A →
      ContDiffOn ℝ (m + 1 : ℕ) f (Ioo (1 / 2 : ℝ) 3) →
      (∀ E ∈ Icc (1 : ℝ) 2, ∀ k ≤ m + 1, ‖iteratedDeriv k f E‖ ≤ A) →
      ∀ E ∈ Icc (1 : ℝ) 2, ∀ k ≤ m, ‖iteratedDeriv k (ibpOp f) E‖ ≤ (2 : ℝ) ^ (m + 1) * Mφ * A := by
    intro f m A hm hA hf hf_bd E hE k hk
    have hφm : ContDiffOn ℝ (m + 1 : ℕ) invPhaseDeriv (Ioo (1 / 2 : ℝ) 3) :=
      invPhaseDeriv_contDiffOn.of_le (by exact_mod_cast (by omega : m + 1 ≤ 3))
    have hbd := norm_iteratedDeriv_mul_le_on_Icc hMφ hA hφm hf
      (fun x hx j hj => hMφ_bd x hx j (hj.trans (by omega))) hf_bd E hE (k + 1) (Nat.succ_le_succ hk)
    simpa only [ibpOp, iteratedDeriv_succ'] using hbd
  have hg1_bd := hderiv_step (m := 2) (by omega) (by positivity) hg0_cd hg0_bd
  have hg2_bd := hderiv_step (m := 1) (by omega) (by positivity) hg1_cd hg1_bd
  have hg3_bd : ∀ E ∈ Icc (1 : ℝ) 2, ‖g3 E‖ ≤ C := fun E hE => by
    have h := hderiv_step (m := 0) (by omega) (by positivity) hg2_cd hg2_bd E hE 0 le_rfl
    simpa [iteratedDeriv_zero, g3] using h.trans_eq (by dsimp only [C]; ring)
  let c : ℂ := 2 * (σ : ℂ) * (κ : ℂ) * Complex.I
  have hcnorm : ‖c⁻¹‖ = (2 * κ)⁻¹ := by
    rw [norm_inv, show c = 2 * (σ : ℂ) * (κ : ℂ) * Complex.I from rfl,
      norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_real,
      Complex.norm_I, Real.norm_eq_abs, Real.norm_eq_abs, hσ, abs_of_pos hκ_pos, mul_one, mul_one]
  have hcomb : (∫ E in (1 : ℝ)..2, g0 E * Complex.exp ((2 * σ * κ * phaseXi E : ℝ) * Complex.I)) =
      -(c⁻¹ ^ 3 * ∫ E in (1 : ℝ)..2, g3 E * Complex.exp ((2 * σ * κ * phaseXi E : ℝ) * Complex.I)) := by
    rw [ibp_step hκ_pos hσ_ne (hg0_cd.of_le (by norm_num)) hg0_supp,
      ibp_step hκ_pos hσ_ne (hg1_cd.of_le (by norm_num)) hg1_supp,
      ibp_step hκ_pos hσ_ne hg2_cd hg2_supp]
    change -(c⁻¹ * -(c⁻¹ * -(c⁻¹ * ∫ E in (1 : ℝ)..2, g3 E * Complex.exp ((2 * σ * κ * phaseXi E : ℝ) * Complex.I)))) = _
    ring
  change ‖∫ E in (1 : ℝ)..2, g0 E * Complex.exp ((2 * σ * κ * phaseXi E : ℝ) * Complex.I)‖ ≤ C * κ⁻¹ ^ 3
  rw [hcomb, norm_neg, norm_mul, norm_pow, hcnorm]
  have hint_bd : ‖∫ E in (1 : ℝ)..2, g3 E * Complex.exp ((2 * σ * κ * phaseXi E : ℝ) * Complex.I)‖ ≤ C := by
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun E => g3 E * Complex.exp ((2 * σ * κ * phaseXi E : ℝ) * Complex.I))
      (a := (1 : ℝ)) (b := 2) (C := C) fun E hE => by
        rw [uIoc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at hE
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
        exact hg3_bd E ⟨hE.1.le, hE.2⟩
    have hnorm' : ‖∫ E in (1 : ℝ)..2, g3 E * Complex.exp ((2 * σ * κ * phaseXi E : ℝ) * Complex.I)‖ ≤ C * |2 - 1| := hnorm
    rw [show |(2 : ℝ) - 1| = 1 by norm_num, mul_one] at hnorm'
    exact hnorm'
  calc (2 * κ)⁻¹ ^ 3 * ‖∫ E in (1 : ℝ)..2, g3 E * Complex.exp ((2 * σ * κ * phaseXi E : ℝ) * Complex.I)‖
      ≤ (2 * κ)⁻¹ ^ 3 * C := mul_le_mul_of_nonneg_left hint_bd (by positivity)
    _ ≤ κ⁻¹ ^ 3 * C := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (inv_anti₀ hκ_pos (by linarith)) 3) (by positivity)
    _ = C * κ⁻¹ ^ 3 := mul_comm _ _

end OscillatoryIBP

/-! ### Section 2: Exact Expectation Equals Diagonal-Kernel Integral -/

section ExpectDiagKernel

/-- Linear statistic `L_w(s) = ∑_a w(E_a)` on `Spectrum`. -/
def linearStat (w : ℝ → ℝ) (s : Spectrum) : ℝ :=
  ∑ a : Fin s.1, w (s.2 a)

theorem linearStat_measurable {w : ℝ → ℝ} (hw : Continuous w) : Measurable (linearStat w) := by
  intro S hS
  apply MeasurableSpace.measurableSet_iInf.mpr
  intro n
  suffices h : Measurable (fun E : Fin n → ℝ => ∑ a : Fin n, w (E a)) from h hS
  exact Finset.measurable_sum _ fun a _ => hw.measurable.comp (measurable_pi_apply a)

theorem linearStat_nonneg {w : ℝ → ℝ} (hw : ∀ E, 0 ≤ w E) (s : Spectrum) : 0 ≤ linearStat w s :=
  Finset.sum_nonneg fun _ _ => hw _

private theorem limitingKernel_posSemidef {κ : ℝ} {hκ : 0 < κ} (dpp : NativeLimitingDpp κ hκ)
    (r : ℕ) (E : Fin r → ℝ) (hE : ∀ a, E a ∈ Icc (1 : ℝ) 2) :
    (Matrix.of fun a b : Fin r => dpp.K (E a) (E b)).PosSemidef := by
  have hK_pt : ∀ a b : Fin r,
      Tendsto (fun n => finitePhysicalKernel (nativeGas κ hκ n) (E a) (E b)) atTop (𝓝 (dpp.K (E a) (E b))) := fun a b => by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp (dpp.hK_unif (ε / 2) (half_pos hε))
    exact ⟨N, fun n hn => by rw [Real.dist_eq]; exact (hN n hn (E a) (hE a) (E b) (hE b)).trans_lt (half_lt_self hε)⟩
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v => ?_⟩
  · ext a b
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial]
    have h1 := hK_pt b a
    have heq : ∀ n, finitePhysicalKernel (nativeGas κ hκ n) (E b) (E a) =
        finitePhysicalKernel (nativeGas κ hκ n) (E a) (E b) := fun n => by
      simpa [Matrix.conjTranspose_apply] using congrFun (congrFun (finitePhysicalKernel_posSemidef (nativeGas κ hκ n) E).1 a) b
    simp_rw [heq] at h1
    exact tendsto_nhds_unique h1 (hK_pt a b)
  · have hlim : Tendsto (fun n => star v ⬝ᵥ (Matrix.of fun a b : Fin r =>
        finitePhysicalKernel (nativeGas κ hκ n) (E a) (E b)).mulVec v)
        atTop (𝓝 (star v ⬝ᵥ (Matrix.of fun a b : Fin r => dpp.K (E a) (E b)).mulVec v)) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, star_trivial]
      exact tendsto_finset_sum _ fun a _ => Tendsto.const_mul _ (tendsto_finset_sum _ fun b _ => (hK_pt a b).mul_const _)
    exact ge_of_tendsto hlim (Eventually.of_forall fun n =>
      (Matrix.posSemidef_iff_dotProduct_mulVec.mp (finitePhysicalKernel_posSemidef (nativeGas κ hκ n) E)).2 v)

private theorem fredholmTerm_zero_eq_one (K : ℝ → ℝ → ℝ) (g : ℝ → ℝ) :
    fredholmTerm K g 0 = 1 := by
  unfold fredholmTerm
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul, Finset.univ_eq_empty,
    Finset.prod_empty, Matrix.det_isEmpty]
  rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real, volume_pi, Measure.pi_pi]; simp

private theorem fredholmTerm_one_eq_neg_integral (K : ℝ → ℝ → ℝ) (g : ℝ → ℝ) :
    fredholmTerm K g 1 = -(∫ E in (1 : ℝ)..2, g E * K E E) := by
  unfold fredholmTerm
  simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one, neg_mul, one_mul]
  congr 1
  rw [volume_pi, Measure.restrict_pi_pi]
  have hrew : ∀ E : Fin 1 → ℝ,
      (∏ a : Fin 1, g (E a)) * (Matrix.of fun a b : Fin 1 => K (E a) (E b)).det =
        ∏ a : Fin 1, (g (E a) * K (E a) (E a)) := fun E => by simp
  simp_rw [hrew]
  rw [MeasureTheory.integral_fintype_prod_eq_prod (μ := fun _ : Fin 1 => volume.restrict (Icc (1 : ℝ) 2))
    (f := fun _ e => g e * K e e)]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton]
  rw [intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2), MeasureTheory.integral_Icc_eq_integral_Ioc]

private theorem one_sub_exp_div_antitone {x : ℝ} (hx : 0 ≤ x) :
    AntitoneOn (fun t : ℝ => (1 - Real.exp (-t * x)) / t) (Ioi (0 : ℝ)) := by
  intro t₁ ht₁ t₂ ht₂ hle
  by_cases hx0 : x = 0
  · simp [hx0]
  have hx_pos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
  have hanti : AntitoneOn (fun u : ℝ => (1 - Real.exp (-u)) / u) (Ioi (0 : ℝ)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioi 0) ?_ ?_ ?_
    · exact ((continuous_const.sub (Real.continuous_exp.comp continuous_neg)).continuousOn).div
        continuousOn_id fun u hu => (mem_Ioi.mp hu).ne'
    · intro u hu
      exact (((differentiableAt_const (1 : ℝ)).sub
        ((Real.differentiableAt_exp).comp u differentiableAt_id.neg)).div differentiableAt_id
        (mem_Ioi.mp (interior_subset hu)).ne').differentiableWithinAt
    · intro u hu
      rw [interior_Ioi] at hu
      have hd : HasDerivAt (fun s : ℝ => (1 - Real.exp (-s)) / s)
          ((Real.exp (-u) * u - (1 - Real.exp (-u)) * 1) / u ^ 2) u := by
        have hnum : HasDerivAt (fun s : ℝ => 1 - Real.exp (-s)) (Real.exp (-u)) u := by
          convert (hasDerivAt_const u (1 : ℝ)).sub ((Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_neg u)) using 1; ring
        exact hnum.div (hasDerivAt_id u) (mem_Ioi.mp hu).ne'
      rw [hd.deriv]
      refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg u)
      have hmul := mul_le_mul_of_nonneg_right (Real.add_one_le_exp u) (Real.exp_pos (-u)).le
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul; linarith
  have h2 := mul_le_mul_of_nonneg_right (hanti (mul_pos ht₁ hx_pos) (mul_pos ht₂ hx_pos) (mul_le_mul_of_nonneg_right hle hx)) hx
  convert h2 using 1 <;> field_simp [(mem_Ioi.mp ht₁).ne', (mem_Ioi.mp ht₂).ne', hx_pos.ne']

/-- **Exact DPP Expectation Formula.** -/
theorem expect_eq_diag_kernel_integral {κ : ℝ} {hκ : 0 < κ} (dpp : NativeLimitingDpp κ hκ)
    {w : ℝ → ℝ} (hw_cont : Continuous w) (hw_nn : ∀ E, 0 ≤ w E)
    (hw_supp : ∀ E ∉ Icc (1 : ℝ) 2, w E = 0) :
    Integrable (linearStat w) dpp.μ ∧
      (∫ s, linearStat w s ∂dpp.μ) = ∫ E in (1 : ℝ)..2, w E * dpp.K E E := by
  have hK_diag_cont : Continuous (fun E : ℝ => dpp.K E E) :=
    dpp.hK_cont.comp (continuous_id.prodMk continuous_id)
  obtain ⟨MK, hMK⟩ := isCompact_Icc.exists_bound_of_continuousOn hK_diag_cont.continuousOn
  obtain ⟨Mw, hMw⟩ := isCompact_Icc.exists_bound_of_continuousOn hw_cont.continuousOn
  let B : ℝ := max MK 0 + 1; let W : ℝ := max Mw 0 + 1
  have hB_pos : 0 < B := by positivity
  have hW_pos : 0 < W := by positivity
  have hK_bd : ∀ E ∈ Icc (1 : ℝ) 2, dpp.K E E ≤ B := fun E hE => by
    have := (le_abs_self (dpp.K E E)).trans (by simpa [Real.norm_eq_abs] using hMK E hE)
    dsimp only [B]; linarith [le_max_left MK 0]
  have hw_bd : ∀ E ∈ Icc (1 : ℝ) 2, w E ≤ W := fun E hE => by
    have := (le_abs_self (w E)).trans (by simpa [Real.norm_eq_abs] using hMw E hE)
    dsimp only [W]; linarith [le_max_left Mw 0]
  let g : ℝ → ℝ → ℝ := fun t E => 1 - Real.exp (-t * w E)
  have hgt_range : ∀ {t : ℝ}, 0 < t → ∀ E ∈ Icc (1 : ℝ) 2, g t E ∈ Icc (0 : ℝ) 1 := fun {_} ht E _ =>
    ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [hw_nn E])), sub_le_self 1 (Real.exp_pos _).le⟩
  have hgt_le : ∀ {t : ℝ}, 0 < t → ∀ E ∈ Icc (1 : ℝ) 2, g t E ≤ t * W := fun {t} ht E hE =>
    (by linarith [Real.add_one_le_exp (-t * w E)] : 1 - Real.exp (-t * w E) ≤ t * w E).trans
      (mul_le_mul_of_nonneg_left (hw_bd E hE) ht.le)
  have hterm_bd : ∀ {t : ℝ}, 0 < t → ∀ r : ℕ,
      |fredholmTerm dpp.K (g t) r| ≤ (t * W * B) ^ r / (r.factorial : ℝ) := fun {t} ht r => by
    unfold fredholmTerm
    rw [abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos (by positivity : (0 : ℝ) < r.factorial)]
    let S : Set (Fin r → ℝ) := Set.univ.pi (fun _ => Icc (1 : ℝ) 2)
    have hvol : volume S = 1 := by rw [volume_pi, Measure.pi_pi]; simp [Real.volume_Icc]; norm_num
    have hint_le : ‖∫ E in S, (∏ a : Fin r, g t (E a)) * (Matrix.of fun a b => dpp.K (E a) (E b)).det‖ ≤ (t * W * B) ^ r := by
      have h1 := MeasureTheory.norm_setIntegral_le_of_norm_le_const (μ := volume) (s := S) (C := (t * W * B) ^ r)
        (hs := by rw [hvol]; exact ENNReal.one_lt_top) fun E hE => by
          have hEa : ∀ a, E a ∈ Icc (1 : ℝ) 2 := fun a => hE a (Set.mem_univ a)
          have hdet := posSemidef_det_le_pow hB_pos (limitingKernel_posSemidef dpp r E hEa) fun a => hK_bd (E a) (hEa a)
          have hg0 : 0 ≤ ∏ a : Fin r, g t (E a) := Finset.prod_nonneg fun a _ => (hgt_range ht (E a) (hEa a)).1
          have hg1 : ∏ a : Fin r, g t (E a) ≤ (t * W) ^ r :=
            (Finset.prod_le_prod (fun a _ => (hgt_range ht (E a) (hEa a)).1) (fun a _ => hgt_le ht (E a) (hEa a))).trans_eq (by simp)
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hg0 hdet.1), mul_pow]
          exact mul_le_mul hg1 hdet.2 hdet.1 (by positivity)
      simpa [Measure.real, hvol] using h1
    rw [← Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left hint_le (by positivity)).trans_eq (by ring)
  have hdiff_eq : ∀ {t : ℝ}, 0 < t →
      (∫ s, (1 - Real.exp (-t * linearStat w s)) / t ∂dpp.μ) =
        (∫ E in (1 : ℝ)..2, (g t E / t) * dpp.K E E) -
          (∑' r : ℕ, fredholmTerm dpp.K (g t) (r + 2)) / t := fun {t} ht => by
    have hlap := dpp.hμ_laplace (fun E => t * w E) (continuous_const.mul hw_cont)
      (fun E => mul_nonneg ht.le (hw_nn E)) (fun E hE => by dsimp only; rw [hw_supp E hE, mul_zero])
    have hL_eq : ∀ s : Spectrum, (-∑ a : Fin s.1, t * w (s.2 a)) = -t * linearStat w s := fun s => by
      simp only [linearStat, ← Finset.mul_sum]; ring
    simp_rw [hL_eq, show (fun E => 1 - Real.exp (-(t * w E))) = g t from funext fun E => by simp [g]] at hlap
    have hexp_int : Integrable (fun s => Real.exp (-t * linearStat w s)) dpp.μ :=
      Integrable.of_bound
        (Real.continuous_exp.measurable.comp (measurable_const.mul (linearStat_measurable hw_cont))).aestronglyMeasurable
        1 (ae_of_all _ fun s => by
          rw [Real.norm_of_nonneg (Real.exp_pos _).le]
          exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.le) (linearStat_nonneg hw_nn s)))
    rw [integral_div, integral_sub (integrable_const (1 : ℝ)) hexp_int, integral_const, probReal_univ, one_smul, hlap]
    have hsum : Summable (fun r : ℕ => fredholmTerm dpp.K (g t) r) :=
      Summable.of_norm_bounded (Real.summable_pow_div_factorial (t * W * B)) fun r => by
        rw [Real.norm_eq_abs]; exact hterm_bd ht r
    have hsplit : fredholmDet dpp.K (g t) =
        fredholmTerm dpp.K (g t) 0 + fredholmTerm dpp.K (g t) 1 +
          ∑' r : ℕ, fredholmTerm dpp.K (g t) (r + 2) := by
      unfold fredholmDet
      rw [hsum.tsum_eq_zero_add, ((summable_nat_add_iff 1).mpr hsum).tsum_eq_zero_add]; ring
    rw [hsplit, fredholmTerm_zero_eq_one, fredholmTerm_one_eq_neg_integral]
    have hdiv_int : (∫ E in (1 : ℝ)..2, g t E * dpp.K E E) / t = ∫ E in (1 : ℝ)..2, (g t E / t) * dpp.K E E := by
      rw [← intervalIntegral.integral_div]; exact intervalIntegral.integral_congr fun E _ => by ring
    rw [← hdiv_int]; ring
  let tSeq : ℕ → ℝ := fun m => 1 / ((m : ℝ) + 1)
  have htSeq_pos : ∀ m, 0 < tSeq m := fun m => by dsimp only [tSeq]; positivity
  have htSeq_lim : Tendsto tSeq atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  have hrhs_lim : Tendsto (fun m => (∫ s, (1 - Real.exp (-tSeq m * linearStat w s)) / tSeq m ∂dpp.μ))
      atTop (𝓝 (∫ E in (1 : ℝ)..2, w E * dpp.K E E)) := by
    simp_rw [fun m => hdiff_eq (htSeq_pos m)]
    have h1 : Tendsto (fun m => ∫ E in (1 : ℝ)..2, (g (tSeq m) E / tSeq m) * dpp.K E E)
        atTop (𝓝 (∫ E in (1 : ℝ)..2, w E * dpp.K E E)) := by
      simp_rw [intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2)]
      refine tendsto_integral_of_dominated_convergence (fun _ => W * B)
        (fun m => (((continuous_const.sub (Real.continuous_exp.comp (continuous_const.mul hw_cont))).div_const _).mul
          hK_diag_cont).aestronglyMeasurable) (integrable_const _) (fun m =>
          (ae_restrict_mem measurableSet_Ioc).mono fun E hE => by
            have hIcc : E ∈ Icc (1 : ℝ) 2 := ⟨hE.1.le, hE.2⟩
            have hK0 : 0 ≤ dpp.K E E := by
              simpa [dotProduct, Matrix.mulVec] using
                (Matrix.posSemidef_iff_dotProduct_mulVec.mp (limitingKernel_posSemidef dpp 1 (fun _ => E) (fun _ => hIcc))).2 (fun _ => 1)
            rw [Real.norm_of_nonneg (mul_nonneg (div_nonneg (hgt_range (htSeq_pos m) E hIcc).1 (htSeq_pos m).le) hK0)]
            exact mul_le_mul ((div_le_iff₀ (htSeq_pos m)).mpr (by linarith [hgt_le (htSeq_pos m) E hIcc])) (hK_bd E hIcc) hK0 hW_pos.le)
        (ae_of_all _ fun E => Tendsto.mul_const _ (by
          have hd : HasDerivAt (fun t : ℝ => 1 - Real.exp (-t * w E)) (w E) 0 := by
            convert (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub
              ((Real.hasDerivAt_exp (-(0 : ℝ) * w E)).comp 0 ((hasDerivAt_id 0).neg.mul_const (w E))) using 1; simp
          exact (hd.tendsto_slope_zero_right.comp
            (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htSeq_lim (Eventually.of_forall htSeq_pos))).congr fun m => by
            simp [g, smul_eq_mul, div_eq_inv_mul]))
    have h2 : Tendsto (fun m => (∑' r : ℕ, fredholmTerm dpp.K (g (tSeq m)) (r + 2)) / tSeq m) atTop (𝓝 0) := by
      refine squeeze_zero_norm (a := fun m => tSeq m * (W * B) ^ 2 * Real.exp (W * B)) (fun m => ?_)
        (by simpa only [zero_mul] using (htSeq_lim.mul_const ((W * B) ^ 2)).mul_const (Real.exp (W * B)))
      set t := tSeq m
      have ht : 0 < t := htSeq_pos m
      have ht1 : t ≤ 1 := div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) m]) (by positivity)
      have hs1 : Summable (fun r : ℕ => (t * W * B) ^ (r + 2) / ((r + 2).factorial : ℝ)) :=
        (summable_nat_add_iff 2).mpr (Real.summable_pow_div_factorial (t * W * B))
      have hs_lhs : Summable (fun r : ℕ => ‖fredholmTerm dpp.K (g t) (r + 2)‖) :=
        Summable.of_norm_bounded hs1 fun r => by rw [norm_norm, Real.norm_eq_abs]; exact hterm_bd ht (r + 2)
      have hsum_bd : ‖∑' r : ℕ, fredholmTerm dpp.K (g t) (r + 2)‖ ≤ (t * W * B) ^ 2 * Real.exp (t * W * B) := by
        refine (norm_tsum_le_tsum_norm hs_lhs).trans ((hs_lhs.tsum_le_tsum (fun r => by
          rw [Real.norm_eq_abs]; exact hterm_bd ht (r + 2)) hs1).trans ?_)
        have hs2 : Summable (fun r : ℕ => (t * W * B) ^ 2 * ((t * W * B) ^ r / (r.factorial : ℝ))) :=
          (Real.summable_pow_div_factorial (t * W * B)).mul_left _
        refine (hs1.tsum_le_tsum (fun r => ?_) hs2).trans_eq ?_
        · rw [pow_add, mul_comm ((t * W * B) ^ r), mul_div_assoc]
          exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (pow_nonneg (by positivity) r) (by positivity)
            (by exact_mod_cast Nat.factorial_le (Nat.le_add_right r 2))) (sq_nonneg _)
        · rw [tsum_mul_left, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
      rw [norm_div, Real.norm_of_nonneg ht.le]
      calc ‖∑' r : ℕ, fredholmTerm dpp.K (g t) (r + 2)‖ / t
          ≤ ((t * W * B) ^ 2 * Real.exp (t * W * B)) / t := div_le_div_of_nonneg_right hsum_bd ht.le
        _ = t * (W * B) ^ 2 * Real.exp (t * W * B) := by field_simp [ht.ne']
        _ ≤ t * (W * B) ^ 2 * Real.exp (W * B) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [mul_pos hW_pos hB_pos])) (by positivity)
    simpa using h1.sub h2
  have hmono_fn : Monotone (fun m : ℕ => fun s : Spectrum =>
      ENNReal.ofReal ((1 - Real.exp (-tSeq m * linearStat w s)) / tSeq m)) := fun a b hab s =>
    ENNReal.ofReal_le_ofReal (one_sub_exp_div_antitone (linearStat_nonneg hw_nn s) (htSeq_pos b) (htSeq_pos a)
      (one_div_le_one_div_of_le (by positivity) (by gcongr)))
  have hmeas_fn : ∀ m, Measurable (fun s : Spectrum =>
      ENNReal.ofReal ((1 - Real.exp (-tSeq m * linearStat w s)) / tSeq m)) := fun m =>
    ENNReal.measurable_ofReal.comp ((measurable_const.sub (Real.continuous_exp.measurable.comp
      (measurable_const.mul (linearStat_measurable hw_cont)))).div_const _)
  have hsup_pt : ∀ s : Spectrum,
      (⨆ m : ℕ, ENNReal.ofReal ((1 - Real.exp (-tSeq m * linearStat w s)) / tSeq m)) =
        ENNReal.ofReal (linearStat w s) := fun s => by
    have hd : HasDerivAt (fun t : ℝ => 1 - Real.exp (-t * linearStat w s)) (linearStat w s) 0 := by
      have h1 := (Real.hasDerivAt_exp (-(0 : ℝ) * linearStat w s)).comp 0 ((hasDerivAt_id (0 : ℝ)).neg.mul_const (linearStat w s))
      convert (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub h1 using 1; simp
    have hlim_s : Tendsto (fun m : ℕ => (1 - Real.exp (-tSeq m * linearStat w s)) / tSeq m) atTop (𝓝 (linearStat w s)) := by
      have hslope := hd.tendsto_slope_zero_right.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htSeq_lim (Eventually.of_forall htSeq_pos))
      exact hslope.congr fun m => by simp [smul_eq_mul, div_eq_inv_mul]
    exact tendsto_nhds_unique (tendsto_atTop_iSup fun a b hab => hmono_fn hab s) ((ENNReal.continuous_ofReal.tendsto _).comp hlim_s)
  have hnn_m : ∀ m s, 0 ≤ (1 - Real.exp (-tSeq m * linearStat w s)) / tSeq m := fun m s =>
    div_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (htSeq_pos m).le) (linearStat_nonneg hw_nn s)))) (htSeq_pos m).le
  have hstep2 : ∀ m, ∫⁻ s, ENNReal.ofReal ((1 - Real.exp (-tSeq m * linearStat w s)) / tSeq m) ∂dpp.μ =
      ENNReal.ofReal (∫ s, (1 - Real.exp (-tSeq m * linearStat w s)) / tSeq m ∂dpp.μ) := fun m =>
    (ofReal_integral_eq_lintegral_ofReal (Integrable.of_bound
      ((measurable_const.sub (Real.continuous_exp.measurable.comp (measurable_const.mul (linearStat_measurable hw_cont)))).div_const _).aestronglyMeasurable
      (1 / tSeq m) (ae_of_all _ fun s => by
        change ‖(1 - Real.exp (-tSeq m * linearStat w s)) / tSeq m‖ ≤ 1 / tSeq m
        rw [Real.norm_of_nonneg (hnn_m m s)]
        exact div_le_div_of_nonneg_right (sub_le_self 1 (Real.exp_pos _).le) (htSeq_pos m).le))
      (ae_of_all _ (hnn_m m))).symm
  have hlint : ∫⁻ s, ENNReal.ofReal (linearStat w s) ∂dpp.μ = ENNReal.ofReal (∫ E in (1 : ℝ)..2, w E * dpp.K E E) := by
    rw [lintegral_congr fun s => (hsup_pt s).symm, lintegral_iSup hmeas_fn hmono_fn]
    simp_rw [hstep2]
    exact tendsto_nhds_unique (tendsto_atTop_iSup fun a b hab => by
        show ENNReal.ofReal (∫ s, (1 - Real.exp (-tSeq a * linearStat w s)) / tSeq a ∂dpp.μ) ≤
          ENNReal.ofReal (∫ s, (1 - Real.exp (-tSeq b * linearStat w s)) / tSeq b ∂dpp.μ)
        rw [← hstep2 a, ← hstep2 b]; exact lintegral_mono (hmono_fn hab))
      ((ENNReal.continuous_ofReal.tendsto _).comp hrhs_lim)
  have hint_L : Integrable (linearStat w) dpp.μ := ⟨(linearStat_measurable hw_cont).aestronglyMeasurable, by
    rw [HasFiniteIntegral, lintegral_congr fun s => by rw [← ofReal_norm_eq_enorm, Real.norm_of_nonneg (linearStat_nonneg hw_nn s)], hlint]
    exact ENNReal.ofReal_lt_top⟩
  refine ⟨hint_L, ?_⟩
  have hback := congrArg ENNReal.toReal ((ofReal_integral_eq_lintegral_ofReal hint_L (ae_of_all _ (linearStat_nonneg hw_nn))).trans hlint)
  rwa [ENNReal.toReal_ofReal (integral_nonneg (linearStat_nonneg hw_nn)),
    ENNReal.toReal_ofReal (ge_of_tendsto hrhs_lim (Eventually.of_forall fun m => integral_nonneg (hnn_m m)))] at hback

end ExpectDiagKernel

/-! ### Section 3: Compatible Continuum Contour Interface -/

section ContourInterface

/-- Holomorphic tilted contour log-determinant data on a fixed disk `Metric.ball 0 r`
attached to the same DPP Fredholm determinant `fredholmDet (dpp hκ).K` and compatible with the
fixed-`ℓ` RH covariance coefficients (`covCoeff 0` and `covCoeff 1`). -/
structure TiltedContourData
    {K_src : ℝ} (dpp : ∀ {κ : ℝ} (hκ : 0 < κ), K_src ≤ κ → NativeLimitingDpp κ hκ)
    (rh : ∀ {lam : ℝ} (hl : 0 < lam), WeightedRHFixedEllExpansion lam hl)
    (κ₀ c_wall : ℝ) (w : ℝ → ℝ) where
  r : ℝ
  hr : 0 < r
  C0 : ℝ
  logDet : ℝ → ℂ → ℂ
  G1 : ℂ → ℂ
  rem : ℝ → ℂ → ℂ
  B_G1 : ℝ
  B_rem : ℝ
  B_wall : ℝ
  hB_G1 : 0 ≤ B_G1
  hB_rem : 0 ≤ B_rem
  hB_wall : 0 ≤ B_wall
  hLogDet_zero : ∀ κ, κ₀ ≤ κ → logDet κ 0 = 0
  hLogDet_im : ∀ κ, κ₀ ≤ κ → ∀ t ∈ Ioo (-r) 0, (logDet κ (t : ℂ)).im = 0
  hLogDet_det : ∀ κ (hκ : 0 < κ) (hsrc : K_src ≤ κ), κ₀ ≤ κ → ∀ t ∈ Ioo (-r) 0,
    Complex.exp (logDet κ (t : ℂ)) =
      (fredholmDet (dpp hκ hsrc).K (fun E => 1 - Real.exp (t * w E)) : ℂ)
  hG1_diff : DifferentiableOn ℂ G1 (Metric.ball 0 r)
  hG1_bound : ∀ z ∈ Metric.ball (0 : ℂ) r, ‖G1 z‖ ≤ B_G1
  hRem_diff : ∀ κ, κ₀ ≤ κ → DifferentiableOn ℂ (rem κ) (Metric.ball 0 r)
  hRem_bound : ∀ κ, κ₀ ≤ κ → ∀ z ∈ Metric.ball (0 : ℂ) r,
    ‖rem κ z‖ ≤ B_rem * κ⁻¹ ^ 2 + B_wall * Real.exp (-c_wall * κ)
  hExpand : ∀ κ, κ₀ ≤ κ → ∀ z ∈ Metric.ball (0 : ℂ) r,
    logDet κ z =
      (κ : ℂ) * ((∫ E in (1 : ℝ)..2, w E * disk E : ℝ) : ℂ) * z +
        (1 / 2 : ℂ) * (C0 : ℂ) * z ^ 2 + (κ : ℂ)⁻¹ * G1 z + rem κ z
  hCov0_compat : Tendsto (fun lam : ℝ =>
      if hl : 0 < lam then (rh hl).covCoeff 0 (fun x => w (physicalEnergy (canonicalHeatQ lam) x))
        (fun x => w (physicalEnergy (canonicalHeatQ lam) x)) else 0) (𝓝[>] 0) (𝓝 C0)
  hCov1_compat : Tendsto (fun lam : ℝ =>
      if hl : 0 < lam then physicalHandleScale lam * (rh hl).covCoeff 1
        (fun x => w (physicalEnergy (canonicalHeatQ lam) x))
        (fun x => w (physicalEnergy (canonicalHeatQ lam) x)) else 0) (𝓝[>] 0) (𝓝 ((iteratedDeriv 2 G1 0).re))

/-- **Single Compatible Continuum Contour Interface.**
Attached to the common-tail limiting DPP family `dpp` (`κ ≥ K_src ≥ 1`) and fixed-`ℓ` `rh` family.
Carries ONLY the two-edge Riemann–Hilbert contour asymptotics (untilted diagonal-kernel
decomposition with `C³` oscillatory amplitudes and `O(κ⁻³) + O(exp(-c_wall κ))` remainder,
holomorphic tilted contour log-determinant attached to `fredholmDet (dpp hκ hsrc).K`, and fixed-`ℓ`
RH coefficient compatibility). Contains NO packet cumulant conclusions, NO evaluated physical
handle/annulus coefficients, NO parity vanishing assertions, and NO receiver errors. -/
structure LimitingContourInterface
    {K_src : ℝ} (dpp : ∀ {κ : ℝ} (hκ : 0 < κ), K_src ≤ κ → NativeLimitingDpp κ hκ)
    (rh : ∀ {lam : ℝ} (hl : 0 < lam), WeightedRHFixedEllExpansion lam hl) where
  hK_src : 1 ≤ K_src
  κ₀ : ℝ
  hκ₀ : K_src ≤ κ₀
  c_wall : ℝ
  hc_wall : 0 < c_wall
  diagSmoothCoeff : ℕ → ℝ → ℝ
  hDiag_cont : ∀ j, ContinuousOn (diagSmoothCoeff j) (Icc (1 : ℝ) 2)
  oscPos : ℝ → ℝ → ℂ
  oscNeg : ℝ → ℝ → ℂ
  B_osc : ℝ
  hB_osc : 0 ≤ B_osc
  hOsc_smooth : ∀ κ, κ₀ ≤ κ →
    ContDiffOn ℝ 3 (oscPos κ) (Ioo (1 / 2 : ℝ) 3) ∧
    ContDiffOn ℝ 3 (oscNeg κ) (Ioo (1 / 2 : ℝ) 3)
  hOsc_bound : ∀ κ, κ₀ ≤ κ → ∀ E ∈ Icc (1 : ℝ) 2, ∀ k ≤ 3,
    ‖iteratedDeriv k (oscPos κ) E‖ ≤ B_osc ∧ ‖iteratedDeriv k (oscNeg κ) E‖ ≤ B_osc
  diagRem : ℝ → ℝ → ℝ
  B_diagRem : ℝ
  B_diagWall : ℝ
  hB_diagRem : 0 ≤ B_diagRem
  hB_diagWall : 0 ≤ B_diagWall
  hDiagRem_bound : ∀ κ, κ₀ ≤ κ → ∀ E ∈ Icc (1 : ℝ) 2,
    |diagRem κ E| ≤ B_diagRem * κ⁻¹ ^ 3 + B_diagWall * Real.exp (-c_wall * κ)
  hDiag_decomp : ∀ κ (hκ : 0 < κ) (hsrc : K_src ≤ κ), κ₀ ≤ κ → ∀ E ∈ Icc (1 : ℝ) 2,
    (dpp hκ hsrc).K E E =
      κ * disk E + diagSmoothCoeff 0 E + κ⁻¹ * diagSmoothCoeff 1 E + κ⁻¹ ^ 2 * diagSmoothCoeff 2 E +
        ((Complex.exp ((2 * (1 : ℝ) * κ * phaseXi E : ℝ) * Complex.I) * oscPos κ E -
          Complex.exp ((2 * (-1 : ℝ) * κ * phaseXi E : ℝ) * Complex.I) * oscNeg κ E) /
          (2 * (Real.pi : ℂ) * Complex.I)).re +
        diagRem κ E
  hDiag_compat : ∀ j : ℕ, (j = 0 ∨ j = 1 ∨ j = 2) → ∀ w : ℝ → ℝ, ContDiff ℝ 24 w →
    (∀ E ∉ Icc (1 : ℝ) 2, w E = 0) →
    Tendsto (fun lam : ℝ =>
      if hl : 0 < lam then
        (physicalHandleScale lam) ^ j *
          (rh hl).meanCoeff j (fun x => w (physicalEnergy (canonicalHeatQ lam) x))
      else 0) (𝓝[>] 0) (𝓝 (∫ E in (1 : ℝ)..2, w E * diagSmoothCoeff j E))
  tilted : ∀ w : ℝ → ℝ, ContDiff ℝ 24 w → (∀ E, 0 ≤ w E) → (∀ E ∉ Icc (1 : ℝ) 2, w E = 0) →
    TiltedContourData dpp rh κ₀ c_wall w

end ContourInterface

/-! ### Section 4: Coefficient Identification and Raw Mean / Variance / Cumulant Bounds -/

section CoefficientTransfer

private theorem pullback_compact_c24_support {lam : ℝ} (hl : 0 < lam) (hlt : lam < 1 / 2)
    {w : ℝ → ℝ} (hw : ContDiff ℝ 24 w) (hsupp : ∀ E ∉ Icc (1 : ℝ) 2, w E = 0) :
    ContDiff ℝ 24 (fun x => w (physicalEnergy (canonicalHeatQ lam) x)) ∧
    ∃ a₀ : ℝ, a₀ < bohrRawRadius lam ∧
      ∀ x : ℝ, a₀ ≤ |x| → w (physicalEnergy (canonicalHeatQ lam) x) = 0 := by
  let a := bohrRawRadius lam
  have ha : 0 < a := div_pos two_pos (Real.sqrt_pos.mpr (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hl))))
  let a₀ : ℝ := a * (1 - lam ^ 2 / 2)
  have hpe_eq : ∀ x : ℝ, physicalEnergy (canonicalHeatQ lam) x = (a - x) / (a * lam ^ 2) := fun x => by
    have hlog : -Real.log (canonicalHeatQ lam) = lam := by unfold canonicalHeatQ; rw [Real.log_exp, neg_neg]
    unfold physicalEnergy bohrRawWallScale a bohrRawRadius; rw [hlog]
  refine ⟨by simp_rw [hpe_eq]; exact hw.comp ((contDiff_const.sub contDiff_id).div_const _),
    a₀, by dsimp only [a₀]; nlinarith [sq_pos_of_pos hl], fun x hx => ?_⟩
  apply hsupp; rw [hpe_eq]; intro ⟨hlo, hhi⟩
  rcases lt_or_ge x 0 with hxneg | hxpos
  · have hlam2 : lam ^ 2 * 2 < 1 / 2 := by nlinarith
    have : 2 < (a - x) / (a * lam ^ 2) := (lt_div_iff₀ (by positivity)).mpr (by nlinarith)
    linarith
  · have hle : a₀ ≤ x := by rwa [abs_of_nonneg hxpos] at hx
    have : (a - x) / (a * lam ^ 2) < 1 := (div_lt_iff₀ (by positivity)).mpr (by dsimp only [a₀] at hle; nlinarith [sq_pos_of_pos hl])
    linarith

/-- **Order-Zero Mean Parity Vanishing:** `∫ E in 1..2, w E * diagSmoothCoeff 0 E = 0`. -/
theorem diagSmoothCoeff_zero_eq_zero
    {K_src : ℝ} {dpp : ∀ {κ : ℝ} (hκ : 0 < κ), K_src ≤ κ → NativeLimitingDpp κ hκ}
    (bg : ∀ {lam : ℝ} (hl : 0 < lam), BGProp11Input lam hl)
    {rh : ∀ {lam : ℝ} (hl : 0 < lam), WeightedRHFixedEllExpansion lam hl}
    (ci : LimitingContourInterface dpp rh)
    {w : ℝ → ℝ} (hw : ContDiff ℝ 24 w) (hsupp : ∀ E ∉ Icc (1 : ℝ) 2, w E = 0) :
    (∫ E in (1 : ℝ)..2, w E * ci.diagSmoothCoeff 0 E) = 0 := by
  refine tendsto_nhds_unique (ci.hDiag_compat 0 (Or.inl rfl) w hw hsupp) (tendsto_const_nhds.congr' ?_)
  filter_upwards [self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with lam hl hlt
  have hl' : 0 < lam := hl
  rw [dif_pos hl', pow_zero, one_mul, Nat.cast_zero]
  obtain ⟨hcd, a₀, ha₀, hsp⟩ := pullback_compact_c24_support hl' hlt hw hsupp
  exact ((rh_parity_vanish_on_compact_c24 (bg hl') (rh hl') hcd hcd ha₀ ha₀ hsp hsp).1).symm

/-- **Handle Coefficient Identification:** `∫ E in 1..2, w E * diagSmoothCoeff 1 E = physicalHandleCoeff w`. -/
theorem diagSmoothCoeff_one_eq_physicalHandleCoeff
    {K_src : ℝ} {dpp : ∀ {κ : ℝ} (hκ : 0 < κ), K_src ≤ κ → NativeLimitingDpp κ hκ}
    (bey : BeyTheorem24) (bg : ∀ {lam : ℝ} (hl : 0 < lam), BGProp11Input lam hl)
    {rh : ∀ {lam : ℝ} (hl : 0 < lam), WeightedRHFixedEllExpansion lam hl}
    (ci : LimitingContourInterface dpp rh)
    {w : ℝ → ℝ} (hw : ContDiff ℝ 24 w) (hsupp : ∀ E ∉ Icc (1 : ℝ) 2, w E = 0) :
    (∫ E in (1 : ℝ)..2, w E * ci.diagSmoothCoeff 1 E) = physicalHandleCoeff w := by
  have h1 := ci.hDiag_compat 1 (Or.inr (Or.inl rfl)) w hw hsupp
  simp only [pow_one, Nat.cast_one] at h1
  exact tendsto_nhds_unique h1
    (tendsto_physicalHandleScale_mul_meanCoeff_one bey bg rh zero_lt_one (by norm_num) hw hsupp)

/-- **Order-Two Mean Parity Vanishing:** `∫ E in 1..2, w E * diagSmoothCoeff 2 E = 0`. -/
theorem diagSmoothCoeff_two_eq_zero
    {K_src : ℝ} {dpp : ∀ {κ : ℝ} (hκ : 0 < κ), K_src ≤ κ → NativeLimitingDpp κ hκ}
    (bg : ∀ {lam : ℝ} (hl : 0 < lam), BGProp11Input lam hl)
    {rh : ∀ {lam : ℝ} (hl : 0 < lam), WeightedRHFixedEllExpansion lam hl}
    (ci : LimitingContourInterface dpp rh)
    {w : ℝ → ℝ} (hw : ContDiff ℝ 24 w) (hsupp : ∀ E ∉ Icc (1 : ℝ) 2, w E = 0) :
    (∫ E in (1 : ℝ)..2, w E * ci.diagSmoothCoeff 2 E) = 0 := by
  refine tendsto_nhds_unique (ci.hDiag_compat 2 (Or.inr (Or.inr rfl)) w hw hsupp) (tendsto_const_nhds.congr' ?_)
  filter_upwards [self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with lam hl hlt
  have hl' : 0 < lam := hl
  rw [dif_pos hl', Nat.cast_ofNat]
  obtain ⟨hcd, a₀, ha₀, hsp⟩ := pullback_compact_c24_support hl' hlt hw hsupp
  rw [(rh_parity_vanish_on_compact_c24 (bg hl') (rh hl') hcd hcd ha₀ ha₀ hsp hsp).2.1, mul_zero]

/-- **Leading Annulus Coefficient Identification:** `td.C0 = physicalAnnulusCoeff w w`. -/
theorem tilted_C0_eq_physicalAnnulusCoeff
    {K_src : ℝ} {dpp : ∀ {κ : ℝ} (hκ : 0 < κ), K_src ≤ κ → NativeLimitingDpp κ hκ} (bey : BeyTheorem24)
    {rh : ∀ {lam : ℝ} (hl : 0 < lam), WeightedRHFixedEllExpansion lam hl}
    (ci : LimitingContourInterface dpp rh)
    {w : ℝ → ℝ} (hw : ContDiff ℝ 24 w) (hnn : ∀ E, 0 ≤ w E) (hsupp : ∀ E ∉ Icc (1 : ℝ) 2, w E = 0) :
    (ci.tilted w hw hnn hsupp).C0 = physicalAnnulusCoeff w w :=
  tendsto_nhds_unique (ci.tilted w hw hnn hsupp).hCov0_compat
    (tendsto_covCoeff_zero bey rh zero_lt_one (by norm_num) hw hw hsupp hsupp)

/-- **Order-One Covariance Parity Cancellation:** `(iteratedDeriv 2 td.G1 0).re = 0`. -/
theorem tilted_G1_second_deriv_eq_zero
    {K_src : ℝ} {dpp : ∀ {κ : ℝ} (hκ : 0 < κ), K_src ≤ κ → NativeLimitingDpp κ hκ}
    (bg : ∀ {lam : ℝ} (hl : 0 < lam), BGProp11Input lam hl)
    {rh : ∀ {lam : ℝ} (hl : 0 < lam), WeightedRHFixedEllExpansion lam hl}
    (ci : LimitingContourInterface dpp rh)
    {w : ℝ → ℝ} (hw : ContDiff ℝ 24 w) (hnn : ∀ E, 0 ≤ w E) (hsupp : ∀ E ∉ Icc (1 : ℝ) 2, w E = 0) :
    (iteratedDeriv 2 (ci.tilted w hw hnn hsupp).G1 0).re = 0 := by
  refine tendsto_nhds_unique (ci.tilted w hw hnn hsupp).hCov1_compat (tendsto_const_nhds.congr' ?_)
  filter_upwards [self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with lam hl hlt
  have hl' : 0 < lam := hl
  rw [dif_pos hl']
  obtain ⟨hcd, a₀, ha₀, hsp⟩ := pullback_compact_c24_support hl' hlt hw hsupp
  rw [(rh_parity_vanish_on_compact_c24 (bg hl') (rh hl') hcd hcd ha₀ ha₀ hsp hsp).2.2, mul_zero]

/-- **Raw Mean Expansion (`O(κ⁻³)`):** uniform in `κ ≥ ci.κ₀`. -/
theorem raw_mean_expansion
    {K_src : ℝ} {dpp : ∀ {κ : ℝ} (hκ : 0 < κ), K_src ≤ κ → NativeLimitingDpp κ hκ}
    (bey : BeyTheorem24) (bg : ∀ {lam : ℝ} (hl : 0 < lam), BGProp11Input lam hl)
    {rh : ∀ {lam : ℝ} (hl : 0 < lam), WeightedRHFixedEllExpansion lam hl}
    (ci : LimitingContourInterface dpp rh)
    {w : ℝ → ℝ} (hw : ContDiff ℝ 24 w) (hnn : ∀ E, 0 ≤ w E) (hsupp : ∀ E ∉ Icc (1 : ℝ) 2, w E = 0) :
    ∃ C, 0 ≤ C ∧ ∀ {κ : ℝ} (hκ : 0 < κ) (hsrc : K_src ≤ κ), ci.κ₀ ≤ κ →
      |(∫ s, linearStat w s ∂(dpp hκ hsrc).μ) -
          κ * (∫ E in (1 : ℝ)..2, w E * disk E) -
          κ⁻¹ * physicalHandleCoeff w| ≤ C * κ⁻¹ ^ 3 := by
  obtain ⟨C_osc, hC_osc, hOsc⟩ := oscillatory_ibp3_bound (hw.of_le (by norm_num)) hsupp ci.hB_osc
  have hI0 := diagSmoothCoeff_zero_eq_zero bg ci hw hsupp
  have hI1 := diagSmoothCoeff_one_eq_physicalHandleCoeff bey bg ci hw hsupp
  have hI2 := diagSmoothCoeff_two_eq_zero bg ci hw hsupp
  obtain ⟨Mw, hMw⟩ := isCompact_Icc.exists_bound_of_continuousOn hw.continuous.continuousOn
  let W : ℝ := max Mw 0; have hW_nn : 0 ≤ W := le_max_right _ _
  have hw_bd : ∀ E ∈ Icc (1 : ℝ) 2, |w E| ≤ W := fun E hE =>
    (show |w E| ≤ Mw by simpa [Real.norm_eq_abs] using hMw E hE).trans (le_max_left _ _)
  let C_wall : ℝ := (Nat.factorial 3 : ℝ) / ci.c_wall ^ 3
  have hC_wall : 0 ≤ C_wall := by dsimp only [C_wall]; have := ci.hc_wall; positivity
  let C : ℝ := C_osc / Real.pi + W * (ci.B_diagRem + ci.B_diagWall * C_wall)
  have hB1 := ci.hB_diagRem; have hB2 := ci.hB_diagWall
  refine ⟨C, by positivity, fun {κ} hκ hsrc hκ₀ => ?_⟩
  have hκ1 : 1 ≤ κ := (ci.hK_src.trans ci.hκ₀).trans hκ₀
  rw [(expect_eq_diag_kernel_integral (dpp hκ hsrc) hw.continuous hnn hsupp).2]
  let fPos : ℝ → ℂ := fun E => (w E : ℂ) * ci.oscPos κ E * Complex.exp ((2 * (1 : ℝ) * κ * phaseXi E : ℝ) * Complex.I)
  let fNeg : ℝ → ℂ := fun E => (w E : ℂ) * ci.oscNeg κ E * Complex.exp ((2 * (-1 : ℝ) * κ * phaseXi E : ℝ) * Complex.I)
  let fOscC : ℝ → ℂ := fun E => (fPos E - fNeg E) / (2 * (Real.pi : ℂ) * Complex.I)
  have hsub : uIcc (1 : ℝ) 2 ⊆ Ioo (1 / 2 : ℝ) 3 := by
    rw [uIcc_of_le (by norm_num)]; intro E hE; exact ⟨by linarith [hE.1], by linarith [hE.2]⟩
  have hdecomp : ∀ E ∈ uIcc (1 : ℝ) 2,
      w E * (dpp hκ hsrc).K E E =
        κ * (w E * disk E) + w E * ci.diagSmoothCoeff 0 E + κ⁻¹ * (w E * ci.diagSmoothCoeff 1 E) +
          κ⁻¹ ^ 2 * (w E * ci.diagSmoothCoeff 2 E) + (fOscC E).re + w E * ci.diagRem κ E := fun E hE => by
    rw [uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at hE
    rw [ci.hDiag_decomp κ hκ hsrc hκ₀ E hE]
    have hre_mul : w E * ((Complex.exp ((2 * (1 : ℝ) * κ * phaseXi E : ℝ) * Complex.I) * ci.oscPos κ E -
        Complex.exp ((2 * (-1 : ℝ) * κ * phaseXi E : ℝ) * Complex.I) * ci.oscNeg κ E) /
        (2 * (Real.pi : ℂ) * Complex.I)).re = (fOscC E).re := by
      rw [← Complex.re_ofReal_mul]; congr 1; dsimp only [fOscC, fPos, fNeg]; ring
    linarith
  have hint_disk : IntervalIntegrable (fun E => κ * (w E * disk E)) volume 1 2 :=
    (continuousOn_const.mul (hw.continuous.continuousOn.mul
      (disk_contDiffOn_Ioi.continuousOn.mono fun E hE => by show (0 : ℝ) < E; linarith [(hsub hE).1]))).intervalIntegrable
  have hint_d0 : IntervalIntegrable (fun E => w E * ci.diagSmoothCoeff 0 E) volume 1 2 :=
    ((hw.continuous.continuousOn.mul (ci.hDiag_cont 0)).mono (by rw [uIcc_of_le (by norm_num)])).intervalIntegrable
  have hint_d1 : IntervalIntegrable (fun E => κ⁻¹ * (w E * ci.diagSmoothCoeff 1 E)) volume 1 2 :=
    ((continuousOn_const.mul (hw.continuous.continuousOn.mul (ci.hDiag_cont 1))).mono (by rw [uIcc_of_le (by norm_num)])).intervalIntegrable
  have hint_d2 : IntervalIntegrable (fun E => κ⁻¹ ^ 2 * (w E * ci.diagSmoothCoeff 2 E)) volume 1 2 :=
    ((continuousOn_const.mul (hw.continuous.continuousOn.mul (ci.hDiag_cont 2))).mono (by rw [uIcc_of_le (by norm_num)])).intervalIntegrable
  have hxi : ContinuousOn phaseXi (Ioo (1 / 2 : ℝ) 3) := fun E _ => (hasDerivAt_phaseXi (E := E)).continuousAt.continuousWithinAt
  have hwc : ContinuousOn (fun E : ℝ => (w E : ℂ)) (Ioo (1 / 2 : ℝ) 3) := (Complex.continuous_ofReal.comp hw.continuous).continuousOn
  have hfPos_cont : ContinuousOn fPos (uIcc (1 : ℝ) 2) :=
    ((hwc.mul (ci.hOsc_smooth κ hκ₀).1.continuousOn).mul (Complex.continuous_exp.comp_continuousOn
      ((Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.mul hxi)).mul continuousOn_const))).mono hsub
  have hfNeg_cont : ContinuousOn fNeg (uIcc (1 : ℝ) 2) :=
    ((hwc.mul (ci.hOsc_smooth κ hκ₀).2.continuousOn).mul (Complex.continuous_exp.comp_continuousOn
      ((Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.mul hxi)).mul continuousOn_const))).mono hsub
  have hfOscC_cont : ContinuousOn fOscC (uIcc (1 : ℝ) 2) := (hfPos_cont.sub hfNeg_cont).div_const _
  have hint_osc : IntervalIntegrable (fun E => (fOscC E).re) volume 1 2 :=
    (Complex.continuous_re.comp_continuousOn hfOscC_cont).intervalIntegrable
  have hint_K : IntervalIntegrable (fun E => w E * (dpp hκ hsrc).K E E) volume 1 2 :=
    (hw.continuous.mul ((dpp hκ hsrc).hK_cont.comp (continuous_id.prodMk continuous_id))).intervalIntegrable 1 2
  have hint_rem : IntervalIntegrable (fun E => w E * ci.diagRem κ E) volume 1 2 :=
    (hint_K.sub ((((hint_disk.add hint_d0).add hint_d1).add hint_d2).add hint_osc)).congr fun E hE => by
      have := hdecomp E (Ioc_subset_Icc_self hE); linarith
  have hint_eq : (∫ E in (1 : ℝ)..2, w E * (dpp hκ hsrc).K E E) =
      κ * (∫ E in (1 : ℝ)..2, w E * disk E) + κ⁻¹ * physicalHandleCoeff w +
        (∫ E in (1 : ℝ)..2, (fOscC E).re) + (∫ E in (1 : ℝ)..2, w E * ci.diagRem κ E) := by
    rw [intervalIntegral.integral_congr hdecomp,
      intervalIntegral.integral_add ((((hint_disk.add hint_d0).add hint_d1).add hint_d2).add hint_osc) hint_rem,
      intervalIntegral.integral_add (((hint_disk.add hint_d0).add hint_d1).add hint_d2) hint_osc,
      intervalIntegral.integral_add ((hint_disk.add hint_d0).add hint_d1) hint_d2,
      intervalIntegral.integral_add (hint_disk.add hint_d0) hint_d1,
      intervalIntegral.integral_add hint_disk hint_d0,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      hI0, hI1, hI2, add_zero, mul_zero, add_zero]
  rw [hint_eq, show κ * (∫ E in (1 : ℝ)..2, w E * disk E) + κ⁻¹ * physicalHandleCoeff w +
        (∫ E in (1 : ℝ)..2, (fOscC E).re) + (∫ E in (1 : ℝ)..2, w E * ci.diagRem κ E) -
        κ * (∫ E in (1 : ℝ)..2, w E * disk E) - κ⁻¹ * physicalHandleCoeff w =
      (∫ E in (1 : ℝ)..2, (fOscC E).re) + (∫ E in (1 : ℝ)..2, w E * ci.diagRem κ E) by ring]
  have hosc_bd : |∫ E in (1 : ℝ)..2, (fOscC E).re| ≤ (C_osc / Real.pi) * κ⁻¹ ^ 3 := by
    have hre_int : (∫ E in (1 : ℝ)..2, (fOscC E).re) = (∫ E in (1 : ℝ)..2, fOscC E).re :=
      (Complex.reCLM.intervalIntegral_comp_comm hfOscC_cont.intervalIntegrable)
    rw [hre_int]
    refine (Complex.abs_re_le_norm _).trans ?_
    have hPos := hOsc hκ1 (by norm_num : |(1 : ℝ)| = 1) (ci.hOsc_smooth κ hκ₀).1
      (fun E hE k hk => (ci.hOsc_bound κ hκ₀ E hE k hk).1)
    have hNeg := hOsc hκ1 (by norm_num : |(-1 : ℝ)| = 1) (ci.hOsc_smooth κ hκ₀).2
      (fun E hE k hk => (ci.hOsc_bound κ hκ₀ E hE k hk).2)
    have hdiv_eq : (∫ E in (1 : ℝ)..2, fOscC E) =
        ((∫ E in (1 : ℝ)..2, fPos E) - (∫ E in (1 : ℝ)..2, fNeg E)) / (2 * (Real.pi : ℂ) * Complex.I) := by
      dsimp only [fOscC]; rw [intervalIntegral.integral_div, intervalIntegral.integral_sub hfPos_cont.intervalIntegrable hfNeg_cont.intervalIntegrable]
    rw [hdiv_eq, norm_div, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_I,
      Real.norm_of_nonneg Real.pi_pos.le, mul_one]
    calc ‖(∫ E in (1 : ℝ)..2, fPos E) - (∫ E in (1 : ℝ)..2, fNeg E)‖ / (2 * Real.pi)
        ≤ (C_osc * κ⁻¹ ^ 3 + C_osc * κ⁻¹ ^ 3) / (2 * Real.pi) :=
          div_le_div_of_nonneg_right ((norm_sub_le _ _).trans (add_le_add hPos hNeg)) (by positivity)
      _ = (C_osc / Real.pi) * κ⁻¹ ^ 3 := by field_simp [Real.pi_pos.ne']; ring
  have hrem_bd : |∫ E in (1 : ℝ)..2, w E * ci.diagRem κ E| ≤
      W * (ci.B_diagRem + ci.B_diagWall * C_wall) * κ⁻¹ ^ 3 := by
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (1 : ℝ)) (b := 2)
      (C := W * (ci.B_diagRem + ci.B_diagWall * C_wall) * κ⁻¹ ^ 3) fun E hE => by
        rw [uIoc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at hE
        have hIcc : E ∈ Icc (1 : ℝ) 2 := ⟨hE.1.le, hE.2⟩
        rw [Real.norm_eq_abs, abs_mul]
        have hr1 : |ci.diagRem κ E| ≤ (ci.B_diagRem + ci.B_diagWall * C_wall) * κ⁻¹ ^ 3 := by
          have := ci.hDiagRem_bound κ hκ₀ E hIcc
          have h2 := mul_le_mul_of_nonneg_left (exp_neg_le_inv_pow ci.hc_wall hκ 3) ci.hB_diagWall
          dsimp only [C_wall]; linarith
        exact (mul_le_mul (hw_bd E hIcc) hr1 (abs_nonneg _) hW_nn).trans_eq (by ring)
    have hnorm' : |∫ E in (1 : ℝ)..2, w E * ci.diagRem κ E| ≤
        W * (ci.B_diagRem + ci.B_diagWall * C_wall) * κ⁻¹ ^ 3 * |2 - 1| := by
      simpa [Real.norm_eq_abs] using hnorm
    linarith [show |2 - 1| = (1 : ℝ) by norm_num]
  calc |(∫ E in (1 : ℝ)..2, (fOscC E).re) + (∫ E in (1 : ℝ)..2, w E * ci.diagRem κ E)|
      ≤ |∫ E in (1 : ℝ)..2, (fOscC E).re| + |∫ E in (1 : ℝ)..2, w E * ci.diagRem κ E| := abs_add_le _ _
    _ ≤ C * κ⁻¹ ^ 3 := by dsimp only [C]; linarith

/-- Extract holomorphic `logDet` differentiability and negative-real Laplace identity from `TiltedContourData`. -/
theorem tilted_laplace_bridge
    {K_src : ℝ} {dpp : ∀ {κ : ℝ} (hκ : 0 < κ), K_src ≤ κ → NativeLimitingDpp κ hκ}
    {rh : ∀ {lam : ℝ} (hl : 0 < lam), WeightedRHFixedEllExpansion lam hl}
    {κ₀ c_wall : ℝ} {w : ℝ → ℝ} (hw : ContDiff ℝ 24 w) (hnn : ∀ E, 0 ≤ w E)
    (hsupp : ∀ E ∉ Icc (1 : ℝ) 2, w E = 0)
    (td : TiltedContourData dpp rh κ₀ c_wall w) {κ : ℝ} (hκ : 0 < κ) (hsrc : K_src ≤ κ) (hκ₀ : κ₀ ≤ κ) :
    DifferentiableOn ℂ (td.logDet κ) (Metric.ball 0 td.r) ∧
      ∀ t ∈ Ioo (-td.r) 0,
        (Complex.exp (td.logDet κ (t : ℂ))).re = ∫ s, Real.exp (t * linearStat w s) ∂(dpp hκ hsrc).μ := by
  refine ⟨?_, fun t ht => ?_⟩
  · have hrhs : DifferentiableOn ℂ (fun z : ℂ =>
        (κ : ℂ) * ((∫ E in (1 : ℝ)..2, w E * disk E : ℝ) : ℂ) * z +
          (1 / 2 : ℂ) * (td.C0 : ℂ) * z ^ 2 + (κ : ℂ)⁻¹ * td.G1 z + td.rem κ z) (Metric.ball 0 td.r) :=
      (((differentiableOn_id.const_mul _).add ((differentiableOn_id.pow 2).const_mul _)).add
        (td.hG1_diff.const_mul _)).add (td.hRem_diff κ hκ₀)
    exact hrhs.congr fun z hz => td.hExpand κ hκ₀ z hz
  · rw [td.hLogDet_det κ hκ hsrc hκ₀ t ht, Complex.ofReal_re]
    have hlap := (dpp hκ hsrc).hμ_laplace (fun E => (-t) * w E) (continuous_const.mul hw.continuous)
      (fun E => mul_nonneg (neg_pos.mpr ht.2).le (hnn E)) (fun E hE => by dsimp only; rw [hsupp E hE, mul_zero])
    simp_rw [show ∀ s : Spectrum, (-∑ a : Fin s.1, (-t) * w (s.2 a)) = t * linearStat w s from fun s => by
      simp only [linearStat, ← Finset.mul_sum]; ring,
      show (fun E => 1 - Real.exp (-((-t) * w E))) = fun E => 1 - Real.exp (t * w E) from funext fun E => by ring_nf] at hlap
    exact hlap.symm

/-- **Raw Variance (`O(κ⁻²)`) and Signed Third Cumulant (`O(κ⁻¹)`) Expansions**
plus polynomial-moment integrability of all orders (`n : ℕ`). -/
theorem raw_var_and_cum3_expansion
    {K_src : ℝ} {dpp : ∀ {κ : ℝ} (hκ : 0 < κ), K_src ≤ κ → NativeLimitingDpp κ hκ}
    (bey : BeyTheorem24) (bg : ∀ {lam : ℝ} (hl : 0 < lam), BGProp11Input lam hl)
    {rh : ∀ {lam : ℝ} (hl : 0 < lam), WeightedRHFixedEllExpansion lam hl}
    (ci : LimitingContourInterface dpp rh)
    {w : ℝ → ℝ} (hw : ContDiff ℝ 24 w) (hnn : ∀ E, 0 ≤ w E) (hsupp : ∀ E ∉ Icc (1 : ℝ) 2, w E = 0) :
    ∃ C2 C3 : ℝ, 0 ≤ C2 ∧ 0 ≤ C3 ∧ ∀ {κ : ℝ} (hκ : 0 < κ) (hsrc : K_src ≤ κ), ci.κ₀ ≤ κ →
      (∀ n : ℕ, Integrable (fun s => linearStat w s ^ n) (dpp hκ hsrc).μ) ∧
      |(∫ s, (linearStat w s - ∫ z, linearStat w z ∂(dpp hκ hsrc).μ) ^ 2 ∂(dpp hκ hsrc).μ) -
          physicalAnnulusCoeff w w| ≤ C2 * κ⁻¹ ^ 2 ∧
      |∫ s, (linearStat w s - ∫ z, linearStat w z ∂(dpp hκ hsrc).μ) ^ 3 ∂(dpp hκ hsrc).μ| ≤ C3 * κ⁻¹ := by
  let td := ci.tilted w hw hnn hsupp
  have hC0 := tilted_C0_eq_physicalAnnulusCoeff bey ci hw hnn hsupp
  have hG1_2 := tilted_G1_second_deriv_eq_zero bg ci hw hnn hsupp
  let ρ : ℝ := td.r / 2; have hρ : 0 < ρ := half_pos td.hr; have hρr : ρ < td.r := half_lt_self td.hr
  let C_wall2 : ℝ := (Nat.factorial 2 : ℝ) / ci.c_wall ^ 2
  have hCw2 : 0 ≤ C_wall2 := by dsimp only [C_wall2]; have := ci.hc_wall; positivity
  have hBG1 := td.hB_G1; have hBrem := td.hB_rem; have hBwall := td.hB_wall
  let C2 : ℝ := (2 : ℝ) * (td.B_rem + td.B_wall * C_wall2) / ρ ^ 2
  let C3 : ℝ := (6 : ℝ) * td.B_G1 / ρ ^ 3 + (6 : ℝ) * (td.B_rem + td.B_wall * C_wall2) / ρ ^ 3
  refine ⟨C2, C3, by positivity, by positivity, fun {κ} hκ hsrc hκ₀ => ?_⟩
  have hκ1 : 1 ≤ κ := (ci.hK_src.trans ci.hκ₀).trans hκ₀
  obtain ⟨hdiff, hlap⟩ := tilted_laplace_bridge hw hnn hsupp td hκ hsrc hκ₀
  have hmoms : ∀ n : ℕ, Integrable (fun s => linearStat w s ^ n) (dpp hκ hsrc).μ := fun n =>
    (one_sided_laplace_moments (linearStat_measurable hw.continuous) (linearStat_nonneg hnn) td.hr hdiff hlap n).1
  have hcum := one_sided_laplace_cumulants (linearStat_measurable hw.continuous) (linearStat_nonneg hnn)
    td.hr hdiff (td.hLogDet_zero κ hκ₀) (td.hLogDet_im κ hκ₀) hlap
  let a : ℂ := (κ : ℂ) * ((∫ E in (1 : ℝ)..2, w E * disk E : ℝ) : ℂ)
  let p : ℂ → ℂ := fun z => a * z + (1 / 2 : ℂ) * (td.C0 : ℂ) * z ^ 2
  have hev : td.logDet κ =ᶠ[𝓝 (0 : ℂ)] fun z => p z + ((κ : ℂ)⁻¹ * td.G1 z + td.rem κ z) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self td.hr)] with z hz
    simpa only [p, a, add_assoc] using td.hExpand κ hκ₀ z hz
  have hp_cd : ∀ k : ℕ, ContDiffAt ℂ k p 0 := fun k => by dsimp only [p]; fun_prop
  have hG1_cd : ∀ k : ℕ, ContDiffAt ℂ k td.G1 0 := fun k =>
    ((td.hG1_diff.contDiffOn Metric.isOpen_ball).contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self td.hr))).of_le le_top
  have hRem_cd : ∀ k : ℕ, ContDiffAt ℂ k (td.rem κ) 0 := fun k =>
    (((td.hRem_diff κ hκ₀).contDiffOn Metric.isOpen_ball).contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self td.hr))).of_le le_top
  have hderiv_k : ∀ k : ℕ, iteratedDeriv k (td.logDet κ) 0 =
      iteratedDeriv k p 0 + (κ : ℂ)⁻¹ * iteratedDeriv k td.G1 0 + iteratedDeriv k (td.rem κ) 0 := fun k => by
    have hmul_cd : ContDiffAt ℂ k (fun z => (κ : ℂ)⁻¹ * td.G1 z) 0 := contDiffAt_const.mul (hG1_cd k)
    have hq_cd : ContDiffAt ℂ k ((fun z => (κ : ℂ)⁻¹ * td.G1 z) + td.rem κ) 0 := hmul_cd.add (hRem_cd k)
    rw [hev.iteratedDeriv_eq,
      show (fun z => p z + ((κ : ℂ)⁻¹ * td.G1 z + td.rem κ z)) = p + ((fun z => (κ : ℂ)⁻¹ * td.G1 z) + td.rem κ) from rfl,
      iteratedDeriv_add (hp_cd k) hq_cd,
      iteratedDeriv_add hmul_cd (hRem_cd k), iteratedDeriv_const_mul_field, add_assoc]
  have hd1_p : deriv p = fun z => a + (td.C0 : ℂ) * z := funext fun z => by
    have h1 : HasDerivAt (fun w : ℂ => a * w) a z := by simpa using (hasDerivAt_id z).const_mul a
    have h2 : HasDerivAt (fun w : ℂ => (1 / 2 : ℂ) * (td.C0 : ℂ) * w ^ 2) ((td.C0 : ℂ) * z) z := by
      convert ((hasDerivAt_id z).pow 2).const_mul ((1 / 2 : ℂ) * (td.C0 : ℂ)) using 1; simp only [id_eq]; ring
    exact (h1.add h2).deriv
  have hd2_p : iteratedDeriv 2 p = fun _ => (td.C0 : ℂ) := funext fun z => by
    rw [show iteratedDeriv 2 p z = deriv (deriv p) z by rw [iteratedDeriv_succ, iteratedDeriv_one], hd1_p]
    have h : HasDerivAt (fun u : ℂ => a + (td.C0 : ℂ) * u) (td.C0 : ℂ) z := by
      convert (hasDerivAt_const z a).add ((hasDerivAt_id z).const_mul (td.C0 : ℂ)) using 1; ring
    exact h.deriv
  have hp3 : iteratedDeriv 3 p 0 = 0 := by
    rw [show iteratedDeriv 3 p 0 = deriv (iteratedDeriv 2 p) 0 from congrFun iteratedDeriv_succ 0, hd2_p, deriv_const]
  have hRem_sph : ∀ z ∈ Metric.sphere (0 : ℂ) ρ,
      ‖td.rem κ z‖ ≤ (td.B_rem + td.B_wall * C_wall2) * κ⁻¹ ^ 2 := fun z hz => by
    have h1 := td.hRem_bound κ hκ₀ z (Metric.sphere_subset_closedBall.trans (Metric.closedBall_subset_ball hρr) hz)
    have h2 := mul_le_mul_of_nonneg_left (exp_neg_le_inv_pow ci.hc_wall hκ 2) td.hB_wall
    dsimp only [C_wall2]; linarith
  have hRem2 := cauchy_iteratedDeriv_zero_le hρ hρr (td.hRem_diff κ hκ₀) hRem_sph 2
  have hRem3 := cauchy_iteratedDeriv_zero_le hρ hρr (td.hRem_diff κ hκ₀) hRem_sph 3
  have hG1_3 := cauchy_iteratedDeriv_zero_le hρ hρr td.hG1_diff
    (fun z hz => td.hG1_bound z (Metric.sphere_subset_closedBall.trans (Metric.closedBall_subset_ball hρr) hz)) 3
  refine ⟨hmoms, ?_, ?_⟩
  · rw [hcum.2.1, hderiv_k 2, hd2_p, ← hC0]
    simp only [Complex.add_re, Complex.ofReal_re]
    rw [show ((κ : ℂ)⁻¹ * iteratedDeriv 2 td.G1 0).re = 0 by
      rw [show (κ : ℂ)⁻¹ = ((κ⁻¹ : ℝ) : ℂ) by simp, Complex.re_ofReal_mul, hG1_2, mul_zero],
      add_zero, add_sub_cancel_left]
    exact (Complex.abs_re_le_norm _).trans (hRem2.trans_eq (by dsimp only [C2]; norm_num [Nat.factorial]; ring))
  · rw [hcum.2.2, hderiv_k 3, hp3, zero_add]
    refine (Complex.abs_re_le_norm _).trans ((norm_add_le _ _).trans ?_)
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hκ.le]
    have hκ_inv_le : κ⁻¹ ^ 2 ≤ κ⁻¹ := by
      rw [sq]; exact (mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hκ1) (inv_nonneg.mpr hκ.le)).trans_eq (one_mul _)
    have h1 : κ⁻¹ * ‖iteratedDeriv 3 td.G1 0‖ ≤ ((6 : ℝ) * td.B_G1 / ρ ^ 3) * κ⁻¹ :=
      (mul_le_mul_of_nonneg_left hG1_3 (by positivity)).trans_eq (by norm_num [Nat.factorial]; ring)
    have h2 : ‖iteratedDeriv 3 (td.rem κ) 0‖ ≤ ((6 : ℝ) * (td.B_rem + td.B_wall * C_wall2) / ρ ^ 3) * κ⁻¹ :=
      hRem3.trans (by
        rw [show ((3 : ℕ).factorial : ℝ) * ((td.B_rem + td.B_wall * C_wall2) * κ⁻¹ ^ 2) / ρ ^ 3 =
            ((6 : ℝ) * (td.B_rem + td.B_wall * C_wall2) / ρ ^ 3) * κ⁻¹ ^ 2 by norm_num [Nat.factorial]; ring]
        exact mul_le_mul_of_nonneg_left hκ_inv_le (by positivity))
    dsimp only [C3]; linarith

end CoefficientTransfer

end SixBirdsBH.Replica.Gravitational.PacketEuler
