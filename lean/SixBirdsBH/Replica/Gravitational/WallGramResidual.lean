import SixBirdsBH.Replica.Gravitational.WallGramDual
import SixBirdsBH.Replica.Gravitational.WallEndpointReturn
import SixBirdsBH.Replica.Gravitational.SoftClockBand
import SixBirdsBH.Replica.Gravitational.SoftClockDeterminant
import SixBirdsBH.Replica.Gravitational.SoftClockRadialKernel

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.WallInverse
open Filter MeasureTheory MeasureTheory.Measure Set Real ProbabilityTheory
open scoped ENNReal Topology Interval
set_option maxHeartbeats 650000

open BohrThermalEmissionContinuumReturn BohrBeyEquilibrium

def cMark (b₀ : ℝ) : ℝ :=
  64 * exp (b₀ / 2) / (cosh (b₀ / 2) - 1)

def cRes (b₀ : ℝ) : ℝ :=
  cMark b₀ + imageConstant b₀ * exp (-2 * b₀)

theorem cMark_pos {b₀ : ℝ} (hb₀ : 0 < b₀) : 0 < cMark b₀ := by
  have h1 : 1 < cosh (b₀ / 2) := one_lt_cosh.mpr (by positivity)
  have hden : 0 < cosh (b₀ / 2) - 1 := sub_pos.mpr h1
  unfold cMark
  positivity

theorem cRes_pos {b₀ : ℝ} (hb₀ : 0 < b₀) : 0 < cRes b₀ := by
  have hc := cMark_pos hb₀
  have hi := imageConstant_nn hb₀
  unfold cRes
  positivity

/-- Explicit noncyclic marked-torus collar kernel interface and geometric `C_mark(b₀)` envelope
(`source_selection_marked_torus_residual_native_lift_v01.md` Eqs. (1)-(2)). -/
structure ResCollarSpec (b₀ : ℝ) (N : Type*) [MeasurableSpace N] (l : N → ℕ → ℝ) where
  noncyclic : N → ℝ → ℝ → ℝ
  meas : Measurable (fun z : (N × ℝ) × ℝ => noncyclic z.1.1 z.1.2 z.2)
  nonneg : ∀ X L d, (∀ i, b₀ ≤ l X i) → b₀ ≤ L → d ∈ Ioo 0 L → 0 ≤ noncyclic X L d
  le_cMark : ∀ X L d, (∀ i, b₀ ≤ l X i) → marked b₀ L (l X) → b₀ ≤ L → d ∈ Ioo 0 L →
    noncyclic X L d ≤ cMark b₀

def residualCollar {b₀ : ℝ} {N : Type*} [MeasurableSpace N] {l : N → ℕ → ℝ}
    (nc : ResCollarSpec b₀ N l) (X : N) (L d : ℝ) : ℝ :=
  imageSum L d + nc.noncyclic X L d

def residualH {b₀ : ℝ} {N : Type*} [MeasurableSpace N] {l : N → ℕ → ℝ}
    (nc : ResCollarSpec b₀ N l) (X : N) (L k m : ℝ) : ℝ :=
  SoftClock.neck L * SoftClock.kernel L (residualCollar nc X L) k m

def residualKernelQ {N : Type*} [MeasurableSpace N] (lam b₀ : ℝ) (w : Kernel ℝ N)
    (l : N → ℕ → ℝ) (nc : ResCollarSpec b₀ N l) (x y : ℝ) : ℝ :=
  (1 / 2) * ∫ L in Ioo b₀ (SoftClock.lengthCap lam b₀),
    L * ∫ X, contribution b₀ (l X) *
      residualH nc X L (SoftClock.effective lam x) (SoftClock.effective lam y) ∂w L

def residualNative {N : Type*} [MeasurableSpace N] (lam b₀ : ℝ) (hl : 0 < lam)
    (w : Kernel ℝ N) (l : N → ℕ → ℝ) (nc : ResCollarSpec b₀ N l)
    (P : ℝ → ℝ → ℝ) : ℝ :=
  (SoftClock.unit lam * (SoftClock.scale lam) ^ 2)⁻¹ *
    ∫ x, ∫ y, residualKernelQ lam b₀ w l nc x y * P x y
      ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ)

def residualKernelBound (lam b₀ : ℝ) : ℝ :=
  let Lq := SoftClock.lengthCap lam b₀
  (1 / 2) * ((Lq - b₀) * (Lq ^ 2 * wpVolume Lq * cRes b₀ *
    exp (packingConstant b₀ * (1 + Lq) + Lq / 2)))

def residualNativeBound (lam b₀ : ℝ) : ℝ :=
  residualKernelBound lam b₀ / (SoftClock.unit lam * (SoftClock.scale lam) ^ 2)

theorem residualKernelBound_nonneg (lam : ℝ) {b₀ : ℝ} (hb₀ : 0 < b₀) :
    0 ≤ residualKernelBound lam b₀ := by
  let Lq := SoftClock.lengthCap lam b₀
  have hLq : b₀ ≤ Lq := SoftClock.cap_ge lam b₀
  have hsub : 0 ≤ Lq - b₀ := sub_nonneg.mpr hLq
  have hcr : 0 < cRes b₀ := cRes_pos hb₀
  have hwp : 0 ≤ wpVolume Lq := by unfold wpVolume; positivity
  unfold residualKernelBound
  dsimp only
  positivity

theorem residualNativeBound_nonneg {lam b₀ : ℝ} (hl : 0 < lam) (hb₀ : 0 < b₀) :
    0 ≤ residualNativeBound lam b₀ := by
  have hu := SoftClock.unit_pos hl
  have hs := SoftClock.scale_pos hl
  have hk := residualKernelBound_nonneg lam hb₀
  unfold residualNativeBound
  positivity

theorem residualH_bound {b₀ L : ℝ} {N : Type*} [MeasurableSpace N] {l : N → ℕ → ℝ}
    (nc : ResCollarSpec b₀ N l) (hb₀ : 0 < b₀) (hL : b₀ ≤ L) {X : N}
    (hreg : ∀ i, b₀ ≤ l X i) (hmk : marked b₀ L (l X)) (k m : ℝ) :
    |residualH nc X L k m| ≤ cRes b₀ * L * exp (L / 2) := by
  have hL_pos : 0 < L := hb₀.trans_le hL
  have hF_b : ∀ d ∈ Ioo 0 L, |residualCollar nc X L d| ≤ cRes b₀ := by
    intro d hd
    have hi_nn : 0 ≤ imageSum L d := by
      unfold imageSum
      exact tsum_nonneg fun n => by unfold tailWeight; positivity
    have hi_le : imageSum L d ≤ imageConstant b₀ * exp (-2 * b₀) := by
      have hb := (image_bound hb₀ hL hd).2
      rw [abs_of_nonneg hi_nn] at hb
      exact hb.trans (mul_le_mul_of_nonneg_left
        (exp_le_exp.mpr (by linarith)) (imageConstant_nn hb₀))
    have hnc_nn := nc.nonneg X L d hreg hL hd
    have hnc_le := nc.le_cMark X L d hreg hmk hL hd
    have hcol_nn : 0 ≤ residualCollar nc X L d := add_nonneg hi_nn hnc_nn
    rw [abs_of_nonneg hcol_nn, residualCollar, cRes]
    linarith
  have hker := SoftClock.kernel_le hL_pos.le hF_b k m
  have hneck := SoftClock.neck_bound hL_pos
  have hcr : 0 < cRes b₀ := cRes_pos hb₀
  rw [residualH, abs_mul]
  calc |SoftClock.neck L| * |SoftClock.kernel L (residualCollar nc X L) k m|
      ≤ exp (L / 2) * (cRes b₀ * L) :=
        mul_le_mul hneck hker (abs_nonneg _) (exp_pos _).le
    _ = cRes b₀ * L * exp (L / 2) := by ring

private theorem residualH_meas_aux {b₀ : ℝ} {N : Type*} [MeasurableSpace N] {l : N → ℕ → ℝ}
    (nc : ResCollarSpec b₀ N l) :
    Measurable (fun z : (N × ℝ) × (ℝ × ℝ) =>
      SoftClock.neck z.1.2 * SoftClock.kernel z.1.2 (residualCollar nc z.1.1 z.1.2) z.2.1 z.2.2) := by
  have hneck : Measurable (fun z : (N × ℝ) × (ℝ × ℝ) => SoftClock.neck z.1.2) := by
    unfold SoftClock.neck
    fun_prop
  have hF : Measurable (fun z : ((N × ℝ) × (ℝ × ℝ)) × ℝ =>
      residualCollar nc z.1.1.1 z.1.1.2 z.2) := by
    have hi : Measurable (fun z : ((N × ℝ) × (ℝ × ℝ)) × ℝ => imageSum z.1.1.2 z.2) :=
      imageSum_meas measurable_fst.fst.snd measurable_snd
    have hnc : Measurable (fun z : ((N × ℝ) × (ℝ × ℝ)) × ℝ =>
        nc.noncyclic z.1.1.1 z.1.1.2 z.2) :=
      nc.meas.comp (measurable_fst.fst.prodMk measurable_snd)
    exact hi.add hnc
  have hker : Measurable (fun z : (N × ℝ) × (ℝ × ℝ) =>
      SoftClock.kernel z.1.2 (residualCollar nc z.1.1 z.1.2) z.2.1 z.2.2) :=
    SoftClock.kernel_meas (F := fun (z : (N × ℝ) × (ℝ × ℝ)) d => residualCollar nc z.1.1 z.1.2 d)
      measurable_fst.snd measurable_snd.fst measurable_snd.snd hF
  exact hneck.mul hker

theorem residualH_meas {b₀ : ℝ} {N : Type*} [MeasurableSpace N] {l : N → ℕ → ℝ}
    (nc : ResCollarSpec b₀ N l) :
    Measurable (fun z : (N × ℝ) × (ℝ × ℝ) => residualH nc z.1.1 z.1.2 z.2.1 z.2.2) :=
  residualH_meas_aux nc

private theorem residualH_meas_comp {b₀ : ℝ} {N α : Type*} [MeasurableSpace N] [MeasurableSpace α]
    {l : N → ℕ → ℝ} (nc : ResCollarSpec b₀ N l)
    {X : α → N} {L k m : α → ℝ}
    (hX : Measurable X) (hL : Measurable L) (hk : Measurable k) (hm : Measurable m) :
    Measurable (fun a => residualH nc (X a) (L a) (k a) (m a)) := by
  have heq : (fun a => residualH nc (X a) (L a) (k a) (m a)) =
      (fun z : (N × ℝ) × (ℝ × ℝ) => residualH nc z.1.1 z.1.2 z.2.1 z.2.2) ∘
        fun a => ((X a, L a), (k a, m a)) :=
    rfl
  rw [heq]
  exact (residualH_meas nc).comp ((hX.prodMk hL).prodMk (hk.prodMk hm))

private theorem effective_meas (lam : ℝ) : Measurable (SoftClock.effective lam) := by
  unfold SoftClock.effective
  fun_prop

theorem residualKernelQ_meas {lam b₀ : ℝ} {N : Type*} [MeasurableSpace N]
    (w : Kernel ℝ N) (l : N → ℕ → ℝ) (nc : ResCollarSpec b₀ N l)
    (hm : Measurable l) (hb₀ : 0 < b₀)
    (hvol : ∀ L, b₀ ≤ L → w L univ = ENNReal.ofReal (wpVolume L)) :
    Measurable (Function.uncurry (residualKernelQ lam b₀ w l nc)) := by
  let Lq := SoftClock.lengthCap lam b₀
  let s : Set ℝ := Ioo b₀ Lq
  have hs : MeasurableSet s := measurableSet_Ioo
  let w₁ : Kernel ℝ N :=
    ⟨fun L => if L ∈ s then w L else 0,
     Measure.measurable_of_measurable_coe _ fun t ht => by
       have heq : (fun L => (if L ∈ s then w L else 0) t) = s.indicator (fun L => w L t) := by
         funext L; by_cases hL : L ∈ s <;> simp [hL]
       rw [heq]
       exact (w.measurable_coe ht).indicator hs⟩
  let κ : Kernel (ℝ × ℝ × ℝ) N := ⟨fun p => w₁ p.1, w₁.measurable.comp measurable_fst⟩
  have hwp_nn : 0 ≤ wpVolume Lq := by unfold wpVolume; positivity
  have hw₁_bound (L : ℝ) : w₁ L univ ≤ ENNReal.ofReal (wpVolume Lq) := by
    dsimp [w₁]
    split_ifs with hL
    · rw [hvol L hL.1.le]
      apply ENNReal.ofReal_le_ofReal
      unfold wpVolume
      have hsq : L ^ 2 ≤ Lq ^ 2 := pow_le_pow_left₀ (hb₀.trans_le hL.1.le).le hL.2.le 2
      linarith
    · simp
  haveI : IsFiniteKernel κ := ⟨⟨ENNReal.ofReal (wpVolume Lq), ENNReal.ofReal_lt_top, fun p => hw₁_bound p.1⟩⟩
  let g : (ℝ × ℝ × ℝ) × N → ℝ := fun z =>
    contribution b₀ (l z.2) *
      residualH nc z.2 z.1.1 (SoftClock.effective lam z.1.2.1) (SoftClock.effective lam z.1.2.2)
  have hg_meas : Measurable g := by
    have hc : Measurable (fun z : (ℝ × ℝ × ℝ) × N => contribution b₀ (l z.2)) :=
      ((contribution_meas b₀).comp hm).comp measurable_snd
    have hr : Measurable (fun z : (ℝ × ℝ × ℝ) × N =>
        residualH nc z.2 z.1.1
          (SoftClock.effective lam z.1.2.1) (SoftClock.effective lam z.1.2.2)) :=
      residualH_meas_comp nc measurable_snd measurable_fst.fst
        ((effective_meas lam).comp measurable_fst.snd.fst)
        ((effective_meas lam).comp measurable_fst.snd.snd)
    exact hc.mul hr
  have hX_sm : StronglyMeasurable
      (fun p : ℝ × ℝ × ℝ => ∫ X, g (p, X) ∂(κ p)) :=
    hg_meas.stronglyMeasurable.integral_kernel_prod_right'
  have hL_sm : StronglyMeasurable (fun p : ℝ × ℝ × ℝ => p.1 * ∫ X, g (p, X) ∂w₁ p.1) :=
    (measurable_fst.stronglyMeasurable).mul hX_sm
  let ν : Measure ℝ := volume.restrict s
  haveI : IsFiniteMeasure ν := ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioo_lt_top⟩
  have hint_sm : StronglyMeasurable
      (fun xy : ℝ × ℝ => ∫ L, (L * ∫ X, g ((L, xy), X) ∂w₁ L) ∂ν) :=
    hL_sm.integral_prod_left'
  have heq : Function.uncurry (residualKernelQ lam b₀ w l nc) =
      fun xy : ℝ × ℝ => (1 / 2 : ℝ) * ∫ L, (L * ∫ X, g ((L, xy), X) ∂w₁ L) ∂ν := by
    funext xy
    dsimp [Function.uncurry, residualKernelQ]
    congr 1
    refine setIntegral_congr_fun hs fun L hL => ?_
    change L * ∫ X, g ((L, xy), X) ∂w L = L * ∫ X, g ((L, xy), X) ∂w₁ L
    dsimp [w₁]
    rw [if_pos hL]
  rw [heq]
  exact measurable_const.mul hint_sm.measurable

theorem residualKernelQ_bound {lam b₀ : ℝ} {N : Type*} [MeasurableSpace N]
    (w : Kernel ℝ N) (l : N → ℕ → ℝ) (nc : ResCollarSpec b₀ N l)
    (hm : Measurable l)
    (hb₀ : 0 < b₀) (hvol : ∀ L, b₀ ≤ L → w L univ = ENNReal.ofReal (wpVolume L))
    (hg : ∀ L, b₀ ≤ L → ∀ᵐ X ∂w L, (∀ i, b₀ ≤ l X i) → marked b₀ L (l X))
    (x y : ℝ) :
    (∀ L ∈ Ioo b₀ (SoftClock.lengthCap lam b₀),
      Integrable (fun X => contribution b₀ (l X) *
        residualH nc X L (SoftClock.effective lam x) (SoftClock.effective lam y)) (w L)) ∧
    IntegrableOn (fun L => L * ∫ X, contribution b₀ (l X) *
        residualH nc X L (SoftClock.effective lam x) (SoftClock.effective lam y) ∂w L)
      (Ioo b₀ (SoftClock.lengthCap lam b₀)) volume ∧
    |residualKernelQ lam b₀ w l nc x y| ≤ residualKernelBound lam b₀ := by
  let Lq := SoftClock.lengthCap lam b₀
  have hLq : b₀ ≤ Lq := SoftClock.cap_ge lam b₀
  have hLq_pos : 0 < Lq := hb₀.trans_le hLq
  have hcr : 0 < cRes b₀ := cRes_pos hb₀
  have hp_pos : 0 < packingConstant b₀ := packing_pos hb₀
  let Uq := Lq ^ 2 * wpVolume Lq * cRes b₀ * exp (packingConstant b₀ * (1 + Lq) + Lq / 2)
  have hUq_nn : 0 ≤ Uq := by
    have hwp : 0 ≤ wpVolume Lq := by unfold wpVolume; positivity
    unfold Uq
    positivity
  have hX_bound : ∀ L ∈ Ioo b₀ Lq,
      ∀ᵐ X ∂w L, ‖contribution b₀ (l X) *
          residualH nc X L (SoftClock.effective lam x) (SoftClock.effective lam y)‖ ≤
        exp (packingConstant b₀ * (1 + L)) * (cRes b₀ * L * exp (L / 2)) := by
    intro L hL_mem
    have hL : b₀ ≤ L := hL_mem.1.le
    refine (wp_det_bound hb₀ w l hg hL).and (hg L hL) |>.mono fun X ⟨hdet, hmk⟩ => ?_
    rw [Real.norm_eq_abs, abs_mul]
    by_cases hreg : l X ∈ regulated b₀
    · have hreg' : ∀ i, b₀ ≤ l X i := hreg
      have hres := residualH_bound nc hb₀ hL hreg' (hmk hreg')
        (SoftClock.effective lam x) (SoftClock.effective lam y)
      rw [Real.norm_eq_abs] at hdet
      exact mul_le_mul hdet hres (abs_nonneg _) (exp_pos _).le
    · have hzero : contribution b₀ (l X) = 0 := by
        unfold contribution
        exact indicator_of_notMem hreg surfaceDet
      rw [hzero, abs_zero, zero_mul]
      have hL_pos : 0 < L := hb₀.trans_le hL
      have hcr_nn : 0 ≤ cRes b₀ := hcr.le
      positivity
  have hX_int_all : ∀ L ∈ Ioo b₀ Lq,
      Integrable (fun X => contribution b₀ (l X) *
        residualH nc X L (SoftClock.effective lam x) (SoftClock.effective lam y)) (w L) := by
    intro L hL_mem
    have hL : b₀ ≤ L := hL_mem.1.le
    haveI : IsFiniteMeasure (w L) := ⟨by rw [hvol L hL]; exact ENNReal.ofReal_lt_top⟩
    have hX_meas : Measurable (fun X => contribution b₀ (l X) *
        residualH nc X L (SoftClock.effective lam x) (SoftClock.effective lam y)) := by
      have hc : Measurable (fun X => contribution b₀ (l X)) := (contribution_meas b₀).comp hm
      have hr : Measurable (fun X =>
          residualH nc X L (SoftClock.effective lam x) (SoftClock.effective lam y)) :=
        residualH_meas_comp nc measurable_id measurable_const measurable_const measurable_const
      exact hc.mul hr
    exact (integrable_const _).mono' hX_meas.aestronglyMeasurable (hX_bound L hL_mem)
  have hL_ae : ∀ᵐ L ∂(volume.restrict (Ioo b₀ Lq)),
      ‖L * ∫ X, contribution b₀ (l X) *
          residualH nc X L (SoftClock.effective lam x) (SoftClock.effective lam y) ∂w L‖ ≤
        Uq := by
    refine (ae_restrict_mem measurableSet_Ioo).mono fun L hL_mem => ?_
    have hL : b₀ ≤ L := hL_mem.1.le
    have hL_pos : 0 < L := hb₀.trans_le hL
    have hLLq : L ≤ Lq := hL_mem.2.le
    haveI : IsFiniteMeasure (w L) := ⟨by rw [hvol L hL]; exact ENNReal.ofReal_lt_top⟩
    have hw_real : (w L).real univ = wpVolume L := by
      rw [measureReal_def, hvol L hL, ENNReal.toReal_ofReal (by unfold wpVolume; positivity)]
    have hX_int : |∫ X, contribution b₀ (l X) *
          residualH nc X L (SoftClock.effective lam x) (SoftClock.effective lam y) ∂w L| ≤
        exp (packingConstant b₀ * (1 + L)) * (cRes b₀ * L * exp (L / 2)) * wpVolume L := by
      have hi := norm_integral_le_of_norm_le_const (hX_bound L hL_mem)
      simpa only [Real.norm_eq_abs, hw_real] using hi
    have hwp_le : wpVolume L ≤ wpVolume Lq := by
      unfold wpVolume
      have hsq : L ^ 2 ≤ Lq ^ 2 := pow_le_pow_left₀ hL_pos.le hLLq 2
      linarith
    have hexp_le : exp (packingConstant b₀ * (1 + L)) * exp (L / 2) ≤
        exp (packingConstant b₀ * (1 + Lq) + Lq / 2) := by
      rw [← Real.exp_add, Real.exp_le_exp]
      nlinarith [hp_pos.le]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hL_pos]
    calc L * |∫ X, contribution b₀ (l X) *
            residualH nc X L (SoftClock.effective lam x) (SoftClock.effective lam y) ∂w L|
        ≤ L * (exp (packingConstant b₀ * (1 + L)) * (cRes b₀ * L * exp (L / 2)) * wpVolume L) :=
          mul_le_mul_of_nonneg_left hX_int hL_pos.le
      _ = L ^ 2 * wpVolume L * cRes b₀ * (exp (packingConstant b₀ * (1 + L)) * exp (L / 2)) := by
          ring
      _ ≤ Lq ^ 2 * wpVolume Lq * cRes b₀ * exp (packingConstant b₀ * (1 + Lq) + Lq / 2) := by
          have h1 : L ^ 2 ≤ Lq ^ 2 := pow_le_pow_left₀ hL_pos.le hLLq 2
          have h2 : 0 ≤ wpVolume L := by unfold wpVolume; positivity
          have h3 : L ^ 2 * wpVolume L ≤ Lq ^ 2 * wpVolume Lq :=
            mul_le_mul h1 hwp_le h2 (sq_nonneg Lq)
          have h4 : L ^ 2 * wpVolume L * cRes b₀ ≤ Lq ^ 2 * wpVolume Lq * cRes b₀ :=
            mul_le_mul_of_nonneg_right h3 hcr.le
          have hwp_nn : 0 ≤ wpVolume Lq := by unfold wpVolume; positivity
          have h5 : 0 ≤ exp (packingConstant b₀ * (1 + L)) * exp (L / 2) :=
            mul_nonneg (exp_pos _).le (exp_pos _).le
          have h6 : 0 ≤ Lq ^ 2 * wpVolume Lq * cRes b₀ := by positivity
          exact mul_le_mul h4 hexp_le h5 h6
      _ = Uq := rfl
  have hL_ae_meas : AEStronglyMeasurable (fun L => L * ∫ X, contribution b₀ (l X) *
      residualH nc X L (SoftClock.effective lam x) (SoftClock.effective lam y) ∂w L)
      (volume.restrict (Ioo b₀ Lq)) := by
    let s : Set ℝ := Ioo b₀ Lq
    have hs : MeasurableSet s := measurableSet_Ioo
    let w₁ : Kernel ℝ N :=
      ⟨fun L => if L ∈ s then w L else 0,
       Measure.measurable_of_measurable_coe _ fun t ht => by
         have heq : (fun L => (if L ∈ s then w L else 0) t) = s.indicator (fun L => w L t) := by
           funext L; by_cases hL : L ∈ s <;> simp [hL]
         rw [heq]
         exact (w.measurable_coe ht).indicator hs⟩
    have hwp_nn : 0 ≤ wpVolume Lq := by unfold wpVolume; positivity
    haveI : IsFiniteKernel w₁ := ⟨⟨ENNReal.ofReal (wpVolume Lq), ENNReal.ofReal_lt_top, fun L => by
      dsimp [w₁]
      split_ifs with hL
      · rw [hvol L hL.1.le]
        apply ENNReal.ofReal_le_ofReal
        unfold wpVolume
        have hsq : L ^ 2 ≤ Lq ^ 2 := pow_le_pow_left₀ (hb₀.trans_le hL.1.le).le hL.2.le 2
        linarith
      · simp⟩⟩
    let g_L : ℝ × N → ℝ := fun z => contribution b₀ (l z.2) *
      residualH nc z.2 z.1 (SoftClock.effective lam x) (SoftClock.effective lam y)
    have hg_L_meas : Measurable g_L := by
      have hc : Measurable (fun z : ℝ × N => contribution b₀ (l z.2)) :=
        ((contribution_meas b₀).comp hm).comp measurable_snd
      have hr : Measurable (fun z : ℝ × N =>
          residualH nc z.2 z.1 (SoftClock.effective lam x) (SoftClock.effective lam y)) :=
        residualH_meas_comp nc measurable_snd measurable_fst measurable_const measurable_const
      exact hc.mul hr
    have hX_sm : StronglyMeasurable (fun L => ∫ X, g_L (L, X) ∂w₁ L) :=
      hg_L_meas.stronglyMeasurable.integral_kernel_prod_right'
    have hL_sm : StronglyMeasurable (fun L => L * ∫ X, g_L (L, X) ∂w₁ L) :=
      measurable_id.stronglyMeasurable.mul hX_sm
    have h_ae_eq : (fun L => L * ∫ X, g_L (L, X) ∂w₁ L) =ᵐ[volume.restrict s]
        (fun L => L * ∫ X, contribution b₀ (l X) *
          residualH nc X L (SoftClock.effective lam x) (SoftClock.effective lam y) ∂w L) := by
      refine (ae_restrict_mem hs).mono fun L hL => ?_
      change L * ∫ X, g_L (L, X) ∂w₁ L = L * ∫ X, g_L (L, X) ∂w L
      dsimp [w₁]
      rw [if_pos hL]
    exact hL_sm.aestronglyMeasurable.congr h_ae_eq
  haveI : IsFiniteMeasure (volume.restrict (Ioo b₀ Lq)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioo_lt_top⟩
  have hL_int : IntegrableOn (fun L => L * ∫ X, contribution b₀ (l X) *
        residualH nc X L (SoftClock.effective lam x) (SoftClock.effective lam y) ∂w L)
      (Ioo b₀ Lq) volume :=
    (integrable_const Uq).mono' hL_ae_meas hL_ae
  refine ⟨hX_int_all, hL_int, ?_⟩
  have hint_L : ‖∫ L in Ioo b₀ Lq, L * ∫ X, contribution b₀ (l X) *
        residualH nc X L (SoftClock.effective lam x) (SoftClock.effective lam y) ∂w L‖ ≤
      Uq * (Lq - b₀) := by
    have hni := norm_integral_le_of_norm_le_const hL_ae
    have hvol_real : (volume.restrict (Ioo b₀ Lq)).real univ = Lq - b₀ := by
      rw [measureReal_def, Measure.restrict_apply_univ, ← measureReal_def,
        Real.volume_real_Ioo_of_le hLq]
    simpa only [hvol_real] using hni
  rw [residualKernelQ, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  calc (1 / 2 : ℝ) * |∫ L in Ioo b₀ Lq, L * ∫ X, contribution b₀ (l X) *
          residualH nc X L (SoftClock.effective lam x) (SoftClock.effective lam y) ∂w L|
      ≤ (1 / 2 : ℝ) * (Uq * (Lq - b₀)) :=
        mul_le_mul_of_nonneg_left (by simpa only [Real.norm_eq_abs] using hint_L) (by norm_num)
    _ = residualKernelBound lam b₀ := by
        unfold residualKernelBound
        dsimp only [Uq, Lq]
        ring

theorem residual_native_bound {lam b₀ : ℝ} {N : Type*} [MeasurableSpace N]
    (hl : 0 < lam) (hb₀ : 0 < b₀) (w : Kernel ℝ N) (l : N → ℕ → ℝ)
    (nc : ResCollarSpec b₀ N l) (hm : Measurable l)
    (hvol : ∀ L, b₀ ≤ L → w L univ = ENNReal.ofReal (wpVolume L))
    (hg : ∀ L, b₀ ≤ L → ∀ᵐ X ∂w L, (∀ i, b₀ ≤ l X i) → marked b₀ L (l X))
    (P : ℝ → ℝ → ℝ) (M_P : ℝ)
    (hP_meas : Measurable (Function.uncurry P))
    (hP_b : ∀ x ∈ Icc (-bohrRawRadius lam) (bohrRawRadius lam),
      ∀ y ∈ Icc (-bohrRawRadius lam) (bohrRawRadius lam), |P x y| ≤ M_P) :
    (∀ x ∈ Icc (-bohrRawRadius lam) (bohrRawRadius lam),
      Integrable (fun y => residualKernelQ lam b₀ w l nc x y * P x y) (qLaw hl : Measure ℝ)) ∧
    Integrable (fun x => ∫ y, residualKernelQ lam b₀ w l nc x y * P x y ∂(qLaw hl : Measure ℝ))
      (qLaw hl : Measure ℝ) ∧
    |residualNative lam b₀ hl w l nc P| ≤ M_P * residualNativeBound lam b₀ := by
  haveI : IsProbabilityMeasure (qLaw hl : Measure ℝ) := (qLaw hl).2
  have hu := SoftClock.unit_pos hl
  have hs := SoftClock.scale_pos hl
  have hden_pos : 0 < SoftClock.unit lam * (SoftClock.scale lam) ^ 2 := by positivity
  have hK_nn : 0 ≤ residualKernelBound lam b₀ := residualKernelBound_nonneg lam hb₀
  have hKP_meas : Measurable (fun z : ℝ × ℝ => residualKernelQ lam b₀ w l nc z.1 z.2 * P z.1 z.2) :=
    (residualKernelQ_meas w l nc hm hb₀ hvol).mul hP_meas
  have hinner_int (x : ℝ) (hx : x ∈ Icc (-bohrRawRadius lam) (bohrRawRadius lam)) :
      Integrable (fun y => residualKernelQ lam b₀ w l nc x y * P x y) (qLaw hl : Measure ℝ) := by
    have h_ae : ∀ᵐ y ∂(qLaw hl : Measure ℝ),
        ‖residualKernelQ lam b₀ w l nc x y * P x y‖ ≤
          residualKernelBound lam b₀ * M_P := by
      refine (q_band hl).mono fun y hy => ?_
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (residualKernelQ_bound w l nc hm hb₀ hvol hg x y).2.2
        (hP_b x hx y hy) (abs_nonneg _) hK_nn
    exact (integrable_const _).mono'
      ((hKP_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable) h_ae
  have hinner_le (x : ℝ) (hx : x ∈ Icc (-bohrRawRadius lam) (bohrRawRadius lam)) :
      |∫ y, residualKernelQ lam b₀ w l nc x y * P x y ∂(qLaw hl : Measure ℝ)| ≤
        residualKernelBound lam b₀ * M_P := by
    have h_ae : ∀ᵐ y ∂(qLaw hl : Measure ℝ),
        ‖residualKernelQ lam b₀ w l nc x y * P x y‖ ≤
          residualKernelBound lam b₀ * M_P := by
      refine (q_band hl).mono fun y hy => ?_
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (residualKernelQ_bound w l nc hm hb₀ hvol hg x y).2.2
        (hP_b x hx y hy) (abs_nonneg _) hK_nn
    have hni := norm_integral_le_of_norm_le_const h_ae
    simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using hni
  have houter_sm : StronglyMeasurable
      (fun x => ∫ y, residualKernelQ lam b₀ w l nc x y * P x y ∂(qLaw hl : Measure ℝ)) :=
    hKP_meas.stronglyMeasurable.integral_prod_right'
  have houter_ae : ∀ᵐ x ∂(qLaw hl : Measure ℝ),
      ‖∫ y, residualKernelQ lam b₀ w l nc x y * P x y ∂(qLaw hl : Measure ℝ)‖ ≤
        residualKernelBound lam b₀ * M_P :=
    (q_band hl).mono fun x hx => by simpa only [Real.norm_eq_abs] using hinner_le x hx
  have houter_int : Integrable
      (fun x => ∫ y, residualKernelQ lam b₀ w l nc x y * P x y ∂(qLaw hl : Measure ℝ))
      (qLaw hl : Measure ℝ) :=
    (integrable_const _).mono' houter_sm.aestronglyMeasurable houter_ae
  refine ⟨hinner_int, houter_int, ?_⟩
  have houter_le :
      |∫ x, ∫ y, residualKernelQ lam b₀ w l nc x y * P x y
          ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ)| ≤
        residualKernelBound lam b₀ * M_P := by
    have hno := norm_integral_le_of_norm_le_const houter_ae
    simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using hno
  rw [residualNative, abs_mul, abs_of_pos (inv_pos.mpr hden_pos)]
  calc (SoftClock.unit lam * (SoftClock.scale lam) ^ 2)⁻¹ *
        |∫ x, ∫ y, residualKernelQ lam b₀ w l nc x y * P x y
            ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ)|
      ≤ (SoftClock.unit lam * (SoftClock.scale lam) ^ 2)⁻¹ *
          (residualKernelBound lam b₀ * M_P) :=
        mul_le_mul_of_nonneg_left houter_le (inv_pos.mpr hden_pos).le
    _ = M_P * residualNativeBound lam b₀ := by
        unfold residualNativeBound
        ring

theorem residual_native_feature_bound {lam b₀ : ℝ} {N : Type*} [MeasurableSpace N]
    (hl : 0 < lam) (hb₀ : 0 < b₀) (w : Kernel ℝ N) (l : N → ℕ → ℝ)
    (nc : ResCollarSpec b₀ N l) (hm : Measurable l)
    (hvol : ∀ L, b₀ ≤ L → w L univ = ENNReal.ofReal (wpVolume L))
    (hg : ∀ L, b₀ ≤ L → ∀ᵐ X ∂w L, (∀ i, b₀ ≤ l X i) → marked b₀ L (l X))
    (j : ℕ) (α : SymPair j) :
    |residualNative lam b₀ hl w l nc (symFeature lam α)| ≤ residualNativeBound lam b₀ := by
  have hres := (residual_native_bound hl hb₀ w l nc hm hvol hg
    (symFeature lam α) 1
    ((symFeature_cont lam α).measurable)
    (fun x hx y hy => symFeature_abs_le_one hl α (abs_le.mpr hx) (abs_le.mpr hy))).2.2
  simpa only [one_mul] using hres

#print axioms cMark
#print axioms cRes
#print axioms cMark_pos
#print axioms cRes_pos
#print axioms residualCollar
#print axioms residualH
#print axioms residualKernelQ
#print axioms residualNative
#print axioms residualKernelBound
#print axioms residualNativeBound
#print axioms residualKernelBound_nonneg
#print axioms residualNativeBound_nonneg
#print axioms residualH_bound
#print axioms residualKernelQ_bound
#print axioms residual_native_bound
#print axioms residual_native_feature_bound

end SixBirdsBH.Replica.Gravitational.WallInverse
