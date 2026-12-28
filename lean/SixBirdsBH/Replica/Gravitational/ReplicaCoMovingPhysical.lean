/-
Copyright (c) 2026 Six Birds Black Hole Program. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SixBirdsBH.Replica.Gravitational.ReplicaCoMovingJoint
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Physical Co-Moving Source Realization, Multiplier Threshold, and Signed Response Rows

Realizes the finite-head co-moving positive density-deformation source on the physical
Dirac / JT coordinates and kernels:
1. Canonical bare kernel `k(E, E') = π / (2 C (X(E) + X(E')))` with `X(E) = cosh(2 π √(2 C E))`,
   canonical densities `ρ_C(E)` and `ρ(s)`, and Chebyshev `U_n` with `U_{n-1}(cos θ) sin θ = sin(n θ)`.
2. Explicit physical Ward modes `φ_n(x) = 4 U_{n-1}(x / a_raw) / (n a_raw h_q(x))` and
   directions `q_n = -(χ r φ_n)' / r` (extended by `0`), instantiating `FiniteHeadDensitySource`.
3. Genuine before-input Schur multiplier threshold `ε_D = sup_E |X(τ_D E) - X(E)| ≤ 1/2 < 1`
   from perturbed CDF uniform control and compact-band positivity, plus Laplace kernel identity.
4. Distinct canonical-label vs transported-heat coordinates, tail Bochner integrability and
   earned continuity of cross/tail/response rows, strict positivity of `Z_base(β)`, and direct
   specialization of `finiteHead_ownRatio_tendsto` and `joint_doubleCap_f2_tendsto`.
5. Exact physical signed row `d_n(F)` via `x = a_raw cos(ℓ s)` and joint cutoff compatibility.
-/

noncomputable section

open scoped BigOperators
open MeasureTheory Filter Topology Set

namespace SixBirdsBH.Replica.Gravitational.ReplicaCoMoving

/-! ### Section 1: Canonical Dirac Kernels, Densities, and Chebyshev `U_n` -/

private lemma one_le_cosh_aux (x : ℝ) : 1 ≤ Real.cosh x := by
  rw [Real.cosh_eq]
  have hmul : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
  nlinarith [Real.exp_pos x, sq_nonneg (Real.exp x - 1),
    show Real.exp x * (Real.exp x + Real.exp (-x) - 2) = (Real.exp x - 1) ^ 2 by linear_combination hmul]

private lemma sinh_nonneg_of_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Real.sinh x := by
  rw [Real.sinh_eq]; linarith [Real.exp_le_exp.mpr (show -x ≤ x by linarith)]

private lemma sinh_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < Real.sinh x := by
  rw [Real.sinh_eq]; linarith [Real.exp_lt_exp.mpr (show -x < x by linarith)]

/-- Canonical Dirac spectral argument `X_C(E) = cosh(2 π √(2 C E))`. -/
def diracX (C E : ℝ) : ℝ := Real.cosh (2 * Real.pi * Real.sqrt (2 * C * E))

lemma one_le_diracX (C E : ℝ) : 1 ≤ diracX C E := one_le_cosh_aux _
lemma diracX_pos (C E : ℝ) : 0 < diracX C E := lt_of_lt_of_le zero_lt_one (one_le_diracX C E)
lemma continuous_diracX (C : ℝ) : Continuous (diracX C) := by unfold diracX; fun_prop

/-- Canonical Dirac bare two-point kernel `k_C(E, E') = π / (2 C (X_C(E) + X_C(E')))`. -/
def diracBareKernel (C E E' : ℝ) : ℝ := Real.pi / (2 * C * (diracX C E + diracX C E'))

lemma diracBareKernel_pos {C : ℝ} (hC : 0 < C) (E E' : ℝ) : 0 < diracBareKernel C E E' :=
  div_pos Real.pi_pos (mul_pos (by positivity) (add_pos (diracX_pos C E) (diracX_pos C E')))

lemma diracBareKernel_le {C : ℝ} (hC : 0 < C) (E E' : ℝ) : diracBareKernel C E E' ≤ Real.pi / (4 * C) :=
  div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by nlinarith [one_le_diracX C E, one_le_diracX C E'])

lemma diracBareKernel_symm (C E E' : ℝ) : diracBareKernel C E E' = diracBareKernel C E' E := by unfold diracBareKernel; ring

lemma continuous_diracBareKernel {C : ℝ} (hC : 0 < C) : Continuous (fun p : ℝ × ℝ => diracBareKernel C p.1 p.2) := by
  unfold diracBareKernel
  exact continuous_const.div (continuous_const.mul
    (((continuous_diracX C).comp continuous_fst).add ((continuous_diracX C).comp continuous_snd)))
    fun p => ne_of_gt (mul_pos (by positivity) (add_pos (diracX_pos C p.1) (diracX_pos C p.2)))

/-- Canonical JT density `ρ_C(E) = C sinh(2 π √(2 C E)) / π²` and `s`-coordinate density/energy. -/
def diracRho (C E : ℝ) : ℝ := C * Real.sinh (2 * Real.pi * Real.sqrt (2 * C * E)) / Real.pi ^ 2
def diracRhoS (s : ℝ) : ℝ := s * Real.sinh (2 * Real.pi * s) / Real.pi ^ 2
def diracEnergyS (C s : ℝ) : ℝ := s ^ 2 / (2 * C)

lemma diracRho_nonneg {C E : ℝ} (hC : 0 ≤ C) : 0 ≤ diracRho C E :=
  div_nonneg (mul_nonneg hC (sinh_nonneg_of_nonneg (by positivity))) (by positivity)
lemma diracRho_pos {C E : ℝ} (hC : 0 < C) (hE : 0 < E) : 0 < diracRho C E :=
  div_pos (mul_pos hC (sinh_pos_of_pos (mul_pos (by positivity) (Real.sqrt_pos.mpr (by positivity))))) (by positivity)
lemma diracRhoS_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ diracRhoS s :=
  div_nonneg (mul_nonneg hs (sinh_nonneg_of_nonneg (by positivity))) (by positivity)
lemma diracRhoS_pos {s : ℝ} (hs : 0 < s) : 0 < diracRhoS s :=
  div_pos (mul_pos hs (sinh_pos_of_pos (by positivity))) (by positivity)
lemma diracX_energyS {C s : ℝ} (hC : 0 < C) (hs : 0 ≤ s) :
    diracX C (diracEnergyS C s) = Real.cosh (2 * Real.pi * s) := by
  unfold diracX diracEnergyS; rw [show 2 * C * (s ^ 2 / (2 * C)) = s ^ 2 by field_simp [hC.ne'], Real.sqrt_sq hs]

/-- Chebyshev polynomial of the second kind `U_n(u)`. -/
def chebyshevU : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, u => 2 * u
  | n + 2, u => 2 * u * chebyshevU (n + 1) u - chebyshevU n u

/-- Exact trigonometric identity `U_{n-1}(cos θ) sin θ = sin(n θ)` for `n ≥ 1`. -/
theorem chebyshevU_cos_mul_sin :
    ∀ (n : ℕ) (θ : ℝ), 1 ≤ n → chebyshevU (n - 1) (Real.cos θ) * Real.sin θ = Real.sin ((n : ℝ) * θ)
  | 0, _, h => by omega
  | 1, θ, _ => by simp [chebyshevU]
  | 2, θ, _ => by simp only [chebyshevU, Nat.cast_ofNat]; rw [Real.sin_two_mul]; ring
  | n + 3, θ, _ => by
      have ih1 := chebyshevU_cos_mul_sin (n + 2) θ (by omega)
      have ih0 := chebyshevU_cos_mul_sin (n + 1) θ (by omega)
      change chebyshevU (n + 1) (Real.cos θ) * Real.sin θ = Real.sin (((n + 2 : ℕ) : ℝ) * θ) at ih1
      change chebyshevU n (Real.cos θ) * Real.sin θ = Real.sin (((n + 1 : ℕ) : ℝ) * θ) at ih0
      change (2 * Real.cos θ * chebyshevU (n + 1) (Real.cos θ) - chebyshevU n (Real.cos θ)) * Real.sin θ = _
      rw [sub_mul, mul_assoc, ih1, ih0]
      have htri : Real.sin (((n + 3 : ℕ) : ℝ) * θ) + Real.sin (((n + 1 : ℕ) : ℝ) * θ) =
          2 * Real.sin (((n + 2 : ℕ) : ℝ) * θ) * Real.cos θ := by
        rw [show (((n + 3 : ℕ) : ℝ) * θ) = (((n + 2 : ℕ) : ℝ) * θ) + θ by push_cast; ring,
          show (((n + 1 : ℕ) : ℝ) * θ) = (((n + 2 : ℕ) : ℝ) * θ) - θ by push_cast; ring,
          Real.sin_add, Real.sin_sub]; ring
      linarith

lemma contDiff_chebyshevU (k : ℕ) : ContDiff ℝ 1 (chebyshevU k) := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
      match k with
      | 0 => exact contDiff_const
      | 1 => exact contDiff_const.mul contDiff_id
      | n + 2 => exact ((contDiff_const.mul contDiff_id).mul (ih (n + 1) (by omega))).sub (ih n (by omega))

/-! ### Section 2: Physical Ward Directions `φ_n`, `q_n` & `FiniteHeadDensitySource` Realization -/

/-- Exact physical Ward mode function `φ_n` and compactly supported density direction `q_n`. -/
def physicalPhi (a_raw : ℝ) (h_q : ℝ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  if x ∈ Ioo (-a_raw) a_raw then 4 * chebyshevU (n - 1) (x / a_raw) / ((n : ℝ) * a_raw * h_q x) else 0

def physicalQn (a_raw : ℝ) (r h_q χ : ℝ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  if x ∈ Ioo (-a_raw) a_raw then -(deriv (wardFlux χ r (physicalPhi a_raw h_q n)) x) / r x else 0

/-- Physical `q`-leading spectral source data on `[-a_raw, a_raw]` with compact interior
support `[a_lo, a_hi] ⊂ (-a_raw, a_raw)` where `r(x) ≥ r_min > 0` and `h_q(x) > 0`. -/
structure PhysicalCoMovingDensityData where
  (C a_raw a_lo a_hi m L_cut r_min lip_Xe : ℝ)
  I : Finset ℕ
  W : ℕ → ℝ
  (r h_q χ E_q e_canon : ℝ → ℝ)
  (hC : 0 < C) (ha_raw : 0 < a_raw) (ha_lo : -a_raw < a_lo) (ha_lo_hi : a_lo < a_hi) (ha_hi : a_hi < a_raw)
  (hm : 0 < m) (hL_cut : 0 < L_cut) (hI_pos : ∀ n ∈ I, 1 ≤ n) (hW_nonneg : ∀ n ∈ I, 0 ≤ W n)
  (hr_cont : ContinuousOn r (Icc (-a_raw) a_raw))
  (hr_nonneg : ∀ x ∈ Icc (-a_raw) a_raw, 0 ≤ r x)
  (hr_int_one : ∫ x in (-a_raw)..a_raw, r x = 1)
  (hr_min_pos : 0 < r_min)
  (hr_lb_band : ∀ x ∈ Icc a_lo a_hi, r_min ≤ r x)
  (hr_pos_open : ∀ x ∈ Ioo (-a_raw) a_raw, 0 < r x)
  (hr_C1 : ContDiffOn ℝ 1 r (Ioo (-a_raw) a_raw))
  (hhq_pos_open : ∀ x ∈ Ioo (-a_raw) a_raw, 0 < h_q x)
  (hhq_C1 : ContDiffOn ℝ 1 h_q (Ioo (-a_raw) a_raw))
  (hχ_C1 : ContDiff ℝ 1 χ)
  (hχ_supp : ∀ x, x ∉ Ioo a_lo a_hi → χ x = 0)
  (hlip_Xe_nonneg : 0 ≤ lip_Xe)
  (hlip_Xe : ∀ x ∈ Icc a_lo a_hi, ∀ y ∈ Icc a_lo a_hi,
    |diracX C (e_canon x) - diracX C (e_canon y)| ≤ lip_Xe * |x - y|)

namespace PhysicalCoMovingDensityData

lemma wardFlux_eq_zero_off_band (P : PhysicalCoMovingDensityData) (n : ℕ) {x : ℝ} (hx : x ∉ Ioo P.a_lo P.a_hi) :
    wardFlux P.χ P.r (physicalPhi P.a_raw P.h_q n) x = 0 := by simp [wardFlux, P.hχ_supp x hx]

lemma wardFlux_C1_open (P : PhysicalCoMovingDensityData) {n : ℕ} (hn : 1 ≤ n) :
    ContDiffOn ℝ 1 (wardFlux P.χ P.r (physicalPhi P.a_raw P.h_q n)) (Ioo (-P.a_raw) P.a_raw) := by
  have heq : EqOn (wardFlux P.χ P.r (physicalPhi P.a_raw P.h_q n))
      (fun x => P.χ x * P.r x * (4 * chebyshevU (n - 1) (x / P.a_raw) / ((n : ℝ) * P.a_raw * P.h_q x)))
      (Ioo (-P.a_raw) P.a_raw) := fun x hx => by simp [wardFlux, physicalPhi, hx]
  exact ((P.hχ_C1.contDiffOn.mul P.hr_C1).mul
    ((contDiffOn_const.mul (((contDiff_chebyshevU (n - 1)).comp (contDiff_id.div_const P.a_raw)).contDiffOn)).div
      (contDiffOn_const.mul P.hhq_C1) fun x hx =>
        mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) P.ha_raw.ne') (P.hhq_pos_open x hx).ne')).congr heq

lemma hasDerivAt_wardFlux_zero_off_band (P : PhysicalCoMovingDensityData) (n : ℕ) {x : ℝ} (hx : x ∉ Icc P.a_lo P.a_hi) :
    HasDerivAt (wardFlux P.χ P.r (physicalPhi P.a_raw P.h_q n)) 0 x :=
  (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq <| by
    filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hx] with y hy
    exact P.wardFlux_eq_zero_off_band n fun h => hy ⟨h.1.le, h.2.le⟩

lemma physicalQn_eq_zero_off_band (P : PhysicalCoMovingDensityData) (n : ℕ) {x : ℝ} (hx : x ∉ Icc P.a_lo P.a_hi) :
    physicalQn P.a_raw P.r P.h_q P.χ n x = 0 := by
  unfold physicalQn; split_ifs with h
  · rw [(P.hasDerivAt_wardFlux_zero_off_band n hx).deriv]; simp
  · rfl

lemma physicalQn_continuousOn (P : PhysicalCoMovingDensityData) {n : ℕ} (hn : 1 ≤ n) :
    ContinuousOn (physicalQn P.a_raw P.r P.h_q P.χ n) (Icc (-P.a_raw) P.a_raw) := by
  have hopen : ContinuousOn (physicalQn P.a_raw P.r P.h_q P.χ n) (Ioo (-P.a_raw) P.a_raw) :=
    ContinuousOn.congr (((P.wardFlux_C1_open hn).continuousOn_deriv_of_isOpen isOpen_Ioo (by norm_num)).neg.div
      P.hr_C1.continuousOn fun x hx => (P.hr_pos_open x hx).ne') fun x hx => by simp [physicalQn, hx]
  intro x _; by_cases hmem : x ∈ Ioo (-P.a_raw) P.a_raw
  · exact (hopen.continuousAt (isOpen_Ioo.mem_nhds hmem)).continuousWithinAt
  · have hx_off : x ∉ Icc P.a_lo P.a_hi := fun h => hmem ⟨lt_of_lt_of_le P.ha_lo h.1, lt_of_le_of_lt h.2 P.ha_hi⟩
    exact (continuousAt_const.congr (by filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hx_off] with y hy; exact (P.physicalQn_eq_zero_off_band n hy).symm)).continuousWithinAt

lemma hasDerivAt_wardFlux_closed (P : PhysicalCoMovingDensityData) {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (_hx : x ∈ Icc (-P.a_raw) P.a_raw) :
    HasDerivAt (wardFlux P.χ P.r (physicalPhi P.a_raw P.h_q n)) (-(physicalQn P.a_raw P.r P.h_q P.χ n x * P.r x)) x := by
  by_cases hmem : x ∈ Ioo (-P.a_raw) P.a_raw
  · have hdiff := ((P.wardFlux_C1_open hn).differentiableOn (by norm_num)).differentiableAt (isOpen_Ioo.mem_nhds hmem)
    rw [show -(physicalQn P.a_raw P.r P.h_q P.χ n x * P.r x) = deriv (wardFlux P.χ P.r (physicalPhi P.a_raw P.h_q n)) x by
      simp only [physicalQn, if_pos hmem]; rw [div_mul_cancel₀ _ (P.hr_pos_open x hmem).ne', neg_neg]]
    exact hdiff.hasDerivAt
  · have hx_off : x ∉ Icc P.a_lo P.a_hi := fun h => hmem ⟨lt_of_lt_of_le P.ha_lo h.1, lt_of_le_of_lt h.2 P.ha_hi⟩
    rw [P.physicalQn_eq_zero_off_band n hx_off, zero_mul, neg_zero]; exact P.hasDerivAt_wardFlux_zero_off_band n hx_off

/-- Exact sup-norm bounds on `|q_n|` and `|wardFlux χ r φ_n|` over `[-a_raw, a_raw]`. -/
def physicalQBound (P : PhysicalCoMovingDensityData) (n : ℕ) : ℝ :=
  sSup (Set.image (fun x => |physicalQn P.a_raw P.r P.h_q P.χ n x|) (Icc (-P.a_raw) P.a_raw))

def physicalFluxBound (P : PhysicalCoMovingDensityData) (n : ℕ) : ℝ :=
  sSup (Set.image (fun x => |wardFlux P.χ P.r (physicalPhi P.a_raw P.h_q n) x|) (Icc (-P.a_raw) P.a_raw))

lemma wardFlux_continuousOn (P : PhysicalCoMovingDensityData) {n : ℕ} (hn : 1 ≤ n) :
    ContinuousOn (wardFlux P.χ P.r (physicalPhi P.a_raw P.h_q n)) (Icc (-P.a_raw) P.a_raw) :=
  fun _ hx => (P.hasDerivAt_wardFlux_closed hn hx).continuousAt.continuousWithinAt

lemma physicalQBound_spec (P : PhysicalCoMovingDensityData) {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ P.physicalQBound n ∧
      ∀ x ∈ Icc (-P.a_raw) P.a_raw, |physicalQn P.a_raw P.r P.h_q P.χ n x| ≤ P.physicalQBound n :=
  have hle : ∀ x ∈ Icc (-P.a_raw) P.a_raw, |physicalQn P.a_raw P.r P.h_q P.χ n x| ≤ P.physicalQBound n :=
    fun x hx => le_csSup (isCompact_Icc.image_of_continuousOn (P.physicalQn_continuousOn hn).abs).bddAbove ⟨x, hx, rfl⟩
  ⟨le_trans (abs_nonneg _) (hle 0 ⟨by linarith [P.ha_raw], by linarith [P.ha_raw]⟩), hle⟩

lemma physicalFluxBound_spec (P : PhysicalCoMovingDensityData) {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ P.physicalFluxBound n ∧
      ∀ x ∈ Icc (-P.a_raw) P.a_raw,
        |wardFlux P.χ P.r (physicalPhi P.a_raw P.h_q n) x| ≤ P.physicalFluxBound n :=
  have hle : ∀ x ∈ Icc (-P.a_raw) P.a_raw, |wardFlux P.χ P.r (physicalPhi P.a_raw P.h_q n) x| ≤ P.physicalFluxBound n :=
    fun x hx => le_csSup (isCompact_Icc.image_of_continuousOn (P.wardFlux_continuousOn hn).abs).bddAbove ⟨x, hx, rfl⟩
  ⟨le_trans (abs_nonneg _) (hle 0 ⟨by linarith [P.ha_raw], by linarith [P.ha_raw]⟩), hle⟩

def fluxAmplitudeSum (P : PhysicalCoMovingDensityData) : ℝ :=
  ∑ n ∈ P.I, modeAmplitude P.W n * P.physicalFluxBound n

lemma fluxAmplitudeSum_nonneg (P : PhysicalCoMovingDensityData) : 0 ≤ P.fluxAmplitudeSum :=
  Finset.sum_nonneg fun n hn =>
    mul_nonneg (modeAmplitude_nonneg P.W n) (P.physicalFluxBound_spec (P.hI_pos n hn)).1

/-- Genuine before-input Schur multiplier threshold `D_doi` ensuring `ε_D ≤ 1/2 < 1`. -/
def multiplierThreshold (P : PhysicalCoMovingDensityData) : ℕ :=
  max 1 (Nat.ceil ((4 * P.lip_Xe * P.fluxAmplitudeSum / P.r_min) ^ 2))

/-- Direct instantiation of `FiniteHeadDensitySource` from `PhysicalCoMovingDensityData`. -/
def toFiniteHeadDensitySource (P : PhysicalCoMovingDensityData) : FiniteHeadDensitySource where
  a_raw := P.a_raw; m := P.m; L_cut := P.L_cut; I := P.I; W := P.W; r := P.r; χ := P.χ
  φ := physicalPhi P.a_raw P.h_q; q := physicalQn P.a_raw P.r P.h_q P.χ
  Q_bd := P.physicalQBound; E_q := P.E_q; ρ_tail := diracRho P.C; D_doi := P.multiplierThreshold
  ha_raw := P.ha_raw; hm := P.hm; hL_cut := P.hL_cut; hI_pos := P.hI_pos; hW_nonneg := P.hW_nonneg
  hr_cont := P.hr_cont; hr_nonneg := P.hr_nonneg; hr_int_one := P.hr_int_one
  hχ_bdry := ⟨P.hχ_supp (-P.a_raw) (fun h => by linarith [h.1, P.ha_lo]),
              P.hχ_supp P.a_raw (fun h => by linarith [h.2, P.ha_hi])⟩
  hflux_deriv := fun n hn _ hx => P.hasDerivAt_wardFlux_closed (P.hI_pos n hn) hx
  hflux_cont := fun n hn => P.wardFlux_continuousOn (P.hI_pos n hn)
  hqr_cont := fun n hn => (P.physicalQn_continuousOn (P.hI_pos n hn)).mul P.hr_cont
  hQ_bd_nonneg := fun n hn => (P.physicalQBound_spec (P.hI_pos n hn)).1
  hq_bound := fun n hn => (P.physicalQBound_spec (P.hI_pos n hn)).2
  hρ_tail_nonneg := fun _ _ => diracRho_nonneg P.hC.le

/-! ### Section 3: Perturbed CDF, Compact-Band Transport & Before-Input Multiplier Bound `ε_D < 1` -/

def baseCDF (P : PhysicalCoMovingDensityData) (x : ℝ) : ℝ := ∫ y in (-P.a_raw)..x, P.r y

def perturbedCDF (P : PhysicalCoMovingDensityData) (D : ℕ) (ω : ModeDraw P.I D) (x : ℝ) : ℝ :=
  ∫ y in (-P.a_raw)..x, P.toFiniteHeadDensitySource.perturbedDensity D ω y

/-- Exact closed-form perturbed CDF identity via FTC on `wardFlux`. -/
theorem perturbedCDF_eq (P : PhysicalCoMovingDensityData) (D : ℕ) (ω : ModeDraw P.I D)
    {x : ℝ} (hx : x ∈ Icc (-P.a_raw) P.a_raw) :
    P.perturbedCDF D ω x = P.baseCDF x -
      if D < P.toFiniteHeadDensitySource.activeThreshold then 0
      else (D : ℝ)⁻¹ * ∑ n : P.I, modeAmplitude P.W n.1 * midpointNormalVar D (ω n) *
        wardFlux P.χ P.r (physicalPhi P.a_raw P.h_q n.1) x := by
  let S := P.toFiniteHeadDensitySource
  have hsub : Icc (-P.a_raw) x ⊆ Icc (-P.a_raw) P.a_raw := fun y hy => ⟨hy.1, hy.2.trans hx.2⟩
  unfold perturbedCDF baseCDF
  by_cases hD : D < P.toFiniteHeadDensitySource.activeThreshold
  · rw [if_pos hD, sub_zero]
    exact intervalIntegral.integral_congr fun y _ => S.perturbedDensity_small_D hD ω y
  · rw [if_neg hD]
    have hpt : ∀ y, P.toFiniteHeadDensitySource.perturbedDensity D ω y = P.r y +
        (D : ℝ)⁻¹ * ∑ n : P.I, modeAmplitude P.W n.1 * midpointNormalVar D (ω n) * (S.q n.1 y * P.r y) := fun y => by
      unfold FiniteHeadDensitySource.perturbedDensity FiniteHeadDensitySource.densityPerturbation
      rw [if_neg hD]; change P.r y * (1 + (D : ℝ)⁻¹ * ∑ n : P.I, modeAmplitude P.W n.1 * midpointNormalVar D (ω n) * S.q n.1 y) = _
      rw [mul_add, mul_one]; congr 1; rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun n _ => by ring
    simp_rw [hpt]
    have hr_int : IntervalIntegrable P.r volume (-P.a_raw) x := (P.hr_cont.mono hsub).intervalIntegrable_of_Icc hx.1
    have hq_int : ∀ n : P.I, IntervalIntegrable (fun y =>
        modeAmplitude P.W n.1 * midpointNormalVar D (ω n) * (S.q n.1 y * P.r y)) volume (-P.a_raw) x :=
      fun n => (((S.hqr_cont n.1 n.2).mono hsub).intervalIntegrable_of_Icc hx.1).const_mul _
    have hsum_int : IntervalIntegrable (fun y => (D : ℝ)⁻¹ * ∑ n : P.I,
        modeAmplitude P.W n.1 * midpointNormalVar D (ω n) * (S.q n.1 y * P.r y)) volume (-P.a_raw) x := by
      have h1 := IntervalIntegrable.sum (Finset.univ : Finset P.I) fun n _ => hq_int n
      rw [show (∑ n ∈ (Finset.univ : Finset P.I), fun y => modeAmplitude P.W n.1 * midpointNormalVar D (ω n) * (S.q n.1 y * P.r y)) =
          fun y => ∑ n : P.I, modeAmplitude P.W n.1 * midpointNormalVar D (ω n) * (S.q n.1 y * P.r y) by ext y; simp [Finset.sum_apply]] at h1
      exact h1.const_mul _
    rw [intervalIntegral.integral_add hr_int hsum_int, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_finset_sum fun n _ => hq_int n]
    have hterm : ∀ n : P.I,
        ∫ y in (-P.a_raw)..x, modeAmplitude P.W n.1 * midpointNormalVar D (ω n) * (S.q n.1 y * P.r y) =
          -(modeAmplitude P.W n.1 * midpointNormalVar D (ω n) * wardFlux P.χ P.r (physicalPhi P.a_raw P.h_q n.1) x) := fun n => by
      rw [intervalIntegral.integral_const_mul]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := wardFlux P.χ P.r (physicalPhi P.a_raw P.h_q n.1)) (f' := fun y => -(S.q n.1 y * P.r y))
        (fun y hy => by rw [Set.uIcc_of_le hx.1] at hy; exact S.hflux_deriv n.1 n.2 y (hsub hy))
        (((S.hqr_cont n.1 n.2).neg.mono hsub).intervalIntegrable_of_Icc hx.1)
      rw [P.wardFlux_eq_zero_off_band n.1 (x := -P.a_raw) (fun h => by linarith [h.1, P.ha_lo]), sub_zero, intervalIntegral.integral_neg] at hftc
      linear_combination -(modeAmplitude P.W n.1 * midpointNormalVar D (ω n)) * hftc
    simp_rw [hterm, Finset.sum_neg_distrib]; ring

/-- Uniform CDF sup-norm defect bound `|G_{D,ω}(x) - G(x)| ≤ F_head * D^{-7/8}` on `[-a_raw, a_raw]`. -/
theorem abs_perturbedCDF_sub_baseCDF_le (P : PhysicalCoMovingDensityData)
    {D : ℕ} (hD : P.toFiniteHeadDensitySource.activeThreshold ≤ D)
    (ω : ModeDraw P.I D) {x : ℝ} (hx : x ∈ Icc (-P.a_raw) P.a_raw) :
    |P.perturbedCDF D ω x - P.baseCDF x| ≤ P.fluxAmplitudeSum * (D : ℝ) ^ (-(7 : ℝ) / 8) := by
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (le_trans P.toFiniteHeadDensitySource.one_le_activeThreshold hD)
  rw [P.perturbedCDF_eq D ω hx, if_neg (not_lt.mpr hD), sub_sub_cancel_left, abs_neg, abs_mul,
    abs_of_nonneg (inv_nonneg.mpr hD_pos.le)]
  have hterm : ∀ n : P.I, |modeAmplitude P.W n.1 * midpointNormalVar D (ω n) *
      wardFlux P.χ P.r (physicalPhi P.a_raw P.h_q n.1) x| ≤
      clipThreshold D * (modeAmplitude P.W n.1 * P.physicalFluxBound n.1) := fun n => by
    have hnn1 := modeAmplitude_nonneg P.W n.1
    rw [abs_mul, abs_mul, abs_of_nonneg hnn1]
    calc modeAmplitude P.W n.1 * |midpointNormalVar D (ω n)| * |wardFlux P.χ P.r (physicalPhi P.a_raw P.h_q n.1) x|
        ≤ modeAmplitude P.W n.1 * clipThreshold D * P.physicalFluxBound n.1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left (midpointNormalVar_abs_le D (ω n)) hnn1)
            ((P.physicalFluxBound_spec (P.hI_pos n.1 n.2)).2 x hx) (abs_nonneg _) (mul_nonneg hnn1 (clipThreshold_nonneg D))
      _ = clipThreshold D * (modeAmplitude P.W n.1 * P.physicalFluxBound n.1) := by ring
  have hsum_le : |∑ n : P.I, modeAmplitude P.W n.1 * midpointNormalVar D (ω n) *
        wardFlux P.χ P.r (physicalPhi P.a_raw P.h_q n.1) x| ≤ clipThreshold D * P.fluxAmplitudeSum := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (le_trans (Finset.sum_le_sum fun n _ => hterm n) ?_)
    rw [← Finset.mul_sum, Finset.sum_coe_sort P.I (fun n => modeAmplitude P.W n * P.physicalFluxBound n)]; rfl
  calc (D : ℝ)⁻¹ * |∑ n : P.I, modeAmplitude P.W n.1 * midpointNormalVar D (ω n) *
          wardFlux P.χ P.r (physicalPhi P.a_raw P.h_q n.1) x|
      ≤ (D : ℝ)⁻¹ * (clipThreshold D * P.fluxAmplitudeSum) := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hD_pos.le)
    _ = P.fluxAmplitudeSum * ((D : ℝ)⁻¹ * (D : ℝ) ^ ((1 : ℝ) / 8)) := by unfold clipThreshold; ring
    _ = P.fluxAmplitudeSum * (D : ℝ) ^ (-(7 : ℝ) / 8) := by congr 1; rw [← Real.rpow_neg_one (D : ℝ), ← Real.rpow_add hD_pos]; norm_num

/-- Compact-band transport bound `|y - x| ≤ (2 F_head / r_min) D^{-7/8}` from `G_{D,ω}(y) = G(x)`. -/
theorem abs_transport_sub_id_le (P : PhysicalCoMovingDensityData)
    {D : ℕ} (hD : P.toFiniteHeadDensitySource.activeThreshold ≤ D)
    (ω : ModeDraw P.I D) {x y : ℝ} (hx : x ∈ Icc P.a_lo P.a_hi) (hy : y ∈ Icc P.a_lo P.a_hi)
    (hG : P.perturbedCDF D ω y = P.baseCDF x) :
    |y - x| ≤ (2 * P.fluxAmplitudeSum / P.r_min) * (D : ℝ) ^ (-(7 : ℝ) / 8) := by
  let S := P.toFiniteHeadDensitySource
  have hsub_band : Icc P.a_lo P.a_hi ⊆ Icc (-P.a_raw) P.a_raw :=
    fun z hz => ⟨le_trans P.ha_lo.le hz.1, le_trans hz.2 P.ha_hi.le⟩
  have hr_lb : ∀ z ∈ Icc P.a_lo P.a_hi, P.r_min / 2 ≤ S.perturbedDensity D ω z := fun z hz => by
    have hb := (S.perturbedDensity_bounds D ω (hsub_band hz)).1
    change 1 / 2 * P.r z ≤ S.perturbedDensity D ω z at hb; linarith [P.hr_lb_band z hz]
  have hcont : ContinuousOn (S.perturbedDensity D ω) (Icc (-P.a_raw) P.a_raw) := by
    unfold FiniteHeadDensitySource.perturbedDensity FiniteHeadDensitySource.densityPerturbation
    by_cases hlt : D < S.activeThreshold
    · simp only [if_pos hlt, add_zero, mul_one]; exact P.hr_cont
    · simp only [if_neg hlt]
      exact P.hr_cont.mul (continuousOn_const.add (continuousOn_const.mul
        (continuousOn_finset_sum _ fun n _ => continuousOn_const.mul (P.physicalQn_continuousOn (P.hI_pos n.1 n.2)))))
  have hint_sub : ∀ a b, a ∈ Icc P.a_lo P.a_hi → b ∈ Icc P.a_lo P.a_hi → a ≤ b →
      (P.r_min / 2) * (b - a) ≤ P.perturbedCDF D ω b - P.perturbedCDF D ω a := fun a b ha hb hab => by
    have ha_int : IntervalIntegrable (S.perturbedDensity D ω) volume (-P.a_raw) a :=
      (hcont.mono fun z hz => ⟨hz.1, hz.2.trans (hsub_band ha).2⟩).intervalIntegrable_of_Icc (hsub_band ha).1
    have hab_int : IntervalIntegrable (S.perturbedDensity D ω) volume a b :=
      (hcont.mono fun z hz => ⟨(hsub_band ha).1.trans hz.1, hz.2.trans (hsub_band hb).2⟩).intervalIntegrable_of_Icc hab
    rw [show P.perturbedCDF D ω b - P.perturbedCDF D ω a = ∫ z in a..b, S.perturbedDensity D ω z by
      unfold perturbedCDF; linarith [intervalIntegral.integral_add_adjacent_intervals ha_int hab_int]]
    have hmono := intervalIntegral.integral_mono_on hab intervalIntegrable_const hab_int
      fun z hz => hr_lb z ⟨ha.1.trans hz.1, hz.2.trans hb.2⟩
    rwa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at hmono
  have hdiff_lb : (P.r_min / 2) * |y - x| ≤ |P.perturbedCDF D ω y - P.perturbedCDF D ω x| := by
    rcases le_total x y with hxy | hyx
    · rw [abs_of_nonneg (sub_nonneg.mpr hxy)]; exact le_trans (hint_sub x y hx hy hxy) (le_abs_self _)
    · rw [abs_sub_comm y x, abs_of_nonneg (sub_nonneg.mpr hyx), abs_sub_comm]
      exact le_trans (hint_sub y x hy hx hyx) (le_abs_self _)
  have hcdf_ub : |P.perturbedCDF D ω y - P.perturbedCDF D ω x| ≤ P.fluxAmplitudeSum * (D : ℝ) ^ (-(7 : ℝ) / 8) := by
    rw [hG, abs_sub_comm]; exact P.abs_perturbedCDF_sub_baseCDF_le hD ω (hsub_band hx)
  calc |y - x| ≤ P.fluxAmplitudeSum * (D : ℝ) ^ (-(7 : ℝ) / 8) / (P.r_min / 2) :=
        (le_div_iff₀' (half_pos P.hr_min_pos)).mpr (le_trans hdiff_lb hcdf_ub)
    _ = (2 * P.fluxAmplitudeSum / P.r_min) * (D : ℝ) ^ (-(7 : ℝ) / 8) := by ring

/-- **Earned Before-Input Multiplier Threshold (`ε_D ≤ 1/2 < 1`):**
Every `D ≥ activeThreshold` (including `multiplierThreshold`) yields `|X(τ_D E) - X(E)| ≤ 1/2`. -/
theorem multiplier_defect_le_half (P : PhysicalCoMovingDensityData)
    {D : ℕ} (hD : P.toFiniteHeadDensitySource.activeThreshold ≤ D)
    (ω : ModeDraw P.I D) (τ : ℝ → ℝ)
    (hτ : ∀ E, τ E = E ∨ ∃ x ∈ Icc P.a_lo P.a_hi, ∃ y ∈ Icc P.a_lo P.a_hi,
      E = P.e_canon x ∧ τ E = P.e_canon y ∧ P.perturbedCDF D ω y = P.baseCDF x) (E : ℝ) :
    |diracX P.C (τ E) - diracX P.C E| ≤ 1 / 2 := by
  rcases hτ E with hid | ⟨x, hx, y, hy, hEx, hτy, hG⟩
  · rw [hid, sub_self, abs_zero]; norm_num
  · rw [hτy, hEx]
    have hD_mult : P.multiplierThreshold ≤ D := le_trans (le_max_right _ _) hD
    have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast (le_trans (le_max_left 1 _) hD_mult)
    have hD_pos : (0 : ℝ) < (D : ℝ) := by linarith
    have hlin_le : 4 * P.lip_Xe * P.fluxAmplitudeSum / P.r_min ≤ Real.sqrt (D : ℝ) :=
      Real.le_sqrt_of_sq_le (le_trans (Nat.le_ceil _) (by exact_mod_cast (le_trans (le_max_right 1 _) hD_mult)))
    have hpow : (D : ℝ) ^ (-(7 : ℝ) / 8) ≤ (Real.sqrt (D : ℝ))⁻¹ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hD_pos.le]
      exact Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num)
    have hq : (4 * P.lip_Xe * P.fluxAmplitudeSum / P.r_min) / Real.sqrt (D : ℝ) ≤ 1 :=
      (div_le_one (Real.sqrt_pos.mpr hD_pos)).mpr hlin_le
    calc |diracX P.C (P.e_canon y) - diracX P.C (P.e_canon x)|
        ≤ P.lip_Xe * |y - x| := P.hlip_Xe y hy x hx
      _ ≤ P.lip_Xe * ((2 * P.fluxAmplitudeSum / P.r_min) * (D : ℝ) ^ (-(7 : ℝ) / 8)) :=
          mul_le_mul_of_nonneg_left (P.abs_transport_sub_id_le hD ω hx hy hG) P.hlip_Xe_nonneg
      _ = (2 * P.lip_Xe * P.fluxAmplitudeSum / P.r_min) * (D : ℝ) ^ (-(7 : ℝ) / 8) := by ring
      _ ≤ (2 * P.lip_Xe * P.fluxAmplitudeSum / P.r_min) * (Real.sqrt (D : ℝ))⁻¹ :=
          mul_le_mul_of_nonneg_left hpow (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) P.hlip_Xe_nonneg)
            P.fluxAmplitudeSum_nonneg) P.hr_min_pos.le)
      _ = ((4 * P.lip_Xe * P.fluxAmplitudeSum / P.r_min) / Real.sqrt (D : ℝ)) / 2 := by ring
      _ ≤ 1 / 2 := by linarith

end PhysicalCoMovingDensityData

/-- Exact Laplace representation `∫_0^∞ exp(-a p) dp = a⁻¹` and Dirac bare kernel representation. -/
theorem laplace_inv_add_exact {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun p : ℝ => Real.exp (-a * p)) (Ioi 0) volume ∧ ∫ p in Ioi (0 : ℝ), Real.exp (-a * p) = a⁻¹ := by
  have hderiv : ∀ p ∈ Ici (0 : ℝ), HasDerivAt (fun t : ℝ => -(Real.exp (-a * t) / a)) (Real.exp (-a * p)) p := fun p _ => by
    convert (((by simpa using (hasDerivAt_id p).const_mul (-a) : HasDerivAt (fun t : ℝ => -a * t) (-a) p).exp).div_const a).neg using 1
    field_simp [ha.ne']
  have hnn : ∀ p ∈ Ioi (0 : ℝ), 0 ≤ Real.exp (-a * p) := fun _ _ => (Real.exp_pos _).le
  have hlim : Tendsto (fun t : ℝ => -(Real.exp (-a * t) / a)) atTop (𝓝 0) := by
    simpa using ((Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr ha))).div_const a).neg
  exact ⟨integrableOn_Ioi_deriv_of_nonneg' hderiv hnn hlim, by rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnn hlim]; simp⟩

theorem laplace_diracBareKernel_repr {C E E' : ℝ} (hC : 0 < C) :
    (Real.pi / (2 * C)) * ∫ p in Ioi (0 : ℝ), Real.exp (-p * diracX C E) * Real.exp (-p * diracX C E') = diracBareKernel C E E' := by
  have hpos : 0 < diracX C E + diracX C E' := add_pos (diracX_pos C E) (diracX_pos C E')
  rw [show (fun p : ℝ => Real.exp (-p * diracX C E) * Real.exp (-p * diracX C E')) =
      fun p => Real.exp (-(diracX C E + diracX C E') * p) by ext p; rw [← Real.exp_add]; congr 1; ring,
    (laplace_inv_add_exact hpos).2]
  unfold diracBareKernel; field_simp [hC.ne', hpos.ne']

/-! ### Section 4: Tail Bochner Integrability, Earned Continuity & Direct Finite-Source Wiring -/

/-- Exact integrability of the canonical high-energy tail `ρ_C(E) e^{-t E}` on `Ioi L` for `t > 0`. -/
theorem integrableOn_diracRho_exp_tail {C t L : ℝ} (hC : 0 < C) (ht : 0 < t) (hL : 0 < L) :
    IntegrableOn (fun E : ℝ => diracRho C E * Real.exp (-t * E)) (Ioi L) volume := by
  have hbound : ∀ E ∈ Ioi L,
      ‖diracRho C E * Real.exp (-t * E)‖ ≤
        (C / Real.pi ^ 2) * Real.exp (4 * Real.pi ^ 2 * C / t) * Real.exp (-(t / 2) * E) := fun E hE => by
    have hE_pos : 0 < E := lt_trans hL hE
    rw [Real.norm_of_nonneg (mul_nonneg (diracRho_nonneg hC.le) (Real.exp_pos _).le)]
    unfold diracRho
    have hsinh : Real.sinh (2 * Real.pi * Real.sqrt (2 * C * E)) ≤ Real.exp (2 * Real.pi * Real.sqrt (2 * C * E)) := by
      rw [Real.sinh_eq]; linarith [Real.exp_pos (-(2 * Real.pi * Real.sqrt (2 * C * E))),
        Real.exp_pos (2 * Real.pi * Real.sqrt (2 * C * E))]
    have hsq : 2 * Real.pi * Real.sqrt (2 * C * E) ≤ (t / 2) * E + 4 * Real.pi ^ 2 * C / t := by
      have h1 : Real.sqrt (t / 2 * E) ^ 2 = t / 2 * E := Real.sq_sqrt (by positivity)
      have h2 : (2 * Real.pi * Real.sqrt (C / t)) ^ 2 = 4 * Real.pi ^ 2 * C / t := by rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
      have h3 : Real.sqrt (t / 2 * E) * Real.sqrt (C / t) = Real.sqrt (2 * C * E) / 2 := by
        rw [← Real.sqrt_mul (by positivity), show t / 2 * E * (C / t) = (2 * C * E) / 4 by field_simp [ht.ne']; ring,
          Real.sqrt_div (by positivity), show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      have hcross : 2 * (Real.sqrt (t / 2 * E) * (2 * Real.pi * Real.sqrt (C / t))) = 2 * Real.pi * Real.sqrt (2 * C * E) := by
        linear_combination 4 * Real.pi * h3
      linarith [sq_nonneg (Real.sqrt (t / 2 * E) - 2 * Real.pi * Real.sqrt (C / t)), h1, h2, hcross,
        show (Real.sqrt (t / 2 * E) - 2 * Real.pi * Real.sqrt (C / t)) ^ 2 =
          Real.sqrt (t / 2 * E) ^ 2 - 2 * (Real.sqrt (t / 2 * E) * (2 * Real.pi * Real.sqrt (C / t))) +
            (2 * Real.pi * Real.sqrt (C / t)) ^ 2 by ring]
    have hexp : Real.exp (2 * Real.pi * Real.sqrt (2 * C * E)) * Real.exp (-t * E) ≤
        Real.exp (4 * Real.pi ^ 2 * C / t) * Real.exp (-(t / 2) * E) := by
      rw [← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
    calc C * Real.sinh (2 * Real.pi * Real.sqrt (2 * C * E)) / Real.pi ^ 2 * Real.exp (-t * E)
        ≤ C * Real.exp (2 * Real.pi * Real.sqrt (2 * C * E)) / Real.pi ^ 2 * Real.exp (-t * E) := by gcongr
      _ = (C / Real.pi ^ 2) * (Real.exp (2 * Real.pi * Real.sqrt (2 * C * E)) * Real.exp (-t * E)) := by ring
      _ ≤ (C / Real.pi ^ 2) * (Real.exp (4 * Real.pi ^ 2 * C / t) * Real.exp (-(t / 2) * E)) := by gcongr
      _ = (C / Real.pi ^ 2) * Real.exp (4 * Real.pi ^ 2 * C / t) * Real.exp (-(t / 2) * E) := by ring
  exact (((laplace_inv_add_exact (half_pos ht)).1).mono_set (Ioi_subset_Ioi hL.le) |>.const_mul _).mono'
    ((by unfold diracRho; fun_prop : ContinuousOn (fun E : ℝ => diracRho C E * Real.exp (-t * E)) (Ioi L)).aestronglyMeasurable measurableSet_Ioi)
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall hbound))

/-- Bochner integrability of the complex-time high-energy tail `ρ_C(E) k(E_0, E) e^{-z E}` for `0 < z.re`. -/
theorem integrableOn_diracTail_cross {C E₀ L : ℝ} {z : ℂ} (hC : 0 < C) (hz : 0 < z.re) (hL : 0 < L) :
    IntegrableOn (fun E : ℝ => ((diracRho C E * diracBareKernel C E₀ E : ℝ) : ℂ) * Complex.exp (-z * (E : ℂ))) (Ioi L) volume := by
  have hρ : Continuous (diracRho C) := by unfold diracRho; fun_prop
  have hcont : ContinuousOn (fun E : ℝ => ((diracRho C E * diracBareKernel C E₀ E : ℝ) : ℂ) * Complex.exp (-z * (E : ℂ))) (Ioi L) :=
    ((Complex.continuous_ofReal.comp (hρ.mul ((continuous_diracBareKernel hC).comp (continuous_const.prodMk continuous_id)))).mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))).continuousOn
  refine ((integrableOn_diracRho_exp_tail hC hz hL).const_mul (Real.pi / (4 * C))).mono'
    (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with E _
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (diracRho_nonneg hC.le) (diracBareKernel_pos hC E₀ E).le),
    Complex.norm_exp, show (-z * (E : ℂ)).re = -z.re * E by simp]
  linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (diracBareKernel_le hC E₀ E) (diracRho_nonneg (E := E) hC.le)) (Real.exp_pos (-z.re * E)).le]

private lemma continuousOn_diracTail_integral {α : Type*} [TopologicalSpace α] [FirstCountableTopology α]
    {C L δ M : ℝ} (hC : 0 < C) (hL : 0 < L) (hδ : 0 < δ) {s : Set α} {f : α → ℝ → ℂ}
    (hf_meas : ∀ q ∈ s, AEStronglyMeasurable (f q) (volume.restrict (Ioi L)))
    (hf_bd : ∀ q ∈ s, ∀ E' ∈ Ioi L, ‖f q E'‖ ≤ M * (diracRho C E' * Real.exp (-δ * E')))
    (hf_cont : ∀ E' ∈ Ioi L, ContinuousOn (fun q => f q E') s) : ContinuousOn (fun q => ∫ E' in Ioi L, f q E') s :=
  continuousOn_of_dominated (μ := volume.restrict (Ioi L)) (bound := fun E' => M * (diracRho C E' * Real.exp (-δ * E'))) hf_meas
    (fun q hq => (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall (hf_bd q hq)))
    ((integrableOn_diracRho_exp_tail hC hδ hL).const_mul M) ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall hf_cont))

private lemma continuousOn_intervalIntegral_compact {α : Type*} [TopologicalSpace α] [FirstCountableTopology α]
    {s : Set α} {a b : ℝ} (hab : a ≤ b) (hs : IsCompact s) {F : α → ℝ → ℂ}
    (hF : ContinuousOn (fun p : α × ℝ => F p.1 p.2) (s ×ˢ Icc a b)) : ContinuousOn (fun u => ∫ x in a..b, F u x) s := by
  rcases (hs.prod isCompact_Icc).exists_bound_of_continuousOn hF with ⟨M, hM⟩
  refine (continuousOn_of_dominated (μ := volume.restrict (Ioc a b)) (bound := fun _ => M)
    (fun u hu => ((hF.comp (continuousOn_const.prodMk continuousOn_id) fun x hx => ⟨hu, hx⟩).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
    (fun u hu => by filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx; exact hM (u, x) ⟨hu, Ioc_subset_Icc_self hx⟩)
    (integrableOn_const (hs := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne))
    (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx; exact hF.comp (continuousOn_id.prodMk continuousOn_const) fun u hu => ⟨hu, Ioc_subset_Icc_self hx⟩)).congr
    (fun u _ => intervalIntegral.integral_of_le hab)

namespace PhysicalCoMovingDensityData

/-- Strict positivity of the actual empty partition `Z_base(β)` for every `β > 0`. -/
theorem physical_emptyPartition_pos (P : PhysicalCoMovingDensityData) {β : ℝ} (hβ : 0 < β)
    (hEq_cont : ContinuousOn P.E_q (Icc (-P.a_raw) P.a_raw)) :
    0 < P.toFiniteHeadDensitySource.scalarTrace 0 (fun _ => ⟨0, by norm_num⟩) (fun E => Real.exp (-β * E)) := by
  let S := P.toFiniteHeadDensitySource
  have hrew : S.scalarTrace 0 (fun _ => ⟨0, by norm_num⟩) (fun E => Real.exp (-β * E)) =
      P.m * (∫ x in (-P.a_raw)..P.a_raw, P.r x * Real.exp (-β * P.E_q x)) + ∫ E in Ioi P.L_cut, diracRho P.C E * Real.exp (-β * E) := by
    unfold FiniteHeadDensitySource.scalarTrace; congr 1; congr 1
    refine intervalIntegral.integral_congr fun x _ => ?_
    rw [S.perturbedDensity_small_D S.one_le_activeThreshold]; dsimp only [S, toFiniteHeadDensitySource]; ring
  rw [hrew]
  have hwin_pos : 0 < ∫ x in (-P.a_raw)..P.a_raw, P.r x * Real.exp (-β * P.E_q x) := by
    rcases isCompact_Icc.exists_bound_of_continuousOn hEq_cont with ⟨M, hM⟩
    have hle : -P.a_raw ≤ P.a_raw := by linarith [P.ha_raw]
    have hg : ContinuousOn (fun x => Real.exp (-β * P.E_q x)) (Icc (-P.a_raw) P.a_raw) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).comp_continuousOn hEq_cont
    have hmono := intervalIntegral.integral_mono_on hle ((P.hr_cont.intervalIntegrable_of_Icc (μ := volume) hle).const_mul (Real.exp (-β * |M|)))
      ((P.hr_cont.mul hg).intervalIntegrable_of_Icc (μ := volume) hle) fun x hx => by
        have h1 : P.E_q x ≤ |M| := le_trans (le_abs_self _) (le_trans (hM x hx) (le_abs_self _))
        rw [mul_comm]; exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (P.hr_nonneg x hx)
    rw [intervalIntegral.integral_const_mul, P.hr_int_one, mul_one] at hmono; exact lt_of_lt_of_le (Real.exp_pos _) hmono
  have htail_nn : 0 ≤ ∫ E in Ioi P.L_cut, diracRho P.C E * Real.exp (-β * E) :=
    setIntegral_nonneg measurableSet_Ioi fun E _ => mul_nonneg (diracRho_nonneg P.hC.le) (Real.exp_pos _).le
  linarith [mul_pos P.hm hwin_pos]

/-- Window–window kernel (`e_canon` in bare kernel, `E_q` in heat legs), cross rows, and tail block. -/
def physicalKww (P : PhysicalCoMovingDensityData) (S_arc T_arc : ℂ) (x y : ℝ) : ℂ :=
  ((diracBareKernel P.C (P.e_canon x) (P.e_canon y) : ℝ) : ℂ) * Complex.exp (-S_arc * (P.E_q x : ℂ) - T_arc * (P.E_q y : ℂ))
def physicalUwt (P : PhysicalCoMovingDensityData) (S_arc T_arc : ℂ) (x : ℝ) : ℂ :=
  ∫ E' in Ioi P.L_cut, ((diracRho P.C E' * diracBareKernel P.C (P.e_canon x) E' : ℝ) : ℂ) * Complex.exp (-S_arc * (P.E_q x : ℂ) - T_arc * (E' : ℂ))
def physicalUtw (P : PhysicalCoMovingDensityData) (S_arc T_arc : ℂ) (y : ℝ) : ℂ :=
  ∫ E in Ioi P.L_cut, ((diracRho P.C E * diracBareKernel P.C E (P.e_canon y) : ℝ) : ℂ) * Complex.exp (-S_arc * (E : ℂ) - T_arc * (P.E_q y : ℂ))
def physicalAtt (P : PhysicalCoMovingDensityData) (S_arc T_arc : ℂ) : ℂ :=
  ∫ E in Ioi P.L_cut, ∫ E' in Ioi P.L_cut,
    ((diracRho P.C E * diracRho P.C E' * diracBareKernel P.C E E' : ℝ) : ℂ) * Complex.exp (-S_arc * (E : ℂ) - T_arc * (E' : ℂ))

lemma physicalUtw_eq_physicalUwt_swap (P : PhysicalCoMovingDensityData) (S_arc T_arc : ℂ) (y : ℝ) :
    P.physicalUtw S_arc T_arc y = P.physicalUwt T_arc S_arc y :=
  setIntegral_congr_fun measurableSet_Ioi fun E _ => by
    rw [diracBareKernel_symm, show -S_arc * (E : ℂ) - T_arc * (P.E_q y : ℂ) = -T_arc * (P.E_q y : ℂ) - S_arc * (E : ℂ) by ring]

/-- Earned joint continuity of `physicalUwt` on compact `(S, T)` with `δ ≤ Re(T)` times `[-a_raw, a_raw]`. -/
theorem continuousOn_physicalUwt (P : PhysicalCoMovingDensityData)
    {K : Set (ℂ × ℂ)} {δ : ℝ} (hδ : 0 < δ) (hK : IsCompact K) (hK_re : ∀ p ∈ K, δ ≤ p.2.re)
    (he_cont : ContinuousOn P.e_canon (Icc (-P.a_raw) P.a_raw))
    (hEq_cont : ContinuousOn P.E_q (Icc (-P.a_raw) P.a_raw)) :
    ContinuousOn (fun q : (ℂ × ℂ) × ℝ => P.physicalUwt q.1.1 q.1.2 q.2) (K ×ˢ Icc (-P.a_raw) P.a_raw) := by
  have hC := P.hC
  have hS_c : ContinuousOn (fun q : (ℂ × ℂ) × ℝ => q.1.1) (K ×ˢ Icc (-P.a_raw) P.a_raw) :=
    (continuous_fst.comp continuous_fst).continuousOn
  have hT_c : ContinuousOn (fun q : (ℂ × ℂ) × ℝ => q.1.2) (K ×ˢ Icc (-P.a_raw) P.a_raw) :=
    (continuous_snd.comp continuous_fst).continuousOn
  have hEq_c := hEq_cont.comp continuousOn_snd (s := K ×ˢ Icc (-P.a_raw) P.a_raw) fun _ h => h.2
  have he_c := he_cont.comp continuousOn_snd (s := K ×ˢ Icc (-P.a_raw) P.a_raw) fun _ h => h.2
  rcases (hK.prod isCompact_Icc).exists_bound_of_continuousOn
      (Complex.continuous_exp.comp_continuousOn (hS_c.neg.mul (Complex.continuous_ofReal.comp_continuousOn hEq_c)))
    with ⟨M, hM⟩
  have hρC : Continuous (diracRho P.C) := by unfold diracRho; fun_prop
  refine continuousOn_diracTail_integral hC P.hL_cut hδ (M := Real.pi / (4 * P.C) * |M|) ?_ ?_ ?_
  · intro q _
    exact (((Complex.continuous_ofReal.comp (hρC.mul
      ((continuous_diracBareKernel hC).comp (continuous_const.prodMk continuous_id)))).mul
      (Complex.continuous_exp.comp (continuous_const.sub (continuous_const.mul Complex.continuous_ofReal)))).continuousOn).aestronglyMeasurable measurableSet_Ioi
  · intro q hq E' hE'
    have hE'_pos : 0 < E' := lt_trans P.hL_cut hE'
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (diracRho_nonneg hC.le) (diracBareKernel_pos hC _ E').le),
      Complex.norm_exp, show (-q.1.1 * (P.E_q q.2 : ℂ) - q.1.2 * (E' : ℂ)).re =
        (-q.1.1 * (P.E_q q.2 : ℂ)).re + (-q.1.2.re * E') by simp; ring, Real.exp_add]
    have h2 : Real.exp (-q.1.1 * (P.E_q q.2 : ℂ)).re ≤ |M| := by rw [← Complex.norm_exp]; exact le_trans (hM q hq) (le_abs_self M)
    have hρ := diracRho_nonneg (E := E') hC.le
    calc diracRho P.C E' * diracBareKernel P.C (P.e_canon q.2) E' * (Real.exp (-q.1.1 * (P.E_q q.2 : ℂ)).re * Real.exp (-q.1.2.re * E'))
        ≤ diracRho P.C E' * (Real.pi / (4 * P.C)) * (|M| * Real.exp (-δ * E')) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (diracBareKernel_le hC _ E') hρ)
            (mul_le_mul h2 (Real.exp_le_exp.mpr (by nlinarith [hK_re q.1 hq.1])) (Real.exp_pos _).le (abs_nonneg M))
            (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) (mul_nonneg hρ (by positivity))
      _ = Real.pi / (4 * P.C) * |M| * (diracRho P.C E' * Real.exp (-δ * E')) := by ring
  · intro E' _
    have hk_c : ContinuousOn (fun q : (ℂ × ℂ) × ℝ => diracBareKernel P.C (P.e_canon q.2) E') (K ×ˢ Icc (-P.a_raw) P.a_raw) := by
      unfold diracBareKernel
      exact continuousOn_const.div (continuousOn_const.mul (((continuous_diracX P.C).comp_continuousOn he_c).add continuousOn_const))
        fun q _ => ne_of_gt (mul_pos (by positivity) (add_pos (diracX_pos P.C _) (diracX_pos P.C E')))
    exact (Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.mul hk_c)).mul
      (Complex.continuous_exp.comp_continuousOn ((hS_c.neg.mul (Complex.continuous_ofReal.comp_continuousOn hEq_c)).sub (hT_c.mul continuousOn_const)))

/-- Earned joint continuity of `physicalUtw` on compact `(S, T)` with `δ ≤ Re(S)` times `[-a_raw, a_raw]`. -/
theorem continuousOn_physicalUtw (P : PhysicalCoMovingDensityData)
    {K : Set (ℂ × ℂ)} {δ : ℝ} (hδ : 0 < δ) (hK : IsCompact K) (hK_re : ∀ p ∈ K, δ ≤ p.1.re)
    (he_cont : ContinuousOn P.e_canon (Icc (-P.a_raw) P.a_raw))
    (hEq_cont : ContinuousOn P.E_q (Icc (-P.a_raw) P.a_raw)) :
    ContinuousOn (fun q : (ℂ × ℂ) × ℝ => P.physicalUtw q.1.1 q.1.2 q.2) (K ×ˢ Icc (-P.a_raw) P.a_raw) :=
  ((P.continuousOn_physicalUwt hδ (hK.image continuous_swap) (by rintro _ ⟨p, hp, rfl⟩; exact hK_re p hp)
      he_cont hEq_cont).comp
    ((continuous_swap.comp continuous_fst).prodMk continuous_snd).continuousOn
    fun q hq => ⟨⟨q.1, hq.1, rfl⟩, hq.2⟩).congr fun q _ => P.physicalUtw_eq_physicalUwt_swap q.1.1 q.1.2 q.2

/-- Earned continuity of `physicalAtt` on any set `K` with `δ ≤ Re(S), Re(T)` via product-measure DCT. -/
theorem continuousOn_physicalAtt (P : PhysicalCoMovingDensityData)
    {K : Set (ℂ × ℂ)} {δ : ℝ} (hδ : 0 < δ) (hK_re : ∀ p ∈ K, δ ≤ p.1.re ∧ δ ≤ p.2.re) :
    ContinuousOn (fun p : ℂ × ℂ => P.physicalAtt p.1 p.2) K := by
  have hC := P.hC; let μ := volume.restrict (Ioi P.L_cut)
  let F : (ℂ × ℂ) → (ℝ × ℝ) → ℂ := fun p q =>
    ((diracRho P.C q.1 * diracRho P.C q.2 * diracBareKernel P.C q.1 q.2 : ℝ) : ℂ) * Complex.exp (-p.1 * (q.1 : ℂ) - p.2 * (q.2 : ℂ))
  let B : ℝ × ℝ → ℝ := fun q =>
    (Real.pi / (4 * P.C)) * ((diracRho P.C q.1 * Real.exp (-δ * q.1)) * (diracRho P.C q.2 * Real.exp (-δ * q.2)))
  have hB_int : Integrable B (μ.prod μ) :=
    ((integrableOn_diracRho_exp_tail hC hδ P.hL_cut).mul_prod (integrableOn_diracRho_exp_tail hC hδ P.hL_cut)).const_mul _
  have hρC : Continuous (diracRho P.C) := by unfold diracRho; fun_prop
  have hF_cont_q : ∀ p : ℂ × ℂ, Continuous (F p) := fun p =>
    (Complex.continuous_ofReal.comp (((hρC.comp continuous_fst).mul (hρC.comp continuous_snd)).mul
      (continuous_diracBareKernel hC))).mul
      (Complex.continuous_exp.comp ((continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst)).sub
        (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd))))
  have hF_bd : ∀ p ∈ K, ∀ᵐ q ∂(μ.prod μ), ‖F p q‖ ≤ B q := fun p hp => by
    have hmem : ∀ᵐ q ∂(μ.prod μ), q ∈ Ioi P.L_cut ×ˢ Ioi P.L_cut := by
      dsimp only [μ]; rw [Measure.prod_restrict]; exact ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)
    filter_upwards [hmem] with q hq
    have h1 := lt_trans P.hL_cut hq.1; have h2 := lt_trans P.hL_cut hq.2; dsimp only [F, B]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (mul_nonneg (diracRho_nonneg hC.le) (diracRho_nonneg hC.le))
        (diracBareKernel_pos hC q.1 q.2).le), Complex.norm_exp,
      show (-p.1 * (q.1 : ℂ) - p.2 * (q.2 : ℂ)).re = -p.1.re * q.1 + -p.2.re * q.2 by simp; ring, Real.exp_add]
    have hρ1 := diracRho_nonneg (E := q.1) hC.le; have hρ2 := diracRho_nonneg (E := q.2) hC.le
    calc diracRho P.C q.1 * diracRho P.C q.2 * diracBareKernel P.C q.1 q.2 * (Real.exp (-p.1.re * q.1) * Real.exp (-p.2.re * q.2))
        ≤ diracRho P.C q.1 * diracRho P.C q.2 * (Real.pi / (4 * P.C)) * (Real.exp (-δ * q.1) * Real.exp (-δ * q.2)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (diracBareKernel_le hC q.1 q.2) (mul_nonneg hρ1 hρ2))
            (mul_le_mul (Real.exp_le_exp.mpr (by nlinarith [(hK_re p hp).1])) (Real.exp_le_exp.mpr (by nlinarith [(hK_re p hp).2]))
              (Real.exp_pos _).le (Real.exp_pos _).le) (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
            (mul_nonneg (mul_nonneg hρ1 hρ2) (by positivity))
      _ = _ := by ring
  refine (continuousOn_of_dominated (μ := μ.prod μ) (bound := B) (fun p _ => (hF_cont_q p).aestronglyMeasurable) hF_bd hB_int
    (Eventually.of_forall fun q => continuousOn_const.mul (Complex.continuous_exp.comp_continuousOn
      ((continuous_fst.neg.mul continuous_const).sub (continuous_snd.mul continuous_const)).continuousOn))).congr
    fun p hp => (integral_prod (F p) (hB_int.mono' (hF_cont_q p).aestronglyMeasurable (hF_bd p hp))).symm

/-- Complete two-point and empty-cap observables and exact physical response rows. -/
def physicalTwoPointObs (P : PhysicalCoMovingDensityData) (S_arc T_arc : ℂ) (D : ℕ) (ω : ModeDraw P.I D) : ℂ :=
  bilinearIntegralWithTail P.toFiniteHeadDensitySource D ω
    (P.physicalKww S_arc T_arc) (P.physicalUwt S_arc T_arc) (P.physicalUtw S_arc T_arc) (P.physicalAtt S_arc T_arc)

def physicalEmptyObs (P : PhysicalCoMovingDensityData) (β : ℝ) (D : ℕ) (ω : ModeDraw P.I D) : ℂ :=
  ((P.toFiniteHeadDensitySource.scalarTrace D ω (fun E => Real.exp (-β * E)) : ℝ) : ℂ)

def physicalFBase (P : PhysicalCoMovingDensityData) (S_arc T_arc : ℂ) : ℂ :=
  (P.m : ℂ) ^ 2 * (∫ x in (-P.a_raw)..P.a_raw, ∫ y in (-P.a_raw)..P.a_raw, P.physicalKww S_arc T_arc x y * (P.r x : ℂ) * (P.r y : ℂ)) +
    (P.m : ℂ) * (∫ x in (-P.a_raw)..P.a_raw, (P.physicalUwt S_arc T_arc x + P.physicalUtw S_arc T_arc x) * (P.r x : ℂ)) +
    P.physicalAtt S_arc T_arc

def physicalLRow (P : PhysicalCoMovingDensityData) (S_arc T_arc : ℂ) (n : P.I) : ℂ :=
  ((modeAmplitude P.W n.1 : ℝ) : ℂ) *
    ((P.m : ℂ) * (∫ x in (-P.a_raw)..P.a_raw, ∫ y in (-P.a_raw)..P.a_raw,
        P.physicalKww S_arc T_arc x y * ((physicalQn P.a_raw P.r P.h_q P.χ n.1 x * P.r x : ℝ) : ℂ) * (P.r y : ℂ)) +
      (P.m : ℂ) * (∫ x in (-P.a_raw)..P.a_raw, ∫ y in (-P.a_raw)..P.a_raw,
        P.physicalKww S_arc T_arc x y * (P.r x : ℂ) * ((physicalQn P.a_raw P.r P.h_q P.χ n.1 y * P.r y : ℝ) : ℂ)) +
      ∫ x in (-P.a_raw)..P.a_raw, (P.physicalUwt S_arc T_arc x + P.physicalUtw S_arc T_arc x) *
        ((physicalQn P.a_raw P.r P.h_q P.χ n.1 x * P.r x : ℝ) : ℂ))

def physicalQMat (P : PhysicalCoMovingDensityData) (S_arc T_arc : ℂ) (n m : P.I) : ℂ :=
  ((modeAmplitude P.W n.1 : ℝ) : ℂ) * ((modeAmplitude P.W m.1 : ℝ) : ℂ) *
    (∫ x in (-P.a_raw)..P.a_raw, ∫ y in (-P.a_raw)..P.a_raw,
      P.physicalKww S_arc T_arc x y * ((physicalQn P.a_raw P.r P.h_q P.χ n.1 x * P.r x : ℝ) : ℂ) *
        ((physicalQn P.a_raw P.r P.h_q P.χ m.1 y * P.r y : ℝ) : ℂ))

def physicalVRow (P : PhysicalCoMovingDensityData) (β : ℝ) (n : P.I) : ℂ :=
  ((P.toFiniteHeadDensitySource.scaledLinearRow (fun E => Real.exp (-β * E)) n.1 : ℝ) : ℂ)

def physicalZBase (P : PhysicalCoMovingDensityData) (β : ℝ) : ℂ :=
  ((P.toFiniteHeadDensitySource.scalarTrace 0 (fun _ => ⟨0, by norm_num⟩) (fun E => Real.exp (-β * E)) : ℝ) : ℂ)

private lemma continuousOn_physicalKww (P : PhysicalCoMovingDensityData)
    {K : Set (ℂ × ℂ)} (he_cont : ContinuousOn P.e_canon (Icc (-P.a_raw) P.a_raw))
    (hEq_cont : ContinuousOn P.E_q (Icc (-P.a_raw) P.a_raw)) :
    ContinuousOn (fun q : ((ℂ × ℂ) × ℝ) × ℝ => P.physicalKww q.1.1.1 q.1.1.2 q.1.2 q.2)
      ((K ×ˢ Icc (-P.a_raw) P.a_raw) ×ˢ Icc (-P.a_raw) P.a_raw) := by
  let S3 : Set (((ℂ × ℂ) × ℝ) × ℝ) := (K ×ˢ Icc (-P.a_raw) P.a_raw) ×ˢ Icc (-P.a_raw) P.a_raw
  have hS : ContinuousOn (fun q : ((ℂ × ℂ) × ℝ) × ℝ => q.1.1.1) S3 :=
    ((continuous_fst.comp continuous_fst).comp continuous_fst).continuousOn
  have hT : ContinuousOn (fun q : ((ℂ × ℂ) × ℝ) × ℝ => q.1.1.2) S3 :=
    ((continuous_snd.comp continuous_fst).comp continuous_fst).continuousOn
  have he1 := he_cont.comp (continuous_snd.comp continuous_fst).continuousOn (s := S3) fun _ h => h.1.2
  have he2 := he_cont.comp continuousOn_snd (s := S3) fun _ h => h.2
  have hEq1 := hEq_cont.comp (continuous_snd.comp continuous_fst).continuousOn (s := S3) fun _ h => h.1.2
  have hEq2 := hEq_cont.comp continuousOn_snd (s := S3) fun _ h => h.2
  unfold physicalKww
  exact (Complex.continuous_ofReal.comp_continuousOn
    ((continuous_diracBareKernel P.hC).comp_continuousOn (he1.prodMk he2))).mul
    (Complex.continuous_exp.comp_continuousOn
      ((hS.neg.mul (Complex.continuous_ofReal.comp_continuousOn hEq1)).sub
        (hT.mul (Complex.continuous_ofReal.comp_continuousOn hEq2))))

/-- Earned continuity of `physicalFBase`, `physicalLRow`, and `physicalQMat` on compact positive-Re sets. -/
theorem continuousOn_physicalRows (P : PhysicalCoMovingDensityData)
    {K : Set (ℂ × ℂ)} {δ : ℝ} (hδ : 0 < δ) (hK : IsCompact K)
    (hK_re : ∀ p ∈ K, δ ≤ p.1.re ∧ δ ≤ p.2.re)
    (he_cont : ContinuousOn P.e_canon (Icc (-P.a_raw) P.a_raw))
    (hEq_cont : ContinuousOn P.E_q (Icc (-P.a_raw) P.a_raw)) :
    ContinuousOn (fun p : ℂ × ℂ => P.physicalFBase p.1 p.2) K ∧
    (∀ n : P.I, ContinuousOn (fun p : ℂ × ℂ => P.physicalLRow p.1 p.2 n) K) ∧
    (∀ n m : P.I, ContinuousOn (fun p : ℂ × ℂ => P.physicalQMat p.1 p.2 n m) K) := by
  have hle : -P.a_raw ≤ P.a_raw := by linarith [P.ha_raw]
  have hUwt_c := P.continuousOn_physicalUwt hδ hK (fun p hp => (hK_re p hp).2) he_cont hEq_cont
  have hUtw_c := P.continuousOn_physicalUtw hδ hK (fun p hp => (hK_re p hp).1) he_cont hEq_cont
  have hAtt_c := P.continuousOn_physicalAtt hδ hK_re
  have hKww_c := P.continuousOn_physicalKww (K := K) he_cont hEq_cont
  have hww_c : ∀ {f g : ℝ → ℂ}, ContinuousOn f (Icc (-P.a_raw) P.a_raw) →
      ContinuousOn g (Icc (-P.a_raw) P.a_raw) →
      ContinuousOn (fun p : ℂ × ℂ => ∫ x in (-P.a_raw)..P.a_raw, ∫ y in (-P.a_raw)..P.a_raw,
        P.physicalKww p.1 p.2 x y * f x * g y) K := fun {f g} hf hg =>
    continuousOn_intervalIntegral_compact hle hK <|
      continuousOn_intervalIntegral_compact hle (hK.prod isCompact_Icc) <|
        (hKww_c.mul (hf.comp (continuous_snd.comp continuous_fst).continuousOn fun _ h => h.1.2)).mul
          (hg.comp continuousOn_snd fun _ h => h.2)
  have hcross_c : ∀ {f : ℝ → ℂ}, ContinuousOn f (Icc (-P.a_raw) P.a_raw) →
      ContinuousOn (fun p : ℂ × ℂ => ∫ x in (-P.a_raw)..P.a_raw,
        (P.physicalUwt p.1 p.2 x + P.physicalUtw p.1 p.2 x) * f x) K := fun {f} hf =>
    continuousOn_intervalIntegral_compact hle hK ((hUwt_c.add hUtw_c).mul (hf.comp continuousOn_snd fun _ h => h.2))
  have hrC : ContinuousOn (fun x => (P.r x : ℂ)) (Icc (-P.a_raw) P.a_raw) :=
    Complex.continuous_ofReal.comp_continuousOn P.hr_cont
  have hqrC : ∀ n : P.I, ContinuousOn (fun x => ((physicalQn P.a_raw P.r P.h_q P.χ n.1 x * P.r x : ℝ) : ℂ))
      (Icc (-P.a_raw) P.a_raw) := fun n =>
    Complex.continuous_ofReal.comp_continuousOn ((P.physicalQn_continuousOn (P.hI_pos n.1 n.2)).mul P.hr_cont)
  refine ⟨((continuousOn_const.mul (hww_c hrC hrC)).add (continuousOn_const.mul (hcross_c hrC))).add hAtt_c,
    fun n => continuousOn_const.mul (((continuousOn_const.mul (hww_c (hqrC n) hrC)).add
      (continuousOn_const.mul (hww_c hrC (hqrC n)))).add (hcross_c (hqrC n))),
    fun n m => continuousOn_const.mul (hww_c (hqrC n) (hqrC m))⟩

/-- Direct construction of `FiniteHeadOwnResponse` from the actual physical source data. -/
def toPhysicalOwnResponse (P : PhysicalCoMovingDensityData) {β : ℝ} (hβ : 0 < β)
    (hEq_cont : ContinuousOn P.E_q (Icc (-P.a_raw) P.a_raw)) (S_arc T_arc : ℂ) :
    FiniteHeadOwnResponse where
  S := P.toFiniteHeadDensitySource; A_base := P.physicalFBase S_arc T_arc; Z_base := P.physicalZBase β
  L := P.physicalLRow S_arc T_arc; Q := P.physicalQMat S_arc T_arc; V := P.physicalVRow β
  hZ_ne := Complex.ofReal_ne_zero.mpr (ne_of_gt (P.physical_emptyPartition_pos hβ hEq_cont))

/-- Exact numerator identification `physicalTwoPointObs = (toPhysicalOwnResponse).numObs`. -/
theorem physicalTwoPointObs_eq_numObs (P : PhysicalCoMovingDensityData) {β : ℝ} (hβ : 0 < β)
    {S_arc T_arc : ℂ} (hS_re : 0 < S_arc.re) (hT_re : 0 < T_arc.re)
    (he_cont : ContinuousOn P.e_canon (Icc (-P.a_raw) P.a_raw))
    (hEq_cont : ContinuousOn P.E_q (Icc (-P.a_raw) P.a_raw))
    (D : ℕ) (ω : ModeDraw P.I D) :
    P.physicalTwoPointObs S_arc T_arc D ω =
      (P.toPhysicalOwnResponse hβ hEq_cont S_arc T_arc).numObs D ω := by
  have hK_cont : ContinuousOn (fun p : ℝ × ℝ => P.physicalKww S_arc T_arc p.1 p.2)
      (Icc (-P.a_raw) P.a_raw ×ˢ Icc (-P.a_raw) P.a_raw) :=
    (P.continuousOn_physicalKww (K := {(S_arc, T_arc)}) he_cont hEq_cont).comp
      (f := fun p : ℝ × ℝ => (((S_arc, T_arc), p.1), p.2))
      (((continuousOn_const (c := (S_arc, T_arc))).prodMk continuousOn_fst).prodMk continuousOn_snd)
      fun _ h => ⟨⟨rfl, h.1⟩, h.2⟩
  have hUwt_cont : ContinuousOn (P.physicalUwt S_arc T_arc) (Icc (-P.a_raw) P.a_raw) :=
    (P.continuousOn_physicalUwt hT_re isCompact_singleton (fun _ hp => by rw [hp]) he_cont hEq_cont).comp
      (f := fun x : ℝ => ((S_arc, T_arc), x))
      ((continuousOn_const (c := (S_arc, T_arc))).prodMk continuousOn_id) fun x hx => ⟨rfl, hx⟩
  have hUtw_cont : ContinuousOn (P.physicalUtw S_arc T_arc) (Icc (-P.a_raw) P.a_raw) :=
    (P.continuousOn_physicalUtw hS_re isCompact_singleton (fun _ hp => by rw [hp]) he_cont hEq_cont).comp
      (f := fun x : ℝ => ((S_arc, T_arc), x))
      ((continuousOn_const (c := (S_arc, T_arc))).prodMk continuousOn_id) fun x hx => ⟨rfl, hx⟩
  set S := P.toFiniteHeadDensitySource
  have hdec := bilinearIntegralWithTail_eq_decomp S D ω
    (K_ww := P.physicalKww S_arc T_arc) (U_wt := P.physicalUwt S_arc T_arc)
    (U_tw := P.physicalUtw S_arc T_arc) (A_tt := P.physicalAtt S_arc T_arc)
    hK_cont hUwt_cont hUtw_cont
  change bilinearIntegralWithTail S D ω (P.physicalKww S_arc T_arc) (P.physicalUwt S_arc T_arc)
    (P.physicalUtw S_arc T_arc) (P.physicalAtt S_arc T_arc) = _
  rw [hdec]
  dsimp only [toPhysicalOwnResponse, FiniteHeadOwnResponse.numObs,
    FiniteHeadOwnResponse.linearNum, FiniteHeadOwnResponse.quadNum,
    physicalFBase, physicalLRow, physicalQMat]
  have hm : S.m = P.m := rfl; have ha : S.a_raw = P.a_raw := rfl; have hr : S.r = P.r := rfl
  have hW : S.W = P.W := rfl; have hq : S.q = physicalQn P.a_raw P.r P.h_q P.χ := rfl
  rw [hm, ha, hr, hW, hq]

/-- Exact denominator identification `physicalEmptyObs = (toPhysicalOwnResponse).denObs`. -/
theorem physicalEmptyObs_eq_denObs (P : PhysicalCoMovingDensityData) {β : ℝ} (hβ : 0 < β)
    (hEq_cont : ContinuousOn P.E_q (Icc (-P.a_raw) P.a_raw)) (S_arc T_arc : ℂ) (D : ℕ) (ω : ModeDraw P.I D) :
    P.physicalEmptyObs β D ω = (P.toPhysicalOwnResponse hβ hEq_cont S_arc T_arc).denObs D ω := by
  let S := P.toFiniteHeadDensitySource
  have hZ_base_eq : S.baseScalarTrace (fun E => Real.exp (-β * E)) =
      S.scalarTrace 0 (fun _ => ⟨0, by norm_num⟩) (fun E => Real.exp (-β * E)) := by
    unfold FiniteHeadDensitySource.baseScalarTrace FiniteHeadDensitySource.scalarTrace; congr 1; congr 1
    exact intervalIntegral.integral_congr fun x _ => by rw [S.perturbedDensity_small_D S.one_le_activeThreshold]
  have hg_cont : ContinuousOn (fun x => Real.exp (-β * P.E_q x)) (Icc (-P.a_raw) P.a_raw) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).comp_continuousOn hEq_cont
  unfold physicalEmptyObs
  rw [S.scalarTrace_exact_linear_decomp D ω hg_cont, hZ_base_eq]
  dsimp only [toPhysicalOwnResponse, physicalZBase, physicalVRow, FiniteHeadOwnResponse.denObs, FiniteHeadOwnResponse.linearDen, S]
  by_cases hlt : D < P.toFiniteHeadDensitySource.activeThreshold
  · rw [if_pos hlt, add_zero, if_pos hlt, add_zero]
  · rw [if_neg hlt, if_neg hlt]; push_cast; congr 1; congr 1; exact Finset.sum_congr rfl fun n _ => by ring

/-- Exact draw-by-draw identification of the physical own ratio with `toPhysicalOwnResponse.ownRatio`. -/
theorem physical_ownRatio_eq (P : PhysicalCoMovingDensityData) {β : ℝ} (hβ : 0 < β)
    {S_arc T_arc : ℂ} (hS_re : 0 < S_arc.re) (hT_re : 0 < T_arc.re)
    (he_cont : ContinuousOn P.e_canon (Icc (-P.a_raw) P.a_raw)) (hEq_cont : ContinuousOn P.E_q (Icc (-P.a_raw) P.a_raw))
    (D : ℕ) (ω : ModeDraw P.I D) :
    P.physicalTwoPointObs S_arc T_arc D ω / P.physicalEmptyObs β D ω =
      (P.toPhysicalOwnResponse hβ hEq_cont S_arc T_arc).ownRatio D ω := by
  rw [P.physicalTwoPointObs_eq_numObs hβ hS_re hT_re he_cont hEq_cont D ω,
    P.physicalEmptyObs_eq_denObs hβ hEq_cont S_arc T_arc D ω]; rfl

/-- Direct specialization of `finiteHead_ownRatio_tendsto` to the actual physical ratio. -/
theorem physical_ownRatio_tendsto (P : PhysicalCoMovingDensityData) {β : ℝ} (hβ : 0 < β)
    {S_arc T_arc : ℂ} (hS_re : 0 < S_arc.re) (hT_re : 0 < T_arc.re)
    (he_cont : ContinuousOn P.e_canon (Icc (-P.a_raw) P.a_raw)) (hEq_cont : ContinuousOn P.E_q (Icc (-P.a_raw) P.a_raw)) :
    let R := P.toPhysicalOwnResponse hβ hEq_cont S_arc T_arc
    Tendsto (fun D : ℕ => (((P.toFiniteHeadDensitySource.receivingScale D : ℝ) : ℂ) ^ 2) *
          (modeExpect P.I D (fun ω => P.physicalTwoPointObs S_arc T_arc D ω / P.physicalEmptyObs β D ω) - R.A_base / R.Z_base))
      atTop (𝓝 R.ownCoeff) := by
  intro R; refine R.finiteHead_ownRatio_tendsto.congr' (Eventually.of_forall fun D => ?_)
  congr 1; congr 1; congr 1; ext ω; exact (P.physical_ownRatio_eq hβ hS_re hT_re he_cont hEq_cont D ω).symm

private lemma capMap_spec {β : ℝ} (hβ : 0 < β) (a : ℂ) (t : ℝ) :
    Continuous (fun p : ℝ × ℝ =>
      (2 * a + ReplicaDirac.capAlpha (((β / 2 : ℝ) : ℂ) + Complex.I * (t : ℂ)) (β : ℂ) p.1 p.2,
       2 * a + ReplicaDirac.capAlphaPrime (((β / 2 : ℝ) : ℂ) + Complex.I * (t : ℂ)) (β : ℂ) p.1 p.2)) ∧
    ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      2 * a.re ≤ (2 * a + ReplicaDirac.capAlpha (((β / 2 : ℝ) : ℂ) + Complex.I * (t : ℂ)) (β : ℂ) p.1 p.2).re ∧
      2 * a.re ≤ (2 * a + ReplicaDirac.capAlphaPrime (((β / 2 : ℝ) : ℂ) + Complex.I * (t : ℂ)) (β : ℂ) p.1 p.2).re := by
  set z : ℂ := ((β / 2 : ℝ) : ℂ) + Complex.I * (t : ℂ)
  have hcA : Continuous (fun p : ℝ × ℝ => ReplicaDirac.capAlpha z (β : ℂ) p.1 p.2) := by
    unfold ReplicaDirac.capAlpha
    exact ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_fst)).mul continuous_const).add
      ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_snd)).mul continuous_const)
  refine ⟨(continuous_const.add hcA).prodMk (continuous_const.add (continuous_const.sub hcA)), fun p hp => ?_⟩
  have hcap := ReplicaDirac.capAlpha_re_nonneg (z := z) (β := (β : ℂ)) (by simp [z]; linarith) (by simp [z]; linarith) hp.1.1 hp.1.2 hp.2.1 hp.2.2
  rw [Complex.add_re, Complex.add_re, show (2 * a).re = 2 * a.re by simp]; exact ⟨by linarith [hcap.1], by linarith [hcap.2]⟩

private lemma capRows_continuousOn (P : PhysicalCoMovingDensityData)
    {β : ℝ} (hβ : 0 < β) {a : ℂ} (ha : 0 < a.re) (t : ℝ)
    (he : ContinuousOn P.e_canon (Icc (-P.a_raw) P.a_raw)) (hEq : ContinuousOn P.E_q (Icc (-P.a_raw) P.a_raw)) :
    ContinuousOn (fun p : ℝ × ℝ => P.physicalFBase (2 * a + ReplicaDirac.capAlpha (((β / 2 : ℝ) : ℂ) + Complex.I * (t : ℂ)) (β : ℂ) p.1 p.2)
        (2 * a + ReplicaDirac.capAlphaPrime (((β / 2 : ℝ) : ℂ) + Complex.I * (t : ℂ)) (β : ℂ) p.1 p.2)) (Icc 0 1 ×ˢ Icc 0 1) ∧
    (∀ n : P.I, ContinuousOn (fun p : ℝ × ℝ => P.physicalLRow (2 * a + ReplicaDirac.capAlpha (((β / 2 : ℝ) : ℂ) + Complex.I * (t : ℂ)) (β : ℂ) p.1 p.2)
        (2 * a + ReplicaDirac.capAlphaPrime (((β / 2 : ℝ) : ℂ) + Complex.I * (t : ℂ)) (β : ℂ) p.1 p.2) n) (Icc 0 1 ×ˢ Icc 0 1)) ∧
    (∀ n m : P.I, ContinuousOn (fun p : ℝ × ℝ => P.physicalQMat (2 * a + ReplicaDirac.capAlpha (((β / 2 : ℝ) : ℂ) + Complex.I * (t : ℂ)) (β : ℂ) p.1 p.2)
        (2 * a + ReplicaDirac.capAlphaPrime (((β / 2 : ℝ) : ℂ) + Complex.I * (t : ℂ)) (β : ℂ) p.1 p.2) n m) (Icc 0 1 ×ˢ Icc 0 1)) := by
  have ⟨hφ_c, hφ_re⟩ := capMap_spec hβ a t
  let φ : ℝ × ℝ → ℂ × ℂ := fun p =>
    (2 * a + ReplicaDirac.capAlpha (((β / 2 : ℝ) : ℂ) + Complex.I * (t : ℂ)) (β : ℂ) p.1 p.2,
     2 * a + ReplicaDirac.capAlphaPrime (((β / 2 : ℝ) : ℂ) + Complex.I * (t : ℂ)) (β : ℂ) p.1 p.2)
  have hrows := P.continuousOn_physicalRows (δ := 2 * a.re) (by linarith)
    ((isCompact_Icc.prod isCompact_Icc).image hφ_c) (by rintro _ ⟨p, hp, rfl⟩; exact hφ_re p hp) he hEq
  exact ⟨hrows.1.comp (f := φ) hφ_c.continuousOn fun p hp => ⟨p, hp, rfl⟩,
    fun n => (hrows.2.1 n).comp (f := φ) hφ_c.continuousOn fun p hp => ⟨p, hp, rfl⟩,
    fun n m => (hrows.2.2 n m).comp (f := φ) hφ_c.continuousOn fun p hp => ⟨p, hp, rfl⟩⟩

/-- Direct physical constructor of `JointDoubleCapCoMovingSource` (zero abstract response rows). -/
def physicalJointDoubleCapSource (P₁ P₂ : PhysicalCoMovingDensityData) (N : ℕ) {β : ℝ} (hβ : 0 < β)
    {a₁ a₂ : ℂ} (ha₁ : 0 < a₁.re) (ha₂ : 0 < a₂.re) (t₁ t₂ : ℝ)
    (he₁ : ContinuousOn P₁.e_canon (Icc (-P₁.a_raw) P₁.a_raw)) (he₂ : ContinuousOn P₂.e_canon (Icc (-P₂.a_raw) P₂.a_raw))
    (hEq₁ : ContinuousOn P₁.E_q (Icc (-P₁.a_raw) P₁.a_raw)) (hEq₂ : ContinuousOn P₂.E_q (Icc (-P₂.a_raw) P₂.a_raw)) :
    JointDoubleCapCoMovingSource where
  S₁ := P₁.toFiniteHeadDensitySource; S₂ := P₂.toFiniteHeadDensitySource; N := N; β := β; a₁ := a₁; a₂ := a₂; t₁ := t₁; t₂ := t₂
  Z₁_base := P₁.physicalZBase β; Z₂_base := P₂.physicalZBase β; V₁ := P₁.physicalVRow β; V₂ := P₂.physicalVRow β
  F₁_base := P₁.physicalFBase; F₂_base := P₂.physicalFBase; L₁ := P₁.physicalLRow; L₂ := P₂.physicalLRow
  Q₁ := P₁.physicalQMat; Q₂ := P₂.physicalQMat
  hZ₁_ne := Complex.ofReal_ne_zero.mpr (ne_of_gt (P₁.physical_emptyPartition_pos hβ hEq₁))
  hZ₂_ne := Complex.ofReal_ne_zero.mpr (ne_of_gt (P₂.physical_emptyPartition_pos hβ hEq₂))
  hF₁_cont := fun τ => by cases τ <;> exact (P₁.capRows_continuousOn hβ ha₁ _ he₁ hEq₁).1
  hF₂_cont := fun τ => by cases τ <;> exact (P₂.capRows_continuousOn hβ ha₂ _ he₂ hEq₂).1
  hL₁_cont := fun τ n => by cases τ <;> exact (P₁.capRows_continuousOn hβ ha₁ _ he₁ hEq₁).2.1 n
  hL₂_cont := fun τ n => by cases τ <;> exact (P₂.capRows_continuousOn hβ ha₂ _ he₂ hEq₂).2.1 n
  hQ₁_cont := fun τ n m => by cases τ <;> exact (P₁.capRows_continuousOn hβ ha₁ _ he₁ hEq₁).2.2 n m
  hQ₂_cont := fun τ n m => by cases τ <;> exact (P₂.capRows_continuousOn hβ ha₂ _ he₂ hEq₂).2.2 n m

/-- **Direct Physical Joint Double-Cap Return** through literal `ReplicaDirac.doubleCapIntegral`. -/
theorem physical_joint_doubleCap_f2_tendsto (P₁ P₂ : PhysicalCoMovingDensityData) (N : ℕ) {β : ℝ} (hβ : 0 < β)
    {a₁ a₂ : ℂ} (ha₁ : 0 < a₁.re) (ha₂ : 0 < a₂.re) (t₁ t₂ : ℝ)
    (he₁ : ContinuousOn P₁.e_canon (Icc (-P₁.a_raw) P₁.a_raw)) (he₂ : ContinuousOn P₂.e_canon (Icc (-P₂.a_raw) P₂.a_raw))
    (hEq₁ : ContinuousOn P₁.E_q (Icc (-P₁.a_raw) P₁.a_raw)) (hEq₂ : ContinuousOn P₂.E_q (Icc (-P₂.a_raw) P₂.a_raw))
    (D₁ D₂ : ℕ → ℕ) (r : ℝ) (hD₁ : Tendsto D₁ atTop atTop) (hD₂ : Tendsto D₂ atTop atTop)
    (hratio : Tendsto (fun k => P₁.toFiniteHeadDensitySource.receivingScale (D₁ k) /
        P₂.toFiniteHeadDensitySource.receivingScale (D₂ k)) atTop (𝓝 r)) :
    let G := physicalJointDoubleCapSource P₁ P₂ N hβ ha₁ ha₂ t₁ t₂ he₁ he₂ hEq₁ hEq₂
    Tendsto (fun k : ℕ => (((P₁.toFiniteHeadDensitySource.receivingScale (D₁ k) : ℝ) : ℂ) ^ 2) *
          (jointModeExpect P₁.I (D₁ k) P₂.I (D₂ k)
              (fun ω₁ ω₂ => -(4 * (N : ℂ)) *
                (ReplicaDirac.doubleCapIntegral (((β / 2 : ℝ) : ℂ) + Complex.I * (t₁ : ℂ)) (β : ℂ) a₁ a₂
                    (fun S T => P₁.physicalTwoPointObs S T (D₁ k) ω₁ / P₁.physicalEmptyObs β (D₁ k) ω₁)
                    (fun S T => P₂.physicalTwoPointObs S T (D₂ k) ω₂ / P₂.physicalEmptyObs β (D₂ k) ω₂) +
                  ReplicaDirac.doubleCapIntegral (((β / 2 : ℝ) : ℂ) + Complex.I * (t₂ : ℂ)) (β : ℂ) a₁ a₂
                    (fun S T => P₁.physicalTwoPointObs S T (D₁ k) ω₁ / P₁.physicalEmptyObs β (D₁ k) ω₁)
                    (fun S T => P₂.physicalTwoPointObs S T (D₂ k) ω₂ / P₂.physicalEmptyObs β (D₂ k) ω₂))) -
            G.f2Base))
      atTop (𝓝 (G.b2Factor₁ + (r : ℂ) ^ 2 * G.b2Factor₂)) := by
  intro G
  refine (G.joint_doubleCap_f2_tendsto D₁ D₂ r hD₁ hD₂ hratio).congr' (Eventually.of_forall fun k => ?_)
  congr 1; congr 1; congr 1; ext ω₁ ω₂
  unfold JointDoubleCapCoMovingSource.f2Obs JointDoubleCapCoMovingSource.capRatioObs JointDoubleCapCoMovingSource.zCap
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hcap_eq : ∀ t : ℝ,
      ReplicaDirac.doubleCapIntegral (((β / 2 : ℝ) : ℂ) + Complex.I * (t : ℂ)) (β : ℂ) a₁ a₂
          (fun S T => (G.factor₁At S T).ownRatio (D₁ k) ω₁) (fun S T => (G.factor₂At S T).ownRatio (D₂ k) ω₂) =
        ReplicaDirac.doubleCapIntegral (((β / 2 : ℝ) : ℂ) + Complex.I * (t : ℂ)) (β : ℂ) a₁ a₂
          (fun S T => P₁.physicalTwoPointObs S T (D₁ k) ω₁ / P₁.physicalEmptyObs β (D₁ k) ω₁)
          (fun S T => P₂.physicalTwoPointObs S T (D₂ k) ω₂ / P₂.physicalEmptyObs β (D₂ k) ω₂) := fun t => by
    unfold ReplicaDirac.doubleCapIntegral; congr 1
    refine intervalIntegral.integral_congr fun u hu => intervalIntegral.integral_congr fun v hv => ?_
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu hv
    have hr₁ := (capMap_spec hβ a₁ t).2 (u, v) ⟨hu, hv⟩; have hr₂ := (capMap_spec hβ a₂ t).2 (u, v) ⟨hu, hv⟩
    have hm₁ := (P₁.physical_ownRatio_eq hβ (lt_of_lt_of_le (by linarith) hr₁.1) (lt_of_lt_of_le (by linarith) hr₁.2) he₁ hEq₁ (D₁ k) ω₁).symm
    have hm₂ := (P₂.physical_ownRatio_eq hβ (lt_of_lt_of_le (by linarith) hr₂.1) (lt_of_lt_of_le (by linarith) hr₂.2) he₂ hEq₂ (D₂ k) ω₂).symm
    dsimp only [G, physicalJointDoubleCapSource, JointDoubleCapCoMovingSource.factor₁At,
      JointDoubleCapCoMovingSource.factor₂At, toPhysicalOwnResponse] at hm₁ hm₂ ⊢
    rw [hm₁, hm₂]
  change -(4 * (N : ℂ)) *
      (ReplicaDirac.doubleCapIntegral (((β / 2 : ℝ) : ℂ) + Complex.I * (t₁ : ℂ)) (β : ℂ) a₁ a₂
          (fun S T => (G.factor₁At S T).ownRatio (D₁ k) ω₁) (fun S T => (G.factor₂At S T).ownRatio (D₂ k) ω₂) +
        ReplicaDirac.doubleCapIntegral (((β / 2 : ℝ) : ℂ) + Complex.I * (t₂ : ℂ)) (β : ℂ) a₁ a₂
          (fun S T => (G.factor₁At S T).ownRatio (D₁ k) ω₁) (fun S T => (G.factor₂At S T).ownRatio (D₂ k) ω₂)) = _
  rw [hcap_eq t₁, hcap_eq t₂]

end PhysicalCoMovingDensityData

/-! ### Section 5: Exact Physical Signed Row `d_n(F)` and Joint Cutoff Compatibility -/

/-- Exact change of variables `x = a_raw cos(ℓ s)` mapping `a_n ∫ f' χ r φ_n dx` to
`-(1/π) √(ℓ W_n / b_n) ∫_0^{π/ℓ} χ(a_raw cos(ℓ s)) sin(b_n s) ∂_s F(s) ds`. -/
theorem physical_signed_row_eq
    {a_raw ℓ W_n : ℝ} {n : ℕ} (ha : 0 < a_raw) (hℓ : 0 < ℓ) (hW : 0 ≤ W_n) (hn : 1 ≤ n)
    {r h_q χ f' : ℝ → ℝ}
    (hr_fac : ∀ s ∈ Ioo (0 : ℝ) (Real.pi / ℓ),
      r (a_raw * Real.cos (ℓ * s)) = (a_raw / (2 * Real.pi)) * h_q (a_raw * Real.cos (ℓ * s)) * Real.sin (ℓ * s))
    (hhq_ne : ∀ s ∈ Ioo (0 : ℝ) (Real.pi / ℓ), h_q (a_raw * Real.cos (ℓ * s)) ≠ 0)
    (hflux_cont : ContinuousOn (fun x => f' x * wardFlux χ r (physicalPhi a_raw h_q n) x) (Icc (-a_raw) a_raw)) :
    let b_n : ℝ := ℓ * (n : ℝ)
    let F_der : ℝ → ℝ := fun s => f' (a_raw * Real.cos (ℓ * s)) * (-(a_raw * ℓ * Real.sin (ℓ * s)))
    modeAmplitude (fun _ => W_n) n * (∫ x in (-a_raw)..a_raw, f' x * wardFlux χ r (physicalPhi a_raw h_q n) x) =
      -(1 / Real.pi) * Real.sqrt (ℓ * W_n / b_n) *
        ∫ s in (0 : ℝ)..(Real.pi / ℓ), χ (a_raw * Real.cos (ℓ * s)) * Real.sin (b_n * s) * F_der s := by
  intro b_n F_der
  have hpiℓ : 0 ≤ Real.pi / ℓ := div_nonneg Real.pi_pos.le hℓ.le
  let g : ℝ → ℝ := fun s => a_raw * Real.cos (ℓ * s)
  let g' : ℝ → ℝ := fun s => -(a_raw * ℓ * Real.sin (ℓ * s))
  have hg_deriv : ∀ s ∈ uIcc (0 : ℝ) (Real.pi / ℓ), HasDerivAt g (g' s) s := fun s _ => by
    have h1 : HasDerivAt (fun u : ℝ => ℓ * u) ℓ s := by simpa using (hasDerivAt_id s).const_mul ℓ
    convert ((Real.hasDerivAt_cos (ℓ * s)).comp s h1).const_mul a_raw using 1; dsimp only [g']; ring
  have hg_img : g '' uIcc (0 : ℝ) (Real.pi / ℓ) ⊆ Icc (-a_raw) a_raw := by
    rintro _ ⟨s, _, rfl⟩; have hc := Real.abs_cos_le_one (ℓ * s); rw [abs_le] at hc; exact ⟨by nlinarith, by nlinarith⟩
  have hsub := intervalIntegral.integral_comp_mul_deriv' (a := (0 : ℝ)) (b := Real.pi / ℓ)
    (f := g) (f' := g') (g := fun x => f' x * wardFlux χ r (physicalPhi a_raw h_q n) x)
    hg_deriv (by unfold g'; fun_prop) (hflux_cont.mono hg_img)
  rw [show g 0 = a_raw by simp [g], show g (Real.pi / ℓ) = -a_raw by simp [g, mul_div_cancel₀ _ hℓ.ne'],
    intervalIntegral.integral_symm (-a_raw) a_raw] at hsub
  have hint_raw : ∫ x in (-a_raw)..a_raw, f' x * wardFlux χ r (physicalPhi a_raw h_q n) x =
      ∫ s in (0 : ℝ)..(Real.pi / ℓ), -(g' s * (f' (g s) * wardFlux χ r (physicalPhi a_raw h_q n) (g s))) := by
    rw [intervalIntegral.integral_neg]
    linarith [hsub, intervalIntegral.integral_congr (a := (0 : ℝ)) (b := Real.pi / ℓ) (μ := volume)
      (f := fun s => ((fun x => f' x * wardFlux χ r (physicalPhi a_raw h_q n) x) ∘ g) s * g' s)
      (g := fun s => g' s * (f' (g s) * wardFlux χ r (physicalPhi a_raw h_q n) (g s))) fun s _ => by dsimp only [Function.comp_apply]; ring]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hpt : ∀ s ∈ Ioo (0 : ℝ) (Real.pi / ℓ),
      -(g' s * (f' (g s) * wardFlux χ r (physicalPhi a_raw h_q n) (g s))) =
        -(2 / ((n : ℝ) * Real.pi)) * (χ (a_raw * Real.cos (ℓ * s)) * Real.sin (b_n * s) * F_der s) := fun s hs => by
    have hsin_pos : 0 < Real.sin (ℓ * s) := Real.sin_pos_of_pos_of_lt_pi (mul_pos hℓ hs.1)
      (by have := mul_lt_mul_of_pos_left hs.2 hℓ; rwa [mul_div_cancel₀ _ hℓ.ne'] at this)
    have hcos_lt : |Real.cos (ℓ * s)| < 1 := by
      rw [abs_lt]; constructor <;> nlinarith [Real.sin_sq_add_cos_sq (ℓ * s), sq_pos_of_pos hsin_pos]
    have hg_mem : g s ∈ Ioo (-a_raw) a_raw := by dsimp only [g]; rw [abs_lt] at hcos_lt; exact ⟨by nlinarith, by nlinarith⟩
    have hcheb : chebyshevU (n - 1) (Real.cos (ℓ * s)) * Real.sin (ℓ * s) = Real.sin (b_n * s) := by
      simpa [show (n : ℝ) * (ℓ * s) = b_n * s by dsimp only [b_n]; ring] using chebyshevU_cos_mul_sin n (ℓ * s) hn
    have hwf : wardFlux χ r (physicalPhi a_raw h_q n) (g s) =
        χ (a_raw * Real.cos (ℓ * s)) * (2 / ((n : ℝ) * Real.pi)) * Real.sin (b_n * s) := by
      simp only [wardFlux, physicalPhi, if_pos hg_mem, show g s / a_raw = Real.cos (ℓ * s) by dsimp only [g]; field_simp [ha.ne']]
      rw [show g s = a_raw * Real.cos (ℓ * s) from rfl, hr_fac s hs]
      have hqne := hhq_ne s hs
      calc χ (a_raw * Real.cos (ℓ * s)) * ((a_raw / (2 * Real.pi)) * h_q (a_raw * Real.cos (ℓ * s)) * Real.sin (ℓ * s)) *
            (4 * chebyshevU (n - 1) (Real.cos (ℓ * s)) / ((n : ℝ) * a_raw * h_q (a_raw * Real.cos (ℓ * s))))
          = χ (a_raw * Real.cos (ℓ * s)) * (2 / ((n : ℝ) * Real.pi)) * (chebyshevU (n - 1) (Real.cos (ℓ * s)) * Real.sin (ℓ * s)) := by
            field_simp [ha.ne', hn_pos.ne', Real.pi_pos.ne', hqne]; ring
        _ = _ := by rw [hcheb]
    rw [hwf]; dsimp only [g, g', F_der]; ring
  have hcongr : ∫ s in (0 : ℝ)..(Real.pi / ℓ), -(g' s * (f' (g s) * wardFlux χ r (physicalPhi a_raw h_q n) (g s))) =
      ∫ s in (0 : ℝ)..(Real.pi / ℓ), -(2 / ((n : ℝ) * Real.pi)) * (χ (a_raw * Real.cos (ℓ * s)) * Real.sin (b_n * s) * F_der s) := by
    rw [intervalIntegral.integral_of_le hpiℓ, intervalIntegral.integral_of_le hpiℓ,
      MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo hpt
  rw [hint_raw, hcongr, intervalIntegral.integral_const_mul, ← mul_assoc]; congr 1
  unfold modeAmplitude
  rw [show ℓ * W_n / b_n = W_n / (n : ℝ) by dsimp only [b_n]; field_simp [hℓ.ne', hn_pos.ne'],
    Real.sqrt_mul hn_pos.le W_n, Real.sqrt_div hW (n : ℝ)]
  field_simp [Real.pi_pos.ne', hn_pos.ne', (Real.sqrt_pos.mpr hn_pos).ne']; rw [Real.sq_sqrt hn_pos.le]; ring

end SixBirdsBH.Replica.Gravitational.ReplicaCoMoving
