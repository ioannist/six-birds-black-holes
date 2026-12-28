import SixBirdsBH.Replica.Gravitational.ReplicaNormalizedCollision
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Parameter-Dependent Physical Co-Moving Source Family

Constructs a single, before-input parameter-dependent physical source family `PhysicalSourceSequence`
indexed by `k : ℕ` (mesh `ℓ k = 1 / (k + 1)`, moving head `H k = b₀ + (k + 2)`, actual finite index
set `I_k = {n : b₀ ≤ ℓ k * n ≤ H k}` including the boundary mode `ℓ k * n = b₀`, and prescribed
determinant weights `W_k(n) = Z_Dir(ℓ k * n)`):

1. `ward_ibp_interior`, `physical_signed_row_interior`, and `physicalQMat_diag_eq_sine_integral_interior`:
   localize Ward integration by parts and the exact diagonal `physicalQMat` sine representation strictly
   to the compact interior support `[a_lo, a_hi] ⊂ (-a_raw, a_raw)`, requiring no endpoint derivatives at
   `±a_raw`.
2. `PhysicalSourceSequence`, `covDerivBound`, and `commonCutoff`: constructs for every `k : ℕ` a single
   smooth (`ContDiff ℝ (⊤ : ℕ∞)`) compact-interior cutoff `χ_k` via `ContDiffBump (0 : ℝ)` simultaneously
   obeying strict interior support `[a_lo k, a_hi k] ⊂ (-a_raw k, a_raw k)`, the canonical-energy preimage
   plateau `e_canon k ⁻¹([1/(k+2), min (k+2) (L_cut k / 2)])`, the expanding `s`-plateau
   `[1/(k+2), min (k+2) (π/(2 ℓ k))]`, and the actual weighted covariance cutoff budget with before-input
   derivative envelope `covDerivBound S k`.
3. `toPhysicalData`: builds `PhysicalCoMovingDensityData` at every `k : ℕ`, deriving positive band
   density floor `r_min k` and `diracX ∘ e_canon` Lipschitz constant `lip_Xe k` directly from
   compactness and interior `C¹` regularity.
4. `integral_window_eq_s_integral`, `diracRho_mul_jac_eq_diracRhoS`, and `diracTail_tendsto_zero`:
   exact `x = a_raw cos(ℓ s)` window change of variables, canonical `E = s²/(2C)` density identity,
   and exponential decay of the deterministic exterior tail above `L_cut k → ∞`.
-/

noncomputable section

namespace SixBirdsBH.Replica.Gravitational.ReplicaCoMoving

open Filter Topology MeasureTheory Set
open scoped BigOperators

/-! ### Section 1: Interior-Localized Ward IBP, Signed Row, and Diagonal `physicalQMat` Identity -/

section InteriorLocalization

namespace PhysicalCoMovingDensityData

/-- Zero-extended product `f' * wardFlux` is continuous on `[-a_raw, a_raw]` whenever `f'` is
continuous on the compact interior support `[a_lo, a_hi]` where `χ` is supported. -/
lemma continuousOn_mul_wardFlux_of_interior (P : PhysicalCoMovingDensityData) {n : ℕ} (hn : 1 ≤ n)
    {f' : ℝ → ℝ} (hf' : ContinuousOn f' (Icc P.a_lo P.a_hi)) :
    ContinuousOn (fun x => (if x ∈ Icc P.a_lo P.a_hi then f' x else 0) *
      wardFlux P.χ P.r (physicalPhi P.a_raw P.h_q n) x) (Icc (-P.a_raw) P.a_raw) := by
  set F : ℝ → ℝ := fun x => (if x ∈ Icc P.a_lo P.a_hi then f' x else 0) *
    wardFlux P.χ P.r (physicalPhi P.a_raw P.h_q n) x
  have hwf_c := P.wardFlux_continuousOn hn
  have hsub : Icc P.a_lo P.a_hi ⊆ Icc (-P.a_raw) P.a_raw := fun z hz => ⟨le_trans P.ha_lo.le hz.1, le_trans hz.2 P.ha_hi.le⟩
  have hF_in : ContinuousOn F (Icc P.a_lo P.a_hi) := (hf'.mul (hwf_c.mono hsub)).congr fun x hx => by dsimp only [F]; rw [if_pos hx]; rfl
  have hF_left : ContinuousOn F (Icc (-P.a_raw) P.a_lo) := continuousOn_const.congr fun x hx => by dsimp only [F]; rw [P.wardFlux_eq_zero_off_band n (fun h => not_lt_of_ge hx.2 h.1), mul_zero]
  have hF_right : ContinuousOn F (Icc P.a_hi P.a_raw) := continuousOn_const.congr fun x hx => by dsimp only [F]; rw [P.wardFlux_eq_zero_off_band n (fun h => not_lt_of_ge hx.1 h.2), mul_zero]
  have hL_in : ContinuousOn F (Icc (-P.a_raw) P.a_hi) := by rw [(Set.Icc_union_Icc_eq_Icc P.ha_lo.le P.ha_lo_hi.le).symm]; exact hF_left.union_of_isClosed hF_in isClosed_Icc isClosed_Icc
  rw [(Set.Icc_union_Icc_eq_Icc (P.ha_lo.trans P.ha_lo_hi).le P.ha_hi.le).symm]
  exact hL_in.union_of_isClosed hF_right isClosed_Icc isClosed_Icc

/-- **Interior-Localized Ward Integration by Parts:**
requires `HasDerivAt f (f' x) x` and `ContinuousOn f' (Icc P.a_lo P.a_hi)` ONLY on the compact
interior support `[a_lo, a_hi] ⊂ (-a_raw, a_raw)` of `P.χ`, with no endpoint derivatives at `±a_raw`. -/
theorem ward_ibp_interior (P : PhysicalCoMovingDensityData) {n : ℕ} (hn : n ∈ P.I)
    {f f' : ℝ → ℝ}
    (hf : ∀ x ∈ Icc P.a_lo P.a_hi, HasDerivAt f (f' x) x)
    (hf'_cont : ContinuousOn f' (Icc P.a_lo P.a_hi)) :
    ∫ x in (-P.a_raw)..P.a_raw, f x * (physicalQn P.a_raw P.r P.h_q P.χ n x * P.r x) =
      ∫ x in (-P.a_raw)..P.a_raw,
        (if x ∈ Icc P.a_lo P.a_hi then f' x else 0) * wardFlux P.χ P.r (physicalPhi P.a_raw P.h_q n) x := by
  have hn1 : 1 ≤ n := P.hI_pos n hn
  have hsub : Icc P.a_lo P.a_hi ⊆ Icc (-P.a_raw) P.a_raw := fun z hz => ⟨le_trans P.ha_lo.le hz.1, le_trans hz.2 P.ha_hi.le⟩
  have hqr_c : ContinuousOn (fun x => physicalQn P.a_raw P.r P.h_q P.χ n x * P.r x) (Icc (-P.a_raw) P.a_raw) := (P.physicalQn_continuousOn hn1).mul P.hr_cont
  have hf_c : ContinuousOn f (Icc P.a_lo P.a_hi) := fun x hx => (hf x hx).continuousAt.continuousWithinAt
  set gL : ℝ → ℝ := fun x => f x * (physicalQn P.a_raw P.r P.h_q P.χ n x * P.r x)
  set gR : ℝ → ℝ := fun x => (if x ∈ Icc P.a_lo P.a_hi then f' x else 0) * wardFlux P.χ P.r (physicalPhi P.a_raw P.h_q n) x
  have hgL_L_zero : ∀ x ∈ Ioo (-P.a_raw) P.a_lo, gL x = 0 := fun x hx => by simp [gL, P.physicalQn_eq_zero_off_band n (fun h => not_lt_of_ge h.1 hx.2)]
  have hgL_R_zero : ∀ x ∈ Ioo P.a_hi P.a_raw, gL x = 0 := fun x hx => by simp [gL, P.physicalQn_eq_zero_off_band n (fun h => not_lt_of_ge h.2 hx.1)]
  have hii_zero : ∀ {a b : ℝ}, a ≤ b → (∀ x ∈ Ioo a b, gL x = 0) → IntervalIntegrable gL volume a b ∧ ∫ x in a..b, gL x = 0 := fun {a b} hab h0 => by
    have hint_oc : IntegrableOn gL (Ioc a b) volume := ((integrableOn_zero (μ := volume) (s := Ioo a b)).congr_fun (fun x hx => (h0 x hx).symm) measurableSet_Ioo).congr_set_ae MeasureTheory.Ioo_ae_eq_Ioc.symm
    refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr hint_oc, ?_⟩
    rw [intervalIntegral.integral_of_le hab, MeasureTheory.integral_Ioc_eq_integral_Ioo]; exact setIntegral_eq_zero_of_forall_eq_zero h0
  have hL1 := hii_zero P.ha_lo.le hgL_L_zero; have hR1 := hii_zero P.ha_hi.le hgL_R_zero
  have hM1 : IntervalIntegrable gL volume P.a_lo P.a_hi := (hf_c.mul (hqr_c.mono hsub)).intervalIntegrable_of_Icc P.ha_lo_hi.le
  have hLHS : ∫ x in (-P.a_raw)..P.a_raw, gL x = ∫ x in P.a_lo..P.a_hi, gL x := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hL1.1.trans hM1) hR1.1, ← intervalIntegral.integral_add_adjacent_intervals hL1.1 hM1, hL1.2, hR1.2, zero_add, add_zero]
  have hgR_c := P.continuousOn_mul_wardFlux_of_interior hn1 hf'_cont
  have hR_int : ∀ a b, -P.a_raw ≤ a → a ≤ b → b ≤ P.a_raw → IntervalIntegrable gR volume a b := fun a b ha hab hb => (hgR_c.mono (Icc_subset_Icc ha hb)).intervalIntegrable_of_Icc hab
  have hgR_L : ∫ x in (-P.a_raw)..P.a_lo, gR x = 0 := by rw [intervalIntegral.integral_of_le P.ha_lo.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]; exact setIntegral_eq_zero_of_forall_eq_zero fun x hx => by simp [gR, P.wardFlux_eq_zero_off_band n (fun h => not_lt_of_ge hx.2.le h.1)]
  have hgR_R : ∫ x in P.a_hi..P.a_raw, gR x = 0 := by rw [intervalIntegral.integral_of_le P.ha_hi.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]; exact setIntegral_eq_zero_of_forall_eq_zero fun x hx => by simp [gR, P.wardFlux_eq_zero_off_band n (fun h => not_lt_of_ge hx.1.le h.2)]
  have hRHS : ∫ x in (-P.a_raw)..P.a_raw, gR x = ∫ x in P.a_lo..P.a_hi, f' x * wardFlux P.χ P.r (physicalPhi P.a_raw P.h_q n) x := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hR_int _ _ le_rfl (P.ha_lo.trans P.ha_lo_hi).le P.ha_hi.le) (hR_int _ _ (P.ha_lo.trans P.ha_lo_hi).le P.ha_hi.le le_rfl),
      ← intervalIntegral.integral_add_adjacent_intervals (hR_int _ _ le_rfl P.ha_lo.le (P.ha_lo_hi.trans P.ha_hi).le) (hR_int _ _ P.ha_lo.le P.ha_lo_hi.le P.ha_hi.le), hgR_L, hgR_R, zero_add, add_zero]
    exact intervalIntegral.integral_congr fun x hx => by rw [Set.uIcc_of_le P.ha_lo_hi.le] at hx; dsimp only [gR]; rw [if_pos hx]
  rw [hLHS, hRHS]
  have hprod : ∀ x ∈ uIcc P.a_lo P.a_hi, HasDerivAt (fun t => f t * wardFlux P.χ P.r (physicalPhi P.a_raw P.h_q n) t) (f' x * wardFlux P.χ P.r (physicalPhi P.a_raw P.h_q n) x + f x * (-(physicalQn P.a_raw P.r P.h_q P.χ n x * P.r x))) x := fun x hx => by
    rw [Set.uIcc_of_le P.ha_lo_hi.le] at hx; exact (hf x hx).mul (P.hasDerivAt_wardFlux_closed hn1 (hsub hx))
  have hint1 : IntervalIntegrable (fun x => f' x * wardFlux P.χ P.r (physicalPhi P.a_raw P.h_q n) x) volume P.a_lo P.a_hi := (hf'_cont.mul ((P.wardFlux_continuousOn hn1).mono hsub)).intervalIntegrable_of_Icc P.ha_lo_hi.le
  have hint2 : IntervalIntegrable (fun x => f x * (-(physicalQn P.a_raw P.r P.h_q P.χ n x * P.r x))) volume P.a_lo P.a_hi := by simpa [mul_neg] using hM1.neg
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hprod (hint1.add hint2); rw [intervalIntegral.integral_add hint1 hint2] at hftc
  have hbdry : f P.a_hi * wardFlux P.χ P.r (physicalPhi P.a_raw P.h_q n) P.a_hi - f P.a_lo * wardFlux P.χ P.r (physicalPhi P.a_raw P.h_q n) P.a_lo = 0 := by
    rw [P.wardFlux_eq_zero_off_band n (fun h => lt_irrefl _ h.2), P.wardFlux_eq_zero_off_band n (fun h => lt_irrefl _ h.1)]; ring
  rw [hbdry] at hftc
  have hneg : ∫ x in P.a_lo..P.a_hi, f x * (-(physicalQn P.a_raw P.r P.h_q P.χ n x * P.r x)) = -(∫ x in P.a_lo..P.a_hi, gL x) := by
    rw [← intervalIntegral.integral_neg]; exact intervalIntegral.integral_congr fun x _ => by dsimp only [gL]; ring
  linarith

/-- **Interior-Localized Physical Signed Row `d_n(f)`:**
combines `ward_ibp_interior` with `physical_signed_row_eq` requiring differentiability of `f` ONLY
on the compact interior support `[a_lo, a_hi]`. -/
theorem physical_signed_row_interior (P : PhysicalCoMovingDensityData)
    {ℓ : ℝ} {n : P.I} (hℓ : 0 < ℓ) (hW : 0 ≤ P.W n.1)
    (hr_fac : ∀ s ∈ Ioo (0 : ℝ) (Real.pi / ℓ),
      P.r (P.a_raw * Real.cos (ℓ * s)) = (P.a_raw / (2 * Real.pi)) * P.h_q (P.a_raw * Real.cos (ℓ * s)) * Real.sin (ℓ * s))
    (hhq_ne : ∀ s ∈ Ioo (0 : ℝ) (Real.pi / ℓ), P.h_q (P.a_raw * Real.cos (ℓ * s)) ≠ 0)
    {f f' : ℝ → ℝ}
    (hf : ∀ x ∈ Icc P.a_lo P.a_hi, HasDerivAt f (f' x) x)
    (hf'_cont : ContinuousOn f' (Icc P.a_lo P.a_hi)) :
    let b_n : ℝ := ℓ * (n.1 : ℝ)
    let f'_ext : ℝ → ℝ := fun x => if x ∈ Icc P.a_lo P.a_hi then f' x else 0
    modeAmplitude P.W n.1 * (∫ x in (-P.a_raw)..P.a_raw, f x * (physicalQn P.a_raw P.r P.h_q P.χ n.1 x * P.r x)) =
      -(1 / Real.pi) * Real.sqrt (ℓ * P.W n.1 / b_n) *
        ∫ s in (0 : ℝ)..(Real.pi / ℓ),
          P.χ (P.a_raw * Real.cos (ℓ * s)) * Real.sin (b_n * s) *
            (f'_ext (P.a_raw * Real.cos (ℓ * s)) * (-(P.a_raw * ℓ * Real.sin (ℓ * s)))) := by
  intro b_n f'_ext
  rw [P.ward_ibp_interior n.2 hf hf'_cont,
    show modeAmplitude P.W n.1 = modeAmplitude (fun _ => P.W n.1) n.1 from rfl]
  exact physical_signed_row_eq P.ha_raw hℓ hW (P.hI_pos n.1 n.2) hr_fac hhq_ne
    (P.continuousOn_mul_wardFlux_of_interior (P.hI_pos n.1 n.2) hf'_cont)

end PhysicalCoMovingDensityData

/-- Derivative of `diracX C E = cosh(2π √(2 C E))` at any `E > 0`, together with the sharp ratio
bound `|X'(E)| / X(E) ≤ 4 π² C`. -/
lemma hasDerivAt_diracX {C E : ℝ} (hC : 0 < C) (hE : 0 < E) :
    HasDerivAt (diracX C) (2 * Real.pi * Real.sinh (2 * Real.pi * Real.sqrt (2 * C * E)) *
      (C / Real.sqrt (2 * C * E))) E := by
  have h2CE : 0 < 2 * C * E := by positivity
  have harg : HasDerivAt (fun u : ℝ => 2 * Real.pi * Real.sqrt (2 * C * u))
      (2 * Real.pi * (C / Real.sqrt (2 * C * E))) E := by
    have h1 : HasDerivAt (fun u : ℝ => 2 * C * u) (2 * C) E := by simpa using (hasDerivAt_id E).const_mul (2 * C)
    have h2 : HasDerivAt (fun u : ℝ => Real.sqrt (2 * C * u)) (1 / (2 * Real.sqrt (2 * C * E)) * (2 * C)) E :=
      (Real.hasDerivAt_sqrt h2CE.ne').comp E h1
    convert h2.const_mul (2 * Real.pi) using 1
    field_simp [(Real.sqrt_pos.mpr h2CE).ne']
  have hc : HasDerivAt (fun u => Real.cosh (2 * Real.pi * Real.sqrt (2 * C * u)))
      (Real.sinh (2 * Real.pi * Real.sqrt (2 * C * E)) * (2 * Real.pi * (C / Real.sqrt (2 * C * E)))) E :=
    (Real.hasDerivAt_cosh _).comp E harg
  exact hc.congr_deriv (by ring)

lemma diracX_deriv_div_le {C E : ℝ} (hC : 0 < C) (hE : 0 < E) :
    0 ≤ 2 * Real.pi * Real.sinh (2 * Real.pi * Real.sqrt (2 * C * E)) * (C / Real.sqrt (2 * C * E)) ∧
    2 * Real.pi * Real.sinh (2 * Real.pi * Real.sqrt (2 * C * E)) * (C / Real.sqrt (2 * C * E)) ≤
      4 * Real.pi ^ 2 * C * diracX C E := by
  set u : ℝ := 2 * Real.pi * Real.sqrt (2 * C * E)
  have hu_pos : 0 < u := by positivity
  have hsh_nn : 0 ≤ Real.sinh u := Real.sinh_nonneg_iff.mpr hu_pos.le
  have hX_eq : diracX C E = Real.cosh u := rfl
  have hth_le : Real.sinh u ≤ u * Real.cosh u := by
    have hmono : MonotoneOn (fun t : ℝ => t * Real.cosh t - Real.sinh t) (Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop : Continuous _).continuousOn
        (by fun_prop : Differentiable ℝ _).differentiableOn fun t ht => by
          have hd : HasDerivAt (fun y : ℝ => y * Real.cosh y - Real.sinh y) (t * Real.sinh t) t := by
            convert (((hasDerivAt_id t).mul (Real.hasDerivAt_cosh t)).sub (Real.hasDerivAt_sinh t)) using 1
            simp only [id]; ring
          rw [hd.deriv]; exact mul_nonneg (interior_subset ht) (Real.sinh_nonneg_iff.mpr (interior_subset ht))
    have h0 := hmono Set.self_mem_Ici hu_pos.le hu_pos.le
    simp only [zero_mul, Real.sinh_zero, sub_self] at h0; linarith
  refine ⟨by positivity, ?_⟩
  rw [hX_eq]
  have hr : 0 < Real.sqrt (2 * C * E) := Real.sqrt_pos.mpr (by positivity)
  calc 2 * Real.pi * Real.sinh u * (C / Real.sqrt (2 * C * E))
      ≤ 2 * Real.pi * (u * Real.cosh u) * (C / Real.sqrt (2 * C * E)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hth_le (by positivity)) (by positivity)
    _ = 4 * Real.pi ^ 2 * C * Real.cosh u := by dsimp only [u]; field_simp [hr.ne']; ring

/-- **Interior-Localized Diagonal `physicalQMat` Sine Identity:**
derives the exact diagonal `physicalQMat` sine representation requiring differentiability of
`e_canon` and `E_q` ONLY on the compact interior support `[a_lo, a_hi]`. -/
theorem physicalQMat_diag_eq_sine_integral_interior (P : PhysicalCoMovingDensityData)
    {ℓ S T : ℝ} {n : P.I} (hℓ : 0 < ℓ) (hS : 0 < S) (hT : 0 < T) (hW : 0 ≤ P.W n.1)
    (he_c : ContinuousOn P.e_canon (Icc (-P.a_raw) P.a_raw))
    (hE_c : ContinuousOn P.E_q (Icc (-P.a_raw) P.a_raw))
    (hr_fac : ∀ s ∈ Ioo (0 : ℝ) (Real.pi / ℓ),
      P.r (P.a_raw * Real.cos (ℓ * s)) = (P.a_raw / (2 * Real.pi)) * P.h_q (P.a_raw * Real.cos (ℓ * s)) * Real.sin (ℓ * s))
    (hhq_ne : ∀ s ∈ Ioo (0 : ℝ) (Real.pi / ℓ), P.h_q (P.a_raw * Real.cos (ℓ * s)) ≠ 0)
    (he_pos : ∀ x ∈ Icc P.a_lo P.a_hi, 0 < P.e_canon x)
    (he_C1 : ContDiffOn ℝ 1 P.e_canon (Ioo (-P.a_raw) P.a_raw))
    (hE_C1 : ContDiffOn ℝ 1 P.E_q (Ioo (-P.a_raw) P.a_raw)) :
    let b_n : ℝ := ℓ * (n.1 : ℝ)
    let fDerS : ℝ → ℝ → ℝ → ℝ := fun γ p s =>
      (if P.a_raw * Real.cos (ℓ * s) ∈ Icc P.a_lo P.a_hi then
        deriv (fun u => Real.exp (-γ * diracX P.C (P.e_canon u) - p * P.E_q u)) (P.a_raw * Real.cos (ℓ * s)) else 0) *
        (-(P.a_raw * ℓ * Real.sin (ℓ * s)))
    P.physicalQMat (S : ℂ) (T : ℂ) n n =
      (((1 / Real.pi ^ 2) * (Real.pi / (2 * P.C)) *
        ∫ γ in Ioi (0 : ℝ), (ℓ * P.W n.1 / b_n) *
          (∫ s in (0 : ℝ)..(Real.pi / ℓ), P.χ (P.a_raw * Real.cos (ℓ * s)) * Real.sin (b_n * s) * fDerS γ S s) *
          (∫ r in (0 : ℝ)..(Real.pi / ℓ), P.χ (P.a_raw * Real.cos (ℓ * r)) * Real.sin (b_n * r) * fDerS γ T r) : ℝ) : ℂ) := by
  intro b_n fDerS; have ha_le : -P.a_raw ≤ P.a_raw := by linarith [P.ha_raw]
  let qr : ℝ → ℝ := fun x => physicalQn P.a_raw P.r P.h_q P.χ n.1 x * P.r x
  let a_n : ℝ := modeAmplitude P.W n.1
  have hq_c : ContinuousOn qr (Icc (-P.a_raw) P.a_raw) := (P.physicalQn_continuousOn (P.hI_pos n.1 n.2)).mul P.hr_cont
  have hQ_real : P.physicalQMat (S : ℂ) (T : ℂ) n n = ((a_n * a_n * ∫ x in (-P.a_raw)..P.a_raw, ∫ y in (-P.a_raw)..P.a_raw, diracBareKernel P.C (P.e_canon x) (P.e_canon y) * Real.exp (-S * P.E_q x - T * P.E_q y) * qr x * qr y : ℝ) : ℂ) := by
    unfold PhysicalCoMovingDensityData.physicalQMat PhysicalCoMovingDensityData.physicalKww
    rw [Complex.ofReal_mul, Complex.ofReal_mul]; congr 1; simp_rw [intervalIntegral.integral_of_le ha_le]
    rw [show ((∫ x in Ioc (-P.a_raw) P.a_raw, ∫ y in Ioc (-P.a_raw) P.a_raw, diracBareKernel P.C (P.e_canon x) (P.e_canon y) * Real.exp (-S * P.E_q x - T * P.E_q y) * qr x * qr y : ℝ) : ℂ) = ∫ x in Ioc (-P.a_raw) P.a_raw, ((∫ y in Ioc (-P.a_raw) P.a_raw, diracBareKernel P.C (P.e_canon x) (P.e_canon y) * Real.exp (-S * P.E_q x - T * P.E_q y) * qr x * qr y : ℝ) : ℂ) by simpa using (_root_.integral_ofReal (𝕜 := ℂ) (f := fun x => ∫ y in Ioc (-P.a_raw) P.a_raw, diracBareKernel P.C (P.e_canon x) (P.e_canon y) * Real.exp (-S * P.E_q x - T * P.E_q y) * qr x * qr y) (μ := volume.restrict (Ioc (-P.a_raw) P.a_raw))).symm]
    refine setIntegral_congr_fun measurableSet_Ioc fun x _ => ?_
    rw [show ((∫ y in Ioc (-P.a_raw) P.a_raw, diracBareKernel P.C (P.e_canon x) (P.e_canon y) * Real.exp (-S * P.E_q x - T * P.E_q y) * qr x * qr y : ℝ) : ℂ) = ∫ y in Ioc (-P.a_raw) P.a_raw, ((diracBareKernel P.C (P.e_canon x) (P.e_canon y) * Real.exp (-S * P.E_q x - T * P.E_q y) * qr x * qr y : ℝ) : ℂ) by simpa using (_root_.integral_ofReal (𝕜 := ℂ) (f := fun y => diracBareKernel P.C (P.e_canon x) (P.e_canon y) * Real.exp (-S * P.E_q x - T * P.E_q y) * qr x * qr y) (μ := volume.restrict (Ioc (-P.a_raw) P.a_raw))).symm]
    exact setIntegral_congr_fun measurableSet_Ioc fun y _ => by dsimp only [qr]; push_cast; rfl
  rw [hQ_real]; congr 1
  let fγ : ℝ → ℝ → ℝ → ℝ := fun γ p x => Real.exp (-γ * diracX P.C (P.e_canon x) - p * P.E_q x)
  have hf_exp : ∀ x y : ℝ, diracBareKernel P.C (P.e_canon x) (P.e_canon y) * Real.exp (-S * P.E_q x - T * P.E_q y) * qr x * qr y = (Real.pi / (2 * P.C)) * ∫ γ in Ioi (0 : ℝ), (fγ γ S x * qr x) * (fγ γ T y * qr y) := fun x y => by
    rw [← laplace_diracBareKernel_repr P.hC, show (Real.pi / (2 * P.C) * ∫ γ in Ioi (0 : ℝ), Real.exp (-γ * diracX P.C (P.e_canon x)) * Real.exp (-γ * diracX P.C (P.e_canon y))) * Real.exp (-S * P.E_q x - T * P.E_q y) * qr x * qr y = (Real.pi / (2 * P.C)) * ((Real.exp (-S * P.E_q x - T * P.E_q y) * qr x * qr y) * ∫ γ in Ioi (0 : ℝ), Real.exp (-γ * diracX P.C (P.e_canon x)) * Real.exp (-γ * diracX P.C (P.e_canon y))) by ring, ← integral_const_mul]
    congr 1; refine setIntegral_congr_fun measurableSet_Ioi fun γ _ => ?_; dsimp only [fγ]
    have hs : ∀ u v w : ℝ, Real.exp (u - v * w) = Real.exp u * Real.exp (-v * w) := fun u v w => by rw [show u - v * w = u + (-v * w) by ring, Real.exp_add]
    rw [hs (-S * P.E_q x) T (P.E_q y), hs (-γ * diracX P.C (P.e_canon x)) S (P.E_q x), hs (-γ * diracX P.C (P.e_canon y)) T (P.E_q y)]; ring
  rcases isCompact_Icc.exists_bound_of_continuousOn hq_c with ⟨Mq, hMq⟩; rcases isCompact_Icc.exists_bound_of_continuousOn hE_c with ⟨ME, hME⟩
  set B_bnd : ℝ := max Mq 0 ^ 2 * Real.exp ((S + T) * max ME 0)
  have hFub_prod : Integrable (fun q : (ℝ × ℝ) × ℝ => (fγ q.2 S q.1.1 * qr q.1.1) * (fγ q.2 T q.1.2 * qr q.1.2)) (((volume.restrict (Ioc (-P.a_raw) P.a_raw)).prod (volume.restrict (Ioc (-P.a_raw) P.a_raw))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    have hmaj : Integrable (fun q : (ℝ × ℝ) × ℝ => (1 : ℝ) * (B_bnd * Real.exp (-2 * q.2))) (((volume.restrict (Ioc (-P.a_raw) P.a_raw)).prod (volume.restrict (Ioc (-P.a_raw) P.a_raw))).prod (volume.restrict (Ioi (0 : ℝ)))) := (integrable_const (1 : ℝ)).mul_prod ((laplace_inv_add_exact (by norm_num : (0 : ℝ) < 2)).1.const_mul B_bnd)
    have hmeas : AEStronglyMeasurable (fun q : (ℝ × ℝ) × ℝ => (fγ q.2 S q.1.1 * qr q.1.1) * (fγ q.2 T q.1.2 * qr q.1.2)) (((volume.restrict (Ioc (-P.a_raw) P.a_raw)).prod (volume.restrict (Ioc (-P.a_raw) P.a_raw))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
      rw [Measure.prod_restrict, Measure.prod_restrict]
      have hf_c : ∀ p : ℝ, ContinuousOn (fun u : ℝ × ℝ => fγ u.2 p u.1) (Icc (-P.a_raw) P.a_raw ×ˢ univ) := fun p => Real.continuous_exp.comp_continuousOn ((continuousOn_snd.neg.mul ((continuous_diracX P.C).comp_continuousOn (he_c.comp continuousOn_fst fun _ h => h.1))).sub (continuousOn_const.mul (hE_c.comp continuousOn_fst fun _ h => h.1)))
      have hc : ContinuousOn (fun q : (ℝ × ℝ) × ℝ => (fγ q.2 S q.1.1 * qr q.1.1) * (fγ q.2 T q.1.2 * qr q.1.2)) ((Icc (-P.a_raw) P.a_raw ×ˢ Icc (-P.a_raw) P.a_raw) ×ˢ univ) :=
        (((hf_c S).comp (by fun_prop : Continuous fun q : (ℝ × ℝ) × ℝ => (q.1.1, q.2)).continuousOn fun _ h => ⟨h.1.1, trivial⟩).mul (hq_c.comp (by fun_prop : Continuous fun q : (ℝ × ℝ) × ℝ => q.1.1).continuousOn fun _ h => h.1.1)).mul
        (((hf_c T).comp (by fun_prop : Continuous fun q : (ℝ × ℝ) × ℝ => (q.1.2, q.2)).continuousOn fun _ h => ⟨h.1.2, trivial⟩).mul (hq_c.comp (by fun_prop : Continuous fun q : (ℝ × ℝ) × ℝ => q.1.2).continuousOn fun _ h => h.1.2))
      exact (hc.aestronglyMeasurable ((measurableSet_Icc.prod measurableSet_Icc).prod MeasurableSet.univ)).mono_measure (Measure.restrict_mono (Set.prod_mono (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self) (Set.subset_univ _)) le_rfl)
    refine hmaj.mono' hmeas ?_; rw [Measure.prod_restrict, Measure.prod_restrict]
    filter_upwards [ae_restrict_mem ((measurableSet_Ioc.prod measurableSet_Ioc).prod measurableSet_Ioi)] with q hq
    have hx := Ioc_subset_Icc_self hq.1.1; have hy := Ioc_subset_Icc_self hq.1.2; have hγ : 0 < q.2 := hq.2
    have hqx : |qr q.1.1| ≤ max Mq 0 := le_trans (by simpa [Real.norm_eq_abs] using hMq _ hx) (le_max_left _ _)
    have hqy : |qr q.1.2| ≤ max Mq 0 := le_trans (by simpa [Real.norm_eq_abs] using hMq _ hy) (le_max_left _ _)
    have hEx : -max ME 0 ≤ P.E_q q.1.1 := by have h := hME _ hx; rw [Real.norm_eq_abs, abs_le] at h; linarith [le_max_left ME 0]
    have hEy : -max ME 0 ≤ P.E_q q.1.2 := by have h := hME _ hy; rw [Real.norm_eq_abs, abs_le] at h; linarith [le_max_left ME 0]
    have hX1 := one_le_diracX P.C (P.e_canon q.1.1); have hX2 := one_le_diracX P.C (P.e_canon q.1.2)
    rw [Real.norm_eq_abs, abs_mul (a := fγ q.2 S q.1.1 * qr q.1.1), abs_mul (a := fγ q.2 S q.1.1), abs_mul (a := fγ q.2 T q.1.2), abs_of_nonneg (Real.exp_pos _).le, abs_of_nonneg (Real.exp_pos _).le, one_mul]
    have hexp : fγ q.2 S q.1.1 * fγ q.2 T q.1.2 ≤ Real.exp ((S + T) * max ME 0) * Real.exp (-2 * q.2) := by dsimp only [fγ]; rw [← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
    calc fγ q.2 S q.1.1 * |qr q.1.1| * (fγ q.2 T q.1.2 * |qr q.1.2|) = (fγ q.2 S q.1.1 * fγ q.2 T q.1.2) * (|qr q.1.1| * |qr q.1.2|) := by ring
      _ ≤ (Real.exp ((S + T) * max ME 0) * Real.exp (-2 * q.2)) * (max Mq 0 * max Mq 0) := mul_le_mul hexp (mul_le_mul hqx hqy (abs_nonneg _) (le_max_right _ _)) (by positivity) (by positivity)
      _ = B_bnd * Real.exp (-2 * q.2) := by dsimp only [B_bnd]; ring
  have hswap : ∫ x in (-P.a_raw)..P.a_raw, ∫ y in (-P.a_raw)..P.a_raw, diracBareKernel P.C (P.e_canon x) (P.e_canon y) * Real.exp (-S * P.E_q x - T * P.E_q y) * qr x * qr y = (Real.pi / (2 * P.C)) * ∫ γ in Ioi (0 : ℝ), (∫ x in (-P.a_raw)..P.a_raw, fγ γ S x * qr x) * (∫ y in (-P.a_raw)..P.a_raw, fγ γ T y * qr y) := by
    simp_rw [hf_exp, intervalIntegral.integral_const_mul]; congr 1; simp_rw [intervalIntegral.integral_of_le ha_le]
    rw [← MeasureTheory.integral_prod (f := fun p : ℝ × ℝ => ∫ γ in Ioi (0 : ℝ), (fγ γ S p.1 * qr p.1) * (fγ γ T p.2 * qr p.2)) (by simpa [Function.uncurry] using hFub_prod.integral_prod_left), MeasureTheory.integral_integral_swap hFub_prod]
    exact setIntegral_congr_fun measurableSet_Ioi fun γ _ => MeasureTheory.integral_prod_mul (fun x => fγ γ S x * qr x) (fun y => fγ γ T y * qr y)
  have hpullL : a_n * a_n * ((Real.pi / (2 * P.C)) * ∫ γ in Ioi (0 : ℝ), (∫ x in (-P.a_raw)..P.a_raw, fγ γ S x * qr x) * (∫ y in (-P.a_raw)..P.a_raw, fγ γ T y * qr y)) = (Real.pi / (2 * P.C)) * ∫ γ in Ioi (0 : ℝ), (a_n * ∫ x in (-P.a_raw)..P.a_raw, fγ γ S x * qr x) * (a_n * ∫ y in (-P.a_raw)..P.a_raw, fγ γ T y * qr y) := by
    rw [mul_left_comm (a_n * a_n), ← integral_const_mul]; congr 1; exact setIntegral_congr_fun measurableSet_Ioi fun _ _ => by ring
  have hpullR : (1 / Real.pi ^ 2) * (Real.pi / (2 * P.C)) * ∫ γ in Ioi (0 : ℝ), (ℓ * P.W n.1 / b_n) * (∫ s in (0 : ℝ)..(Real.pi / ℓ), P.χ (P.a_raw * Real.cos (ℓ * s)) * Real.sin (b_n * s) * fDerS γ S s) * (∫ r in (0 : ℝ)..(Real.pi / ℓ), P.χ (P.a_raw * Real.cos (ℓ * r)) * Real.sin (b_n * r) * fDerS γ T r) = (Real.pi / (2 * P.C)) * ∫ γ in Ioi (0 : ℝ), (1 / Real.pi ^ 2) * ((ℓ * P.W n.1 / b_n) * (∫ s in (0 : ℝ)..(Real.pi / ℓ), P.χ (P.a_raw * Real.cos (ℓ * s)) * Real.sin (b_n * s) * fDerS γ S s) * (∫ r in (0 : ℝ)..(Real.pi / ℓ), P.χ (P.a_raw * Real.cos (ℓ * r)) * Real.sin (b_n * r) * fDerS γ T r)) := by
    rw [integral_const_mul]; ring
  rw [hswap, hpullL, hpullR]; congr 1
  have hband_open : Icc P.a_lo P.a_hi ⊆ Ioo (-P.a_raw) P.a_raw := fun x hx => ⟨lt_of_lt_of_le P.ha_lo hx.1, lt_of_le_of_lt hx.2 P.ha_hi⟩
  have hfe_deriv : ∀ x ∈ Icc P.a_lo P.a_hi, HasDerivAt P.e_canon (deriv P.e_canon x) x := fun x hx => ((he_C1.differentiableOn (by norm_num) x (hband_open hx)).differentiableAt (isOpen_Ioo.mem_nhds (hband_open hx))).hasDerivAt
  have hfE_deriv : ∀ x ∈ Icc P.a_lo P.a_hi, HasDerivAt P.E_q (deriv P.E_q x) x := fun x hx => ((hE_C1.differentiableOn (by norm_num) x (hband_open hx)).differentiableAt (isOpen_Ioo.mem_nhds (hband_open hx))).hasDerivAt
  have hfe'_c : ContinuousOn (deriv P.e_canon) (Icc P.a_lo P.a_hi) := (he_C1.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl).mono hband_open
  have hfE'_c : ContinuousOn (deriv P.E_q) (Icc P.a_lo P.a_hi) := (hE_C1.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl).mono hband_open
  refine setIntegral_congr_fun measurableSet_Ioi fun γ (_hγ : 0 < γ) => ?_
  have h1D : ∀ p : ℝ, a_n * ∫ x in (-P.a_raw)..P.a_raw, fγ γ p x * qr x = -(1 / Real.pi) * Real.sqrt (ℓ * P.W n.1 / b_n) * ∫ s in (0 : ℝ)..(Real.pi / ℓ), P.χ (P.a_raw * Real.cos (ℓ * s)) * Real.sin (b_n * s) * fDerS γ p s := fun p => by
    have hfd : ∀ x ∈ Icc P.a_lo P.a_hi, HasDerivAt (fγ γ p) (deriv (fγ γ p) x) x := fun x hx => ((((hasDerivAt_diracX P.hC (he_pos x hx)).comp x (hfe_deriv x hx)).const_mul (-γ)).sub ((hfE_deriv x hx).const_mul p)).exp.differentiableAt.hasDerivAt
    have hfdc : ContinuousOn (deriv (fγ γ p)) (Icc P.a_lo P.a_hi) := by
      have heq : EqOn (deriv (fγ γ p)) (fun x => Real.exp (-γ * diracX P.C (P.e_canon x) - p * P.E_q x) * (-γ * (2 * Real.pi * Real.sinh (2 * Real.pi * Real.sqrt (2 * P.C * P.e_canon x)) * (P.C / Real.sqrt (2 * P.C * P.e_canon x)) * deriv P.e_canon x) - p * deriv P.E_q x)) (Icc P.a_lo P.a_hi) := fun x hx =>
        ((((hasDerivAt_diracX P.hC (he_pos x hx)).comp x (hfe_deriv x hx)).const_mul (-γ)).sub ((hfE_deriv x hx).const_mul p)).exp.deriv
      refine ContinuousOn.congr ?_ heq
      have he_b := he_c.mono (fun x hx => ⟨(hband_open hx).1.le, (hband_open hx).2.le⟩); have hE_b := hE_c.mono (fun x hx => ⟨(hband_open hx).1.le, (hband_open hx).2.le⟩)
      have hsq_c : ContinuousOn (fun x => Real.sqrt (2 * P.C * P.e_canon x)) (Icc P.a_lo P.a_hi) := Real.continuous_sqrt.comp_continuousOn (continuousOn_const.mul he_b)
      have hsq_ne : ∀ x ∈ Icc P.a_lo P.a_hi, Real.sqrt (2 * P.C * P.e_canon x) ≠ 0 := fun x hx => (Real.sqrt_pos.mpr (mul_pos (mul_pos two_pos P.hC) (he_pos x hx))).ne'
      exact (Real.continuous_exp.comp_continuousOn ((continuousOn_const.mul ((continuous_diracX P.C).comp_continuousOn he_b)).sub (continuousOn_const.mul hE_b))).mul ((continuousOn_const.mul (((continuousOn_const.mul (Real.continuous_sinh.comp_continuousOn (continuousOn_const.mul hsq_c))).mul (continuousOn_const.div hsq_c hsq_ne)).mul hfe'_c)).sub (continuousOn_const.mul hfE'_c))
    exact P.physical_signed_row_interior hℓ hW hr_fac hhq_ne hfd hfdc
  rw [h1D S, h1D T]
  have hnn_w : 0 ≤ ℓ * P.W n.1 / b_n := by
    have : (0 : ℝ) < (n.1 : ℝ) := by exact_mod_cast (P.hI_pos n.1 n.2)
    dsimp only [b_n]; positivity
  calc -(1 / Real.pi) * Real.sqrt (ℓ * P.W n.1 / b_n) * (∫ s in (0 : ℝ)..(Real.pi / ℓ), P.χ (P.a_raw * Real.cos (ℓ * s)) * Real.sin (b_n * s) * fDerS γ S s) * (-(1 / Real.pi) * Real.sqrt (ℓ * P.W n.1 / b_n) * (∫ r in (0 : ℝ)..(Real.pi / ℓ), P.χ (P.a_raw * Real.cos (ℓ * r)) * Real.sin (b_n * r) * fDerS γ T r))
      = (1 / Real.pi ^ 2) * (Real.sqrt (ℓ * P.W n.1 / b_n) ^ 2 * (∫ s in (0 : ℝ)..(Real.pi / ℓ), P.χ (P.a_raw * Real.cos (ℓ * s)) * Real.sin (b_n * s) * fDerS γ S s) * (∫ r in (0 : ℝ)..(Real.pi / ℓ), P.χ (P.a_raw * Real.cos (ℓ * r)) * Real.sin (b_n * r) * fDerS γ T r)) := by ring
    _ = _ := by rw [Real.sq_sqrt hnn_w]

end InteriorLocalization

/-! ### Section 2: Parameter-Dependent Physical Source Family and Common Before-Input Cutoff -/

section PhysicalSourceFamily

/-- Common growth envelope `r_*(s) = A₀ (s + ρ(s))` matching the physical quantile derivative bound `A₀ ρ(s)` for `s ≥ 1`. -/
def rStar (A₀ s : ℝ) : ℝ := A₀ * (s + diracRhoS s)

lemma rStar_nonneg {A₀ s : ℝ} (hA : 0 ≤ A₀) (hs : 0 ≤ s) : 0 ≤ rStar A₀ s := by
  unfold rStar diracRhoS; have := Real.sinh_nonneg_iff.mpr (by positivity : 0 ≤ 2 * Real.pi * s); positivity

lemma rStar_le_exp {A₀ s : ℝ} (hA : 0 ≤ A₀) (hs : 0 ≤ s) :
    rStar A₀ s ≤ 2 * A₀ * Real.exp ((2 * Real.pi + 1) * s) := by
  have hs1 : s ≤ Real.exp s := by linarith [Real.add_one_le_exp s]
  have hs2 : Real.exp s ≤ Real.exp ((2 * Real.pi + 1) * s) := Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
  have hsh : Real.sinh (2 * Real.pi * s) ≤ Real.exp (2 * Real.pi * s) := by
    rw [Real.sinh_eq]; linarith [Real.exp_pos (2 * Real.pi * s), Real.exp_pos (-(2 * Real.pi * s))]
  have hrho : diracRhoS s ≤ Real.exp ((2 * Real.pi + 1) * s) := by
    unfold diracRhoS
    have h1 : s * Real.sinh (2 * Real.pi * s) ≤ Real.exp ((2 * Real.pi + 1) * s) := by
      have hm := mul_le_mul hs1 hsh (Real.sinh_nonneg_iff.mpr (by positivity)) (Real.exp_pos s).le
      rwa [← Real.exp_add, show s + 2 * Real.pi * s = (2 * Real.pi + 1) * s by ring] at hm
    exact (div_le_self (mul_nonneg hs (Real.sinh_nonneg_iff.mpr (by positivity))) (by nlinarith [Real.pi_gt_three])).trans h1
  unfold rStar
  calc A₀ * (s + diracRhoS s) ≤ A₀ * (Real.exp ((2 * Real.pi + 1) * s) + Real.exp ((2 * Real.pi + 1) * s)) :=
        mul_le_mul_of_nonneg_left (add_le_add (hs1.trans hs2) hrho) hA
    _ = 2 * A₀ * Real.exp ((2 * Real.pi + 1) * s) := by ring

/-- Exact `E = s²/(2C)` Jacobian identity `diracRho C (s²/(2C)) * (s/C) = diracRhoS s` for `s ≥ 0`. -/
lemma diracRho_mul_jac_eq_diracRhoS {C s : ℝ} (hC : 0 < C) (hs : 0 ≤ s) :
    diracRho C (diracEnergyS C s) * (s / C) = diracRhoS s := by
  unfold diracRho diracEnergyS diracRhoS
  rw [show 2 * C * (s ^ 2 / (2 * C)) = s ^ 2 by field_simp [hC.ne'], Real.sqrt_sq hs]
  field_simp [hC.ne', Real.pi_pos.ne']

/-- Exact change of variables `x = a_raw cos(ℓ s)` converting `m ∫_{-a_raw}^{a_raw} F(x) r(x) dx`
into `∫_0^{π/ℓ} F(a_raw cos(ℓ s)) * (m r(a_raw cos(ℓ s)) a_raw ℓ sin(ℓ s)) ds`. -/
theorem integral_window_eq_s_integral {a_raw ℓ m : ℝ} (ha : 0 < a_raw) (hℓ : 0 < ℓ)
    {r F : ℝ → ℝ} (hrF : ContinuousOn (fun x => F x * r x) (Icc (-a_raw) a_raw)) :
    m * (∫ x in (-a_raw)..a_raw, F x * r x) =
      ∫ s in (0 : ℝ)..(Real.pi / ℓ),
        F (a_raw * Real.cos (ℓ * s)) * (m * r (a_raw * Real.cos (ℓ * s)) * a_raw * ℓ * Real.sin (ℓ * s)) := by
  let g : ℝ → ℝ := fun s => a_raw * Real.cos (ℓ * s)
  let g' : ℝ → ℝ := fun s => -(a_raw * ℓ * Real.sin (ℓ * s))
  have hg_deriv : ∀ s ∈ uIcc (0 : ℝ) (Real.pi / ℓ), HasDerivAt g (g' s) s := fun s _ => by
    have h1 : HasDerivAt (fun u : ℝ => ℓ * u) ℓ s := by simpa using (hasDerivAt_id s).const_mul ℓ
    convert ((Real.hasDerivAt_cos (ℓ * s)).comp s h1).const_mul a_raw using 1; dsimp only [g']; ring
  have hg_img : g '' uIcc (0 : ℝ) (Real.pi / ℓ) ⊆ Icc (-a_raw) a_raw := by
    rintro _ ⟨s, _, rfl⟩; have hc := Real.abs_cos_le_one (ℓ * s); rw [abs_le] at hc; exact ⟨by nlinarith, by nlinarith⟩
  have hsub := intervalIntegral.integral_comp_mul_deriv' (a := (0 : ℝ)) (b := Real.pi / ℓ)
    (f := g) (f' := g') (g := fun x => F x * r x) hg_deriv (by unfold g'; fun_prop) (hrF.mono hg_img)
  rw [show g 0 = a_raw by simp [g], show g (Real.pi / ℓ) = -a_raw by simp [g, mul_div_cancel₀ _ hℓ.ne'],
    intervalIntegral.integral_symm (-a_raw) a_raw] at hsub
  have hraw : ∫ x in (-a_raw)..a_raw, F x * r x =
      ∫ s in (0 : ℝ)..(Real.pi / ℓ), F (g s) * (r (g s) * a_raw * ℓ * Real.sin (ℓ * s)) := by
    have hneg := congrArg Neg.neg hsub
    rw [neg_neg, ← intervalIntegral.integral_neg] at hneg
    rw [← hneg]; exact intervalIntegral.integral_congr fun s _ => by dsimp only [g, g', Function.comp_apply]; ring
  rw [hraw, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun s _ => by dsimp only [g]; ring

/-- Exponential tail decay of the canonical exterior energy integral `∫_{L_cut k}^∞ ρ_C(E) e^{-t E} dE → 0`
whenever `L_cut k → ∞` and `t > 0`. -/
theorem diracTail_tendsto_zero {C t : ℝ} {L_cut : ℕ → ℝ} (hC : 0 < C) (ht : 0 < t)
    (hL_top : Tendsto L_cut atTop atTop) :
    Tendsto (fun k => ∫ E in Ioi (L_cut k), diracRho C E * Real.exp (-t * E)) atTop (𝓝 0) := by
  have hint1 := integrableOn_diracRho_exp_tail hC ht zero_lt_one
  have hsub : Tendsto (fun L : ℝ => (∫ E in Ioi (1 : ℝ), diracRho C E * Real.exp (-t * E)) -
      ∫ E in (1 : ℝ)..L, diracRho C E * Real.exp (-t * E)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := ∫ E in Ioi (1 : ℝ), diracRho C E * Real.exp (-t * E))).sub
      (intervalIntegral_tendsto_integral_Ioi (1 : ℝ) hint1 tendsto_id)
  have htailR : Tendsto (fun L : ℝ => ∫ E in Ioi L, diracRho C E * Real.exp (-t * E)) atTop (𝓝 0) := by
    refine hsub.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with L hL
    have hu := setIntegral_union (μ := volume) Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint1.mono_set Ioc_subset_Ioi_self) (hint1.mono_set (Ioi_subset_Ioi hL))
    rw [Ioc_union_Ioi_eq_Ioi hL] at hu; rw [intervalIntegral.integral_of_le hL, hu]; ring
  exact htailR.comp hL_top

/-- **Single Parameter-Dependent Physical Co-Moving Source Sequence:**
fixes one shared `(C, b₀, Z_Dir, Z₀)` and supplies the prescribed `q`-leading spectral coordinate
and density sequence `(a_raw_k, m_k, L_cut_k, r_k, h_qk, e_k, E_qk)` at mesh `ℓ_k = 1/(k+1)` and
moving head `H_k = b₀ + (k+2)`. Contains ZERO coefficient-limit hypotheses; all five Stage-2
coefficient limits (`Z`, `F₀`, `∑ Q_nn`, `∑ L_n V_n`, `∑ V_n²`) are proved from this structure. -/
structure PhysicalSourceSequence where
  (C b₀ Z₀ c_star A₀ : ℝ)
  (hC : 0 < C) (hb₀ : 0 < b₀) (hZ₀ : 0 ≤ Z₀) (hc_star : 0 < c_star) (hA₀ : 0 ≤ A₀)
  Z_Dir : ℝ → ℝ
  hZ_cont : ContinuousOn Z_Dir (Ici b₀)
  hZ_bd : ∀ b ∈ Ici b₀, 0 ≤ Z_Dir b ∧ Z_Dir b ≤ Z₀
  (a_raw m L_cut : ℕ → ℝ)
  (ha_raw : ∀ k, 0 < a_raw k) (hm : ∀ k, 0 < m k) (hL_cut : ∀ k, 0 < L_cut k)
  (hL_top : Tendsto L_cut atTop atTop)
  (r h_q e_canon E_q : ℕ → ℝ → ℝ)
  (hr_cont : ∀ k, ContinuousOn (r k) (Icc (-(a_raw k)) (a_raw k)))
  (hr_nonneg : ∀ k, ∀ x ∈ Icc (-(a_raw k)) (a_raw k), 0 ≤ r k x)
  (hr_int_one : ∀ k, ∫ x in (-(a_raw k))..(a_raw k), r k x = 1)
  (hr_pos_open : ∀ k, ∀ x ∈ Ioo (-(a_raw k)) (a_raw k), 0 < r k x)
  (hr_C1 : ∀ k, ContDiffOn ℝ 1 (r k) (Ioo (-(a_raw k)) (a_raw k)))
  (hhq_pos_open : ∀ k, ∀ x ∈ Ioo (-(a_raw k)) (a_raw k), 0 < h_q k x)
  (hhq_C1 : ∀ k, ContDiffOn ℝ 1 (h_q k) (Ioo (-(a_raw k)) (a_raw k)))
  (hr_fac : ∀ k : ℕ, ∀ s ∈ Ioo (0 : ℝ) (Real.pi / (1 / ((k : ℝ) + 1))),
    r k (a_raw k * Real.cos (1 / ((k : ℝ) + 1) * s)) =
      (a_raw k / (2 * Real.pi)) * h_q k (a_raw k * Real.cos (1 / ((k : ℝ) + 1) * s)) * Real.sin (1 / ((k : ℝ) + 1) * s))
  (he_cont : ∀ k, ContinuousOn (e_canon k) (Icc (-(a_raw k)) (a_raw k)))
  (hEq_cont : ∀ k, ContinuousOn (E_q k) (Icc (-(a_raw k)) (a_raw k)))
  (he_C1 : ∀ k, ContDiffOn ℝ 1 (e_canon k) (Ioo (-(a_raw k)) (a_raw k)))
  (hEq_C1 : ∀ k, ContDiffOn ℝ 1 (E_q k) (Ioo (-(a_raw k)) (a_raw k)))
  (he_pos_open : ∀ k, ∀ x ∈ Ioo (-(a_raw k)) (a_raw k), 0 < e_canon k x)
  (he_right_zero : ∀ k, e_canon k (a_raw k) = 0)
  (he_left_Lcut : ∀ k, e_canon k (-(a_raw k)) = L_cut k)
  (G_lip E_lip : ℕ → ℝ)
  (hG_lip_nn : ∀ k, 0 ≤ G_lip k) (hE_lip_nn : ∀ k, 0 ≤ E_lip k)
  (he_deriv_bd : ∀ k, ∀ x ∈ Ioo (-(a_raw k)) (a_raw k), |deriv (e_canon k) x| ≤ G_lip k)
  (hEq_deriv_bd : ∀ k, ∀ x ∈ Ioo (-(a_raw k)) (a_raw k), |deriv (E_q k) x| ≤ E_lip k)
  (hE_lb : ∀ k : ℕ, ∀ s ∈ Ioo (0 : ℝ) (Real.pi / (1 / ((k : ℝ) + 1))),
    c_star * s ^ 2 ≤ E_q k (a_raw k * Real.cos (1 / ((k : ℝ) + 1) * s)))
  (hE_deriv_bd : ∀ k : ℕ, ∀ s ∈ Ioo (0 : ℝ) (Real.pi / (1 / ((k : ℝ) + 1))),
    |deriv (fun u => E_q k (a_raw k * Real.cos (1 / ((k : ℝ) + 1) * u))) s| ≤ s / C)
  (hR_deriv_bd : ∀ k : ℕ, ∀ s ∈ Ioo (0 : ℝ) (Real.pi / (1 / ((k : ℝ) + 1))),
    |deriv (fun u => e_canon k (a_raw k * Real.cos (1 / ((k : ℝ) + 1) * u))) s| ≤ rStar A₀ s)
  (hρ_bd : ∀ k : ℕ, ∀ s ∈ Ioo (0 : ℝ) (Real.pi / (1 / ((k : ℝ) + 1))),
    m k * r k (a_raw k * Real.cos (1 / ((k : ℝ) + 1) * s)) * a_raw k * (1 / ((k : ℝ) + 1)) * Real.sin (1 / ((k : ℝ) + 1) * s) ≤
      A₀ * (1 + s) * Real.exp (2 * Real.pi * s))
  (hR_lim : ∀ s > 0, Tendsto (fun k : ℕ => e_canon k (a_raw k * Real.cos (1 / ((k : ℝ) + 1) * s))) atTop (𝓝 (diracEnergyS C s)))
  (hR'_lim : ∀ s > 0, Tendsto (fun k : ℕ => deriv (fun u => e_canon k (a_raw k * Real.cos (1 / ((k : ℝ) + 1) * u))) s) atTop (𝓝 (s / C)))
  (hE_lim : ∀ s > 0, Tendsto (fun k : ℕ => E_q k (a_raw k * Real.cos (1 / ((k : ℝ) + 1) * s))) atTop (𝓝 (diracEnergyS C s)))
  (hE'_lim : ∀ s > 0, Tendsto (fun k : ℕ => deriv (fun u => E_q k (a_raw k * Real.cos (1 / ((k : ℝ) + 1) * u))) s) atTop (𝓝 (s / C)))
  (hρ_lim : ∀ s > 0, Tendsto (fun k : ℕ =>
    m k * r k (a_raw k * Real.cos (1 / ((k : ℝ) + 1) * s)) * a_raw k * (1 / ((k : ℝ) + 1)) * Real.sin (1 / ((k : ℝ) + 1) * s))
    atTop (𝓝 (diracRhoS s)))

namespace PhysicalSourceSequence

def mesh (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
def headH (S : PhysicalSourceSequence) (k : ℕ) : ℝ := S.b₀ + ((k : ℝ) + 2)

/-- Actual finite head index set `{n : b₀ ≤ ℓ_k n ≤ H_k}`, explicitly retaining the boundary mode `ℓ_k n = b₀`. -/
def headIdx (S : PhysicalSourceSequence) (k : ℕ) : Finset ℕ :=
  Finset.Icc (Nat.ceil (S.b₀ * ((k : ℝ) + 1))) (Nat.floor (S.headH k * ((k : ℝ) + 1)))

/-- Prescribed determinant mode weight `W_k(n) = 1_{ℓ_k n ≥ b₀} Z_Dir(ℓ_k n)`. -/
def modeWeight (S : PhysicalSourceSequence) (k n : ℕ) : ℝ :=
  if S.b₀ ≤ mesh k * (n : ℝ) then S.Z_Dir (mesh k * (n : ℝ)) else 0

def R_pull (S : PhysicalSourceSequence) (k : ℕ) (s : ℝ) : ℝ :=
  S.e_canon k (S.a_raw k * Real.cos (mesh k * s))
def E_pull (S : PhysicalSourceSequence) (k : ℕ) (s : ℝ) : ℝ :=
  S.E_q k (S.a_raw k * Real.cos (mesh k * s))
def ρ_pull (S : PhysicalSourceSequence) (k : ℕ) (s : ℝ) : ℝ :=
  S.m k * S.r k (S.a_raw k * Real.cos (mesh k * s)) * S.a_raw k * mesh k * Real.sin (mesh k * s)

lemma mesh_pos (k : ℕ) : 0 < mesh k := by unfold mesh; positivity
lemma headH_gt (S : PhysicalSourceSequence) (k : ℕ) : S.b₀ < S.headH k := by unfold headH; linarith
lemma pi_div_mesh (k : ℕ) : Real.pi / mesh k = ((k : ℝ) + 1) * Real.pi := by
  unfold mesh; field_simp [(by positivity : (0 : ℝ) < (k : ℝ) + 1).ne']

lemma headIdx_mem_bounds (S : PhysicalSourceSequence) (k : ℕ) {n : ℕ} (hn : n ∈ S.headIdx k) :
    1 ≤ n ∧ S.b₀ ≤ mesh k * (n : ℝ) ∧ mesh k * (n : ℝ) ≤ S.headH k := by
  rcases Finset.mem_Icc.mp hn with ⟨h1, h2⟩
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hH_pos : 0 < S.headH k := S.hb₀.trans (S.headH_gt k)
  have h1r : S.b₀ * ((k : ℝ) + 1) ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast h1)
  have h2r : (n : ℝ) ≤ S.headH k * ((k : ℝ) + 1) := le_trans (by exact_mod_cast h2) (Nat.floor_le (by positivity))
  have hn1 : 1 ≤ n := by
    by_contra h0; push_neg at h0
    have : n = 0 := by omega
    subst this; simp at h1r; nlinarith [S.hb₀]
  refine ⟨hn1, ?_, ?_⟩
  · unfold mesh; rw [one_div_mul_eq_div]; exact (le_div_iff₀ hk).mpr h1r
  · unfold mesh; rw [one_div_mul_eq_div]; exact (div_le_iff₀ hk).mpr h2r

lemma modeWeight_eq_on_head (S : PhysicalSourceSequence) (k : ℕ) {n : ℕ} (hn : n ∈ S.headIdx k) :
    S.modeWeight k n = S.Z_Dir (mesh k * (n : ℝ)) := by
  unfold modeWeight; rw [if_pos (S.headIdx_mem_bounds k hn).2.1]

lemma modeWeight_bounds (S : PhysicalSourceSequence) (k n : ℕ) :
    0 ≤ S.modeWeight k n ∧ S.modeWeight k n ≤ S.Z₀ := by
  unfold modeWeight; split_ifs with h
  · exact S.hZ_bd _ h
  · exact ⟨le_rfl, S.hZ₀⟩

/-- Expanding interior `s`-plateau endpoints `[s_lo k, s_hi k] ⊂ (0, π / ℓ_k)`. -/
def plateauLo (k : ℕ) : ℝ := 1 / ((k : ℝ) + 2)
def plateauHi (k : ℕ) : ℝ := min ((k : ℝ) + 2) (Real.pi / (2 * mesh k))

lemma plateau_bounds (k : ℕ) :
    0 < plateauLo k ∧ plateauLo k < plateauHi k ∧ plateauHi k < Real.pi / mesh k := by
  have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hlo_le : plateauLo k ≤ 1 / 2 := by unfold plateauLo; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hpi2 : Real.pi / 2 ≤ Real.pi / (2 * mesh k) := by
    rw [show Real.pi / (2 * mesh k) = ((k : ℝ) + 1) * (Real.pi / 2) by unfold mesh; field_simp [(by positivity : (0 : ℝ) < (k : ℝ) + 1).ne']]
    nlinarith [Real.pi_gt_three]
  refine ⟨by unfold plateauLo; positivity, lt_min (hlo_le.trans_lt (by linarith)) (by linarith [Real.pi_gt_three]), ?_⟩
  exact lt_of_le_of_lt (min_le_right _ _) (by rw [pi_div_mesh]; unfold mesh; field_simp [(by positivity : (0 : ℝ) < (k : ℝ) + 1).ne']; nlinarith [Real.pi_pos])

/-- Continuous extension of `|φ_n(x)| r_k(x)` onto `[-a_raw k, a_raw k]`. -/
def fluxEnvelope (S : PhysicalSourceSequence) (k n : ℕ) (x : ℝ) : ℝ :=
  (2 / ((n : ℝ) * Real.pi)) * |chebyshevU (n - 1) (x / S.a_raw k)| * Real.sqrt (max (1 - (x / S.a_raw k) ^ 2) 0)

lemma continuousOn_fluxEnvelope (S : PhysicalSourceSequence) (k n : ℕ) :
    ContinuousOn (S.fluxEnvelope k n) (Icc (-(S.a_raw k)) (S.a_raw k)) := by
  unfold fluxEnvelope
  have hcU : Continuous (fun x : ℝ => |chebyshevU (n - 1) (x / S.a_raw k)|) :=
    continuous_abs.comp ((contDiff_chebyshevU (n - 1)).continuous.comp (continuous_id.div_const _))
  exact ((continuous_const.mul hcU).mul (Real.continuous_sqrt.comp ((continuous_const.sub ((continuous_id.div_const _).pow 2)).max continuous_const))).continuousOn

/-- Before-input uniform raw-coordinate derivative envelope `C_{k,j}` on the frozen thermal compact
`Ω_k = [1/(k+2), k+2]³` covering both the empty heat test and the symmetric marked-response test. -/
def covDerivBound (S : PhysicalSourceSequence) (k : ℕ) : ℝ :=
  let j : ℝ := (k : ℝ) + 2
  let Z_env : ℝ :=
    (∫ s in Ioi (0 : ℝ), S.A₀ * (1 + s) * Real.exp (-((1 / j) * S.c_star) * s ^ 2 + 2 * Real.pi * s)) +
      ∫ E' in Ioi (0 : ℝ), diracRho S.C E' * Real.exp (-(1 / j) * E')
  2 * (j * S.E_lip k * (Real.pi / (4 * S.C)) + (2 * Real.pi ^ 3) * S.G_lip k) * Z_env + j * S.E_lip k

/-- Smooth (`C^∞`) compact-interior cutoff built from `ContDiffBump (0 : ℝ)` with `rIn = a_raw - 2δ`
and `rOut = a_raw - δ`: identically `1` on `[-(a_raw - 2δ), a_raw - 2δ]` and `0` outside `(-a_raw + δ, a_raw - δ)`. -/
def smoothInteriorCutoff {a_raw δ : ℝ} (hδ : 0 < δ) (h3 : 3 * δ < a_raw) : ℝ → ℝ :=
  (⟨a_raw - 2 * δ, a_raw - δ, by linarith, by linarith⟩ : ContDiffBump (0 : ℝ))

/-- Constructive before-input smooth (`C^∞`) cutoff width `δ_k > 0` meeting the expanding `s`-plateau,
the canonical-energy preimage plateau `e_canon k ⁻¹([1/(k+2), min (k+2) (L_cut k / 2)])`, AND the
actual weighted covariance budget with before-input derivative envelope `covDerivBound S k`. -/
lemma exists_commonCutoff_width (S : PhysicalSourceSequence) (k : ℕ) :
    ∃ δ : ℝ, ∃ hδ : 0 < δ, ∃ h3 : 3 * δ < S.a_raw k,
      let χ := smoothInteriorCutoff hδ h3
      ContDiff ℝ (⊤ : ℕ∞) χ ∧
      (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧
      (∀ x, x ≤ -(S.a_raw k) + δ ∨ S.a_raw k - δ ≤ x → χ x = 0) ∧
      (∀ x ∈ Icc (S.a_raw k * Real.cos (mesh k * plateauHi k)) (S.a_raw k * Real.cos (mesh k * plateauLo k)), χ x = 1) ∧
      (∀ x ∈ Icc (-(S.a_raw k)) (S.a_raw k), 1 / ((k : ℝ) + 2) ≤ S.e_canon k x →
        S.e_canon k x ≤ min ((k : ℝ) + 2) (S.L_cut k / 2) → χ x = 1) ∧
      ((S.covDerivBound k) ^ 2 / 2) * ∑ n ∈ S.headIdx k, (n : ℝ) * S.modeWeight k n *
        (∫ x in (-(S.a_raw k))..(S.a_raw k), S.fluxEnvelope k n x) *
        (∫ x in (-(S.a_raw k))..(S.a_raw k), (1 - χ x) * S.fluxEnvelope k n x) ≤ (1 / 2 : ℝ) ^ (k + 2) := by
  have hp := plateau_bounds k; have hm := mesh_pos k; have ha := S.ha_raw k
  have hθ1 : 0 < mesh k * plateauLo k := mul_pos hm hp.1
  have hθ2 : mesh k * plateauLo k < mesh k * plateauHi k := mul_lt_mul_of_pos_left hp.2.1 hm
  have hθ3 : mesh k * plateauHi k < Real.pi := by have := mul_lt_mul_of_pos_left hp.2.2 hm; rwa [mul_div_cancel₀ _ hm.ne'] at this
  have hcos_gt : -1 < Real.cos (mesh k * plateauHi k) := by simpa [Real.cos_pi] using Real.strictAntiOn_cos ⟨(hθ1.trans hθ2).le, hθ3.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hθ3
  have hcos_lt1 : Real.cos (mesh k * plateauLo k) < 1 := by simpa [Real.cos_zero] using Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hθ1.le, (hθ2.trans hθ3).le⟩ hθ1
  set mL : ℝ := S.a_raw k * (1 + Real.cos (mesh k * plateauHi k)); have hmL : 0 < mL := mul_pos ha (by linarith)
  set mR : ℝ := S.a_raw k * (1 - Real.cos (mesh k * plateauLo k)); have hmR : 0 < mR := mul_pos ha (by linarith)
  rcases Metric.continuousWithinAt_iff.mp (S.he_cont k (S.a_raw k) ⟨by linarith, le_rfl⟩) (1 / ((k : ℝ) + 2)) (by positivity) with ⟨η₁, hη₁, h1_ball⟩
  rcases Metric.continuousWithinAt_iff.mp (S.he_cont k (-(S.a_raw k)) ⟨le_rfl, by linarith⟩) (S.L_cut k / 2) (half_pos (S.hL_cut k)) with ⟨η₂, hη₂, h2_ball⟩
  have hM_ex : ∀ n : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ Icc (-(S.a_raw k)) (S.a_raw k), S.fluxEnvelope k n x ≤ M := fun n => by
    rcases isCompact_Icc.exists_bound_of_continuousOn (S.continuousOn_fluxEnvelope k n) with ⟨M, hM⟩
    exact ⟨max M 0, le_max_right _ _, fun x hx => (le_abs_self _).trans ((show |S.fluxEnvelope k n x| ≤ M by simpa [Real.norm_eq_abs] using hM x hx).trans (le_max_left M 0))⟩
  let M : ℕ → ℝ := fun n => (hM_ex n).choose
  have hM_nn : ∀ n, 0 ≤ M n := fun n => (hM_ex n).choose_spec.1
  have hM_bd : ∀ n, ∀ x ∈ Icc (-(S.a_raw k)) (S.a_raw k), S.fluxEnvelope k n x ≤ M n := fun n => (hM_ex n).choose_spec.2
  have hP_nn : ∀ n ∈ S.headIdx k, 0 ≤ ∫ x in (-(S.a_raw k))..(S.a_raw k), S.fluxEnvelope k n x := fun n _ =>
    intervalIntegral.integral_nonneg (by linarith) fun x _ => by unfold fluxEnvelope; positivity
  set K_bud : ℝ := ((S.covDerivBound k) ^ 2 / 2) * ∑ n ∈ S.headIdx k, (n : ℝ) * S.modeWeight k n *
    (∫ x in (-(S.a_raw k))..(S.a_raw k), S.fluxEnvelope k n x) * (4 * M n)
  have hK_nn : 0 ≤ K_bud := mul_nonneg (by positivity) (Finset.sum_nonneg fun n hn =>
    mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (S.modeWeight_bounds k n).1) (hP_nn n hn)) (by linarith [hM_nn n]))
  set δ : ℝ := min (min (min (S.a_raw k / 4) (min (mL / 2) (mR / 2))) (min (η₁ / 2) (η₂ / 2))) ((1 / 2 : ℝ) ^ (k + 2) / (K_bud + 1))
  have hδ : 0 < δ := lt_min (lt_min (lt_min (by linarith) (lt_min (by linarith) (by linarith))) (lt_min (by linarith) (by linarith))) (by positivity)
  have h3 : 3 * δ < S.a_raw k := by have : δ ≤ S.a_raw k / 4 := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)); linarith
  have h2mL : 2 * δ ≤ mL := by have : δ ≤ mL / 2 := (min_le_left _ _).trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))); linarith
  have h2mR : 2 * δ ≤ mR := by have : δ ≤ mR / 2 := (min_le_left _ _).trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))); linarith
  have h2η₁ : 2 * δ ≤ η₁ := by have : δ ≤ η₁ / 2 := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)); linarith
  have h2η₂ : 2 * δ ≤ η₂ := by have : δ ≤ η₂ / 2 := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)); linarith
  have hδ_bud : δ ≤ (1 / 2 : ℝ) ^ (k + 2) / (K_bud + 1) := min_le_right _ _
  let b : ContDiffBump (0 : ℝ) := ⟨S.a_raw k - 2 * δ, S.a_raw k - δ, by linarith, by linarith⟩
  have hb_one : ∀ x : ℝ, -(S.a_raw k) + 2 * δ ≤ x → x ≤ S.a_raw k - 2 * δ → b x = 1 := fun x hx1 hx2 =>
    b.one_of_mem_closedBall (by rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le]; exact ⟨by dsimp only [b]; linarith, by dsimp only [b]; linarith⟩)
  refine ⟨δ, hδ, h3, b.contDiff (n := (⊤ : ℕ∞)), fun x => ⟨b.nonneg, b.le_one⟩, fun x hx => ?_, fun x hx => ?_, fun x hx hlo hhi => ?_, ?_⟩
  · exact b.zero_of_le_dist (by rw [Real.dist_eq, sub_zero]; rcases hx with h | h <;> dsimp only [b] <;> [exact le_trans (by linarith) (neg_le_abs x); exact le_trans (by linarith) (le_abs_self x)])
  · exact hb_one x (by dsimp only [mL] at h2mL; linarith [hx.1]) (by dsimp only [mR] at h2mR; linarith [hx.2])
  · refine hb_one x ?_ ?_
    · by_contra hlt; push_neg at hlt
      have hd := h2_ball hx (by rw [Real.dist_eq, abs_of_nonneg (by linarith [hx.1])]; linarith)
      rw [Real.dist_eq, S.he_left_Lcut k, abs_lt] at hd; linarith [min_le_right ((k : ℝ) + 2) (S.L_cut k / 2)]
    · by_contra hlt; push_neg at hlt
      have hd := h1_ball hx (by rw [Real.dist_eq, abs_of_nonpos (by linarith [hx.2])]; linarith)
      rw [Real.dist_eq, S.he_right_zero k, sub_zero, abs_lt] at hd; linarith
  · have hJ_le : ∀ n ∈ S.headIdx k, ∫ x in (-(S.a_raw k))..(S.a_raw k), (1 - b x) * S.fluxEnvelope k n x ≤ 4 * M n * δ := fun n _ => by
      have hc : ContinuousOn (fun x => (1 - b x) * S.fluxEnvelope k n x) (Icc (-(S.a_raw k)) (S.a_raw k)) :=
        (continuousOn_const.sub b.continuous.continuousOn).mul (S.continuousOn_fluxEnvelope k n)
      have hint : ∀ u v, -(S.a_raw k) ≤ u → u ≤ v → v ≤ S.a_raw k →
          IntervalIntegrable (fun x => (1 - b x) * S.fluxEnvelope k n x) volume u v := fun u v hu huv hv =>
        (hc.mono (Icc_subset_Icc hu hv)).intervalIntegrable_of_Icc huv
      have hsplit : ∫ x in (-(S.a_raw k))..(S.a_raw k), (1 - b x) * S.fluxEnvelope k n x =
          (∫ x in (-(S.a_raw k))..(-(S.a_raw k) + 2 * δ), (1 - b x) * S.fluxEnvelope k n x) +
          (∫ x in (-(S.a_raw k) + 2 * δ)..(S.a_raw k - 2 * δ), (1 - b x) * S.fluxEnvelope k n x) +
          (∫ x in (S.a_raw k - 2 * δ)..(S.a_raw k), (1 - b x) * S.fluxEnvelope k n x) := by
        rw [intervalIntegral.integral_add_adjacent_intervals (hint (-(S.a_raw k)) (-(S.a_raw k) + 2 * δ) le_rfl (by linarith) (by linarith))
              (hint (-(S.a_raw k) + 2 * δ) (S.a_raw k - 2 * δ) (by linarith) (by linarith) (by linarith)),
            intervalIntegral.integral_add_adjacent_intervals (hint (-(S.a_raw k)) (S.a_raw k - 2 * δ) le_rfl (by linarith) (by linarith))
              (hint (S.a_raw k - 2 * δ) (S.a_raw k) (by linarith) (by linarith) le_rfl)]
      have hmid : ∫ x in (-(S.a_raw k) + 2 * δ)..(S.a_raw k - 2 * δ), (1 - b x) * S.fluxEnvelope k n x = 0 := by
        rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun x hx => by
          rw [uIcc_of_le (by linarith)] at hx; rw [hb_one x hx.1 hx.2, sub_self, zero_mul]]
        simp
      have hL : ∫ x in (-(S.a_raw k))..(-(S.a_raw k) + 2 * δ), (1 - b x) * S.fluxEnvelope k n x ≤ 2 * δ * M n := by
        have hle := intervalIntegral.integral_mono_on (a := -(S.a_raw k)) (b := -(S.a_raw k) + 2 * δ) (by linarith)
          (hint (-(S.a_raw k)) (-(S.a_raw k) + 2 * δ) le_rfl (by linarith) (by linarith))
          (intervalIntegrable_const (c := M n)) fun x hx =>
            (mul_le_of_le_one_left (by unfold fluxEnvelope; positivity) (by linarith [b.nonneg (x := x)])).trans (hM_bd n x ⟨hx.1, by linarith [hx.2]⟩)
        rw [intervalIntegral.integral_const, smul_eq_mul] at hle; linarith
      have hR : ∫ x in (S.a_raw k - 2 * δ)..(S.a_raw k), (1 - b x) * S.fluxEnvelope k n x ≤ 2 * δ * M n := by
        have hle := intervalIntegral.integral_mono_on (a := S.a_raw k - 2 * δ) (b := S.a_raw k) (by linarith)
          (hint (S.a_raw k - 2 * δ) (S.a_raw k) (by linarith) (by linarith) le_rfl)
          (intervalIntegrable_const (c := M n)) fun x hx =>
            (mul_le_of_le_one_left (by unfold fluxEnvelope; positivity) (by linarith [b.nonneg (x := x)])).trans (hM_bd n x ⟨by linarith [hx.1], hx.2⟩)
        rw [intervalIntegral.integral_const, smul_eq_mul] at hle; linarith
      linarith
    have hsum : ∑ n ∈ S.headIdx k, (n : ℝ) * S.modeWeight k n * (∫ x in (-(S.a_raw k))..(S.a_raw k), S.fluxEnvelope k n x) *
          (∫ x in (-(S.a_raw k))..(S.a_raw k), (1 - b x) * S.fluxEnvelope k n x) ≤
        (∑ n ∈ S.headIdx k, (n : ℝ) * S.modeWeight k n * (∫ x in (-(S.a_raw k))..(S.a_raw k), S.fluxEnvelope k n x) * (4 * M n)) * δ := by
      rw [Finset.sum_mul]; refine Finset.sum_le_sum fun n hn => ?_
      have hcoeff : 0 ≤ (n : ℝ) * S.modeWeight k n * ∫ x in (-(S.a_raw k))..(S.a_raw k), S.fluxEnvelope k n x :=
        mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (S.modeWeight_bounds k n).1) (hP_nn n hn)
      exact (mul_le_mul_of_nonneg_left (hJ_le n hn) hcoeff).trans_eq (by ring)
    calc ((S.covDerivBound k) ^ 2 / 2) * ∑ n ∈ S.headIdx k, (n : ℝ) * S.modeWeight k n *
            (∫ x in (-(S.a_raw k))..(S.a_raw k), S.fluxEnvelope k n x) *
            (∫ x in (-(S.a_raw k))..(S.a_raw k), (1 - b x) * S.fluxEnvelope k n x)
        ≤ K_bud * δ := by
          have := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ (S.covDerivBound k) ^ 2 / 2)
          exact this.trans_eq (by dsimp only [K_bud]; ring)
      _ ≤ (K_bud + 1) * ((1 / 2 : ℝ) ^ (k + 2) / (K_bud + 1)) := mul_le_mul (by linarith) hδ_bud hδ.le (by linarith)
      _ = (1 / 2 : ℝ) ^ (k + 2) := mul_div_cancel₀ _ (by linarith)

/-- Selected before-input cutoff width `δ_k > 0` and smooth (`C^∞`) plateau cutoff `χ_k`. -/
def commonWidth (S : PhysicalSourceSequence) (k : ℕ) : ℝ :=
  (S.exists_commonCutoff_width k).choose

def commonCutoff (S : PhysicalSourceSequence) (k : ℕ) : ℝ → ℝ :=
  smoothInteriorCutoff (S.exists_commonCutoff_width k).choose_spec.choose
    (S.exists_commonCutoff_width k).choose_spec.choose_spec.choose

lemma commonCutoff_spec (S : PhysicalSourceSequence) (k : ℕ) :
    0 < S.commonWidth k ∧ 3 * S.commonWidth k < S.a_raw k ∧
    ContDiff ℝ (⊤ : ℕ∞) (S.commonCutoff k) ∧
    (∀ x, 0 ≤ S.commonCutoff k x ∧ S.commonCutoff k x ≤ 1) ∧
    (∀ x, x ≤ -(S.a_raw k) + S.commonWidth k ∨ S.a_raw k - S.commonWidth k ≤ x → S.commonCutoff k x = 0) ∧
    (∀ x ∈ Icc (S.a_raw k * Real.cos (mesh k * plateauHi k)) (S.a_raw k * Real.cos (mesh k * plateauLo k)),
      S.commonCutoff k x = 1) ∧
    (∀ x ∈ Icc (-(S.a_raw k)) (S.a_raw k), 1 / ((k : ℝ) + 2) ≤ S.e_canon k x →
      S.e_canon k x ≤ min ((k : ℝ) + 2) (S.L_cut k / 2) → S.commonCutoff k x = 1) ∧
    ((S.covDerivBound k) ^ 2 / 2) * ∑ n ∈ S.headIdx k, (n : ℝ) * S.modeWeight k n *
      (∫ x in (-(S.a_raw k))..(S.a_raw k), S.fluxEnvelope k n x) *
      (∫ x in (-(S.a_raw k))..(S.a_raw k), (1 - S.commonCutoff k x) * S.fluxEnvelope k n x) ≤ (1 / 2 : ℝ) ^ (k + 2) := by
  have h1 := (S.exists_commonCutoff_width k).choose_spec.choose
  have h2 := (S.exists_commonCutoff_width k).choose_spec.choose_spec.choose
  have h3 := (S.exists_commonCutoff_width k).choose_spec.choose_spec.choose_spec
  exact ⟨h1, h2, h3.1, h3.2.1, h3.2.2.1, h3.2.2.2.1, h3.2.2.2.2.1, h3.2.2.2.2.2⟩

/-- Pointwise eventual saturation: for every fixed `s > 0`, eventually `χ_k(a_raw_k cos(ℓ_k s)) = 1`. -/
lemma commonCutoff_eventually_one (S : PhysicalSourceSequence) {s : ℝ} (hs : 0 < s) :
    ∀ᶠ k in atTop, S.commonCutoff k (S.a_raw k * Real.cos (mesh k * s)) = 1 := by
  have h1 : ∀ᶠ k : ℕ in atTop, plateauLo k ≤ s := by
    have ht : Tendsto plateauLo atTop (𝓝 0) := by
      unfold plateauLo
      exact tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    exact (ht.eventually (gt_mem_nhds hs)).mono fun k hk => hk.le
  have h2 : ∀ᶠ k : ℕ in atTop, s ≤ plateauHi k := by
    have ha : ∀ᶠ k : ℕ in atTop, s ≤ (k : ℝ) + 2 :=
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).eventually (Filter.eventually_ge_atTop s)
    have hb : ∀ᶠ k : ℕ in atTop, s ≤ Real.pi / (2 * mesh k) := by
      have ht : Tendsto (fun k : ℕ => ((k : ℝ) + 1) * (Real.pi / 2)) atTop atTop :=
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_mul_const (half_pos Real.pi_pos)
      refine (ht.eventually (Filter.eventually_ge_atTop s)).mono fun k hk => ?_
      rw [show Real.pi / (2 * mesh k) = ((k : ℝ) + 1) * (Real.pi / 2) by unfold mesh; field_simp [(by positivity : (0 : ℝ) < (k : ℝ) + 1).ne']]
      exact hk
    exact (ha.and hb).mono fun k ⟨hka, hkb⟩ => le_min hka hkb
  filter_upwards [h1, h2] with k hlo hhi
  have hp := plateau_bounds k; have hm := mesh_pos k
  have hθ1 : 0 ≤ mesh k * plateauLo k := (mul_pos hm hp.1).le
  have hθ2 : mesh k * plateauHi k ≤ Real.pi := by
    have := mul_lt_mul_of_pos_left hp.2.2 hm; rw [mul_div_cancel₀ _ hm.ne'] at this; exact this.le
  have hcos1 : Real.cos (mesh k * plateauHi k) ≤ Real.cos (mesh k * s) :=
    Real.antitoneOn_cos ⟨(mul_pos hm hs).le, (mul_le_mul_of_nonneg_left hhi hm.le).trans hθ2⟩ ⟨hθ1.trans (mul_le_mul_of_nonneg_left hp.2.1.le hm.le), hθ2⟩
      (mul_le_mul_of_nonneg_left hhi hm.le)
  have hcos2 : Real.cos (mesh k * s) ≤ Real.cos (mesh k * plateauLo k) :=
    Real.antitoneOn_cos ⟨hθ1, (mul_le_mul_of_nonneg_left hp.2.1.le hm.le).trans hθ2⟩
      ⟨(mul_pos hm hs).le, (mul_le_mul_of_nonneg_left hhi hm.le).trans hθ2⟩
      (mul_le_mul_of_nonneg_left hlo hm.le)
  exact (S.commonCutoff_spec k).2.2.2.2.2.1 _ ⟨mul_le_mul_of_nonneg_left hcos1 (S.ha_raw k).le,
    mul_le_mul_of_nonneg_left hcos2 (S.ha_raw k).le⟩

/-- Earned positive density floor `r_min k > 0` on `[a_lo k, a_hi k]` from compactness. -/
lemma exists_band_r_min (S : PhysicalSourceSequence) (k : ℕ) :
    ∃ r_min : ℝ, 0 < r_min ∧
      ∀ x ∈ Icc (-(S.a_raw k) + S.commonWidth k) (S.a_raw k - S.commonWidth k), r_min ≤ S.r k x := by
  have hspec := S.commonCutoff_spec k
  have hne : (Icc (-(S.a_raw k) + S.commonWidth k) (S.a_raw k - S.commonWidth k)).Nonempty :=
    ⟨0, by linarith, by linarith⟩
  have hsub : Icc (-(S.a_raw k) + S.commonWidth k) (S.a_raw k - S.commonWidth k) ⊆ Ioo (-(S.a_raw k)) (S.a_raw k) :=
    fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hc : ContinuousOn (S.r k) (Icc (-(S.a_raw k) + S.commonWidth k) (S.a_raw k - S.commonWidth k)) :=
    (S.hr_cont k).mono fun x hx => ⟨(hsub hx).1.le, (hsub hx).2.le⟩
  rcases isCompact_Icc.exists_isMinOn hne hc with ⟨x₀, hx₀, hmin⟩
  exact ⟨S.r k x₀, S.hr_pos_open k x₀ (hsub hx₀), fun x hx => hmin hx⟩

/-- Earned Lipschitz constant for `x ↦ diracX C (e_canon k x)` on `[a_lo k, a_hi k]` via MVT. -/
lemma exists_band_lip_Xe (S : PhysicalSourceSequence) (k : ℕ) :
    ∃ L : ℝ, 0 ≤ L ∧
      ∀ x ∈ Icc (-(S.a_raw k) + S.commonWidth k) (S.a_raw k - S.commonWidth k),
      ∀ y ∈ Icc (-(S.a_raw k) + S.commonWidth k) (S.a_raw k - S.commonWidth k),
        |diracX S.C (S.e_canon k x) - diracX S.C (S.e_canon k y)| ≤ L * |x - y| := by
  have hspec := S.commonCutoff_spec k
  set I_b := Icc (-(S.a_raw k) + S.commonWidth k) (S.a_raw k - S.commonWidth k)
  have hsub : I_b ⊆ Ioo (-(S.a_raw k)) (S.a_raw k) := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hf_d : ∀ x ∈ I_b, HasDerivAt (fun u => diracX S.C (S.e_canon k u))
      (2 * Real.pi * Real.sinh (2 * Real.pi * Real.sqrt (2 * S.C * S.e_canon k x)) *
        (S.C / Real.sqrt (2 * S.C * S.e_canon k x)) * deriv (S.e_canon k) x) x := fun x hx =>
    (hasDerivAt_diracX S.hC (S.he_pos_open k x (hsub hx))).comp x
      (((S.he_C1 k).differentiableOn (by norm_num) x (hsub hx)).differentiableAt (isOpen_Ioo.mem_nhds (hsub hx)) |>.hasDerivAt)
  have hder_c : ContinuousOn (fun x => 2 * Real.pi * Real.sinh (2 * Real.pi * Real.sqrt (2 * S.C * S.e_canon k x)) *
      (S.C / Real.sqrt (2 * S.C * S.e_canon k x)) * deriv (S.e_canon k) x) I_b := by
    have he_b := (S.he_cont k).mono fun x hx => ⟨(hsub hx).1.le, (hsub hx).2.le⟩
    have hsq_c : ContinuousOn (fun x => Real.sqrt (2 * S.C * S.e_canon k x)) I_b :=
      Real.continuous_sqrt.comp_continuousOn (continuousOn_const.mul he_b)
    have hsq_ne : ∀ x ∈ I_b, Real.sqrt (2 * S.C * S.e_canon k x) ≠ 0 := fun x hx =>
      (Real.sqrt_pos.mpr (mul_pos (mul_pos two_pos S.hC) (S.he_pos_open k x (hsub hx)))).ne'
    exact ((continuousOn_const.mul (Real.continuous_sinh.comp_continuousOn (continuousOn_const.mul hsq_c))).mul
      (continuousOn_const.div hsq_c hsq_ne)).mul (((S.he_C1 k).continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl).mono hsub)
  rcases isCompact_Icc.exists_bound_of_continuousOn hder_c with ⟨M, hM⟩
  refine ⟨max M 0, le_max_right _ _, fun x hx y hy => ?_⟩
  have hnorm := (convex_Icc (-(S.a_raw k) + S.commonWidth k) (S.a_raw k - S.commonWidth k)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun u => diracX S.C (S.e_canon k u))
    (f' := fun z => 2 * Real.pi * Real.sinh (2 * Real.pi * Real.sqrt (2 * S.C * S.e_canon k z)) *
      (S.C / Real.sqrt (2 * S.C * S.e_canon k z)) * deriv (S.e_canon k) z)
    (C := max M 0)
    (fun z hz => (hf_d z hz).hasDerivWithinAt) (fun z hz => (hM z hz).trans (le_max_left M 0)) hy hx
  simpa only [Real.norm_eq_abs] using hnorm

/-- **Instantiated Physical Co-Moving Density Data at Scale `k`:**
constructs `PhysicalCoMovingDensityData` with exact head `S.headIdx k`, prescribed determinant
weights `S.modeWeight k`, common `C¹` plateau cutoff `S.commonCutoff k`, and earned `(r_min, lip_Xe)`. -/
def toPhysicalData (S : PhysicalSourceSequence) (k : ℕ) : PhysicalCoMovingDensityData where
  C := S.C
  a_raw := S.a_raw k
  a_lo := -(S.a_raw k) + S.commonWidth k
  a_hi := S.a_raw k - S.commonWidth k
  m := S.m k
  L_cut := S.L_cut k
  r_min := (S.exists_band_r_min k).choose
  lip_Xe := (S.exists_band_lip_Xe k).choose
  I := S.headIdx k
  W := S.modeWeight k
  r := S.r k
  h_q := S.h_q k
  χ := S.commonCutoff k
  E_q := S.E_q k
  e_canon := S.e_canon k
  hC := S.hC
  ha_raw := S.ha_raw k
  ha_lo := by linarith [(S.commonCutoff_spec k).1]
  ha_lo_hi := by have h := S.commonCutoff_spec k; linarith [h.1, h.2.1]
  ha_hi := by linarith [(S.commonCutoff_spec k).1]
  hm := S.hm k
  hL_cut := S.hL_cut k
  hI_pos := fun n hn => (S.headIdx_mem_bounds k hn).1
  hW_nonneg := fun n _ => (S.modeWeight_bounds k n).1
  hr_cont := S.hr_cont k
  hr_nonneg := S.hr_nonneg k
  hr_int_one := S.hr_int_one k
  hr_min_pos := (S.exists_band_r_min k).choose_spec.1
  hr_lb_band := (S.exists_band_r_min k).choose_spec.2
  hr_pos_open := S.hr_pos_open k
  hr_C1 := S.hr_C1 k
  hhq_pos_open := S.hhq_pos_open k
  hhq_C1 := S.hhq_C1 k
  hχ_C1 := (S.commonCutoff_spec k).2.2.1.of_le (by simp)
  hχ_supp := fun x hx => (S.commonCutoff_spec k).2.2.2.2.1 x (by
    rw [Set.mem_Ioo, not_and_or] at hx; rcases hx with h | h
    · exact Or.inl (not_lt.mp h)
    · exact Or.inr (not_lt.mp h))
  hlip_Xe_nonneg := (S.exists_band_lip_Xe k).choose_spec.1
  hlip_Xe := (S.exists_band_lip_Xe k).choose_spec.2

/-! ### Section 4: Base Partition (`hZ_lim`) and Disk Two-Point Function (`hF₀_lim`) -/

lemma pull_cos_mem_Icc (S : PhysicalSourceSequence) (k : ℕ) (s : ℝ) :
    S.a_raw k * Real.cos (mesh k * s) ∈ Icc (-(S.a_raw k)) (S.a_raw k) := by
  have hc := Real.abs_cos_le_one (mesh k * s); rw [abs_le] at hc
  exact ⟨by nlinarith [S.ha_raw k], by nlinarith [S.ha_raw k]⟩

lemma continuousOn_pull_rho (S : PhysicalSourceSequence) (k : ℕ) :
    ContinuousOn (S.ρ_pull k) (Ioo 0 (Real.pi / mesh k)) :=
  (((continuousOn_const.mul ((S.hr_cont k).comp
      (by fun_prop : Continuous fun s => S.a_raw k * Real.cos (mesh k * s)).continuousOn
      fun s _ => S.pull_cos_mem_Icc k s)).mul continuousOn_const).mul continuousOn_const).mul
    (by fun_prop : Continuous fun s => Real.sin (mesh k * s)).continuousOn

lemma rhoPull_nonneg (S : PhysicalSourceSequence) (k : ℕ) {s : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) (Real.pi / mesh k)) : 0 ≤ S.ρ_pull k s := by
  have hm := mesh_pos k
  have hsin : 0 ≤ Real.sin (mesh k * s) := (Real.sin_pos_of_pos_of_lt_pi (mul_pos hm hs.1)
    (by have := mul_lt_mul_of_pos_left hs.2 hm; rwa [mul_div_cancel₀ _ hm.ne'] at this)).le
  have hr := S.hr_nonneg k _ (S.pull_cos_mem_Icc k s)
  unfold PhysicalSourceSequence.ρ_pull; have := S.hm k; have := S.ha_raw k; positivity

lemma integrableOn_rhoPull_majorant (S : PhysicalSourceSequence) {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun s : ℝ => S.A₀ * (1 + s) * Real.exp (-(t * S.c_star) * s ^ 2 + (2 * Real.pi) * s))
      (Ioi 0) volume := by
  set α : ℝ := t * S.c_star / 2; have hα : 0 < α := by have := S.hc_star; positivity
  set K : ℝ := S.A₀ * Real.exp (Real.pi ^ 2 / α)
  have hdom : IntegrableOn (fun s : ℝ => K * (Real.exp (-α * s ^ 2) + s * Real.exp (-α * s ^ 2))) (Ioi 0) volume :=
    ((integrable_exp_neg_mul_sq hα).integrableOn.add
      (by simpa [Real.rpow_one] using (integrable_rpow_mul_exp_neg_mul_sq hα (by norm_num : (-1 : ℝ) < 1)).integrableOn)).const_mul K
  refine hdom.mono' (by fun_prop : Continuous _).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
  rw [Real.norm_of_nonneg (by have := S.hA₀; positivity)]
  have hexp : Real.exp (-(t * S.c_star) * s ^ 2 + 2 * Real.pi * s) ≤ Real.exp (Real.pi ^ 2 / α) * Real.exp (-α * s ^ 2) := by
    rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
    have hsq : 0 ≤ α * (s - Real.pi / α) ^ 2 := mul_nonneg hα.le (sq_nonneg _)
    have hα2 : t * S.c_star = 2 * α := by dsimp only [α]; ring
    rw [hα2]; field_simp [hα.ne'] at hsq ⊢; nlinarith
  have h1 := mul_le_mul_of_nonneg_left hexp (show 0 ≤ S.A₀ * (1 + s) by have := S.hA₀; positivity)
  linarith [show S.A₀ * (1 + s) * (Real.exp (Real.pi ^ 2 / α) * Real.exp (-α * s ^ 2)) =
    K * (Real.exp (-α * s ^ 2) + s * Real.exp (-α * s ^ 2)) by dsimp only [K]; ring]

lemma pull_exp_rho_le (S : PhysicalSourceSequence) (k : ℕ) {p s : ℝ} (hp : 0 < p)
    (hio : s ∈ Ioo (0 : ℝ) (Real.pi / mesh k)) :
    Real.exp (-p * S.E_pull k s) * S.ρ_pull k s ≤
      S.A₀ * (1 + s) * Real.exp (-(p * S.c_star) * s ^ 2 + 2 * Real.pi * s) := by
  have hlb : S.c_star * s ^ 2 ≤ S.E_pull k s := S.hE_lb k s hio
  have he : Real.exp (-p * S.E_pull k s) ≤ Real.exp (-(p * S.c_star) * s ^ 2) :=
    Real.exp_le_exp.mpr (by nlinarith)
  calc Real.exp (-p * S.E_pull k s) * S.ρ_pull k s
      ≤ Real.exp (-(p * S.c_star) * s ^ 2) * (S.A₀ * (1 + s) * Real.exp (2 * Real.pi * s)) :=
        mul_le_mul he (S.hρ_bd k s hio) (S.rhoPull_nonneg k hio) (Real.exp_pos _).le
    _ = S.A₀ * (1 + s) * Real.exp (-(p * S.c_star) * s ^ 2 + 2 * Real.pi * s) := by rw [Real.exp_add]; ring

lemma tail_bareKernel_integral_bounds (S : PhysicalSourceSequence) (k : ℕ) {p : ℝ} (hp : 0 < p) (E₀ : ℝ) :
    0 ≤ (∫ E in Ioi (S.L_cut k), diracRho S.C E * diracBareKernel S.C E₀ E * Real.exp (-p * E)) ∧
    (∫ E in Ioi (S.L_cut k), diracRho S.C E * diracBareKernel S.C E₀ E * Real.exp (-p * E)) ≤
      (Real.pi / (4 * S.C)) * ∫ E in Ioi (S.L_cut k), diracRho S.C E * Real.exp (-p * E) := by
  have hdom := (integrableOn_diracRho_exp_tail S.hC hp (S.hL_cut k)).const_mul (Real.pi / (4 * S.C))
  have hpt : ∀ E ∈ Ioi (S.L_cut k), diracRho S.C E * diracBareKernel S.C E₀ E * Real.exp (-p * E) ≤
      (Real.pi / (4 * S.C)) * (diracRho S.C E * Real.exp (-p * E)) := fun E _ => by
    have := mul_le_mul_of_nonneg_left (diracBareKernel_le S.hC E₀ E) (diracRho_nonneg (E := E) S.hC.le)
    have h2 := mul_le_mul_of_nonneg_right this (Real.exp_pos (-p * E)).le; linarith
  have hrho_c : Continuous (diracRho S.C) := by
    unfold diracRho
    exact (continuous_const.mul (Real.continuous_sinh.comp (continuous_const.mul (Real.continuous_sqrt.comp (continuous_const.mul continuous_id))))).div_const _
  have hcont_tb : Continuous (fun E => diracRho S.C E * diracBareKernel S.C E₀ E * Real.exp (-p * E)) :=
    (hrho_c.mul ((continuous_diracBareKernel S.hC).comp (continuous_const.prodMk continuous_id))).mul (by fun_prop)
  have hint : IntegrableOn (fun E => diracRho S.C E * diracBareKernel S.C E₀ E * Real.exp (-p * E)) (Ioi (S.L_cut k)) volume :=
    hdom.mono' hcont_tb.aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun E hE => by
        rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (diracRho_nonneg S.hC.le) (diracBareKernel_pos S.hC _ _).le) (Real.exp_pos _).le)]
        exact hpt E hE))
  refine ⟨setIntegral_nonneg measurableSet_Ioi fun E _ =>
      mul_nonneg (mul_nonneg (diracRho_nonneg S.hC.le) (diracBareKernel_pos S.hC _ _).le) (Real.exp_pos _).le, ?_⟩
  rw [← integral_const_mul]; exact setIntegral_mono_on hint hdom measurableSet_Ioi hpt

lemma integral_window_eq_Ioi_indicator (S : PhysicalSourceSequence) (k : ℕ) {F : ℝ → ℝ}
    (hF : ContinuousOn (fun x => F x * S.r k x) (Icc (-(S.a_raw k)) (S.a_raw k))) :
    S.m k * ∫ x in (-(S.a_raw k))..(S.a_raw k), F x * S.r k x =
      ∫ s in Ioi (0 : ℝ), Set.indicator (Ioo 0 (Real.pi / mesh k))
        (fun s => F (S.a_raw k * Real.cos (mesh k * s)) * S.ρ_pull k s) s := by
  rw [integral_window_eq_s_integral (F := F) (S.ha_raw k) (mesh_pos k) hF,
    intervalIntegral.integral_of_le (div_nonneg Real.pi_pos.le (mesh_pos k).le),
    MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.setIntegral_indicator measurableSet_Ioo,
    show Ioi (0 : ℝ) ∩ Ioo (0 : ℝ) (Real.pi / mesh k) = Ioo 0 (Real.pi / mesh k) from inter_eq_right.mpr fun _ h => h.1]
  exact setIntegral_congr_fun measurableSet_Ioo fun _ _ => by unfold PhysicalSourceSequence.ρ_pull; ring

lemma pull_mem_Ioo (S : PhysicalSourceSequence) (k : ℕ) {s : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) (Real.pi / mesh k)) :
    S.a_raw k * Real.cos (mesh k * s) ∈ Ioo (-(S.a_raw k)) (S.a_raw k) := by
  have hm := mesh_pos k
  have hsin : 0 < Real.sin (mesh k * s) := Real.sin_pos_of_pos_of_lt_pi (mul_pos hm hs.1)
    (by have := mul_lt_mul_of_pos_left hs.2 hm; rwa [mul_div_cancel₀ _ hm.ne'] at this)
  have hcos : |Real.cos (mesh k * s)| < 1 := by
    rw [abs_lt]; constructor <;> nlinarith [Real.sin_sq_add_cos_sq (mesh k * s), sq_pos_of_pos hsin]
  rw [abs_lt] at hcos; exact ⟨by nlinarith [S.ha_raw k], by nlinarith [S.ha_raw k]⟩

lemma ev_mem_Ioo {s : ℝ} (hs : 0 < s) : ∀ᶠ k : ℕ in atTop, s ∈ Ioo (0 : ℝ) (Real.pi / mesh k) :=
  (((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_mul_const Real.pi_pos).eventually
    (Filter.eventually_gt_atTop s)).mono fun k hk => ⟨hs, by rw [pi_div_mesh]; exact hk⟩

lemma win_exp_le (S : PhysicalSourceSequence) (k : ℕ) {p : ℝ} (hp : 0 < p) :
    S.m k * ∫ x in (-(S.a_raw k))..(S.a_raw k), Real.exp (-p * S.E_q k x) * S.r k x ≤
      ∫ s in Ioi (0 : ℝ), S.A₀ * (1 + s) * Real.exp (-(p * S.c_star) * s ^ 2 + 2 * Real.pi * s) := by
  rw [S.integral_window_eq_Ioi_indicator k (F := fun x => Real.exp (-p * S.E_q k x)) ((Real.continuous_exp.comp_continuousOn ((continuousOn_const (c := -p)).mul (S.hEq_cont k))).mul (S.hr_cont k))]
  have hc : ContinuousOn (fun s => Real.exp (-p * S.E_pull k s) * S.ρ_pull k s) (Ioo 0 (Real.pi / mesh k)) :=
    (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul ((S.hEq_cont k).comp
      (by fun_prop : Continuous fun s => S.a_raw k * Real.cos (mesh k * s)).continuousOn fun s _ => S.pull_cos_mem_Icc k s))).mul (S.continuousOn_pull_rho k)
  have hint_ind : IntegrableOn (Set.indicator (Ioo 0 (Real.pi / mesh k)) (fun s => Real.exp (-p * S.E_pull k s) * S.ρ_pull k s)) (Ioi 0) volume :=
    (S.integrableOn_rhoPull_majorant hp).mono'
      (((aestronglyMeasurable_indicator_iff measurableSet_Ioo).mpr (hc.aestronglyMeasurable measurableSet_Ioo)).mono_measure Measure.restrict_le_self)
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun s (hs : 0 < s) => by
        by_cases hio : s ∈ Ioo (0 : ℝ) (Real.pi / mesh k)
        · rw [Set.indicator_of_mem hio, Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (S.rhoPull_nonneg k hio))]; exact S.pull_exp_rho_le k hp hio
        · rw [Set.indicator_of_notMem hio, norm_zero]; have := S.hA₀; positivity))
  refine setIntegral_mono_on hint_ind (S.integrableOn_rhoPull_majorant hp) measurableSet_Ioi fun s (hs : 0 < s) => ?_
  by_cases hio : s ∈ Ioo (0 : ℝ) (Real.pi / mesh k)
  · rw [Set.indicator_of_mem hio]; exact S.pull_exp_rho_le k hp hio
  · rw [Set.indicator_of_notMem hio]; have := S.hA₀; positivity

/-- **Base Partition Convergence (`hZ_lim`):**
`(S.toPhysicalData k).physicalZBase β → canonZ S.C β` as `k → ∞`. -/
theorem physicalZBase_tendsto_canonZ (S : PhysicalSourceSequence) {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun k => (S.toPhysicalData k).physicalZBase β) atTop (𝓝 (canonZ S.C β : ℂ)) := by
  suffices hR : Tendsto (fun k =>
      S.m k * (∫ x in (-(S.a_raw k))..(S.a_raw k), Real.exp (-β * S.E_q k x) * S.r k x) +
        ∫ E in Ioi (S.L_cut k), diracRho S.C E * Real.exp (-β * E)) atTop (𝓝 (canonZ S.C β)) by
    refine (Complex.continuous_ofReal.tendsto _ |>.comp hR).congr fun k => ?_
    dsimp only [Function.comp_apply]
    unfold PhysicalCoMovingDensityData.physicalZBase FiniteHeadDensitySource.scalarTrace
    congr 1; congr 1; congr 1
    exact intervalIntegral.integral_congr fun x _ => by
      rw [(S.toPhysicalData k).toFiniteHeadDensitySource.perturbedDensity_small_D
        (S.toPhysicalData k).toFiniteHeadDensitySource.one_le_activeThreshold]; rfl
  have hwin : Tendsto (fun k => S.m k * ∫ x in (-(S.a_raw k))..(S.a_raw k), Real.exp (-β * S.E_q k x) * S.r k x)
      atTop (𝓝 (canonZ S.C β)) := by
    simp_rw [fun k => S.integral_window_eq_Ioi_indicator k (F := fun x => Real.exp (-β * S.E_q k x)) ((Real.continuous_exp.comp_continuousOn ((continuousOn_const (c := -β)).mul (S.hEq_cont k))).mul (S.hr_cont k))]
    unfold canonZ
    refine MeasureTheory.tendsto_integral_of_dominated_convergence _ (fun k =>
      ((aestronglyMeasurable_indicator_iff measurableSet_Ioo).mpr (((Real.continuous_exp.comp_continuousOn (continuousOn_const.mul ((S.hEq_cont k).comp
        (by fun_prop : Continuous fun s => S.a_raw k * Real.cos (mesh k * s)).continuousOn fun s _ => S.pull_cos_mem_Icc k s))).mul (S.continuousOn_pull_rho k)).aestronglyMeasurable measurableSet_Ioo)).mono_measure Measure.restrict_le_self)
      (S.integrableOn_rhoPull_majorant hβ)
      (fun k => (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun s (hs : 0 < s) => by
        by_cases hio : s ∈ Ioo (0 : ℝ) (Real.pi / mesh k)
        · rw [Set.indicator_of_mem hio, Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (S.rhoPull_nonneg k hio))]; exact S.pull_exp_rho_le k hβ hio
        · rw [Set.indicator_of_notMem hio, norm_zero]; have := S.hA₀; positivity))
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun s (hs : 0 < s) =>
        ((((Real.continuous_exp.tendsto _).comp ((S.hE_lim s hs).const_mul (-β))).mul (S.hρ_lim s hs)).congr'
          ((ev_mem_Ioo hs).mono fun k hk => (Set.indicator_of_mem hk _).symm)).trans (le_of_eq (by congr 1; ring))))
  simpa using hwin.add (diracTail_tendsto_zero S.hC hβ S.hL_top)

end PhysicalSourceSequence

lemma continuous_diracRho {C : ℝ} : Continuous (diracRho C) := by
  unfold diracRho; exact (continuous_const.mul (Real.continuous_sinh.comp (continuous_const.mul (Real.continuous_sqrt.comp (continuous_const.mul continuous_id))))).div_const _

lemma integrableOn_diracRho_exp_Ioi {C p : ℝ} (hC : 0 < C) (hp : 0 < p) :
    IntegrableOn (fun E : ℝ => diracRho C E * Real.exp (-p * E)) (Ioi 0) volume := by
  have hun : Ioi (0 : ℝ) = Ioc (0 : ℝ) 1 ∪ Ioi (1 : ℝ) := by
    ext E; simp only [mem_Ioi, mem_union, mem_Ioc]
    exact ⟨fun h => if h1 : E ≤ 1 then Or.inl ⟨h, h1⟩ else Or.inr (lt_of_not_ge h1), fun h => h.elim (fun h => h.1) (fun h => by linarith)⟩
  rw [hun]
  exact ((continuous_diracRho.mul (by fun_prop : Continuous fun E : ℝ => Real.exp (-p * E))).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self).union
    (integrableOn_diracRho_exp_tail hC hp zero_lt_one)

lemma diracBareKernel_pull_eq_S {C s r : ℝ} (hC : 0 < C) (hs : 0 ≤ s) (hr : 0 ≤ r) :
    diracBareKernel C (diracEnergyS C s) (diracEnergyS C r) = diracBareKernelS C s r := by
  unfold diracBareKernel diracBareKernelS; rw [diracX_energyS hC hs, diracX_energyS hC hr]

/-- Exact `E`-derivative of `diracBareKernel C E E'` and smooth `s`-derivative of `diracBareKernelS`. -/
def diracBareKernelDerivE (C E E' : ℝ) : ℝ :=
  -(Real.pi / (2 * C)) * (2 * Real.pi * Real.sinh (2 * Real.pi * Real.sqrt (2 * C * E)) * (C / Real.sqrt (2 * C * E))) / (diracX C E + diracX C E') ^ 2

def diracBareKernelSDerivS (C s r : ℝ) : ℝ :=
  -(Real.pi ^ 2 * Real.sinh (2 * Real.pi * s)) / (C * (Real.cosh (2 * Real.pi * s) + Real.cosh (2 * Real.pi * r)) ^ 2)

lemma hasDerivAt_diracBareKernel_left {C E E' : ℝ} (hC : 0 < C) (hE : 0 < E) :
    HasDerivAt (fun u => diracBareKernel C u E') (diracBareKernelDerivE C E E') E := by
  have hden : diracX C E + diracX C E' ≠ 0 := (add_pos (diracX_pos C E) (diracX_pos C E')).ne'
  refine ((((hasDerivAt_diracX hC hE).add_const (diracX C E')).inv hden).const_mul (Real.pi / (2 * C))).congr_of_eventuallyEq
    (Eventually.of_forall fun u => by dsimp only [Pi.inv_apply]; unfold diracBareKernel; field_simp [hC.ne', (add_pos (diracX_pos C u) (diracX_pos C E')).ne']) |>.congr_deriv ?_
  unfold diracBareKernelDerivE; field_simp [hC.ne', hden]

lemma abs_diracBareKernelDerivE_le {C E E' : ℝ} (hC : 0 < C) (hE : 0 < E) :
    |diracBareKernelDerivE C E E'| ≤ 2 * Real.pi ^ 3 := by
  have hX' := diracX_deriv_div_le hC hE; have hX1 := one_le_diracX C E; have hX2 := one_le_diracX C E'
  unfold diracBareKernelDerivE
  rw [abs_div, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < Real.pi / (2 * C)), abs_of_nonneg hX'.1, abs_of_pos (sq_pos_of_pos (by linarith : 0 < diracX C E + diracX C E'))]
  exact (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hX'.2 (by positivity)) (by linarith) (by nlinarith : diracX C E ≤ (diracX C E + diracX C E') ^ 2)).trans_eq
    (by field_simp [hC.ne', (show diracX C E ≠ 0 by linarith)]; ring)

lemma hasDerivAt_diracBareKernelS_left {C : ℝ} (hC : 0 < C) (s r : ℝ) :
    HasDerivAt (fun t => diracBareKernelS C t r) (diracBareKernelSDerivS C s r) s := by
  have hch : HasDerivAt (fun t => Real.cosh (2 * Real.pi * t) + Real.cosh (2 * Real.pi * r)) (2 * Real.pi * Real.sinh (2 * Real.pi * s)) s := by
    convert ((Real.hasDerivAt_cosh (2 * Real.pi * s)).comp s (by simpa using (hasDerivAt_id s).const_mul (2 * Real.pi))).add_const _ using 1; ring
  have hden : Real.cosh (2 * Real.pi * s) + Real.cosh (2 * Real.pi * r) ≠ 0 := (add_pos (Real.cosh_pos _) (Real.cosh_pos _)).ne'
  refine ((hch.inv hden).const_mul (Real.pi / (2 * C))).congr_of_eventuallyEq
    (Eventually.of_forall fun t => by dsimp only [Pi.inv_apply]; unfold diracBareKernelS; field_simp [hC.ne', (add_pos (Real.cosh_pos _) (Real.cosh_pos _)).ne']) |>.congr_deriv ?_
  unfold diracBareKernelSDerivS; field_simp [hC.ne', hden]

lemma abs_diracBareKernelSDerivS_le {C : ℝ} (hC : 0 < C) (s r : ℝ) :
    |diracBareKernelSDerivS C s r| ≤ Real.pi ^ 2 / C := by
  unfold diracBareKernelSDerivS
  have hsh : |Real.sinh (2 * Real.pi * s)| ≤ Real.cosh (2 * Real.pi * s) := by
    rw [abs_le, Real.sinh_eq, Real.cosh_eq]; constructor <;> linarith [Real.exp_pos (2 * Real.pi * s), Real.exp_pos (-(2 * Real.pi * s))]
  have hch1 := Real.one_le_cosh (2 * Real.pi * s); have hch2 := Real.one_le_cosh (2 * Real.pi * r)
  rw [abs_div, abs_neg, abs_mul, abs_of_pos (by positivity : 0 < Real.pi ^ 2), abs_mul, abs_of_pos hC,
    abs_of_pos (sq_pos_of_pos (by linarith : 0 < Real.cosh (2 * Real.pi * s) + Real.cosh (2 * Real.pi * r)))]
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hsh.trans (by nlinarith : Real.cosh (2 * Real.pi * s) ≤ (Real.cosh (2 * Real.pi * s) + Real.cosh (2 * Real.pi * r)) ^ 2)) (by positivity)) (by positivity)).trans_eq
    (by field_simp [hC.ne', (show Real.cosh (2 * Real.pi * s) + Real.cosh (2 * Real.pi * r) ≠ 0 by linarith)])

lemma diracBareKernelDerivE_mul_jac {C s r : ℝ} (hC : 0 < C) (hs : 0 < s) (hr : 0 ≤ r) :
    diracBareKernelDerivE C (diracEnergyS C s) (diracEnergyS C r) * (s / C) = diracBareKernelSDerivS C s r := by
  unfold diracBareKernelDerivE diracBareKernelSDerivS
  rw [diracX_energyS hC hs.le, diracX_energyS hC hr,
    show Real.sqrt (2 * C * diracEnergyS C s) = s by unfold diracEnergyS; rw [show 2 * C * (s ^ 2 / (2 * C)) = s ^ 2 by field_simp [hC.ne'], Real.sqrt_sq hs.le]]
  field_simp [hC.ne', hs.ne', (add_pos (Real.cosh_pos _) (Real.cosh_pos _)).ne']

lemma continuousOn_diracBareKernelDerivE {C : ℝ} (hC : 0 < C) :
    ContinuousOn (fun w : ℝ × ℝ => diracBareKernelDerivE C w.1 w.2) (Ioi 0 ×ˢ univ) := by
  unfold diracBareKernelDerivE
  have hsq_c : ContinuousOn (fun w : ℝ × ℝ => Real.sqrt (2 * C * w.1)) (Ioi 0 ×ˢ univ) := by fun_prop
  exact (continuousOn_const.mul ((continuousOn_const.mul (Real.continuous_sinh.comp_continuousOn (continuousOn_const.mul hsq_c))).mul
    (continuousOn_const.div hsq_c fun w hw => (Real.sqrt_pos.mpr (mul_pos (by positivity) hw.1)).ne'))).div
    ((((continuous_diracX C).comp continuous_fst).add ((continuous_diracX C).comp continuous_snd)).pow 2).continuousOn
    fun w _ => (sq_pos_of_pos (add_pos (diracX_pos C w.1) (diracX_pos C w.2))).ne'

end PhysicalSourceFamily

end SixBirdsBH.Replica.Gravitational.ReplicaCoMoving
