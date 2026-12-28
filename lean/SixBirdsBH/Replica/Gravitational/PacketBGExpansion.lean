import SixBirdsBH.Replica.Gravitational.PacketBGWall
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Faithful Borot–Guionnet Proposition 1.1 & Eq. (1-5) Specialization and Parity Exclusions

Establishes the fixed-`ℓ` Borot–Guionnet resolvent expansion and finite parity exclusions:
1. Exact finite-`M` Cauchy–Stieltjes resolvent correlators `bgW1` and `bgW2` on
   `nativeWallLaw (canonicalHeatQ lam) M`, proved identical to their `WallInverse.law`
   counterparts via `PacketBGWall.nativeWallLaw_integral_eq_ordered`.
2. Direct algebraic encoding of Borot–Guionnet eq. (1-5) (`bgBetaTerm`) and finite proof
   from `k = 2g - 2 + n` at `β = 2` that every odd-parity term vanishes: in particular the
   one-point `M^0`, one-point `M^{-2}`, and two-point `M^{-1}` coefficients are identically `0`.
3. Faithful statement of approved Borot–Guionnet Proposition 1.1 & eq. (1-5) (`BGProp11Input`,
   with zero BG Theorem 4.1, zero BG Prop. 5.2, zero Do–Norbury, and zero assumed parity).
4. Exact Cauchy contour integration + Fubini on `C(0, b + 1)` transferring `bgW1` / `bgW2`
   asymptotics to arbitrary entire tests `F, G : ℂ → ℂ` (in particular all weighted polynomials
   `W_p(z) = (a^2 - z^2)^10000 * p(z)`).
-/

noncomputable section

namespace SixBirdsBH.Replica.Gravitational.PacketBG

open MeasureTheory Set Filter Real Complex
open SixBirdsBH.Replica.Gravitational
open SixBirdsBH.Replica.Gravitational.CanonicalPacketTilt
open SixBirdsBH.Replica.Gravitational.BohrThermalEmissionContinuumReturn
open scoped ENNReal Topology BigOperators Real

set_option maxHeartbeats 1200000

/-! ### Section 1: Finite-`M` Resolvents and Exact Box/Ordered Agreement -/

section FiniteResolvents

/-- Unnormalized empirical Cauchy–Stieltjes resolvent `∑_{i=1}^M (z - x_i)^{-1}`. -/
def resolventSum {M : ℕ} (x : Fin M → ℝ) (z : ℂ) : ℂ :=
  ∑ i : Fin M, (z - (x i : ℂ))⁻¹

/-- Finite-`M` one-point correlator `W_1(z)` on `nativeWallLaw (canonicalHeatQ lam) M`. -/
def bgW1 (lam : ℝ) (M : ℕ) (z : ℂ) : ℂ :=
  ∫ x, resolventSum x z ∂(nativeWallLaw (canonicalHeatQ lam) M)

/-- Finite-`M` connected two-point correlator `W_2(z₁, z₂)` on `nativeWallLaw (canonicalHeatQ lam) M`. -/
def bgW2 (lam : ℝ) (M : ℕ) (z₁ z₂ : ℂ) : ℂ :=
  (∫ x, resolventSum x z₁ * resolventSum x z₂ ∂(nativeWallLaw (canonicalHeatQ lam) M)) -
    bgW1 lam M z₁ * bgW1 lam M z₂

/-- Linear statistic `∑_{i=1}^M F(x_i)` for a complex test function `F : ℂ → ℂ`. -/
def linearStat {M : ℕ} (F : ℂ → ℂ) (x : Fin M → ℝ) : ℂ :=
  ∑ i : Fin M, F (x i : ℂ)

/-- Real clamp onto `[-b, b]`. -/
private def clampCoord (b t : ℝ) : ℝ := max (-b) (min b t)

private theorem clampCoord_mem {b : ℝ} (hb : 0 ≤ b) (t : ℝ) : clampCoord b t ∈ Icc (-b) b :=
  ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private theorem clampCoord_eq_self {b t : ℝ} (ht : t ∈ Icc (-b) b) : clampCoord b t = t := by
  unfold clampCoord
  rw [min_eq_right ht.2, max_eq_right ht.1]

private theorem clampCoord_continuous (b : ℝ) : Continuous (clampCoord b) :=
  continuous_const.max (continuous_const.min continuous_id)

/-- Clamped resolvent agreeing with `(z - t)⁻¹` on `[-b, b]` and globally continuous on `ℝ^M`
whenever `z ∉ ofReal '' [-b, b]`. -/
private def clampedResolventSum {M : ℕ} (b : ℝ) (x : Fin M → ℝ) (z : ℂ) : ℂ :=
  ∑ i : Fin M, (z - (clampCoord b (x i) : ℂ))⁻¹

private theorem clampedResolventSum_eq_of_mem {M : ℕ} {b : ℝ} {x : Fin M → ℝ}
    (hx : ∀ i : Fin M, x i ∈ Icc (-b) b) (z : ℂ) :
    clampedResolventSum b x z = resolventSum x z :=
  Finset.sum_congr rfl fun i _ => by rw [clampCoord_eq_self (hx i)]

private theorem clampedResolventSum_continuous {M : ℕ} {b : ℝ} {z : ℂ}
    (hz : z ∉ Complex.ofReal '' Icc (-b) b) (hb : 0 ≤ b) :
    Continuous (fun x : Fin M → ℝ => clampedResolventSum b x z) := by
  refine continuous_finset_sum _ fun i _ => ?_
  have hne : ∀ x : Fin M → ℝ, z - (clampCoord b (x i) : ℂ) ≠ 0 := fun x h0 =>
    hz ⟨clampCoord b (x i), clampCoord_mem hb (x i), (sub_eq_zero.mp h0).symm⟩
  exact (continuous_const.sub (Complex.continuous_ofReal.comp
    ((clampCoord_continuous b).comp (continuous_apply i)))).inv₀ hne

private theorem clampedResolventSum_perm {M : ℕ} (b : ℝ) (z : ℂ)
    (σ : Equiv.Perm (Fin M)) (x : Fin M → ℝ) :
    clampedResolventSum b (x ∘ σ) z = clampedResolventSum b x z :=
  Fintype.sum_equiv σ (fun i => (z - (clampCoord b (x (σ i)) : ℂ))⁻¹)
    (fun i => (z - (clampCoord b (x i) : ℂ))⁻¹) (fun _ => rfl)

private theorem nativeWallLaw_ae_box {lam : ℝ} (M : ℕ) :
    ∀ᵐ x ∂(nativeWallLaw (canonicalHeatQ lam) M),
      ∀ i : Fin M, x i ∈ Icc (-WallInverse.wall lam) (WallInverse.wall lam) := by
  let b := WallInverse.wall lam
  have hm : MeasurableSet (Set.univ.pi fun _ : Fin M => Icc (-b) b) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have h1 : ∀ᵐ x ∂(volume.restrict (Set.univ.pi fun _ : Fin M => Icc (-b) b)),
      ∀ i : Fin M, x i ∈ Icc (-b) b :=
    (ae_restrict_mem hm).mono fun x hx i => hx i (Set.mem_univ i)
  unfold nativeWallLaw
  rw [ae_iff] at h1 ⊢
  simp only [Measure.smul_apply, smul_eq_mul, mul_eq_zero]
  exact Or.inr (withDensity_absolutelyContinuous _ _ h1)

theorem bgW1_eq_ordered {lam : ℝ} (hl : 0 < lam) {M : ℕ} (hM : 0 < M)
    {z : ℂ} (hz : z ∉ Complex.ofReal '' Icc (-WallInverse.wall lam) (WallInverse.wall lam)) :
    bgW1 lam M z = ∫ x, resolventSum x z ∂(WallInverse.law lam M) := by
  let b := WallInverse.wall lam
  have hb : 0 ≤ b := (WallInverse.wall_pos hl).le
  have hbox_eq : (fun x => resolventSum x z) =ᵐ[nativeWallLaw (canonicalHeatQ lam) M]
      fun x => clampedResolventSum b x z :=
    (nativeWallLaw_ae_box M).mono fun x hx => (clampedResolventSum_eq_of_mem hx z).symm
  have hord_eq : (fun x => resolventSum x z) =ᵐ[WallInverse.law lam M]
      fun x => clampedResolventSum b x z :=
    (WallInverse.inside lam M).mono fun x hx =>
      (clampedResolventSum_eq_of_mem (fun i => abs_le.mp (hx i)) z).symm
  rw [bgW1, integral_congr_ae hbox_eq, integral_congr_ae hord_eq]
  exact nativeWallLaw_integral_eq_ordered hl hM
    (clampedResolventSum_continuous hz hb) (clampedResolventSum_perm b z)

theorem bgW2_eq_ordered {lam : ℝ} (hl : 0 < lam) {M : ℕ} (hM : 0 < M)
    {z₁ z₂ : ℂ}
    (hz₁ : z₁ ∉ Complex.ofReal '' Icc (-WallInverse.wall lam) (WallInverse.wall lam))
    (hz₂ : z₂ ∉ Complex.ofReal '' Icc (-WallInverse.wall lam) (WallInverse.wall lam)) :
    bgW2 lam M z₁ z₂ =
      (∫ x, resolventSum x z₁ * resolventSum x z₂ ∂(WallInverse.law lam M)) -
        (∫ x, resolventSum x z₁ ∂(WallInverse.law lam M)) *
        (∫ x, resolventSum x z₂ ∂(WallInverse.law lam M)) := by
  let b := WallInverse.wall lam
  have hb : 0 ≤ b := (WallInverse.wall_pos hl).le
  have hbox_eq : (fun x => resolventSum x z₁ * resolventSum x z₂) =ᵐ[nativeWallLaw (canonicalHeatQ lam) M]
      fun x => clampedResolventSum b x z₁ * clampedResolventSum b x z₂ :=
    (nativeWallLaw_ae_box M).mono fun x hx => by
      dsimp only
      rw [clampedResolventSum_eq_of_mem hx z₁, clampedResolventSum_eq_of_mem hx z₂]
  have hord_eq : (fun x => resolventSum x z₁ * resolventSum x z₂) =ᵐ[WallInverse.law lam M]
      fun x => clampedResolventSum b x z₁ * clampedResolventSum b x z₂ :=
    (WallInverse.inside lam M).mono fun x hx => by
      dsimp only
      rw [clampedResolventSum_eq_of_mem (fun i => abs_le.mp (hx i)) z₁,
        clampedResolventSum_eq_of_mem (fun i => abs_le.mp (hx i)) z₂]
  rw [bgW2, bgW1_eq_ordered hl hM hz₁, bgW1_eq_ordered hl hM hz₂,
    integral_congr_ae hbox_eq, integral_congr_ae hord_eq]
  congr 1
  exact nativeWallLaw_integral_eq_ordered hl hM
    ((clampedResolventSum_continuous hz₁ hb).mul (clampedResolventSum_continuous hz₂ hb))
    (fun σ x => by rw [clampedResolventSum_perm, clampedResolventSum_perm])

end FiniteResolvents

/-! ### Section 2: Borot–Guionnet Eq. (1-5) and Direct Finite Parity Exclusions -/

section BGParity

/-- Exact Borot–Guionnet eq. (1-5) `β`-expansion for the `M^{-k}` coefficient of `W_n`:
`W_n^{V;{k}} = ∑_{g=0}^{⌊(k-n+2)/2⌋} (β/2)^{1-g-n} (1 - 2/β)^{k+2-2g-n} calW_n(g, k+2-2g-n)`. -/
def bgBetaTerm (n : ℕ) (k : ℤ) (β : ℝ) (calW : ℕ → ℕ → ℂ) : ℂ :=
  if (n : ℤ) - 2 ≤ k then
    ∑ g ∈ Finset.range (((k - (n : ℤ) + 2).toNat) / 2 + 1),
      (((β / 2 : ℝ) : ℂ) ^ ((1 : ℤ) - (g : ℤ) - (n : ℤ))) *
      (((1 - 2 / β : ℝ) : ℂ) ^ ((k - (n : ℤ) + 2).toNat - 2 * g)) *
      calW g ((k - (n : ℤ) + 2).toNat - 2 * g)
  else 0

/-- **Direct Finite Parity Exclusion at `β = 2` (from `k = 2g - 2 + n` in eq. 1-5).**
Whenever `(k - n + 2)` is odd, every summand has `l = k + 2 - 2g - n ≥ 1`, so `(1 - 2/2)^l = 0`
and `bgBetaTerm n k 2 calW = 0` identically. -/
theorem bgBetaTerm_eq_zero_of_beta_two_odd (n : ℕ) (k : ℤ) (calW : ℕ → ℕ → ℂ)
    (hodd : (k - (n : ℤ) + 2).toNat % 2 = 1) :
    bgBetaTerm n k 2 calW = 0 := by
  unfold bgBetaTerm
  split_ifs with hkn
  · refine Finset.sum_eq_zero fun g hg => ?_
    have hpos : 0 < (k - (n : ℤ) + 2).toNat - 2 * g := by
      have hgle : g ≤ (k - (n : ℤ) + 2).toNat / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hg)
      omega
    have hsub : (1 - 2 / (2 : ℝ) : ℝ) = 0 := by norm_num
    rw [hsub, Complex.ofReal_zero, zero_pow hpos.ne', mul_zero, zero_mul]
  · rfl

theorem bgBetaTerm_one_zero_eq_zero (calW : ℕ → ℕ → ℂ) :
    bgBetaTerm 1 0 2 calW = 0 :=
  bgBetaTerm_eq_zero_of_beta_two_odd 1 0 calW (by decide)

/-- Vanishing one-point `M^{-2}` coefficient at `β = 2` (`n = 1, k = 2 ⇒ k - n + 2 = 3`, odd). -/
theorem bgBetaTerm_one_two_eq_zero (calW : ℕ → ℕ → ℂ) :
    bgBetaTerm 1 2 2 calW = 0 :=
  bgBetaTerm_eq_zero_of_beta_two_odd 1 2 calW (by decide)

/-- Vanishing two-point `M^{-1}` coefficient at `β = 2` (`n = 2, k = 1 ⇒ k - n + 2 = 1`, odd). -/
theorem bgBetaTerm_two_one_eq_zero (calW : ℕ → ℕ → ℂ) :
    bgBetaTerm 2 1 2 calW = 0 :=
  bgBetaTerm_eq_zero_of_beta_two_odd 2 1 calW (by decide)

/-- **Faithful Borot–Guionnet Proposition 1.1 & Eq. (1-5) Expansion (`β = 2`, `n = 1, 2`).**
Records ONLY the compact-uniform `1/M` asymptotic expansions of `bgW1` and `bgW2` with
coefficients given by eq. (1-5) at `β = 2`. Contains NO auxiliary coefficient-continuity
premises, NO BG Theorem 4.1, NO BG Prop. 5.2, NO Do–Norbury, NO assumed parity cancellation,
and NO evaluated handle/annulus values. -/
structure BGProp11Expansion (lam : ℝ) (hl : 0 < lam) where
  calW1 : ℕ → ℕ → ℂ → ℂ
  calW2 : ℕ → ℕ → ℂ → ℂ → ℂ
  hW1_asymp : ∀ (K : ℤ), (-1 : ℤ) ≤ K →
    ∀ C : Set ℂ, IsCompact C → C ⊆ (Complex.ofReal '' Icc (-WallInverse.wall lam) (WallInverse.wall lam))ᶜ →
    ∀ ε > 0, ∀ᶠ M : ℕ in atTop, ∀ z ∈ C,
      ((M : ℝ) ^ K) *
        ‖bgW1 lam M z - ∑ k ∈ Finset.Icc (-1 : ℤ) K, ((M : ℂ) ^ (-k)) * bgBetaTerm 1 k 2 (fun g l => calW1 g l z)‖ ≤ ε
  hW2_asymp : ∀ (K : ℤ), (0 : ℤ) ≤ K →
    ∀ C₁ C₂ : Set ℂ, IsCompact C₁ → IsCompact C₂ →
    C₁ ⊆ (Complex.ofReal '' Icc (-WallInverse.wall lam) (WallInverse.wall lam))ᶜ →
    C₂ ⊆ (Complex.ofReal '' Icc (-WallInverse.wall lam) (WallInverse.wall lam))ᶜ →
    ∀ ε > 0, ∀ᶠ M : ℕ in atTop, ∀ z₁ ∈ C₁, ∀ z₂ ∈ C₂,
      ((M : ℝ) ^ K) *
        ‖bgW2 lam M z₁ z₂ - ∑ k ∈ Finset.Icc (0 : ℤ) K, ((M : ℂ) ^ (-k)) * bgBetaTerm 2 k 2 (fun g l => calW2 g l z₁ z₂)‖ ≤ ε

/-- **Published Borot–Guionnet Proposition 1.1 Application Interface (`β = 2`).**
An external theorem receiving the independently proved native-wall one-cut hypothesis
`BGOneCutHyp lam hl` and producing the fixed-`ℓ` compact-uniform resolvent expansion
`BGProp11Expansion lam hl`. -/
abbrev BGProp11Input (lam : ℝ) (hl : 0 < lam) :=
  BGOneCutHyp lam hl → BGProp11Expansion lam hl

/-- Specialize the published BG Proposition 1.1 theorem to the independently proved
native-wall one-cut hypothesis `native_wall_bg_hyp hl`. -/
def bgExpansionOfNative {lam : ℝ} {hl : 0 < lam} (bg : BGProp11Input lam hl) :
    BGProp11Expansion lam hl :=
  bg (native_wall_bg_hyp hl)

/-- One-point BG coefficient `W_1^{V;{k}}(z)` evaluated via eq. (1-5) at `β = 2`. -/
def BGProp11Expansion.W1Coeff {lam : ℝ} {hl : 0 < lam} (e : BGProp11Expansion lam hl) (k : ℤ) (z : ℂ) : ℂ :=
  bgBetaTerm 1 k 2 (fun g l => e.calW1 g l z)

/-- Two-point BG coefficient `W_2^{V;{k}}(z₁, z₂)` evaluated via eq. (1-5) at `β = 2`. -/
def BGProp11Expansion.W2Coeff {lam : ℝ} {hl : 0 < lam} (e : BGProp11Expansion lam hl) (k : ℤ) (z₁ z₂ : ℂ) : ℂ :=
  bgBetaTerm 2 k 2 (fun g l => e.calW2 g l z₁ z₂)

theorem BGProp11Expansion.W1Coeff_zero_eq_zero {lam : ℝ} {hl : 0 < lam} (e : BGProp11Expansion lam hl) (z : ℂ) :
    e.W1Coeff 0 z = 0 := bgBetaTerm_one_zero_eq_zero _

theorem BGProp11Expansion.W1Coeff_two_eq_zero {lam : ℝ} {hl : 0 < lam} (e : BGProp11Expansion lam hl) (z : ℂ) :
    e.W1Coeff 2 z = 0 := bgBetaTerm_one_two_eq_zero _

theorem BGProp11Expansion.W2Coeff_one_eq_zero {lam : ℝ} {hl : 0 < lam} (e : BGProp11Expansion lam hl) (z₁ z₂ : ℂ) :
    e.W2Coeff 1 z₁ z₂ = 0 := bgBetaTerm_two_one_eq_zero _

/-- Positive distance gap between any compact off-wall set `C ⊆ ([-b, b])ᶜ` and `[-b, b]`. -/
private theorem exists_pos_dist_of_compact_off_wall {lam : ℝ} (hl : 0 < lam)
    {C : Set ℂ} (hC : IsCompact C) (hC_ne : C.Nonempty)
    (hC_sub : C ⊆ (Complex.ofReal '' Icc (-WallInverse.wall lam) (WallInverse.wall lam))ᶜ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ C, ∀ t ∈ Icc (-WallInverse.wall lam) (WallInverse.wall lam),
      δ ≤ ‖z - (t : ℂ)‖ := by
  let b := WallInverse.wall lam
  have hb : 0 < b := WallInverse.wall_pos hl
  have hK : IsCompact (C ×ˢ Icc (-b) b) := hC.prod isCompact_Icc
  have hK_ne : (C ×ˢ Icc (-b) b).Nonempty := hC_ne.prod ⟨0, ⟨by linarith, hb.le⟩⟩
  have hcont : ContinuousOn (fun p : ℂ × ℝ => ‖p.1 - (p.2 : ℂ)‖) (C ×ˢ Icc (-b) b) :=
    ((continuous_fst.sub (Complex.continuous_ofReal.comp continuous_snd)).norm).continuousOn
  obtain ⟨⟨z₀, t₀⟩, ⟨hz₀, ht₀⟩, hmin⟩ := hK.exists_isMinOn hK_ne hcont
  have hpos : 0 < ‖z₀ - (t₀ : ℂ)‖ := by
    rw [norm_pos_iff, sub_ne_zero]
    intro heq
    exact hC_sub hz₀ ⟨t₀, ht₀, heq.symm⟩
  exact ⟨‖z₀ - (t₀ : ℂ)‖, hpos, fun z hz t ht => hmin (show (z, t) ∈ C ×ˢ Icc (-b) b from ⟨hz, ht⟩)⟩

private theorem clampedResolventSum_norm_le_of_dist {b δ : ℝ} (hb : 0 ≤ b) (hδ : 0 < δ)
    {M : ℕ} (x : Fin M → ℝ) {z : ℂ} (hdist : ∀ t ∈ Icc (-b) b, δ ≤ ‖z - (t : ℂ)‖) :
    ‖clampedResolventSum b x z‖ ≤ (M : ℝ) * δ⁻¹ := by
  refine (norm_sum_le _ _).trans ?_
  calc ∑ i : Fin M, ‖(z - (clampCoord b (x i) : ℂ))⁻¹‖
      ≤ ∑ _i : Fin M, δ⁻¹ := Finset.sum_le_sum fun i _ => by
        rw [norm_inv]; exact inv_anti₀ hδ (hdist _ (clampCoord_mem hb (x i)))
    _ = (M : ℝ) * δ⁻¹ := by simp

/-- Continuity of the finite-`M` one-point resolvent `bgW1 lam M` on any compact off-wall set `C`. -/
theorem bgW1_continuousOn_compact {lam : ℝ} (hl : 0 < lam) {M : ℕ} (hM : 0 < M)
    {C : Set ℂ} (hC : IsCompact C)
    (hC_sub : C ⊆ (Complex.ofReal '' Icc (-WallInverse.wall lam) (WallInverse.wall lam))ᶜ) :
    ContinuousOn (bgW1 lam M) C := by
  by_cases hC_ne : C.Nonempty
  · obtain ⟨δ, hδ, hdist⟩ := exists_pos_dist_of_compact_off_wall hl hC hC_ne hC_sub
    haveI : IsProbabilityMeasure (nativeWallLaw (canonicalHeatQ lam) M) :=
      native_wall_probability (Real.exp_pos _) (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hl)) hM
    refine ContinuousOn.congr (f := fun z => ∫ x, clampedResolventSum (WallInverse.wall lam) x z
        ∂(nativeWallLaw (canonicalHeatQ lam) M)) ?_ (fun z _ =>
      integral_congr_ae ((nativeWallLaw_ae_box M).mono fun x hx =>
        (clampedResolventSum_eq_of_mem hx z).symm))
    refine continuousOn_iff_continuous_restrict.mpr
      (continuous_of_dominated (bound := fun _ => (M : ℝ) * δ⁻¹) ?_ ?_ (integrable_const _) ?_)
    · intro z
      exact (clampedResolventSum_continuous (hC_sub z.2) (WallInverse.wall_pos hl).le).aestronglyMeasurable
    · intro z
      exact ae_of_all _ fun x => clampedResolventSum_norm_le_of_dist (WallInverse.wall_pos hl).le hδ x (hdist z.1 z.2)
    · refine ae_of_all _ fun x => continuous_finset_sum _ fun i _ => ?_
      have hne : ∀ z : C, z.1 - (clampCoord (WallInverse.wall lam) (x i) : ℂ) ≠ 0 := fun z h0 =>
        hC_sub z.2 ⟨clampCoord (WallInverse.wall lam) (x i),
          clampCoord_mem (WallInverse.wall_pos hl).le (x i), (sub_eq_zero.mp h0).symm⟩
      exact (continuous_subtype_val.sub continuous_const).inv₀ hne
  · rw [Set.not_nonempty_iff_eq_empty.mp hC_ne]
    exact continuousOn_empty _

/-- Continuity of the finite-`M` raw two-point resolvent expectation on any product `C₁ ×ˢ C₂`
of compact off-wall sets. -/
theorem bgW2_raw_continuousOn_compact {lam : ℝ} (hl : 0 < lam) {M : ℕ} (hM : 0 < M)
    {C₁ C₂ : Set ℂ} (hC₁ : IsCompact C₁) (hC₂ : IsCompact C₂)
    (hC₁_sub : C₁ ⊆ (Complex.ofReal '' Icc (-WallInverse.wall lam) (WallInverse.wall lam))ᶜ)
    (hC₂_sub : C₂ ⊆ (Complex.ofReal '' Icc (-WallInverse.wall lam) (WallInverse.wall lam))ᶜ) :
    ContinuousOn (fun p : ℂ × ℂ => ∫ x, resolventSum x p.1 * resolventSum x p.2
        ∂(nativeWallLaw (canonicalHeatQ lam) M)) (C₁ ×ˢ C₂) := by
  by_cases hne : (C₁ ×ˢ C₂).Nonempty
  · obtain ⟨⟨z₁₀, z₂₀⟩, hz₁₀, hz₂₀⟩ := hne
    obtain ⟨δ₁, hδ₁, hdist₁⟩ := exists_pos_dist_of_compact_off_wall hl hC₁ ⟨z₁₀, hz₁₀⟩ hC₁_sub
    obtain ⟨δ₂, hδ₂, hdist₂⟩ := exists_pos_dist_of_compact_off_wall hl hC₂ ⟨z₂₀, hz₂₀⟩ hC₂_sub
    haveI : IsProbabilityMeasure (nativeWallLaw (canonicalHeatQ lam) M) :=
      native_wall_probability (Real.exp_pos _) (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hl)) hM
    refine ContinuousOn.congr (f := fun p : ℂ × ℂ => ∫ x,
        clampedResolventSum (WallInverse.wall lam) x p.1 * clampedResolventSum (WallInverse.wall lam) x p.2
        ∂(nativeWallLaw (canonicalHeatQ lam) M)) ?_ (fun p _ =>
      integral_congr_ae ((nativeWallLaw_ae_box M).mono fun x hx => by
        dsimp only
        rw [clampedResolventSum_eq_of_mem hx p.1, clampedResolventSum_eq_of_mem hx p.2]))
    refine continuousOn_iff_continuous_restrict.mpr
      (continuous_of_dominated (bound := fun _ => ((M : ℝ) * δ₁⁻¹) * ((M : ℝ) * δ₂⁻¹)) ?_ ?_ (integrable_const _) ?_)
    · intro p
      exact ((clampedResolventSum_continuous (hC₁_sub p.2.1) (WallInverse.wall_pos hl).le).mul
        (clampedResolventSum_continuous (hC₂_sub p.2.2) (WallInverse.wall_pos hl).le)).aestronglyMeasurable
    · intro p
      exact ae_of_all _ fun x => by
        rw [norm_mul]
        exact mul_le_mul
          (clampedResolventSum_norm_le_of_dist (WallInverse.wall_pos hl).le hδ₁ x (hdist₁ p.1.1 p.2.1))
          (clampedResolventSum_norm_le_of_dist (WallInverse.wall_pos hl).le hδ₂ x (hdist₂ p.1.2 p.2.2))
          (norm_nonneg _) (by positivity)
    · refine ae_of_all _ fun x => ?_
      have hc1 : Continuous (fun p : ↑(C₁ ×ˢ C₂) => clampedResolventSum (WallInverse.wall lam) x p.1.1) :=
        continuous_finset_sum _ fun i _ => ((continuous_fst.comp continuous_subtype_val).sub continuous_const).inv₀
          fun p h0 => hC₁_sub p.2.1 ⟨clampCoord (WallInverse.wall lam) (x i),
            clampCoord_mem (WallInverse.wall_pos hl).le (x i), (sub_eq_zero.mp h0).symm⟩
      have hc2 : Continuous (fun p : ↑(C₁ ×ˢ C₂) => clampedResolventSum (WallInverse.wall lam) x p.1.2) :=
        continuous_finset_sum _ fun i _ => ((continuous_snd.comp continuous_subtype_val).sub continuous_const).inv₀
          fun p h0 => hC₂_sub p.2.2 ⟨clampCoord (WallInverse.wall lam) (x i),
            clampCoord_mem (WallInverse.wall_pos hl).le (x i), (sub_eq_zero.mp h0).symm⟩
      exact hc1.mul hc2
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    exact continuousOn_empty _

/-- Continuity of the finite-`M` connected two-point resolvent `bgW2 lam M` on any product `C₁ ×ˢ C₂`
of compact off-wall sets. -/
theorem bgW2_continuousOn_compact {lam : ℝ} (hl : 0 < lam) {M : ℕ} (hM : 0 < M)
    {C₁ C₂ : Set ℂ} (hC₁ : IsCompact C₁) (hC₂ : IsCompact C₂)
    (hC₁_sub : C₁ ⊆ (Complex.ofReal '' Icc (-WallInverse.wall lam) (WallInverse.wall lam))ᶜ)
    (hC₂_sub : C₂ ⊆ (Complex.ofReal '' Icc (-WallInverse.wall lam) (WallInverse.wall lam))ᶜ) :
    ContinuousOn (fun p : ℂ × ℂ => bgW2 lam M p.1 p.2) (C₁ ×ˢ C₂) :=
  (bgW2_raw_continuousOn_compact hl hM hC₁ hC₂ hC₁_sub hC₂_sub).sub
    (((bgW1_continuousOn_compact hl hM hC₁ hC₁_sub).comp continuousOn_fst (fun _ hp => hp.1)).mul
     ((bgW1_continuousOn_compact hl hM hC₂ hC₂_sub).comp continuousOn_snd (fun _ hp => hp.2)))

/-- **Derived Continuity of `A_{-1}(z) = lim M^{-1} W_{1,M}(z)`** on any compact off-wall set `C`,
proved publicly as a uniform limit of continuous finite-`M` resolvents (zero extra regularity assumed). -/
theorem BGProp11Expansion.W1Coeff_neg_one_continuousOn {lam : ℝ} {hl : 0 < lam}
    (e : BGProp11Expansion lam hl) {C : Set ℂ} (hC : IsCompact C)
    (hC_sub : C ⊆ (Complex.ofReal '' Icc (-WallInverse.wall lam) (WallInverse.wall lam))ᶜ) :
    ContinuousOn (e.W1Coeff (-1)) C := by
  have hunif : TendstoUniformlyOn (fun M : ℕ => fun z : ℂ => (M : ℂ)⁻¹ * bgW1 lam M z)
      (e.W1Coeff (-1)) atTop C := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hbg := e.hW1_asymp (-1) le_rfl C hC hC_sub (ε / 2) (half_pos hε)
    filter_upwards [hbg, eventually_ge_atTop 1] with M hM_bg hM1 z hz
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM1
    have hM_cne : (M : ℂ) ≠ 0 := by exact_mod_cast (Nat.pos_of_ne_zero (by omega)).ne'
    have h1 := hM_bg z hz
    have hIcc : Finset.Icc (-1 : ℤ) (-1) = {-1} := by decide
    rw [hIcc, Finset.sum_singleton, neg_neg, zpow_one, zpow_neg_one] at h1
    change dist (e.W1Coeff (-1) z) ((M : ℂ)⁻¹ * bgW1 lam M z) < ε
    rw [dist_comm, dist_eq_norm]
    have hrew : (M : ℂ)⁻¹ * bgW1 lam M z - e.W1Coeff (-1) z =
        (M : ℂ)⁻¹ * (bgW1 lam M z - (M : ℂ) * e.W1Coeff (-1) z) := by
      field_simp [hM_cne]
    rw [hrew, norm_mul, norm_inv, Complex.norm_natCast]
    exact lt_of_le_of_lt h1 (half_lt_self hε)
  refine hunif.continuousOn ((eventually_ge_atTop 1).mono fun M hM1 => ?_).frequently
  exact continuousOn_const.mul (bgW1_continuousOn_compact hl hM1 hC hC_sub)

/-- **Derived Continuity of `A_1(z) = lim M (W_{1,M}(z) - M A_{-1}(z))`** on any compact off-wall
set `C`, using the already-proved parity vanishing `A_0 = 0` and `W1Coeff_neg_one_continuousOn`. -/
theorem BGProp11Expansion.W1Coeff_one_continuousOn {lam : ℝ} {hl : 0 < lam}
    (e : BGProp11Expansion lam hl) {C : Set ℂ} (hC : IsCompact C)
    (hC_sub : C ⊆ (Complex.ofReal '' Icc (-WallInverse.wall lam) (WallInverse.wall lam))ᶜ) :
    ContinuousOn (e.W1Coeff 1) C := by
  have hA_m1 : ContinuousOn (e.W1Coeff (-1)) C := e.W1Coeff_neg_one_continuousOn hC hC_sub
  have hunif : TendstoUniformlyOn
      (fun M : ℕ => fun z : ℂ => (M : ℂ) * (bgW1 lam M z - (M : ℂ) * e.W1Coeff (-1) z))
      (e.W1Coeff 1) atTop C := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hbg := e.hW1_asymp 1 (by omega) C hC hC_sub (ε / 2) (half_pos hε)
    filter_upwards [hbg, eventually_ge_atTop 1] with M hM_bg hM1 z hz
    have hM_cne : (M : ℂ) ≠ 0 := by exact_mod_cast (Nat.pos_of_ne_zero (by omega)).ne'
    have h1 := hM_bg z hz
    have hIcc : Finset.Icc (-1 : ℤ) 1 = {-1, 0, 1} := by decide
    rw [hIcc, zpow_one] at h1
    have hsum : ∑ k ∈ ({-1, 0, 1} : Finset ℤ), ((M : ℂ) ^ (-k)) * bgBetaTerm 1 k 2 (fun g l => e.calW1 g l z) =
        (M : ℂ) * e.W1Coeff (-1) z + (M : ℂ)⁻¹ * e.W1Coeff 1 z := by
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
        Int.reduceNeg, Int.reduceEq, or_self, not_false_eq_true]
      change (M : ℂ) ^ (1 : ℤ) * e.W1Coeff (-1) z +
        ((M : ℂ) ^ (-(0 : ℤ)) * e.W1Coeff 0 z + (M : ℂ) ^ (-(1 : ℤ)) * e.W1Coeff 1 z) = _
      rw [e.W1Coeff_zero_eq_zero, mul_zero, zero_add, zpow_one, zpow_neg_one]
    rw [hsum] at h1
    change dist (e.W1Coeff 1 z) ((M : ℂ) * (bgW1 lam M z - (M : ℂ) * e.W1Coeff (-1) z)) < ε
    rw [dist_comm, dist_eq_norm]
    have hrew : (M : ℂ) * (bgW1 lam M z - (M : ℂ) * e.W1Coeff (-1) z) - e.W1Coeff 1 z =
        (M : ℂ) * (bgW1 lam M z - ((M : ℂ) * e.W1Coeff (-1) z + (M : ℂ)⁻¹ * e.W1Coeff 1 z)) := by
      field_simp [hM_cne]; ring
    rw [hrew, norm_mul, Complex.norm_natCast]
    exact lt_of_le_of_lt h1 (half_lt_self hε)
  refine hunif.continuousOn ((eventually_ge_atTop 1).mono fun M hM1 => ?_).frequently
  exact continuousOn_const.mul ((bgW1_continuousOn_compact hl hM1 hC hC_sub).sub (continuousOn_const.mul hA_m1))

/-- **Derived Continuity of `B_0(z, w) = lim W_{2,M}(z, w)`** on any product `C₁ ×ˢ C₂` of compact
off-wall sets, proved publicly as a uniform limit of continuous finite-`M` connected resolvents. -/
theorem BGProp11Expansion.W2Coeff_zero_continuousOn {lam : ℝ} {hl : 0 < lam}
    (e : BGProp11Expansion lam hl) {C₁ C₂ : Set ℂ} (hC₁ : IsCompact C₁) (hC₂ : IsCompact C₂)
    (hC₁_sub : C₁ ⊆ (Complex.ofReal '' Icc (-WallInverse.wall lam) (WallInverse.wall lam))ᶜ)
    (hC₂_sub : C₂ ⊆ (Complex.ofReal '' Icc (-WallInverse.wall lam) (WallInverse.wall lam))ᶜ) :
    ContinuousOn (fun p : ℂ × ℂ => e.W2Coeff 0 p.1 p.2) (C₁ ×ˢ C₂) := by
  have hunif : TendstoUniformlyOn (fun M : ℕ => fun p : ℂ × ℂ => bgW2 lam M p.1 p.2)
      (fun p : ℂ × ℂ => e.W2Coeff 0 p.1 p.2) atTop (C₁ ×ˢ C₂) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hbg := e.hW2_asymp 0 le_rfl C₁ C₂ hC₁ hC₂ hC₁_sub hC₂_sub (ε / 2) (half_pos hε)
    filter_upwards [hbg] with M hM_bg p hp
    have h1 := hM_bg p.1 hp.1 p.2 hp.2
    have hIcc : Finset.Icc (0 : ℤ) 0 = {0} := by decide
    rw [hIcc, Finset.sum_singleton, neg_zero, zpow_zero, zpow_zero, one_mul, one_mul] at h1
    change dist (e.W2Coeff 0 p.1 p.2) (bgW2 lam M p.1 p.2) < ε
    rw [dist_comm, dist_eq_norm]
    exact lt_of_le_of_lt h1 (half_lt_self hε)
  refine hunif.continuousOn ((eventually_ge_atTop 1).mono fun M hM1 => ?_).frequently
  exact bgW2_continuousOn_compact hl hM1 hC₁ hC₂ hC₁_sub hC₂_sub

end BGParity

/-! ### Section 3: Exact Contour Integration Transfer for Entire Tests -/

section ContourTransfer

/-- Standard enclosing contour radius `R = b + 1` around the hard wall `[-b, b]`. -/
def bgContourRadius (lam : ℝ) : ℝ := WallInverse.wall lam + 1

theorem bgContourRadius_pos {lam : ℝ} (hl : 0 < lam) : 0 < bgContourRadius lam := by
  unfold bgContourRadius; linarith [WallInverse.wall_pos hl]

theorem sphere_subset_compl_wall_of_gt {lam R : ℝ} (hR : WallInverse.wall lam < R) :
    Metric.sphere (0 : ℂ) R ⊆
      (Complex.ofReal '' Icc (-WallInverse.wall lam) (WallInverse.wall lam))ᶜ := by
  rintro z hz ⟨x, hx, rfl⟩
  rw [Metric.mem_sphere, dist_zero_right, Complex.norm_real, Real.norm_eq_abs] at hz
  have hle : |x| ≤ WallInverse.wall lam := abs_le.mpr hx
  linarith

theorem sphere_subset_compl_wall (lam : ℝ) :
    Metric.sphere (0 : ℂ) (bgContourRadius lam) ⊆
      (Complex.ofReal '' Icc (-WallInverse.wall lam) (WallInverse.wall lam))ᶜ :=
  sphere_subset_compl_wall_of_gt (by unfold bgContourRadius; linarith)

/-- One-point contour coefficient `(2πi)⁻¹ ∮_{C(0, b+1)} F(z) W_1^{V;{k}}(z) dz`, evaluated
via the explicit native-wall BG specialization `bgExpansionOfNative bg`. -/
def bgContourMeanCoeff {lam : ℝ} {hl : 0 < lam} (bg : BGProp11Input lam hl) (k : ℤ) (F : ℂ → ℂ) : ℂ :=
  (2 * π * I : ℂ)⁻¹ * ∮ z in C(0, bgContourRadius lam), F z * (bgExpansionOfNative bg).W1Coeff k z

/-- Two-point contour coefficient `(2πi)⁻² ∮∮ F(z₁) G(z₂) W_2^{V;{k}}(z₁, z₂) dz₁ dz₂`, evaluated
via the explicit native-wall BG specialization `bgExpansionOfNative bg`. -/
def bgContourCovCoeff {lam : ℝ} {hl : 0 < lam} (bg : BGProp11Input lam hl) (k : ℤ) (F G : ℂ → ℂ) : ℂ :=
  (2 * π * I : ℂ)⁻¹ * ((2 * π * I : ℂ)⁻¹ *
    ∮ z₁ in C(0, bgContourRadius lam), F z₁ * (∮ z₂ in C(0, bgContourRadius lam), G z₂ * (bgExpansionOfNative bg).W2Coeff k z₁ z₂))

theorem bgContourMeanCoeff_zero_eq_zero {lam : ℝ} {hl : 0 < lam} (bg : BGProp11Input lam hl) (F : ℂ → ℂ) :
    bgContourMeanCoeff bg 0 F = 0 := by
  unfold bgContourMeanCoeff
  simp [(bgExpansionOfNative bg).W1Coeff_zero_eq_zero, circleIntegral]

theorem bgContourMeanCoeff_two_eq_zero {lam : ℝ} {hl : 0 < lam} (bg : BGProp11Input lam hl) (F : ℂ → ℂ) :
    bgContourMeanCoeff bg 2 F = 0 := by
  unfold bgContourMeanCoeff
  simp [(bgExpansionOfNative bg).W1Coeff_two_eq_zero, circleIntegral]

theorem bgContourCovCoeff_one_eq_zero {lam : ℝ} {hl : 0 < lam} (bg : BGProp11Input lam hl) (F G : ℂ → ℂ) :
    bgContourCovCoeff bg 1 F G = 0 := by
  unfold bgContourCovCoeff
  simp [(bgExpansionOfNative bg).W2Coeff_one_eq_zero, circleIntegral]

private theorem cauchy_eval_on_wall {lam : ℝ} {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    {x : ℝ} (hx : x ∈ Icc (-WallInverse.wall lam) (WallInverse.wall lam)) :
    (2 * π * I : ℂ)⁻¹ * ∮ z in C(0, bgContourRadius lam), F z * (z - (x : ℂ))⁻¹ = F (x : ℂ) := by
  have hx_ball : (x : ℂ) ∈ Metric.ball (0 : ℂ) (bgContourRadius lam) := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
    unfold bgContourRadius
    linarith [abs_le.mpr hx]
  have hC := Complex.two_pi_I_inv_smul_circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
    (R := bgContourRadius lam) (c := 0) (w := (x : ℂ)) (f := F) (s := ∅)
    countable_empty hx_ball hF.continuous.continuousOn (fun z _ => hF z)
  simpa only [smul_eq_mul, mul_comm (F _)] using hC

private theorem circleIntegral_norm_le_of_bound {R B : ℝ} (hR : 0 ≤ R)
    {f : ℂ → ℂ} (hf : ∀ z ∈ Metric.sphere (0 : ℂ) R, ‖f z‖ ≤ B) :
    ‖∮ z in C(0, R), f z‖ ≤ 2 * π * R * B := by
  have h1 := circleIntegral.norm_integral_le_of_norm_le_const (c := 0) (R := R) (C := B) hR
    (fun z hz => hf z (by simpa [abs_of_nonneg hR] using hz))
  simpa [mul_assoc, mul_comm, mul_left_comm] using h1

private theorem clampedResolventSum_norm_le_sphere {lam : ℝ} (hl : 0 < lam) {M : ℕ}
    (x : Fin M → ℝ) {z : ℂ} (hz : z ∈ Metric.sphere (0 : ℂ) (bgContourRadius lam)) :
    ‖clampedResolventSum (WallInverse.wall lam) x z‖ ≤ (M : ℝ) := by
  refine (norm_sum_le _ _).trans ?_
  calc ∑ i : Fin M, ‖(z - (clampCoord (WallInverse.wall lam) (x i) : ℂ))⁻¹‖
      ≤ ∑ _i : Fin M, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
        rw [norm_inv]
        have hz1 : ‖z‖ = WallInverse.wall lam + 1 := by
          simpa [Metric.mem_sphere, dist_zero_right, bgContourRadius] using hz
        have h2 : ‖(clampCoord (WallInverse.wall lam) (x i) : ℂ)‖ ≤ WallInverse.wall lam := by
          rw [Complex.norm_real, Real.norm_eq_abs]
          exact abs_le.mpr (clampCoord_mem (WallInverse.wall_pos hl).le (x i))
        have htri := norm_sub_norm_le z (clampCoord (WallInverse.wall lam) (x i) : ℂ)
        exact inv_le_one_of_one_le₀ (by linarith)
    _ = (M : ℝ) := by simp

private theorem clampedResolventSum_continuous_on_sphere {lam : ℝ} (hl : 0 < lam) {M : ℕ} :
    Continuous (fun p : (Fin M → ℝ) × Metric.sphere (0 : ℂ) (bgContourRadius lam) =>
      clampedResolventSum (WallInverse.wall lam) p.1 p.2.1) := by
  refine continuous_finset_sum _ fun i _ => ?_
  have hne : ∀ p : (Fin M → ℝ) × Metric.sphere (0 : ℂ) (bgContourRadius lam),
      p.2.1 - (clampCoord (WallInverse.wall lam) (p.1 i) : ℂ) ≠ 0 := fun p h0 =>
    sphere_subset_compl_wall lam p.2.2
      ⟨clampCoord (WallInverse.wall lam) (p.1 i),
       clampCoord_mem (WallInverse.wall_pos hl).le (p.1 i),
       (sub_eq_zero.mp h0).symm⟩
  exact ((continuous_subtype_val.comp continuous_snd).sub
    (Complex.continuous_ofReal.comp
      ((clampCoord_continuous (WallInverse.wall lam)).comp
        ((continuous_apply i).comp continuous_fst)))).inv₀ hne

private theorem bgW1_continuousOn_sphere {lam : ℝ} (hl : 0 < lam) {M : ℕ} (hM : 0 < M) :
    ContinuousOn (bgW1 lam M) (Metric.sphere (0 : ℂ) (bgContourRadius lam)) :=
  bgW1_continuousOn_compact hl hM (isCompact_sphere 0 _) (sphere_subset_compl_wall lam)

private theorem bgW2_raw_continuousOn_sphere {lam : ℝ} (hl : 0 < lam) {M : ℕ} (hM : 0 < M) :
    ContinuousOn (fun p : ℂ × ℂ => ∫ x, resolventSum x p.1 * resolventSum x p.2
        ∂(nativeWallLaw (canonicalHeatQ lam) M))
      (Metric.sphere (0 : ℂ) (bgContourRadius lam) ×ˢ Metric.sphere (0 : ℂ) (bgContourRadius lam)) :=
  bgW2_raw_continuousOn_compact hl hM (isCompact_sphere 0 _) (isCompact_sphere 0 _)
    (sphere_subset_compl_wall lam) (sphere_subset_compl_wall lam)

private theorem bgW2_continuousOn_sphere {lam : ℝ} (hl : 0 < lam) {M : ℕ} (hM : 0 < M) :
    ContinuousOn (fun p : ℂ × ℂ => bgW2 lam M p.1 p.2)
      (Metric.sphere (0 : ℂ) (bgContourRadius lam) ×ˢ Metric.sphere (0 : ℂ) (bgContourRadius lam)) :=
  bgW2_continuousOn_compact hl hM (isCompact_sphere 0 _) (isCompact_sphere 0 _)
    (sphere_subset_compl_wall lam) (sphere_subset_compl_wall lam)

private theorem linearStat_eq_Ioc_integral {lam : ℝ} (hl : 0 < lam) {M : ℕ}
    {F : ℂ → ℂ} (hF : Differentiable ℂ F) {x : Fin M → ℝ}
    (hx : ∀ i : Fin M, x i ∈ Icc (-WallInverse.wall lam) (WallInverse.wall lam)) :
    linearStat F x = (2 * π * I : ℂ)⁻¹ *
      ∫ θ in Set.Ioc (0 : ℝ) (2 * π),
        deriv (circleMap 0 (bgContourRadius lam)) θ *
          (F (circleMap 0 (bgContourRadius lam) θ) *
            clampedResolventSum (WallInverse.wall lam) x (circleMap 0 (bgContourRadius lam) θ)) := by
  let R := bgContourRadius lam
  have hR_pos : 0 < R := bgContourRadius_pos hl
  unfold linearStat
  simp_rw [fun i => (cauchy_eval_on_wall hF (hx i)).symm, ← Finset.mul_sum]
  congr 1
  simp only [circleIntegral, smul_eq_mul]
  rw [← intervalIntegral.integral_finset_sum]
  · rw [intervalIntegral.integral_of_le (by positivity)]
    refine setIntegral_congr_fun measurableSet_Ioc fun θ _ => ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum, clampedResolventSum_eq_of_mem hx]
    rfl
  · intro i _
    have hne : ∀ θ : ℝ, circleMap 0 R θ - (x i : ℂ) ≠ 0 := fun θ h0 =>
      sphere_subset_compl_wall lam (circleMap_mem_sphere 0 hR_pos.le θ) ⟨x i, hx i, (sub_eq_zero.mp h0).symm⟩
    have hd : Continuous (fun θ => deriv (circleMap 0 R) θ) := by simp_rw [deriv_circleMap]; fun_prop
    exact (hd.mul ((hF.continuous.comp (continuous_circleMap 0 R)).mul
      (((continuous_circleMap 0 R).sub continuous_const).inv₀ hne))).intervalIntegrable _ _

/-- Exact Cauchy–Fubini identity equating `E[∑_i F(x_i)]` with `(2πi)⁻¹ ∮ F(z) W_1(z) dz`
on `nativeWallLaw (canonicalHeatQ lam) M` for every entire `F : ℂ → ℂ`. -/
theorem nativeWallLaw_linearStat_eq_circleIntegral {lam : ℝ} (hl : 0 < lam) {M : ℕ} (hM : 0 < M)
    {F : ℂ → ℂ} (hF : Differentiable ℂ F) :
    (∫ x, linearStat F x ∂(nativeWallLaw (canonicalHeatQ lam) M)) =
      (2 * π * I : ℂ)⁻¹ * ∮ z in C(0, bgContourRadius lam), F z * bgW1 lam M z := by
  let μ := nativeWallLaw (canonicalHeatQ lam) M
  let b := WallInverse.wall lam
  let R := bgContourRadius lam
  have hq0 : 0 < canonicalHeatQ lam := Real.exp_pos _
  have hq1 : canonicalHeatQ lam < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hl)
  haveI : IsProbabilityMeasure μ := native_wall_probability hq0 hq1 hM
  have hR_pos : 0 < R := bgContourRadius_pos hl
  obtain ⟨CF, hCF⟩ := (isCompact_sphere (0 : ℂ) R).exists_bound_of_continuousOn hF.continuous.continuousOn
  have hLHS_ae : (fun x : Fin M → ℝ => linearStat F x) =ᵐ[μ]
      fun x => (2 * π * I : ℂ)⁻¹ *
        ∫ θ in Set.Ioc (0 : ℝ) (2 * π),
          deriv (circleMap 0 R) θ * (F (circleMap 0 R θ) * clampedResolventSum b x (circleMap 0 R θ)) :=
    (nativeWallLaw_ae_box M).mono fun x hx => linearStat_eq_Ioc_integral hl hF hx
  rw [integral_congr_ae hLHS_ae, integral_const_mul]
  congr 1
  let ν : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) (2 * π))
  haveI : IsFiniteMeasure ν :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  have hprod_int : Integrable (Function.uncurry fun (x : Fin M → ℝ) (θ : ℝ) =>
      deriv (circleMap 0 R) θ * (F (circleMap 0 R θ) * clampedResolventSum b x (circleMap 0 R θ)))
      (μ.prod ν) := by
    have hcont : Continuous (fun p : (Fin M → ℝ) × ℝ =>
        deriv (circleMap 0 R) p.2 * (F (circleMap 0 R p.2) * clampedResolventSum b p.1 (circleMap 0 R p.2))) := by
      have hd : Continuous (fun p : (Fin M → ℝ) × ℝ => deriv (circleMap 0 R) p.2) := by
        simp_rw [deriv_circleMap]; fun_prop
      have hFc : Continuous (fun p : (Fin M → ℝ) × ℝ => F (circleMap 0 R p.2)) :=
        hF.continuous.comp ((continuous_circleMap 0 R).comp continuous_snd)
      have hRc : Continuous (fun p : (Fin M → ℝ) × ℝ => clampedResolventSum b p.1 (circleMap 0 R p.2)) :=
        (clampedResolventSum_continuous_on_sphere hl).comp
          (continuous_fst.prodMk (Continuous.subtype_mk ((continuous_circleMap 0 R).comp continuous_snd)
            fun p => circleMap_mem_sphere 0 hR_pos.le p.2))
      exact hd.mul (hFc.mul hRc)
    refine Integrable.of_bound hcont.aestronglyMeasurable (R * (max CF 0 * (M : ℝ)))
      (ae_of_all _ fun p => ?_)
    rw [Function.uncurry_apply_pair, norm_mul, norm_mul, deriv_circleMap, norm_mul,
      norm_circleMap_zero, Complex.norm_I, mul_one, abs_of_pos hR_pos]
    have h1 := (hCF _ (circleMap_mem_sphere 0 hR_pos.le p.2)).trans (le_max_left CF 0)
    have h2 := clampedResolventSum_norm_le_sphere hl p.1 (circleMap_mem_sphere 0 hR_pos.le p.2)
    exact mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (norm_nonneg _) (le_max_right CF 0)) hR_pos.le
  rw [integral_integral_swap hprod_int]
  unfold circleIntegral
  simp_rw [smul_eq_mul]
  rw [intervalIntegral.integral_of_le (by positivity)]
  refine setIntegral_congr_fun measurableSet_Ioc fun θ _ => ?_
  have hfact : ∀ x : Fin M → ℝ,
      deriv (circleMap 0 R) θ * (F (circleMap 0 R θ) * clampedResolventSum b x (circleMap 0 R θ)) =
      (deriv (circleMap 0 R) θ * F (circleMap 0 R θ)) * clampedResolventSum b x (circleMap 0 R θ) :=
    fun x => by ring
  simp_rw [hfact, integral_const_mul]
  rw [integral_congr_ae ((nativeWallLaw_ae_box M).mono fun x hx => clampedResolventSum_eq_of_mem hx _)]
  unfold bgW1; ring

private theorem nativeWallLaw_linearStat_prod_eq_circleIntegral {lam : ℝ} (hl : 0 < lam) {M : ℕ} (hM : 0 < M)
    {F G : ℂ → ℂ} (hF : Differentiable ℂ F) (hG : Differentiable ℂ G) :
    (∫ x, linearStat F x * linearStat G x ∂(nativeWallLaw (canonicalHeatQ lam) M)) =
      (2 * π * I : ℂ)⁻¹ * ((2 * π * I : ℂ)⁻¹ *
        ∮ z₁ in C(0, bgContourRadius lam), F z₁ * (∮ z₂ in C(0, bgContourRadius lam), G z₂ *
          ∫ x, resolventSum x z₁ * resolventSum x z₂ ∂(nativeWallLaw (canonicalHeatQ lam) M))) := by
  let μ := nativeWallLaw (canonicalHeatQ lam) M
  let b := WallInverse.wall lam
  let R := bgContourRadius lam
  have hq0 : 0 < canonicalHeatQ lam := Real.exp_pos _
  have hq1 : canonicalHeatQ lam < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hl)
  haveI : IsProbabilityMeasure μ := native_wall_probability hq0 hq1 hM
  have hR_pos : 0 < R := bgContourRadius_pos hl
  obtain ⟨CF, hCF⟩ := (isCompact_sphere (0 : ℂ) R).exists_bound_of_continuousOn hF.continuous.continuousOn
  obtain ⟨CG, hCG⟩ := (isCompact_sphere (0 : ℂ) R).exists_bound_of_continuousOn hG.continuous.continuousOn
  have hIoc_eq : ∀ g : ℝ → ℂ, (∫ θ in (0 : ℝ)..2 * π, g θ) = ∫ θ in Set.Ioc 0 (2 * π), g θ :=
    fun g => intervalIntegral.integral_of_le (by positivity)
  let K : (Fin M → ℝ) → ℝ → ℝ → ℂ := fun x θ₁ θ₂ =>
    (deriv (circleMap 0 R) θ₁ * (F (circleMap 0 R θ₁) * clampedResolventSum b x (circleMap 0 R θ₁))) *
    (deriv (circleMap 0 R) θ₂ * (G (circleMap 0 R θ₂) * clampedResolventSum b x (circleMap 0 R θ₂)))
  have hLHS_ae : (fun x : Fin M → ℝ => linearStat F x * linearStat G x) =ᵐ[μ]
      fun x => (2 * π * I : ℂ)⁻¹ * ((2 * π * I : ℂ)⁻¹ *
        ∫ θ₁ in Set.Ioc 0 (2 * π), ∫ θ₂ in Set.Ioc 0 (2 * π), K x θ₁ θ₂) := by
    refine (nativeWallLaw_ae_box M).mono fun x hx => ?_
    dsimp only
    rw [linearStat_eq_Ioc_integral hl hF hx, linearStat_eq_Ioc_integral hl hG hx]
    have hmul : (∫ θ₁ in Set.Ioc (0 : ℝ) (2 * π), deriv (circleMap 0 R) θ₁ *
          (F (circleMap 0 R θ₁) * clampedResolventSum b x (circleMap 0 R θ₁))) *
        (∫ θ₂ in Set.Ioc (0 : ℝ) (2 * π), deriv (circleMap 0 R) θ₂ *
          (G (circleMap 0 R θ₂) * clampedResolventSum b x (circleMap 0 R θ₂))) =
        ∫ θ₁ in Set.Ioc (0 : ℝ) (2 * π), ∫ θ₂ in Set.Ioc (0 : ℝ) (2 * π), K x θ₁ θ₂ := by
      simp_rw [K, integral_const_mul, integral_mul_const]
    rw [← hmul]; ring
  rw [integral_congr_ae hLHS_ae, integral_const_mul, integral_const_mul]
  congr 2
  let ν : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) (2 * π))
  haveI : IsFiniteMeasure ν :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  have hK_cont : Continuous (fun p : (Fin M → ℝ) × (ℝ × ℝ) => K p.1 p.2.1 p.2.2) := by
    have hd : Continuous (fun θ : ℝ => deriv (circleMap 0 R) θ) := by simp_rw [deriv_circleMap]; fun_prop
    have hRc : Continuous (fun p : (Fin M → ℝ) × ℝ => clampedResolventSum b p.1 (circleMap 0 R p.2)) :=
      (clampedResolventSum_continuous_on_sphere hl).comp
        (continuous_fst.prodMk (Continuous.subtype_mk ((continuous_circleMap 0 R).comp continuous_snd)
          fun p => circleMap_mem_sphere 0 hR_pos.le p.2))
    have h1 : Continuous (fun p : (Fin M → ℝ) × ℝ =>
        deriv (circleMap 0 R) p.2 * (F (circleMap 0 R p.2) * clampedResolventSum b p.1 (circleMap 0 R p.2))) :=
      (hd.comp continuous_snd).mul ((hF.continuous.comp ((continuous_circleMap 0 R).comp continuous_snd)).mul hRc)
    have h2 : Continuous (fun p : (Fin M → ℝ) × ℝ =>
        deriv (circleMap 0 R) p.2 * (G (circleMap 0 R p.2) * clampedResolventSum b p.1 (circleMap 0 R p.2))) :=
      (hd.comp continuous_snd).mul ((hG.continuous.comp ((continuous_circleMap 0 R).comp continuous_snd)).mul hRc)
    exact (h1.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).mul
      (h2.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))
  let BK : ℝ := (R * (max CF 0 * (M : ℝ))) * (R * (max CG 0 * (M : ℝ)))
  have hK_bd : ∀ (x : Fin M → ℝ) (θ₁ θ₂ : ℝ), ‖K x θ₁ θ₂‖ ≤ BK := fun x θ₁ θ₂ => by
    dsimp only [K, BK]
    rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, deriv_circleMap, deriv_circleMap,
      norm_mul, norm_mul, norm_circleMap_zero, norm_circleMap_zero, Complex.norm_I, mul_one, abs_of_pos hR_pos]
    have h1 := mul_le_mul_of_nonneg_left
      (mul_le_mul ((hCF _ (circleMap_mem_sphere 0 hR_pos.le θ₁)).trans (le_max_left CF 0))
        (clampedResolventSum_norm_le_sphere hl x (circleMap_mem_sphere 0 hR_pos.le θ₁))
        (norm_nonneg _) (le_max_right CF 0)) hR_pos.le
    have h2 := mul_le_mul_of_nonneg_left
      (mul_le_mul ((hCG _ (circleMap_mem_sphere 0 hR_pos.le θ₂)).trans (le_max_left CG 0))
        (clampedResolventSum_norm_le_sphere hl x (circleMap_mem_sphere 0 hR_pos.le θ₂))
        (norm_nonneg _) (le_max_right CG 0)) hR_pos.le
    exact mul_le_mul h1 h2 (by positivity) (by positivity)
  have hK_prod : Integrable (fun p : (Fin M → ℝ) × (ℝ × ℝ) => K p.1 p.2.1 p.2.2) (μ.prod (ν.prod ν)) :=
    Integrable.of_bound hK_cont.aestronglyMeasurable BK (ae_of_all _ fun p => hK_bd p.1 p.2.1 p.2.2)
  have hinner_eq : ∀ x : Fin M → ℝ, (∫ θ₁, ∫ θ₂, K x θ₁ θ₂ ∂ν ∂ν) =
      ∫ q, K x q.1 q.2 ∂(ν.prod ν) := fun x =>
    (integral_prod (fun q : ℝ × ℝ => K x q.1 q.2)
      (Integrable.of_bound (hK_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
        BK (ae_of_all _ fun q => hK_bd x q.1 q.2))).symm
  change (∫ x, ∫ θ₁, ∫ θ₂, K x θ₁ θ₂ ∂ν ∂ν ∂μ) = _
  simp_rw [hinner_eq]
  rw [integral_integral_swap hK_prod]
  have hK_prod2 : Integrable (fun q : ℝ × ℝ => ∫ x, K x q.1 q.2 ∂μ) (ν.prod ν) :=
    hK_prod.swap.integral_prod_left
  rw [integral_prod _ hK_prod2]
  unfold circleIntegral
  simp_rw [smul_eq_mul, hIoc_eq]
  refine setIntegral_congr_fun measurableSet_Ioc fun θ₁ _ => ?_
  rw [← integral_const_mul, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioc fun θ₂ _ => ?_
  have hfact : ∀ x : Fin M → ℝ, K x θ₁ θ₂ =
      ((deriv (circleMap 0 R) θ₁ * F (circleMap 0 R θ₁)) *
       (deriv (circleMap 0 R) θ₂ * G (circleMap 0 R θ₂))) *
        (clampedResolventSum b x (circleMap 0 R θ₁) * clampedResolventSum b x (circleMap 0 R θ₂)) := fun x => by
    dsimp only [K]; ring
  simp_rw [hfact, integral_const_mul]
  have hcongr : (∫ x, clampedResolventSum b x (circleMap 0 R θ₁) *
        clampedResolventSum b x (circleMap 0 R θ₂) ∂μ) =
      ∫ x, resolventSum x (circleMap 0 R θ₁) * resolventSum x (circleMap 0 R θ₂) ∂μ :=
    integral_congr_ae ((nativeWallLaw_ae_box M).mono fun x hx => by
      dsimp only
      rw [clampedResolventSum_eq_of_mem hx (circleMap 0 R θ₁),
        clampedResolventSum_eq_of_mem hx (circleMap 0 R θ₂)])
  rw [hcongr]
  dsimp only [μ, R]
  ring

private theorem circleIntegrable_double_of_continuousOn {R : ℝ} (hR_pos : 0 < R)
    {F G : ℂ → ℂ} (hF : Differentiable ℂ F) (hG : Differentiable ℂ G)
    {H : ℂ → ℂ → ℂ}
    (hH : ContinuousOn (fun p : ℂ × ℂ => H p.1 p.2) (Metric.sphere (0 : ℂ) R ×ˢ Metric.sphere (0 : ℂ) R)) :
    CircleIntegrable (fun z₁ => F z₁ * (∮ z₂ in C(0, R), G z₂ * H z₁ z₂)) 0 R := by
  obtain ⟨CG, hCG⟩ := (isCompact_sphere (0 : ℂ) R).exists_bound_of_continuousOn hG.continuous.continuousOn
  obtain ⟨CH, hCH⟩ := ((isCompact_sphere (0 : ℂ) R).prod (isCompact_sphere 0 R)).exists_bound_of_continuousOn hH
  let BG : ℝ := max CG 0 + 1
  have hBG_pos : 0 < BG := by positivity
  have hinner_cont : ContinuousOn (fun z₁ => ∮ z₂ in C(0, R), G z₂ * H z₁ z₂) (Metric.sphere 0 R) := by
    refine continuousOn_iff_continuous_restrict.mpr ?_
    have hIoc_eq : ∀ g : ℝ → ℂ, (∫ θ in (0 : ℝ)..2 * π, g θ) = ∫ θ in Set.Ioc 0 (2 * π), g θ :=
      fun g => intervalIntegral.integral_of_le (by positivity)
    haveI : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) (2 * π))) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
    have hrew : ∀ z₁ : Metric.sphere (0 : ℂ) R,
        (∮ z₂ in C(0, R), G z₂ * H z₁.1 z₂) =
        ∫ θ in Set.Ioc 0 (2 * π), deriv (circleMap 0 R) θ * (G (circleMap 0 R θ) * H z₁.1 (circleMap 0 R θ)) :=
      fun z₁ => by unfold circleIntegral; simp_rw [smul_eq_mul, hIoc_eq]
    change Continuous (fun z₁ : Metric.sphere (0 : ℂ) R => ∮ z₂ in C(0, R), G z₂ * H z₁.1 z₂)
    simp_rw [hrew]
    refine continuous_of_dominated (bound := fun _ => R * (BG * max CH 0)) ?_ ?_ (integrable_const _) ?_
    · intro z₁
      have hd : Continuous (fun θ => deriv (circleMap 0 R) θ) := by simp_rw [deriv_circleMap]; fun_prop
      have hHz : Continuous (fun θ => H z₁.1 (circleMap 0 R θ)) :=
        hH.comp_continuous (continuous_const.prodMk (continuous_circleMap 0 R))
          (fun θ => ⟨z₁.2, circleMap_mem_sphere 0 hR_pos.le θ⟩)
      exact (hd.mul ((hG.continuous.comp (continuous_circleMap 0 R)).mul hHz)).aestronglyMeasurable
    · intro z₁
      refine ae_of_all _ fun θ => ?_
      rw [norm_mul, norm_mul, deriv_circleMap, norm_mul, norm_circleMap_zero, Complex.norm_I, mul_one, abs_of_pos hR_pos]
      have hGz : ‖G (circleMap 0 R θ)‖ ≤ BG :=
        (hCG _ (circleMap_mem_sphere 0 hR_pos.le θ)).trans ((le_max_left CG 0).trans (by dsimp [BG]; linarith))
      have hHz : ‖H z₁.1 (circleMap 0 R θ)‖ ≤ max CH 0 :=
        (hCH (z₁.1, circleMap 0 R θ) ⟨z₁.2, circleMap_mem_sphere 0 hR_pos.le θ⟩).trans (le_max_left CH 0)
      exact mul_le_mul_of_nonneg_left (mul_le_mul hGz hHz (norm_nonneg _) hBG_pos.le) hR_pos.le
    · refine ae_of_all _ fun θ => continuous_const.mul (continuous_const.mul ?_)
      exact hH.comp_continuous (continuous_subtype_val.prodMk continuous_const)
        (fun z₁ => ⟨z₁.2, circleMap_mem_sphere 0 hR_pos.le θ⟩)
  exact (hF.continuous.continuousOn.mul hinner_cont).circleIntegrable hR_pos.le

private theorem circleIntegral_double_sub {R : ℝ} (hR_pos : 0 < R)
    {F G : ℂ → ℂ} (hF : Differentiable ℂ F) (hG : Differentiable ℂ G)
    {H₁ H₂ : ℂ → ℂ → ℂ}
    (hH₁ : ContinuousOn (fun p : ℂ × ℂ => H₁ p.1 p.2) (Metric.sphere (0 : ℂ) R ×ˢ Metric.sphere (0 : ℂ) R))
    (hH₂ : ContinuousOn (fun p : ℂ × ℂ => H₂ p.1 p.2) (Metric.sphere (0 : ℂ) R ×ˢ Metric.sphere (0 : ℂ) R)) :
    (∮ z₁ in C(0, R), F z₁ * (∮ z₂ in C(0, R), G z₂ * H₁ z₁ z₂)) -
      (∮ z₁ in C(0, R), F z₁ * (∮ z₂ in C(0, R), G z₂ * H₂ z₁ z₂)) =
    ∮ z₁ in C(0, R), F z₁ * (∮ z₂ in C(0, R), G z₂ * (H₁ z₁ z₂ - H₂ z₁ z₂)) := by
  rw [← circleIntegral.integral_sub
    (circleIntegrable_double_of_continuousOn hR_pos hF hG hH₁)
    (circleIntegrable_double_of_continuousOn hR_pos hF hG hH₂)]
  refine circleIntegral.integral_congr hR_pos.le fun z₁ hz₁ => ?_
  have hz₁' : z₁ ∈ Metric.sphere (0 : ℂ) R := by simpa [abs_of_pos hR_pos] using hz₁
  rw [← mul_sub]
  congr 1
  have hci1 : CircleIntegrable (fun z₂ => G z₂ * H₁ z₁ z₂) 0 R :=
    (hG.continuous.continuousOn.mul
      (hH₁.comp (continuousOn_const.prodMk continuousOn_id) (fun z₂ hz₂ => ⟨hz₁', hz₂⟩))).circleIntegrable hR_pos.le
  have hci2 : CircleIntegrable (fun z₂ => G z₂ * H₂ z₁ z₂) 0 R :=
    (hG.continuous.continuousOn.mul
      (hH₂.comp (continuousOn_const.prodMk continuousOn_id) (fun z₂ hz₂ => ⟨hz₁', hz₂⟩))).circleIntegrable hR_pos.le
  rw [← circleIntegral.integral_sub hci1 hci2]
  exact circleIntegral.integral_congr hR_pos.le fun z₂ _ => by ring

/-- Exact Cauchy–Fubini covariance identity equating `Cov(∑_i F(x_i), ∑_j G(x_j))` with
`(2πi)⁻² ∮∮ F(z₁) G(z₂) W_2(z₁, z₂) dz₁ dz₂` on `nativeWallLaw (canonicalHeatQ lam) M`. -/
theorem nativeWallLaw_linearStat_cov_eq_circleIntegral {lam : ℝ} (hl : 0 < lam) {M : ℕ} (hM : 0 < M)
    {F G : ℂ → ℂ} (hF : Differentiable ℂ F) (hG : Differentiable ℂ G) :
    ((∫ x, linearStat F x * linearStat G x ∂(nativeWallLaw (canonicalHeatQ lam) M)) -
      (∫ x, linearStat F x ∂(nativeWallLaw (canonicalHeatQ lam) M)) *
      (∫ x, linearStat G x ∂(nativeWallLaw (canonicalHeatQ lam) M))) =
    (2 * π * I : ℂ)⁻¹ * ((2 * π * I : ℂ)⁻¹ *
      ∮ z₁ in C(0, bgContourRadius lam), F z₁ * (∮ z₂ in C(0, bgContourRadius lam), G z₂ * bgW2 lam M z₁ z₂)) := by
  have hR_pos : 0 < bgContourRadius lam := bgContourRadius_pos hl
  rw [nativeWallLaw_linearStat_prod_eq_circleIntegral hl hM hF hG,
    nativeWallLaw_linearStat_eq_circleIntegral hl hM hF,
    nativeWallLaw_linearStat_eq_circleIntegral hl hM hG]
  have hprod_eq :
      (∮ z₁ in C(0, bgContourRadius lam), F z₁ * bgW1 lam M z₁) *
        (∮ z₂ in C(0, bgContourRadius lam), G z₂ * bgW1 lam M z₂) =
      ∮ z₁ in C(0, bgContourRadius lam), F z₁ *
        (∮ z₂ in C(0, bgContourRadius lam), G z₂ * (bgW1 lam M z₁ * bgW1 lam M z₂)) := by
    unfold circleIntegral
    simp_rw [smul_eq_mul, ← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_congr fun θ₁ _ => ?_
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun θ₂ _ => by ring
  have hpull : ∀ (c A B₁ B₂ : ℂ), c * (c * A) - (c * B₁) * (c * B₂) = c * (c * (A - B₁ * B₂)) :=
    fun _ _ _ _ => by ring
  rw [hpull, hprod_eq]
  congr 2
  have hH₂ : ContinuousOn (fun p : ℂ × ℂ => bgW1 lam M p.1 * bgW1 lam M p.2)
      (Metric.sphere (0 : ℂ) (bgContourRadius lam) ×ˢ Metric.sphere (0 : ℂ) (bgContourRadius lam)) :=
    ((bgW1_continuousOn_sphere hl hM).comp continuousOn_fst (fun _ hp => hp.1)).mul
      ((bgW1_continuousOn_sphere hl hM).comp continuousOn_snd (fun _ hp => hp.2))
  exact circleIntegral_double_sub hR_pos hF hG (bgW2_raw_continuousOn_sphere hl hM) hH₂

/-- **Fixed-`ℓ` BG One-Point Linear-Statistic Expansion (through `M^{-2}`, with `M^0` and `M^{-2}` proved `0`).** -/
theorem bg_linearStat_mean_expansion {lam : ℝ} {hl : 0 < lam} (bg : BGProp11Input lam hl)
    {F : ℂ → ℂ} (hF : Differentiable ℂ F) :
    Tendsto (fun M : ℕ =>
      ((M : ℝ) ^ (2 : ℕ)) *
        ‖(∫ x, linearStat F x ∂(nativeWallLaw (canonicalHeatQ lam) M)) -
          ((M : ℂ) * bgContourMeanCoeff bg (-1) F +
            ((M : ℂ)⁻¹) * bgContourMeanCoeff bg 1 F)‖)
      atTop (𝓝 0) := by
  let e := bgExpansionOfNative bg
  let R := bgContourRadius lam
  have hR_pos : 0 < R := bgContourRadius_pos hl
  obtain ⟨CF, hCF⟩ := (isCompact_sphere (0 : ℂ) R).exists_bound_of_continuousOn hF.continuous.continuousOn
  let B : ℝ := max CF 0 + 1
  have hB_pos : 0 < B := by positivity
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hδ : 0 < ε / (2 * R * B) := div_pos hε (by positivity)
  have hbg := e.hW1_asymp 2 (by omega) (Metric.sphere 0 R) (isCompact_sphere 0 R)
    (sphere_subset_compl_wall lam) (ε / (2 * R * B)) hδ
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hbg
  refine ⟨max N₀ 1, fun M hM => ?_⟩
  have hM_pos : 0 < M := lt_of_lt_of_le Nat.zero_lt_one ((le_max_right N₀ 1).trans hM)
  have hM_bg := hN₀ M ((le_max_left N₀ 1).trans hM)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (by positivity) (norm_nonneg _))]
  have hW1_m1_cont : ContinuousOn (e.W1Coeff (-1)) (Metric.sphere 0 R) :=
    e.W1Coeff_neg_one_continuousOn (isCompact_sphere 0 R) (sphere_subset_compl_wall lam)
  have hW1_1_cont : ContinuousOn (e.W1Coeff 1) (Metric.sphere 0 R) :=
    e.W1Coeff_one_continuousOn (isCompact_sphere 0 R) (sphere_subset_compl_wall lam)
  have hsum_eq : ∀ z : ℂ,
      ∑ k ∈ Finset.Icc (-1 : ℤ) 2, ((M : ℂ) ^ (-k)) * e.W1Coeff k z =
      (M : ℂ) * e.W1Coeff (-1) z + (M : ℂ)⁻¹ * e.W1Coeff 1 z := fun z => by
    have hIcc : Finset.Icc (-1 : ℤ) 2 = {-1, 0, 1, 2} := by decide
    rw [hIcc]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      Int.reduceNeg, Int.reduceEq, or_self, not_false_eq_true,
      e.W1Coeff_zero_eq_zero, e.W1Coeff_two_eq_zero, mul_zero, add_zero, zero_add,
      zpow_one, zpow_neg_one]
  have hsum_coeff : (M : ℂ) * bgContourMeanCoeff bg (-1) F + (M : ℂ)⁻¹ * bgContourMeanCoeff bg 1 F =
      (2 * π * I : ℂ)⁻¹ * ∮ z in C(0, R), F z *
        ∑ k ∈ Finset.Icc (-1 : ℤ) 2, ((M : ℂ) ^ (-k)) * e.W1Coeff k z := by
    have hpt : ∀ z : ℂ, F z * ∑ k ∈ Finset.Icc (-1 : ℤ) 2, ((M : ℂ) ^ (-k)) * e.W1Coeff k z =
        (M : ℂ) * (F z * e.W1Coeff (-1) z) + (M : ℂ)⁻¹ * (F z * e.W1Coeff 1 z) := fun z => by
      rw [hsum_eq z]; ring
    simp_rw [hpt]
    have hi1 : CircleIntegrable (fun z => (M : ℂ) * (F z * e.W1Coeff (-1) z)) 0 R :=
      (continuousOn_const.mul (hF.continuous.continuousOn.mul hW1_m1_cont)).circleIntegrable hR_pos.le
    have hi2 : CircleIntegrable (fun z => (M : ℂ)⁻¹ * (F z * e.W1Coeff 1 z)) 0 R :=
      (continuousOn_const.mul (hF.continuous.continuousOn.mul hW1_1_cont)).circleIntegrable hR_pos.le
    rw [circleIntegral.integral_add hi1 hi2, circleIntegral.integral_const_mul,
      circleIntegral.integral_const_mul]
    unfold bgContourMeanCoeff; dsimp only [e]; ring
  rw [nativeWallLaw_linearStat_eq_circleIntegral hl hM_pos hF, hsum_coeff, ← mul_sub]
  have hsub_int :
      (∮ z in C(0, R), F z * bgW1 lam M z) -
        (∮ z in C(0, R), F z * ∑ k ∈ Finset.Icc (-1 : ℤ) 2, ((M : ℂ) ^ (-k)) * e.W1Coeff k z) =
      ∮ z in C(0, R), F z * (bgW1 lam M z -
        ∑ k ∈ Finset.Icc (-1 : ℤ) 2, ((M : ℂ) ^ (-k)) * e.W1Coeff k z) := by
    have h1 : CircleIntegrable (fun z => F z * bgW1 lam M z) 0 R :=
      (hF.continuous.continuousOn.mul (bgW1_continuousOn_sphere hl hM_pos)).circleIntegrable hR_pos.le
    have h2_cont : ContinuousOn (fun z => F z * ∑ k ∈ Finset.Icc (-1 : ℤ) 2, ((M : ℂ) ^ (-k)) * e.W1Coeff k z)
        (Metric.sphere 0 R) := by
      simp_rw [hsum_eq]
      exact hF.continuous.continuousOn.mul
        ((continuousOn_const.mul hW1_m1_cont).add (continuousOn_const.mul hW1_1_cont))
    have h2 : CircleIntegrable (fun z => F z * ∑ k ∈ Finset.Icc (-1 : ℤ) 2, ((M : ℂ) ^ (-k)) * e.W1Coeff k z) 0 R :=
      h2_cont.circleIntegrable hR_pos.le
    rw [← circleIntegral.integral_sub h1 h2]
    exact circleIntegral.integral_congr hR_pos.le fun z _ => by ring
  rw [hsub_int, norm_mul, norm_inv]
  have h2pi : ‖(2 * π * I : ℂ)‖ = 2 * π := by
    rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
  rw [h2pi]
  have hbd_int : ‖∮ z in C(0, R), F z * (bgW1 lam M z -
      ∑ k ∈ Finset.Icc (-1 : ℤ) 2, ((M : ℂ) ^ (-k)) * e.W1Coeff k z)‖ ≤
      2 * π * R * (B * ((M : ℝ) ^ (2 : ℕ))⁻¹ * (ε / (2 * R * B))) := by
    refine circleIntegral_norm_le_of_bound hR_pos.le fun z hz => ?_
    rw [norm_mul]
    have hFz : ‖F z‖ ≤ B := (hCF z hz).trans ((le_max_left CF 0).trans (by dsimp [B]; linarith))
    have hdiff : ‖bgW1 lam M z - ∑ k ∈ Finset.Icc (-1 : ℤ) 2, ((M : ℂ) ^ (-k)) * e.W1Coeff k z‖ ≤
        ((M : ℝ) ^ (2 : ℕ))⁻¹ * (ε / (2 * R * B)) := by
      have hM2_pos : 0 < (M : ℝ) ^ (2 : ℕ) := by positivity
      have h1 := hM_bg z hz
      rw [show ((M : ℝ) ^ (2 : ℤ)) = (M : ℝ) ^ (2 : ℕ) by norm_cast] at h1
      rw [inv_mul_eq_div, le_div_iff₀' hM2_pos]
      exact h1
    calc ‖F z‖ * ‖bgW1 lam M z - ∑ k ∈ Finset.Icc (-1 : ℤ) 2, ((M : ℂ) ^ (-k)) * e.W1Coeff k z‖
        ≤ B * (((M : ℝ) ^ (2 : ℕ))⁻¹ * (ε / (2 * R * B))) :=
          mul_le_mul hFz hdiff (norm_nonneg _) hB_pos.le
      _ = B * ((M : ℝ) ^ (2 : ℕ))⁻¹ * (ε / (2 * R * B)) := by ring
  have hM2_ne : ((M : ℝ) ^ (2 : ℕ)) ≠ 0 := by positivity
  calc ((M : ℝ) ^ (2 : ℕ)) * ((2 * π)⁻¹ * ‖∮ z in C(0, R), F z * (bgW1 lam M z -
        ∑ k ∈ Finset.Icc (-1 : ℤ) 2, ((M : ℂ) ^ (-k)) * e.W1Coeff k z)‖)
      ≤ ((M : ℝ) ^ (2 : ℕ)) * ((2 * π)⁻¹ * (2 * π * R * (B * ((M : ℝ) ^ (2 : ℕ))⁻¹ * (ε / (2 * R * B))))) := by
        gcongr
    _ = ε / 2 := by field_simp [Real.pi_ne_zero, hR_pos.ne', hB_pos.ne', hM2_ne]
    _ < ε := half_lt_self hε

/-- **Fixed-`ℓ` BG Two-Point Linear-Statistic Covariance Expansion (through `M^{-1}`, with `M^{-1}` proved `0`).** -/
theorem bg_linearStat_cov_expansion {lam : ℝ} {hl : 0 < lam} (bg : BGProp11Input lam hl)
    {F G : ℂ → ℂ} (hF : Differentiable ℂ F) (hG : Differentiable ℂ G) :
    Tendsto (fun M : ℕ =>
      (M : ℝ) *
        ‖((∫ x, linearStat F x * linearStat G x ∂(nativeWallLaw (canonicalHeatQ lam) M)) -
          (∫ x, linearStat F x ∂(nativeWallLaw (canonicalHeatQ lam) M)) *
          (∫ x, linearStat G x ∂(nativeWallLaw (canonicalHeatQ lam) M))) -
          bgContourCovCoeff bg 0 F G‖)
      atTop (𝓝 0) := by
  let e := bgExpansionOfNative bg
  let R := bgContourRadius lam
  have hR_pos : 0 < R := bgContourRadius_pos hl
  obtain ⟨CF, hCF⟩ := (isCompact_sphere (0 : ℂ) R).exists_bound_of_continuousOn hF.continuous.continuousOn
  obtain ⟨CG, hCG⟩ := (isCompact_sphere (0 : ℂ) R).exists_bound_of_continuousOn hG.continuous.continuousOn
  let BF : ℝ := max CF 0 + 1
  let BG : ℝ := max CG 0 + 1
  have hBF_pos : 0 < BF := by positivity
  have hBG_pos : 0 < BG := by positivity
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hδ : 0 < ε / (2 * R * R * BF * BG) := div_pos hε (by positivity)
  have hbg := e.hW2_asymp 1 (by omega) (Metric.sphere 0 R) (Metric.sphere 0 R)
    (isCompact_sphere 0 R) (isCompact_sphere 0 R)
    (sphere_subset_compl_wall lam) (sphere_subset_compl_wall lam)
    (ε / (2 * R * R * BF * BG)) hδ
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hbg
  refine ⟨max N₀ 1, fun M hM => ?_⟩
  have hM_pos : 0 < M := lt_of_lt_of_le Nat.zero_lt_one ((le_max_right N₀ 1).trans hM)
  have hM_bg := hN₀ M ((le_max_left N₀ 1).trans hM)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _))]
  rw [nativeWallLaw_linearStat_cov_eq_circleIntegral hl hM_pos hF hG]
  unfold bgContourCovCoeff
  rw [← mul_sub, ← mul_sub]
  have hW2_diff_eq :
      (∮ z₁ in C(0, R), F z₁ * (∮ z₂ in C(0, R), G z₂ * bgW2 lam M z₁ z₂)) -
        (∮ z₁ in C(0, R), F z₁ * (∮ z₂ in C(0, R), G z₂ * e.W2Coeff 0 z₁ z₂)) =
      ∮ z₁ in C(0, R), F z₁ * (∮ z₂ in C(0, R), G z₂ * (bgW2 lam M z₁ z₂ - e.W2Coeff 0 z₁ z₂)) :=
    circleIntegral_double_sub hR_pos hF hG (bgW2_continuousOn_sphere hl hM_pos)
      (e.W2Coeff_zero_continuousOn (isCompact_sphere 0 R) (isCompact_sphere 0 R)
        (sphere_subset_compl_wall lam) (sphere_subset_compl_wall lam))
  rw [hW2_diff_eq, norm_mul, norm_mul, norm_inv]
  have h2pi : ‖(2 * π * I : ℂ)‖ = 2 * π := by
    rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
  rw [h2pi]
  have hbd_outer : ‖∮ z₁ in C(0, R), F z₁ * (∮ z₂ in C(0, R), G z₂ * (bgW2 lam M z₁ z₂ - e.W2Coeff 0 z₁ z₂))‖ ≤
      2 * π * R * (BF * (2 * π * R * (BG * ((M : ℝ)⁻¹ * (ε / (2 * R * R * BF * BG)))))) := by
    refine circleIntegral_norm_le_of_bound hR_pos.le fun z₁ hz₁ => ?_
    rw [norm_mul]
    have hFz₁ : ‖F z₁‖ ≤ BF := (hCF z₁ hz₁).trans ((le_max_left CF 0).trans (by dsimp [BF]; linarith))
    have hinner : ‖∮ z₂ in C(0, R), G z₂ * (bgW2 lam M z₁ z₂ - e.W2Coeff 0 z₁ z₂)‖ ≤
        2 * π * R * (BG * ((M : ℝ)⁻¹ * (ε / (2 * R * R * BF * BG)))) := by
      refine circleIntegral_norm_le_of_bound hR_pos.le fun z₂ hz₂ => ?_
      rw [norm_mul]
      have hGz₂ : ‖G z₂‖ ≤ BG := (hCG z₂ hz₂).trans ((le_max_left CG 0).trans (by dsimp [BG]; linarith))
      have hdiff : ‖bgW2 lam M z₁ z₂ - e.W2Coeff 0 z₁ z₂‖ ≤ (M : ℝ)⁻¹ * (ε / (2 * R * R * BF * BG)) := by
        have h1 := hM_bg z₁ hz₁ z₂ hz₂
        have hIcc : Finset.Icc (0 : ℤ) 1 = {0, 1} := by decide
        rw [hIcc, Finset.sum_pair (by decide : (0 : ℤ) ≠ 1)] at h1
        have hsum_eq : ((M : ℂ) ^ (-(0 : ℤ))) * bgBetaTerm 2 0 2 (fun g l => e.calW2 g l z₁ z₂) +
            ((M : ℂ) ^ (-(1 : ℤ))) * bgBetaTerm 2 1 2 (fun g l => e.calW2 g l z₁ z₂) =
            e.W2Coeff 0 z₁ z₂ := by
          change ((M : ℂ) ^ (-(0 : ℤ))) * e.W2Coeff 0 z₁ z₂ + ((M : ℂ) ^ (-(1 : ℤ))) * e.W2Coeff 1 z₁ z₂ = _
          rw [e.W2Coeff_one_eq_zero, mul_zero, add_zero, neg_zero, zpow_zero, one_mul]
        rw [hsum_eq, zpow_one] at h1
        have hM_rpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
        rw [inv_mul_eq_div, le_div_iff₀' hM_rpos]
        exact h1
      exact mul_le_mul hGz₂ hdiff (norm_nonneg _) hBG_pos.le
    exact mul_le_mul hFz₁ hinner (norm_nonneg _) hBF_pos.le
  have hM_ne : (M : ℝ) ≠ 0 := by exact_mod_cast hM_pos.ne'
  calc (M : ℝ) * ((2 * π)⁻¹ * ((2 * π)⁻¹ * ‖∮ z₁ in C(0, R), F z₁ *
        (∮ z₂ in C(0, R), G z₂ * (bgW2 lam M z₁ z₂ - e.W2Coeff 0 z₁ z₂))‖))
      ≤ (M : ℝ) * ((2 * π)⁻¹ * ((2 * π)⁻¹ *
        (2 * π * R * (BF * (2 * π * R * (BG * ((M : ℝ)⁻¹ * (ε / (2 * R * R * BF * BG))))))))) := by
        gcongr
    _ = ε / 2 := by field_simp [Real.pi_ne_zero, hR_pos.ne', hBF_pos.ne', hBG_pos.ne', hM_ne]
    _ < ε := half_lt_self hε

end ContourTransfer

end SixBirdsBH.Replica.Gravitational.PacketBG
