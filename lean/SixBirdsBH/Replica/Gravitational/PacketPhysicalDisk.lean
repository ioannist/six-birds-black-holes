import SixBirdsBH.Replica.Gravitational.PacketPhysicalHandle
import SixBirdsBH.Replica.Gravitational.PacketNativePath
import SixBirdsBH.Replica.Gravitational.PacketNativeReturn
import Mathlib.Analysis.SpecialFunctions.Trigonometric.EulerSineProd

/-!
# Prelimit Native-Wall Disk Density and Fixed-`κ` Disk Shift

Establishes the exact prelimit density in physical energy coordinates
  `prelimitDensity lam E = (a ℓ² / b_ℓ) * bohrRawQDensity lam (a (1 - ℓ² E))`
preserving the physical Jacobian `a ℓ²` and the factor `2` in
`b_ℓ = 2 ℓ (q; q)_∞³ (1 - q)²`, derives its exact infinite product formula,
proves uniform convergence `prelimitDensity lam E → CanonicalPacketFrame.disk E`
on arbitrary compact positive energy bands `[E₁, E₂] ⊂ (0, ∞)` via Euler's
sine product (`Complex.tendsto_euler_sin_prod`), and proves the exact fixed-`κ`
disk-density shift bound along the coupled native-wall path `nativeGas κ hκ`.
-/

noncomputable section

namespace SixBirdsBH.Replica.Gravitational.PacketEuler

open MeasureTheory Set Filter Real
open SixBirdsBH.Replica.Gravitational
open SixBirdsBH.Replica.Gravitational.PacketWard
open SixBirdsBH.Replica.Gravitational.PacketNative
open SixBirdsBH.Replica.Gravitational.CanonicalPacketFrame
open SixBirdsBH.Replica.Gravitational.CanonicalPacketTilt
open scoped Topology BigOperators

set_option maxHeartbeats 1200000

/-! ### Section 1: Exact Prelimit Physical Density and Product Identity -/

/-- Prelimit native-wall density in physical energy coordinates `E`, rescaled by
`a ℓ² / b_ℓ` where `a = bohrRawRadius lam` and `b_ℓ = physicalHandleScale lam`. -/
def prelimitDensity (lam E : ℝ) : ℝ :=
  (bohrRawRadius lam * lam ^ 2 / physicalHandleScale lam) *
    bohrRawQDensity lam (physicalCoord (canonicalHeatQ lam) E)

/-- Individual factor `1 + 4 u ℓ² q^{j+1} / (1 - q^{j+1})²` in the prelimit disk product. -/
def prelimitProdTerm (lam u : ℝ) (j : ℕ) : ℝ :=
  1 + 4 * u * lam ^ 2 * (canonicalHeatQ lam) ^ (j + 1) / (1 - (canonicalHeatQ lam) ^ (j + 1)) ^ 2

private theorem q_pos (lam : ℝ) : 0 < canonicalHeatQ lam := Real.exp_pos _

private theorem q_lt_one {lam : ℝ} (hl : 0 < lam) : canonicalHeatQ lam < 1 :=
  Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hl)

private theorem q_pow_lt_one {lam : ℝ} (hl : 0 < lam) (j : ℕ) :
    (canonicalHeatQ lam) ^ (j + 1) < 1 :=
  pow_lt_one₀ (q_pos lam).le (q_lt_one hl) (Nat.succ_ne_zero j)

private theorem physicalCoord_canonical {lam : ℝ} (_hl : 0 < lam) (E : ℝ) :
    physicalCoord (canonicalHeatQ lam) E = bohrRawRadius lam * (1 - lam ^ 2 * E) := by
  unfold physicalCoord canonicalHeatQ
  rw [Real.log_exp, neg_neg]
  rfl

private theorem one_sub_q_pow_ge {lam : ℝ} (hl : 0 < lam) (j : ℕ) :
    lam ^ 2 * (canonicalHeatQ lam) ^ (j + 1) / (1 - (canonicalHeatQ lam) ^ (j + 1)) ^ 2 ≤
      1 / ((j : ℝ) + 1) ^ 2 := by
  set n : ℝ := (j : ℝ) + 1
  have hn : 0 < n := by positivity
  set t : ℝ := n * lam / 2
  have ht : 0 < t := by positivity
  have hsinh : 2 * t ≤ Real.exp t - Real.exp (-t) := by
    have hderiv : ∀ x : ℝ, HasDerivAt (fun s => Real.exp s - Real.exp (-s) - 2 * s)
        (Real.exp x + Real.exp (-x) - 2) x := fun x => by
      have h := (Real.hasDerivAt_exp x).sub ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x))
      convert h.sub ((hasDerivAt_id x).const_mul 2) using 1; ring
    have hmono : MonotoneOn (fun s => Real.exp s - Real.exp (-s) - 2 * s) (Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (by fun_prop : Continuous fun s => Real.exp s - Real.exp (-s) - 2 * s).continuousOn
        (fun x _ => (hderiv x).differentiableAt.differentiableWithinAt)
        (fun x _ => by
          rw [(hderiv x).deriv, Real.exp_neg]
          have hp : 0 < Real.exp x := Real.exp_pos x
          have hsq : 0 ≤ (Real.exp x - 1) ^ 2 := sq_nonneg _
          have heq : Real.exp x + (Real.exp x)⁻¹ - 2 = (Real.exp x - 1) ^ 2 / Real.exp x := by
            field_simp [hp.ne']; ring
          rw [heq]; exact div_nonneg hsq hp.le)
    have h0 := hmono Set.self_mem_Ici ht.le ht.le
    simp at h0; linarith
  have hqn : (canonicalHeatQ lam) ^ (j + 1) = Real.exp (-(2 * t)) := by
    unfold canonicalHeatQ
    rw [← Real.exp_nat_mul]
    congr 1; dsimp only [t, n]; push_cast; ring
  have h1q : (1 - (canonicalHeatQ lam) ^ (j + 1)) ^ 2 / (canonicalHeatQ lam) ^ (j + 1) =
      (Real.exp t - Real.exp (-t)) ^ 2 := by
    rw [hqn]
    have hexp : Real.exp (-(2 * t)) = Real.exp (-t) * Real.exp (-t) := by
      rw [← Real.exp_add]; congr 1; ring
    have hcancel : Real.exp t * Real.exp (-t) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [div_eq_iff (Real.exp_pos _).ne', hexp]
    calc (1 - Real.exp (-t) * Real.exp (-t)) ^ 2
        = ((Real.exp t - Real.exp (-t)) * Real.exp (-t)) ^ 2 := by
          congr 1; rw [sub_mul, hcancel]
      _ = (Real.exp t - Real.exp (-t)) ^ 2 * (Real.exp (-t) * Real.exp (-t)) := by ring
  have hsq : (n * lam) ^ 2 ≤ (Real.exp t - Real.exp (-t)) ^ 2 := by
    have h2t : n * lam = 2 * t := by dsimp only [t]; ring
    rw [h2t]
    exact sq_le_sq.mpr (by rw [abs_of_pos (by positivity), abs_of_pos (by linarith)]; exact hsinh)
  have hpos1 : 0 < (1 - (canonicalHeatQ lam) ^ (j + 1)) ^ 2 :=
    sq_pos_of_pos (sub_pos.mpr (q_pow_lt_one hl j))
  have hpos2 : 0 < (canonicalHeatQ lam) ^ (j + 1) := pow_pos (q_pos lam) _
  rw [div_le_div_iff₀ hpos1 (sq_pos_of_pos hn)]
  have hmul : (n * lam) ^ 2 * (canonicalHeatQ lam) ^ (j + 1) ≤ (1 - (canonicalHeatQ lam) ^ (j + 1)) ^ 2 := by
    have := (le_div_iff₀ hpos2).mp (hsq.trans_eq h1q.symm)
    linarith
  nlinarith [mul_pow n lam 2]

private theorem prelimitProdTerm_multipliable {lam u : ℝ} (hl : 0 < lam) (hu : 0 ≤ u) :
    Multipliable (prelimitProdTerm lam u) := by
  have hs : Summable (fun j : ℕ => 4 * u * lam ^ 2 * (canonicalHeatQ lam) ^ (j + 1) /
      (1 - (canonicalHeatQ lam) ^ (j + 1)) ^ 2) := by
    refine Summable.of_nonneg_of_le
      (fun j => by have := q_pos lam; positivity)
      (fun j => ?_)
      ((Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).comp_injective
        Nat.succ_injective |>.mul_left (4 * u))
    have h1 := one_sub_q_pow_ge hl j
    have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 4 * u)
    simpa [mul_div_assoc, Nat.cast_succ, mul_assoc] using hmul
  refine multipliable_one_add_of_summable ?_
  refine hs.congr fun j => ?_
  rw [Real.norm_of_nonneg (by have := q_pos lam; positivity)]

/-- Exact infinite product formula for `prelimitDensity lam E` on the positive energy band
`0 < E`, `lam² E < 2`. -/
theorem prelimitDensity_eq {lam E : ℝ} (hl : 0 < lam) (hE : 0 < E) (hEu : lam ^ 2 * E < 2) :
    prelimitDensity lam E =
      (lam ^ 2 * √(E * (2 - lam ^ 2 * E))) / (Real.pi * (1 - canonicalHeatQ lam) ^ 2) *
        ∏' j : ℕ, prelimitProdTerm lam (E * (2 - lam ^ 2 * E)) j := by
  set q := canonicalHeatQ lam
  set a := bohrRawRadius lam
  set Q := canonicalHeatPochhammer lam
  set u := E * (2 - lam ^ 2 * E)
  have hq0 : 0 < q := q_pos lam
  have hq1 : q < 1 := q_lt_one hl
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hQ : 0 < Q := (canonical_heat_pochhammer_range lam hl).1
  have ha_pos : 0 < a := div_pos (by norm_num) (Real.sqrt_pos.mpr h1q)
  have ha_sq : a ^ 2 = 4 / (1 - q) := by
    dsimp only [a, bohrRawRadius]; rw [div_pow, Real.sq_sqrt h1q.le]; norm_num
  have hu_pos : 0 < u := mul_pos hE (sub_pos.mpr hEu)
  have hx : physicalCoord q E = a * (1 - lam ^ 2 * E) := physicalCoord_canonical hl E
  have hsqrt : √(a ^ 2 - (a * (1 - lam ^ 2 * E)) ^ 2) = a * lam * √u := by
    have hdiff : a ^ 2 - (a * (1 - lam ^ 2 * E)) ^ 2 = (a * lam) ^ 2 * u := by
      dsimp only [u]; ring
    rw [hdiff, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_pos ha_pos hl).le]
  have hfactor : ∀ j : ℕ, ((1 + q ^ (j + 1)) ^ 2 - (1 - q) * q ^ (j + 1) * (a * (1 - lam ^ 2 * E)) ^ 2) =
      (1 - q ^ (j + 1)) ^ 2 * prelimitProdTerm lam u j := fun j => by
    have h1qj : 1 - q ^ (j + 1) ≠ 0 := (sub_pos.mpr (q_pow_lt_one hl j)).ne'
    have hax : (1 - q) * (a * (1 - lam ^ 2 * E)) ^ 2 = 4 * (1 - lam ^ 2 * u) := by
      rw [mul_pow, ← mul_assoc, ha_sq]
      field_simp [h1q.ne']
      dsimp only [u]; ring
    calc (1 + q ^ (j + 1)) ^ 2 - (1 - q) * q ^ (j + 1) * (a * (1 - lam ^ 2 * E)) ^ 2
        = (1 + q ^ (j + 1)) ^ 2 - q ^ (j + 1) * ((1 - q) * (a * (1 - lam ^ 2 * E)) ^ 2) := by ring
      _ = (1 + q ^ (j + 1)) ^ 2 - q ^ (j + 1) * (4 * (1 - lam ^ 2 * u)) := by rw [hax]
      _ = (1 - q ^ (j + 1)) ^ 2 + 4 * u * lam ^ 2 * q ^ (j + 1) := by ring
      _ = (1 - q ^ (j + 1)) ^ 2 * prelimitProdTerm lam u j := by
          unfold prelimitProdTerm
          have hne : 1 - canonicalHeatQ lam ^ (j + 1) ≠ 0 := h1qj
          dsimp only [q]; field_simp [hne]
  have hp_mult : Multipliable (fun j : ℕ => 1 - q ^ (j + 1)) := by
    have hs : Summable (fun j : ℕ => ‖-(q ^ (j + 1))‖) := by
      simp_rw [norm_neg, Real.norm_of_nonneg (pow_nonneg hq0.le _), pow_succ]
      exact (summable_geometric_of_lt_one hq0.le hq1).mul_right q
    simpa only [sub_eq_add_neg] using multipliable_one_add_of_summable hs
  have hp2_mult : Multipliable (fun j : ℕ => (1 - q ^ (j + 1)) ^ 2) := by
    simpa only [pow_two] using hp_mult.mul hp_mult
  have hprod_split :
      (∏' j : ℕ, ((1 + q ^ (j + 1)) ^ 2 - (1 - q) * q ^ (j + 1) * (a * (1 - lam ^ 2 * E)) ^ 2)) =
        Q ^ 2 * ∏' j : ℕ, prelimitProdTerm lam u j := by
    simp_rw [hfactor]
    rw [hp2_mult.tprod_mul (prelimitProdTerm_multipliable hl hu_pos.le)]
    congr 1
    simp_rw [pow_two]
    rw [hp_mult.tprod_mul hp_mult]
    rfl
  unfold prelimitDensity bohrRawQDensity physicalHandleScale
  rw [hx, hsqrt]
  change (a * lam ^ 2 / (2 * lam * Q ^ 3 * (1 - q) ^ 2)) *
      (((1 - q) * Q * ∏' j : ℕ, ((1 + q ^ (j + 1)) ^ 2 - (1 - q) * q ^ (j + 1) *
        (a * (1 - lam ^ 2 * E)) ^ 2)) * (a * lam * √u) / (2 * Real.pi)) = _
  rw [hprod_split]
  have hcomb : (a * lam ^ 2 / (2 * lam * Q ^ 3 * (1 - q) ^ 2)) *
      (((1 - q) * Q * (Q ^ 2 * ∏' j : ℕ, prelimitProdTerm lam u j)) * (a * lam * √u) / (2 * Real.pi)) =
      (a ^ 2 * (1 - q) * lam ^ 2 * √u) / (4 * Real.pi * (1 - q) ^ 2) *
        ∏' j : ℕ, prelimitProdTerm lam u j := by
    field_simp [hl.ne', hQ.ne', h1q.ne', Real.pi_ne_zero]; ring
  rw [hcomb, ha_sq]
  congr 1
  field_simp [h1q.ne', Real.pi_ne_zero]

/-! ### Section 2: Euler Sine Product and Uniform Convergence to `disk` -/

/-- Exact limiting Euler infinite product for the JT disk density:
`∏' j, (1 + 8 E / (j + 1)²) = sinh(2 π √(2 E)) / (2 π √(2 E))`. -/
theorem euler_sinh_prod {E : ℝ} (hE : 0 < E) :
    (∏' j : ℕ, (1 + 8 * E / ((j : ℝ) + 1) ^ 2)) =
      Real.sinh (2 * Real.pi * √(2 * E)) / (2 * Real.pi * √(2 * E)) := by
  set α : ℝ := 2 * √(2 * E)
  have hα : 0 < α := by positivity
  have hα_sq : α ^ 2 = 8 * E := by
    dsimp only [α]; rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
  let z : ℂ := Complex.I * (α : ℂ)
  have hz_ne : (Real.pi : ℂ) * z ≠ 0 := by
    dsimp only [z]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
      (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hα.ne'))
  have heuler := Complex.tendsto_euler_sin_prod z
  have hdiv : Tendsto (fun n => ∏ j ∈ Finset.range n, (1 - z ^ 2 / ((j : ℂ) + 1) ^ 2)) atTop
      (𝓝 (Complex.sin ((Real.pi : ℂ) * z) / ((Real.pi : ℂ) * z))) := by
    have h := heuler.div_const ((Real.pi : ℂ) * z)
    refine h.congr fun n => ?_
    rw [mul_div_cancel_left₀ _ hz_ne]
  have hterm : ∀ j : ℕ, (1 : ℂ) - z ^ 2 / ((j : ℂ) + 1) ^ 2 =
      ((1 + 8 * E / ((j : ℝ) + 1) ^ 2 : ℝ) : ℂ) := fun j => by
    have hz2 : z ^ 2 = -((8 * E : ℝ) : ℂ) := by
      dsimp only [z]; rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, hα_sq]; ring
    rw [hz2]; push_cast; ring
  have hsin_val : Complex.sin ((Real.pi : ℂ) * z) / ((Real.pi : ℂ) * z) =
      ((Real.sinh (Real.pi * α) / (Real.pi * α) : ℝ) : ℂ) := by
    have h1 : (Real.pi : ℂ) * z = ((Real.pi * α : ℝ) : ℂ) * Complex.I := by
      dsimp only [z]; push_cast; ring
    rw [h1, Complex.sin_mul_I]
    have hpiα : ((Real.pi * α : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mul_pos Real.pi_pos hα).ne'
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    rw [Complex.ofReal_div, Complex.ofReal_sinh, Complex.ofReal_mul]
    field_simp [hI, hpiα]
  have hreal_lim : Tendsto (fun n => ∏ j ∈ Finset.range n, (1 + 8 * E / ((j : ℝ) + 1) ^ 2)) atTop
      (𝓝 (Real.sinh (Real.pi * α) / (Real.pi * α))) := by
    have hc := (Complex.continuous_re.tendsto _).comp hdiv
    rw [hsin_val, Complex.ofReal_re] at hc
    refine hc.congr fun n => ?_
    dsimp only [Function.comp_apply]
    simp_rw [hterm]
    rw [← Complex.ofReal_prod, Complex.ofReal_re]
  have hmult : Multipliable (fun j : ℕ => 1 + 8 * E / ((j : ℝ) + 1) ^ 2) := by
    refine multipliable_one_add_of_summable ?_
    have hs : Summable (fun j : ℕ => (8 * E) * (1 / ((j : ℝ) + 1) ^ 2)) :=
      ((Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).comp_injective
        Nat.succ_injective).mul_left (8 * E) |>.congr fun j => by simp [Nat.cast_succ]
    refine hs.congr fun j => ?_
    rw [Real.norm_of_nonneg (by positivity)]; ring
  have hprod_lim : Tendsto (fun n => ∏ j ∈ Finset.range n, (1 + 8 * E / ((j : ℝ) + 1) ^ 2)) atTop
      (𝓝 (∏' j : ℕ, (1 + 8 * E / ((j : ℝ) + 1) ^ 2))) :=
    hmult.hasProd.tendsto_prod_nat
  have heq := tendsto_nhds_unique hprod_lim hreal_lim
  simpa only [α, show Real.pi * (2 * √(2 * E)) = 2 * Real.pi * √(2 * E) by ring] using heq

private theorem log_tprod_eq_tsum_log {f : ℕ → ℝ} (hf : ∀ j, 0 ≤ f j) (hs : Summable f) :
    Real.log (∏' j : ℕ, (1 + f j)) = ∑' j : ℕ, Real.log (1 + f j) := by
  have hm : Multipliable (fun j => 1 + f j) :=
    multipliable_one_add_of_summable (hs.congr fun j => (Real.norm_of_nonneg (hf j)).symm)
  have hpos : 0 < ∏' j : ℕ, (1 + f j) := by
    have hge : ∀ n : ℕ, (1 : ℝ) ≤ ∏ j ∈ Finset.range n, (1 + f j) := fun n => by
      simpa using Finset.prod_le_prod (s := Finset.range n) (f := fun _ => (1 : ℝ)) (g := fun j => 1 + f j)
        (fun _ _ => zero_le_one) (fun j _ => by linarith [hf j])
    exact lt_of_lt_of_le zero_lt_one (ge_of_tendsto hm.hasProd.tendsto_prod_nat (Eventually.of_forall hge))
  have hlog_sum : Summable (fun j => Real.log (1 + f j)) :=
    Summable.of_nonneg_of_le (fun j => Real.log_nonneg (by linarith [hf j]))
      (fun j => (Real.log_le_sub_one_of_pos (by linarith [hf j])).trans_eq (by ring)) hs
  have h1 : Tendsto (fun n => Real.log (∏ j ∈ Finset.range n, (1 + f j))) atTop
      (𝓝 (Real.log (∏' j : ℕ, (1 + f j)))) :=
    (Real.continuousAt_log hpos.ne').tendsto.comp hm.hasProd.tendsto_prod_nat
  have h2 : Tendsto (fun n => ∑ j ∈ Finset.range n, Real.log (1 + f j)) atTop
      (𝓝 (∑' j : ℕ, Real.log (1 + f j))) := hlog_sum.hasSum.tendsto_sum_nat
  have hcongr : ∀ n, Real.log (∏ j ∈ Finset.range n, (1 + f j)) =
      ∑ j ∈ Finset.range n, Real.log (1 + f j) := fun n =>
    Real.log_prod fun j _ => (by linarith [hf j] : (1 + f j) ≠ 0)
  exact tendsto_nhds_unique (h1.congr hcongr) h2

private theorem abs_exp_sub_one_le_two_mul {δ : ℝ} (hδ : |δ| ≤ 1 / 2) :
    |Real.exp δ - 1| ≤ 2 * |δ| := by
  have hb := Real.exp_bound (x := δ) (n := 1) (by linarith) (by omega)
  simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one,
    Nat.factorial_one, Nat.succ_eq_add_one] at hb
  norm_num at hb
  linarith

/-- Uniform convergence of the prelimit physical disk density `prelimitDensity lam E` to
`CanonicalPacketFrame.disk E` on any compact positive energy interval `[E₁, E₂] ⊂ (0, ∞)`. -/
theorem prelimitDensity_tendsto_disk_uniform {E₁ E₂ : ℝ} (hE₁ : 0 < E₁) (hE₁₂ : E₁ ≤ E₂) :
    ∀ ε > 0, ∀ᶠ lam in 𝓝[>] (0 : ℝ), ∀ E ∈ Icc E₁ E₂,
      |prelimitDensity lam E - disk E| ≤ ε := by
  have hE₂ : 0 < E₂ := lt_of_lt_of_le hE₁ hE₁₂
  set B_maj : ℝ := 8 * E₂
  have hmaj_sum : Summable (fun j : ℕ => B_maj / ((j : ℝ) + 1) ^ 2) :=
    ((Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).comp_injective
      Nat.succ_injective).mul_left B_maj |>.congr fun j => by simp [Nat.cast_succ, div_eq_mul_inv]
  have hM_disk : ∃ M_d > 0, ∀ E ∈ Icc E₁ E₂, disk E ≤ M_d := by
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := E₁) (b := E₂)).exists_bound_of_continuousOn
      (by unfold disk; fun_prop : Continuous disk).continuousOn
    exact ⟨max B 1, by positivity, fun E hE => (le_abs_self _).trans ((hB E hE).trans (le_max_left _ _))⟩
  obtain ⟨M_d, hMd_pos, hMd⟩ := hM_disk
  have hpref_lim : Tendsto (fun lam : ℝ => lam ^ 2 / (1 - canonicalHeatQ lam) ^ 2) (𝓝[>] 0) (𝓝 1) := by
    have h1 : Tendsto (fun lam : ℝ => (1 - canonicalHeatQ lam) / lam) (𝓝[>] 0) (𝓝 1) := by
      have hd : HasDerivAt (fun lam : ℝ => 1 - Real.exp (-lam)) 1 0 := by
        have h := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub ((Real.hasDerivAt_exp (-0)).comp 0 (hasDerivAt_neg 0))
        simpa using h
      simpa [canonicalHeatQ, smul_eq_mul, div_eq_inv_mul] using hd.tendsto_slope_zero_right
    have hinv : Tendsto (fun lam : ℝ => lam / (1 - canonicalHeatQ lam)) (𝓝[>] 0) (𝓝 1) := by
      simpa using (h1.inv₀ one_ne_zero).congr fun lam => by rw [inv_div]
    simpa [div_pow] using hinv.pow 2
  have hterm_lim : ∀ j : ℕ, Tendsto (fun lam : ℝ =>
      lam ^ 2 * (canonicalHeatQ lam) ^ (j + 1) / (1 - (canonicalHeatQ lam) ^ (j + 1)) ^ 2)
      (𝓝[>] 0) (𝓝 (1 / ((j : ℝ) + 1) ^ 2)) := fun j => by
    set n : ℝ := (j : ℝ) + 1
    have hn : 0 < n := by positivity
    have hnum : Tendsto (fun lam : ℝ => (canonicalHeatQ lam) ^ (j + 1)) (𝓝[>] 0) (𝓝 1) := by
      have hq : Tendsto canonicalHeatQ (𝓝[>] 0) (𝓝 1) := by
        unfold canonicalHeatQ
        simpa using ((Real.continuous_exp.comp continuous_neg).tendsto 0).mono_left nhdsWithin_le_nhds
      simpa using hq.pow (j + 1)
    have hslope : Tendsto (fun lam : ℝ => (1 - (canonicalHeatQ lam) ^ (j + 1)) / lam) (𝓝[>] 0) (𝓝 n) := by
      have hd : HasDerivAt (fun lam : ℝ => 1 - Real.exp (-((j + 1 : ℕ) : ℝ) * lam)) n 0 := by
        have h1 : HasDerivAt (fun lam : ℝ => -((j + 1 : ℕ) : ℝ) * lam) (-n) 0 := by
          simpa [n] using (hasDerivAt_id (0 : ℝ)).const_mul (-n)
        have h2 := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub
          ((Real.hasDerivAt_exp (-((j + 1 : ℕ) : ℝ) * 0)).comp 0 h1)
        convert h2 using 1; simp
      refine hd.tendsto_slope_zero_right.congr' (eventually_nhdsWithin_of_forall fun lam _ => ?_)
      simp only [canonicalHeatQ, ← Real.exp_nat_mul, smul_eq_mul, div_eq_inv_mul, sub_zero, mul_zero,
        Real.exp_zero, sub_self]
      congr 3; ring
    have hrat : Tendsto (fun lam : ℝ => lam / (1 - (canonicalHeatQ lam) ^ (j + 1))) (𝓝[>] 0) (𝓝 (1 / n)) := by
      simpa [one_div] using (hslope.inv₀ hn.ne').congr fun lam => by rw [inv_div]
    have hsq := (hrat.pow 2).mul hnum
    rw [div_pow, one_pow, mul_one] at hsq
    exact hsq.congr fun lam => by rw [div_pow]; ring
  intro ε hε
  let η : ℝ := min (1 / 2) (ε / (6 * M_d))
  have hη_pos : 0 < η := lt_min (by norm_num) (div_pos hε (by positivity))
  have hη_half : η ≤ 1 / 2 := min_le_left _ _
  have htail_lim : Tendsto (fun N : ℕ => ∑' j : ℕ, B_maj / (((j + N : ℕ) : ℝ) + 1) ^ 2) atTop (𝓝 0) := by
    have h := tendsto_sum_nat_add (fun j : ℕ => B_maj / ((j : ℝ) + 1) ^ 2)
    simpa [Nat.cast_add] using h
  obtain ⟨N, hN⟩ := eventually_atTop.mp (htail_lim.eventually (gt_mem_nhds (show 0 < η / 4 by positivity)))
  have htail_N : (∑' j : ℕ, B_maj / (((j + N : ℕ) : ℝ) + 1) ^ 2) < η / 4 := hN N le_rfl
  have hlam2_zero : Tendsto (fun lam : ℝ => lam ^ 2) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((continuous_pow 2 : Continuous fun x : ℝ => x ^ 2).tendsto 0).mono_left nhdsWithin_le_nhds
  have hEv_small : ∀ᶠ lam in 𝓝[>] (0 : ℝ),
      lam ^ 2 * E₂ < 1 ∧
      |lam ^ 2 / (1 - canonicalHeatQ lam) ^ 2 - 1| ≤ η / 4 ∧
      lam ^ 2 * E₂ ≤ η / 2 ∧
      4 * lam ^ 2 * E₂ ^ 2 ≤ η / (4 * ((N : ℝ) + 1)) ∧
      ∀ j ∈ Finset.range N,
        |lam ^ 2 * (canonicalHeatQ lam) ^ (j + 1) / (1 - (canonicalHeatQ lam) ^ (j + 1)) ^ 2 -
          1 / ((j : ℝ) + 1) ^ 2| ≤ η / (32 * E₂ * ((N : ℝ) + 1)) := by
    have h1 : ∀ᶠ lam in 𝓝[>] (0 : ℝ), lam ^ 2 * E₂ < 1 :=
      (by simpa using hlam2_zero.mul_const E₂ : Tendsto (fun lam : ℝ => lam ^ 2 * E₂) (𝓝[>] 0) (𝓝 0)).eventually
        (gt_mem_nhds one_pos)
    have h2 : ∀ᶠ lam in 𝓝[>] (0 : ℝ), |lam ^ 2 / (1 - canonicalHeatQ lam) ^ 2 - 1| ≤ η / 4 :=
      (Metric.tendsto_nhds.mp hpref_lim (η / 4) (by positivity)).mono fun _ h => by
        rw [Real.dist_eq] at h; exact h.le
    have h3 : ∀ᶠ lam in 𝓝[>] (0 : ℝ), lam ^ 2 * E₂ ≤ η / 2 :=
      ((by simpa using hlam2_zero.mul_const E₂ : Tendsto (fun lam : ℝ => lam ^ 2 * E₂) (𝓝[>] 0) (𝓝 0)).eventually
        (gt_mem_nhds (show 0 < η / 2 by positivity))).mono fun _ h => h.le
    have h4 : ∀ᶠ lam in 𝓝[>] (0 : ℝ), 4 * lam ^ 2 * E₂ ^ 2 ≤ η / (4 * ((N : ℝ) + 1)) :=
      ((by simpa using (hlam2_zero.const_mul 4).mul_const (E₂ ^ 2) :
        Tendsto (fun lam : ℝ => 4 * lam ^ 2 * E₂ ^ 2) (𝓝[>] 0) (𝓝 0)).eventually
        (gt_mem_nhds (by positivity : 0 < η / (4 * ((N : ℝ) + 1))))).mono fun _ h => h.le
    have h5 : ∀ᶠ lam in 𝓝[>] (0 : ℝ), ∀ j ∈ Finset.range N,
        |lam ^ 2 * (canonicalHeatQ lam) ^ (j + 1) / (1 - (canonicalHeatQ lam) ^ (j + 1)) ^ 2 -
          1 / ((j : ℝ) + 1) ^ 2| ≤ η / (32 * E₂ * ((N : ℝ) + 1)) := by
      rw [eventually_all_finset]
      intro j _
      exact (Metric.tendsto_nhds.mp (hterm_lim j) (η / (32 * E₂ * ((N : ℝ) + 1))) (by positivity)).mono
        fun _ h => by rw [Real.dist_eq] at h; exact h.le
    filter_upwards [h1, h2, h3, h4, h5] with lam a1 a2 a3 a4 a5
    exact ⟨a1, a2, a3, a4, a5⟩
  filter_upwards [self_mem_nhdsWithin, hEv_small] with lam hl ⟨hlamE, hpref_bd, hlam_eta, hlam_e2, hfin_bd⟩ E hE
  have hE_pos : 0 < E := lt_of_lt_of_le hE₁ hE.1
  have hEu : lam ^ 2 * E < 2 := by nlinarith [hE.2, hlamE]
  set u := E * (2 - lam ^ 2 * E)
  have hu_pos : 0 < u := mul_pos hE_pos (sub_pos.mpr hEu)
  have hu_le : u ≤ 2 * E₂ := by
    have : 2 - lam ^ 2 * E ≤ 2 := by nlinarith [sq_nonneg lam, hE_pos]
    nlinarith [hE.2]
  rw [prelimitDensity_eq hl hE_pos hEu]
  have hdisk_eq : disk E = (√(2 * E) / Real.pi) * ∏' j : ℕ, (1 + 8 * E / ((j : ℝ) + 1) ^ 2) := by
    rw [euler_sinh_prod hE_pos]; unfold disk
    have hsq : 0 < √(2 * E) := Real.sqrt_pos.mpr (by positivity)
    field_simp [Real.pi_ne_zero, hsq.ne']
  let f1 : ℕ → ℝ := fun j => 4 * u * lam ^ 2 * (canonicalHeatQ lam) ^ (j + 1) /
    (1 - (canonicalHeatQ lam) ^ (j + 1)) ^ 2
  let f2 : ℕ → ℝ := fun j => 8 * E / ((j : ℝ) + 1) ^ 2
  have hf1_nn : ∀ j, 0 ≤ f1 j := fun j => by dsimp only [f1]; have := q_pos lam; positivity
  have hf2_nn : ∀ j, 0 ≤ f2 j := fun j => by dsimp only [f2]; positivity
  have hf1_le : ∀ j, f1 j ≤ B_maj / ((j : ℝ) + 1) ^ 2 := fun j => by
    dsimp only [f1, B_maj]
    have h1 := one_sub_q_pow_ge hl j
    have h3 : 0 ≤ lam ^ 2 * (canonicalHeatQ lam) ^ (j + 1) / (1 - (canonicalHeatQ lam) ^ (j + 1)) ^ 2 := by
      have := q_pos lam; positivity
    calc 4 * u * lam ^ 2 * (canonicalHeatQ lam) ^ (j + 1) / (1 - (canonicalHeatQ lam) ^ (j + 1)) ^ 2
        = (4 * u) * (lam ^ 2 * (canonicalHeatQ lam) ^ (j + 1) / (1 - (canonicalHeatQ lam) ^ (j + 1)) ^ 2) := by ring
      _ ≤ (8 * E₂) * (1 / ((j : ℝ) + 1) ^ 2) := mul_le_mul (by linarith) h1 h3 (by positivity)
      _ = 8 * E₂ / ((j : ℝ) + 1) ^ 2 := by ring
  have hf2_le : ∀ j, f2 j ≤ B_maj / ((j : ℝ) + 1) ^ 2 := fun j => by
    dsimp only [f2, B_maj]; gcongr; exact hE.2
  have hf1_sum : Summable f1 := Summable.of_nonneg_of_le hf1_nn hf1_le hmaj_sum
  have hf2_sum : Summable f2 := Summable.of_nonneg_of_le hf2_nn hf2_le hmaj_sum
  have hP1_pos : 0 < ∏' j : ℕ, prelimitProdTerm lam u j := by
    have hm := prelimitProdTerm_multipliable hl hu_pos.le
    have hge : ∀ n : ℕ, (1 : ℝ) ≤ ∏ j ∈ Finset.range n, prelimitProdTerm lam u j := fun n => by
      simpa using Finset.prod_le_prod (s := Finset.range n) (f := fun _ => (1 : ℝ))
        (g := fun j => prelimitProdTerm lam u j) (fun _ _ => zero_le_one)
        (fun j _ => by unfold prelimitProdTerm; have := hf1_nn j; dsimp only [f1] at this; linarith)
    exact lt_of_lt_of_le zero_lt_one (ge_of_tendsto hm.hasProd.tendsto_prod_nat (Eventually.of_forall hge))
  have hP2_pos : 0 < ∏' j : ℕ, (1 + f2 j) := by
    have hm : Multipliable (fun j => 1 + f2 j) :=
      multipliable_one_add_of_summable (hf2_sum.congr fun j => (Real.norm_of_nonneg (hf2_nn j)).symm)
    have hge : ∀ n : ℕ, (1 : ℝ) ≤ ∏ j ∈ Finset.range n, (1 + f2 j) := fun n => by
      simpa using Finset.prod_le_prod (s := Finset.range n) (f := fun _ => (1 : ℝ))
        (g := fun j => 1 + f2 j) (fun _ _ => zero_le_one) (fun j _ => by linarith [hf2_nn j])
    exact lt_of_lt_of_le zero_lt_one (ge_of_tendsto hm.hasProd.tendsto_prod_nat (Eventually.of_forall hge))
  have hlog1 : Real.log (∏' j : ℕ, prelimitProdTerm lam u j) = ∑' j : ℕ, Real.log (1 + f1 j) :=
    log_tprod_eq_tsum_log hf1_nn hf1_sum
  have hlog2 : Real.log (∏' j : ℕ, (1 + f2 j)) = ∑' j : ℕ, Real.log (1 + f2 j) :=
    log_tprod_eq_tsum_log hf2_nn hf2_sum
  have hlog_sum1 : Summable (fun j => Real.log (1 + f1 j)) :=
    Summable.of_nonneg_of_le (fun j => Real.log_nonneg (by linarith [hf1_nn j]))
      (fun j => (Real.log_le_sub_one_of_pos (by linarith [hf1_nn j])).trans_eq (by ring)) hf1_sum
  have hlog_sum2 : Summable (fun j => Real.log (1 + f2 j)) :=
    Summable.of_nonneg_of_le (fun j => Real.log_nonneg (by linarith [hf2_nn j]))
      (fun j => (Real.log_le_sub_one_of_pos (by linarith [hf2_nn j])).trans_eq (by ring)) hf2_sum
  have hlog_diff_le : |Real.log (∏' j : ℕ, prelimitProdTerm lam u j) - Real.log (∏' j : ℕ, (1 + f2 j))| ≤ η := by
    rw [hlog1, hlog2, ← hlog_sum1.tsum_sub hlog_sum2]
    rw [← (hlog_sum1.sub hlog_sum2).sum_add_tsum_nat_add N]
    refine (abs_add_le _ _).trans ?_
    have hlog_lip : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → |Real.log (1 + a) - Real.log (1 + b)| ≤ |a - b| := by
      intro a b ha hb
      wlog hab : a ≤ b generalizing a b
      · rw [abs_sub_comm (Real.log _), abs_sub_comm a]; exact this hb ha (le_of_not_ge hab)
      rw [abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log (by linarith) (by linarith))),
        abs_of_nonpos (sub_nonpos.mpr hab), neg_sub, neg_sub]
      rw [← Real.log_div (by linarith) (by linarith)]
      have hdiv : (1 + b) / (1 + a) - 1 = (b - a) / (1 + a) := by
        field_simp [show 1 + a ≠ 0 by linarith]; ring
      exact (Real.log_le_sub_one_of_pos (div_pos (by linarith) (by linarith))).trans
        (by rw [hdiv]; exact div_le_self (by linarith) (by linarith))
    have hfin_part : |∑ j ∈ Finset.range N, (Real.log (1 + f1 j) - Real.log (1 + f2 j))| ≤ η / 2 := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hterm_diff : ∀ j ∈ Finset.range N, |Real.log (1 + f1 j) - Real.log (1 + f2 j)| ≤
          η / (2 * ((N : ℝ) + 1)) := fun j hj => by
        refine (hlog_lip (hf1_nn j) (hf2_nn j)).trans ?_
        set r_j := lam ^ 2 * (canonicalHeatQ lam) ^ (j + 1) / (1 - (canonicalHeatQ lam) ^ (j + 1)) ^ 2
        set c_j := 1 / ((j : ℝ) + 1) ^ 2
        have hsplit : f1 j - f2 j = 4 * u * (r_j - c_j) + (4 * u - 8 * E) * c_j := by
          dsimp only [f1, f2, r_j, c_j]; ring
        rw [hsplit]
        refine (abs_add_le _ _).trans ?_
        have hp1 : |4 * u * (r_j - c_j)| ≤ η / (4 * ((N : ℝ) + 1)) := by
          rw [abs_mul, abs_of_pos (by positivity)]
          calc 4 * u * |r_j - c_j|
              ≤ (8 * E₂) * (η / (32 * E₂ * ((N : ℝ) + 1))) :=
                mul_le_mul (by linarith) (hfin_bd j hj) (abs_nonneg _) (by positivity)
            _ = η / (4 * ((N : ℝ) + 1)) := by field_simp [hE₂.ne']; ring
        have hp2 : |(4 * u - 8 * E) * c_j| ≤ η / (4 * ((N : ℝ) + 1)) := by
          have h4u : 4 * u - 8 * E = -(4 * lam ^ 2 * E ^ 2) := by dsimp only [u]; ring
          have hcj_le : c_j ≤ 1 := by
            dsimp only [c_j]; rw [div_le_one (by positivity)]
            have : (1 : ℝ) ≤ (j : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) j]
            nlinarith
          have hcj_nn : 0 ≤ c_j := by dsimp only [c_j]; positivity
          rw [h4u, abs_mul, abs_neg, abs_of_nonneg (by positivity), abs_of_nonneg hcj_nn]
          have hEsq : E ^ 2 ≤ E₂ ^ 2 := by nlinarith [hE.2, hE_pos]
          calc (4 * lam ^ 2 * E ^ 2) * c_j
              ≤ (4 * lam ^ 2 * E ^ 2) * 1 := mul_le_mul_of_nonneg_left hcj_le (by positivity)
            _ = 4 * lam ^ 2 * E ^ 2 := mul_one _
            _ ≤ 4 * lam ^ 2 * E₂ ^ 2 := by nlinarith [hEsq, sq_nonneg lam]
            _ ≤ η / (4 * ((N : ℝ) + 1)) := hlam_e2
        have hadd_eq : η / (4 * ((N : ℝ) + 1)) + η / (4 * ((N : ℝ) + 1)) = η / (2 * ((N : ℝ) + 1)) := by
          field_simp; ring
        linarith
      calc ∑ j ∈ Finset.range N, |Real.log (1 + f1 j) - Real.log (1 + f2 j)|
          ≤ ∑ _j ∈ Finset.range N, (η / (2 * ((N : ℝ) + 1))) := Finset.sum_le_sum hterm_diff
        _ = (N : ℝ) * (η / (2 * ((N : ℝ) + 1))) := by simp
        _ ≤ ((N : ℝ) + 1) * (η / (2 * ((N : ℝ) + 1))) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = η / 2 := by field_simp
    have htail_part : |∑' j : ℕ, (Real.log (1 + f1 (j + N)) - Real.log (1 + f2 (j + N)))| ≤ η / 2 := by
      have hmaj_shift : Summable (fun j : ℕ => 2 * (B_maj / (((j + N : ℕ) : ℝ) + 1) ^ 2)) :=
        ((hmaj_sum.comp_injective (add_left_injective N)).mul_left 2).congr fun j => by
          simp [Nat.cast_add]
      have hterm_le : ∀ j : ℕ, ‖Real.log (1 + f1 (j + N)) - Real.log (1 + f2 (j + N))‖ ≤
          2 * (B_maj / (((j + N : ℕ) : ℝ) + 1) ^ 2) := fun j => by
        rw [Real.norm_eq_abs]
        have h1 : 0 ≤ Real.log (1 + f1 (j + N)) := Real.log_nonneg (by linarith [hf1_nn (j + N)])
        have h2 : 0 ≤ Real.log (1 + f2 (j + N)) := Real.log_nonneg (by linarith [hf2_nn (j + N)])
        have hb1 : Real.log (1 + f1 (j + N)) ≤ B_maj / (((j + N : ℕ) : ℝ) + 1) ^ 2 :=
          ((Real.log_le_sub_one_of_pos (by linarith [hf1_nn (j + N)])).trans_eq (by ring)).trans (hf1_le (j + N))
        have hb2 : Real.log (1 + f2 (j + N)) ≤ B_maj / (((j + N : ℕ) : ℝ) + 1) ^ 2 :=
          ((Real.log_le_sub_one_of_pos (by linarith [hf2_nn (j + N)])).trans_eq (by ring)).trans (hf2_le (j + N))
        have habs : |Real.log (1 + f1 (j + N)) - Real.log (1 + f2 (j + N))| ≤
            Real.log (1 + f1 (j + N)) + Real.log (1 + f2 (j + N)) := by
          rw [abs_le]; constructor <;> linarith
        linarith
      have hnorm := norm_tsum_le_tsum_norm ((hlog_sum1.sub hlog_sum2).comp_injective (add_left_injective N) |>.norm)
      rw [Real.norm_eq_abs] at hnorm
      calc |∑' j : ℕ, (Real.log (1 + f1 (j + N)) - Real.log (1 + f2 (j + N)))|
          ≤ ∑' j : ℕ, ‖Real.log (1 + f1 (j + N)) - Real.log (1 + f2 (j + N))‖ := hnorm
        _ ≤ ∑' j : ℕ, 2 * (B_maj / (((j + N : ℕ) : ℝ) + 1) ^ 2) :=
            Summable.tsum_le_tsum hterm_le
              (((hlog_sum1.sub hlog_sum2).comp_injective (add_left_injective N)).norm) hmaj_shift
        _ = 2 * ∑' j : ℕ, B_maj / (((j + N : ℕ) : ℝ) + 1) ^ 2 := tsum_mul_left
        _ ≤ 2 * (η / 4) := mul_le_mul_of_nonneg_left htail_N.le (by norm_num)
        _ = η / 2 := by ring
    linarith
  -- Convert log ratio to multiplicative ratio `|P1 / P2 - 1| ≤ 2 η`
  set P1 := ∏' j : ℕ, prelimitProdTerm lam u j
  set P2 := ∏' j : ℕ, (1 + f2 j)
  have hP_ratio : |P1 / P2 - 1| ≤ 2 * η := by
    have heq : P1 / P2 = Real.exp (Real.log P1 - Real.log P2) := by
      rw [Real.exp_sub, Real.exp_log hP1_pos, Real.exp_log hP2_pos]
    rw [heq]
    exact (abs_exp_sub_one_le_two_mul (hlog_diff_le.trans hη_half)).trans (by linarith)
  -- Prefactor ratio `prefRatio = (lam² / (1 - q)²) * √(1 - lam² E / 2)`
  set prefRatio : ℝ := (lam ^ 2 / (1 - canonicalHeatQ lam) ^ 2) * √(1 - lam ^ 2 * E / 2)
  have hsqrt_u : √u = √(2 * E) * √(1 - lam ^ 2 * E / 2) := by
    rw [← Real.sqrt_mul (by positivity)]
    congr 1; dsimp only [u]; ring
  have hpref_ratio_bd : |prefRatio - 1| ≤ η := by
    have harg_ge : 1 - η / 4 ≤ 1 - lam ^ 2 * E / 2 := by nlinarith [hE.2, hlam_eta, sq_nonneg lam]
    have harg_le : 1 - lam ^ 2 * E / 2 ≤ 1 := by nlinarith [hE_pos, sq_nonneg lam]
    have harg_nn : 0 ≤ 1 - lam ^ 2 * E / 2 := by linarith
    have hrt_le : √(1 - lam ^ 2 * E / 2) ≤ 1 := Real.sqrt_le_one.mpr harg_le
    have hrt_ge : 1 - lam ^ 2 * E / 2 ≤ √(1 - lam ^ 2 * E / 2) :=
      Real.le_sqrt_of_sq_le (by nlinarith)
    have hrt_abs : |√(1 - lam ^ 2 * E / 2) - 1| ≤ η / 4 := by
      rw [abs_le]; constructor <;> linarith
    have hsplit : prefRatio - 1 = (lam ^ 2 / (1 - canonicalHeatQ lam) ^ 2 - 1) * √(1 - lam ^ 2 * E / 2) +
        (√(1 - lam ^ 2 * E / 2) - 1) := by dsimp only [prefRatio]; ring
    rw [hsplit]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    have h1 : |lam ^ 2 / (1 - canonicalHeatQ lam) ^ 2 - 1| * √(1 - lam ^ 2 * E / 2) ≤ η / 4 := by
      calc _ ≤ (η / 4) * 1 := mul_le_mul hpref_bd hrt_le (Real.sqrt_nonneg _) (by positivity)
        _ = η / 4 := mul_one _
    linarith
  have hrewrite : (lam ^ 2 * √u) / (Real.pi * (1 - canonicalHeatQ lam) ^ 2) * P1 - disk E =
      disk E * (prefRatio * (P1 / P2) - 1) := by
    rw [hdisk_eq, hsqrt_u]
    dsimp only [prefRatio]
    field_simp [Real.pi_ne_zero, (sub_pos.mpr (q_lt_one hl)).ne', hP2_pos.ne']
  have hdisk_nn : 0 ≤ disk E := div_nonneg (Real.sinh_nonneg_iff.mpr (by positivity)) (by positivity)
  rw [hrewrite, abs_mul, abs_of_nonneg hdisk_nn]
  have hprod_err : |prefRatio * (P1 / P2) - 1| ≤ 5 * η := by
    have hsplit : prefRatio * (P1 / P2) - 1 = (prefRatio - 1) * (P1 / P2) + (P1 / P2 - 1) := by ring
    rw [hsplit]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have hP_le : |P1 / P2| ≤ 2 := by
      have := abs_le.mp hP_ratio
      rw [abs_le]; constructor <;> linarith
    have h1 : |prefRatio - 1| * |P1 / P2| ≤ 2 * η := by
      calc _ ≤ η * 2 := mul_le_mul hpref_ratio_bd hP_le (abs_nonneg _) hη_pos.le
        _ = 2 * η := by ring
    linarith
  have hMd_eta : M_d * (5 * η) ≤ ε := by
    have hη_le : η ≤ ε / (6 * M_d) := min_le_right _ _
    have h6 : η * (6 * M_d) ≤ ε := (le_div_iff₀ (by positivity)).mp hη_le
    nlinarith
  calc disk E * |prefRatio * (P1 / P2) - 1|
      ≤ M_d * (5 * η) := mul_le_mul (hMd E hE) hprod_err (abs_nonneg _) hMd_pos.le
    _ ≤ ε := hMd_eta

/-! ### Section 3: Fixed-`κ` Disk-Density Shift Along `nativeGas κ hκ` -/

/-- Exact fixed-`κ` disk-density shift inequality on the coupled native-wall path `nativeGas κ hκ`:
`|K_n ∫ w ν_{ℓ_n} - κ d_w| ≤ K_n ‖w‖₁ sup_{[E₁, E₂]} |ν_{ℓ_n} - ν_P| + b_n |d_w|`. -/
theorem disk_shift_bound {κ E₁ E₂ : ℝ} (hκ : 0 < κ) (_hE₁ : 0 < E₁) (hE₁₂ : E₁ ≤ E₂)
    {w : ℝ → ℝ} (hw_cont : Continuous w) (_hw_supp : ∀ E ∉ Icc E₁ E₂, w E = 0)
    (n : ℕ) {δ : ℝ} (hδ : ∀ E ∈ Icc E₁ E₂, |prelimitDensity (nativeEll n) E - disk E| ≤ δ)
    (hν_int : IntervalIntegrable (fun E => w E * prelimitDensity (nativeEll n) E) volume E₁ E₂) :
    let K_n := nativeIntensity (nativeGas κ hκ n).q (nativeGas κ hκ n).M
    let d_w := ∫ E in E₁..E₂, w E * disk E
    |K_n * (∫ E in E₁..E₂, w E * prelimitDensity (nativeEll n) E) - κ * d_w| ≤
      K_n * (∫ E in E₁..E₂, |w E|) * δ + nativeUnitIntensity n * |d_w| := by
  intro K_n d_w
  have hK_pos : 0 < K_n := native_intensity_positive (nativeGas κ hκ n).h0
    (nativeGas κ hκ n).h1 (nativeGas κ hκ n).hm
  have hd_int : IntervalIntegrable (fun E => w E * disk E) volume E₁ E₂ :=
    (hw_cont.mul (by unfold disk; fun_prop : Continuous disk)).intervalIntegrable E₁ E₂
  have hsplit : K_n * (∫ E in E₁..E₂, w E * prelimitDensity (nativeEll n) E) - κ * d_w =
      K_n * (∫ E in E₁..E₂, (w E * prelimitDensity (nativeEll n) E - w E * disk E)) +
      (K_n - κ) * d_w := by
    rw [intervalIntegral.integral_sub hν_int hd_int]; dsimp only [d_w]; ring
  rw [hsplit]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_pos hK_pos, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hK_pos.le
    have hnorm := intervalIntegral.norm_integral_le_integral_norm (μ := volume) hE₁₂
      (f := fun E => w E * prelimitDensity (nativeEll n) E - w E * disk E)
    rw [Real.norm_eq_abs] at hnorm
    refine hnorm.trans ?_
    have hint1 : IntervalIntegrable (fun E => ‖w E * prelimitDensity (nativeEll n) E - w E * disk E‖) volume E₁ E₂ :=
      (hν_int.sub hd_int).norm
    have hint2 : IntervalIntegrable (fun E => |w E| * δ) volume E₁ E₂ :=
      (hw_cont.abs.mul continuous_const).intervalIntegrable E₁ E₂
    have hmono := intervalIntegral.integral_mono_on hE₁₂ hint1 hint2 fun E hE => by
      rw [← mul_sub, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (hδ E hE) (abs_nonneg _)
    simpa only [intervalIntegral.integral_mul_const] using hmono
  · rw [abs_mul]
    have hKb := nativeGas_intensity_bounds hκ n
    have hdiff : |K_n - κ| ≤ nativeUnitIntensity n := by
      rw [abs_of_nonneg (sub_nonneg.mpr hKb.1)]
      exact (sub_le_iff_le_add'.mpr hKb.2.le)
    exact mul_le_mul_of_nonneg_right hdiff (abs_nonneg _)

/-- At any fixed finite `κ > 0`, the disk-density shift vanishes along the coupled path
`nativeGas κ hκ`: `K_n ∫_{E₁}^{E₂} w ν_{ℓ_n} → κ ∫_{E₁}^{E₂} w ν_P`. -/
theorem disk_shift_tendsto_zero {κ E₁ E₂ : ℝ} (hκ : 0 < κ) (hE₁ : 0 < E₁) (hE₁₂ : E₁ ≤ E₂)
    {w : ℝ → ℝ} (hw_cont : Continuous w) (hw_supp : ∀ E ∉ Icc E₁ E₂, w E = 0) :
    Tendsto (fun n => nativeIntensity (nativeGas κ hκ n).q (nativeGas κ hκ n).M *
        (∫ E in E₁..E₂, w E * prelimitDensity (nativeEll n) E) -
        κ * (∫ E in E₁..E₂, w E * disk E))
      atTop (𝓝 0) := by
  have hE₂ : 0 < E₂ := lt_of_lt_of_le hE₁ hE₁₂
  set Iabs : ℝ := ∫ E in E₁..E₂, |w E|
  set d_w : ℝ := ∫ E in E₁..E₂, w E * disk E
  have hIabs_nn : 0 ≤ Iabs := intervalIntegral.integral_nonneg hE₁₂ fun _ _ => abs_nonneg _
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hK_le : ∀ n, nativeIntensity (nativeGas κ hκ n).q (nativeGas κ hκ n).M ≤ κ + 2 := fun n => by
    have h1 := (nativeGas_intensity_bounds hκ n).2.le
    have h2 := nativeUnitIntensity_le n
    have h3 := nativeEll_le_one n
    linarith
  have hδ_pos : 0 < ε / (2 * ((κ + 2) * Iabs + 1)) := div_pos hε (by positivity)
  have hunif := prelimitDensity_tendsto_disk_uniform hE₁ hE₁₂ (ε / (2 * ((κ + 2) * Iabs + 1))) hδ_pos
  have hcomp : Tendsto nativeEll atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ nativeEll_tendsto_zero
      (Eventually.of_forall nativeEll_pos)
  have hev_unif := hcomp.eventually hunif
  have hev_b := nativeUnitIntensity_tendsto_zero.eventually
    (gt_mem_nhds (show 0 < ε / (2 * (|d_w| + 1)) by positivity))
  have hev_ell : ∀ᶠ n in atTop, (nativeEll n) ^ 2 * E₂ < 2 := by
    have ht : Tendsto (fun n => (nativeEll n) ^ 2 * E₂) atTop (𝓝 0) := by
      simpa using (nativeEll_tendsto_zero.pow 2).mul_const E₂
    exact ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 2))
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hev_unif.and (hev_b.and hev_ell))
  refine ⟨N, fun n hn => ?_⟩
  rcases hN n hn with ⟨hδ, hb, hEu⟩
  rw [Real.dist_eq, sub_zero]
  have hν_cont : ContinuousOn (fun E => w E * prelimitDensity (nativeEll n) E) (uIcc E₁ E₂) := by
    rw [uIcc_of_le hE₁₂]
    refine hw_cont.continuousOn.mul ?_
    unfold prelimitDensity bohrRawQDensity
    have hpc : Continuous (physicalCoord (canonicalHeatQ (nativeEll n))) := by
      unfold physicalCoord; fun_prop
    have hprof : Continuous (bohrRawQProfile (nativeEll n)) :=
      (bohr_raw_q_profile_smooth (nativeEll_pos n)).continuous
    exact (continuous_const.mul ((hprof.comp hpc).mul
      (Real.continuous_sqrt.comp (continuous_const.sub (hpc.pow 2))) |>.div_const _)).continuousOn
  have hbd := disk_shift_bound hκ hE₁ hE₁₂ hw_cont hw_supp n hδ hν_cont.intervalIntegrable
  have h1 : nativeIntensity (nativeGas κ hκ n).q (nativeGas κ hκ n).M * Iabs *
      (ε / (2 * ((κ + 2) * Iabs + 1))) < ε / 2 := by
    have hlt : nativeIntensity (nativeGas κ hκ n).q (nativeGas κ hκ n).M * Iabs < (κ + 2) * Iabs + 1 := by
      nlinarith [hK_le n]
    have := mul_lt_mul_of_pos_right hlt hδ_pos
    have heq : ((κ + 2) * Iabs + 1) * (ε / (2 * ((κ + 2) * Iabs + 1))) = ε / 2 := by
      field_simp [show (κ + 2) * Iabs + 1 ≠ 0 by positivity]
    linarith
  have h2 : nativeUnitIntensity n * |d_w| < ε / 2 := by
    calc nativeUnitIntensity n * |d_w|
        ≤ nativeUnitIntensity n * (|d_w| + 1) := mul_le_mul_of_nonneg_left (by linarith) (nativeUnitIntensity_pos n).le
      _ < (ε / (2 * (|d_w| + 1))) * (|d_w| + 1) := mul_lt_mul_of_pos_right hb (by positivity)
      _ = ε / 2 := by field_simp [show |d_w| + 1 ≠ 0 by positivity]
  linarith

/-- Normalization `∫ E in 1..2, eightPacketWeight j E * disk E = 1` for each of the eight
canonical packets, directly from `CanonicalPacketFrame.band_integral`. -/
theorem eightPacketWeight_disk_integral (j : Fin 8) :
    (∫ E in (1 : ℝ)..2, eightPacketWeight j E * disk E) = 1 := by
  have heq : (∫ E in (1 : ℝ)..2, eightPacketWeight j E * disk E) =
      ∫ E, disk E * (amplitude j E) ^ 2 := by
    rw [intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2)]
    rw [← integral_indicator measurableSet_Ioc]
    have hcongr : (fun E : ℝ => (Ioc (1 : ℝ) 2).indicator (fun E => eightPacketWeight j E * disk E) E) =ᵐ[volume]
        fun E => disk E * (amplitude j E) ^ 2 := by
      filter_upwards [ae_iff.mpr (show volume {E : ℝ | ¬E ≠ 1} = 0 by simp)] with E hE1
      by_cases hE : E ∈ Ioc (1 : ℝ) 2
      · rw [Set.indicator_of_mem hE]; unfold eightPacketWeight; ring
      · rw [Set.indicator_of_notMem hE]
        have hnotIcc : E ∉ Icc (1 : ℝ) 2 := fun h => hE ⟨lt_of_le_of_ne h.1 (Ne.symm hE1), h.2⟩
        have h0 := eightPacketWeight_supp j E hnotIcc
        unfold eightPacketWeight at h0
        rw [h0, mul_zero]
    exact integral_congr_ae hcongr
  rw [heq]
  exact band_integral j

end SixBirdsBH.Replica.Gravitational.PacketEuler
