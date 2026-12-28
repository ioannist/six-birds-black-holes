import SixBirdsBH.Replica.CanonicalHeatSource
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.WithDensity

/-! Fixed-q normalization at the native endpoints of the raw q-Hermite
density, before the latent correction and before the physical clip. -/
noncomputable section
open Asymptotics Filter MeasureTheory Set
open scoped Topology ENNReal

namespace SixBirdsBH.Replica.Gravitational

def bohrRawRadius (lam : ℝ) : ℝ := 2 / √(1 - canonicalHeatQ lam)

private def rawFactor {R : Type*} [CommRing R] (q x : R) (n : ℕ) : R :=
  (1 + q^(n+1))^2 - (1-q)*q^(n+1)*x^2

def bohrRawQProfile (lam x : ℝ) : ℝ :=
  (1 - canonicalHeatQ lam) * canonicalHeatPochhammer lam *
    ∏' n : ℕ, rawFactor (canonicalHeatQ lam) x n

/-- The native equilibrium density, zero outside the original support. -/
def bohrRawQDensity (lam x : ℝ) : ℝ :=
  bohrRawQProfile lam x * √((bohrRawRadius lam)^2-x^2) / (2*Real.pi)

private theorem q_lt_one {lam : ℝ} (h : 0 < lam) : canonicalHeatQ lam < 1 :=
  Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr h)

private theorem radius_pos {lam : ℝ} (h : 0 < lam) : 0 < bohrRawRadius lam :=
  div_pos (by norm_num) (Real.sqrt_pos.2 (sub_pos.2 (q_lt_one h)))

private theorem radius_sq {lam : ℝ} (h : 0 < lam) :
    (bohrRawRadius lam)^2 = 4 / (1 - canonicalHeatQ lam) := by
  rw [bohrRawRadius, div_pow, Real.sq_sqrt (sub_nonneg.2 (q_lt_one h).le)]
  norm_num

private theorem raw_factor_deviation {R : Type*} [CommRing R] (q x : R) (n : ℕ) :
    rawFactor q x n = 1 + q^(n+1) * (2 + q^(n+1) - (1-q)*x^2) := by
  unfold rawFactor
  ring

set_option maxHeartbeats 1500000 in
private theorem raw_factor_locally_uniform {lam : ℝ} (h : 0 < lam) :
    HasProdLocallyUniformlyOn (fun n (x : ℂ) => rawFactor (canonicalHeatQ lam : ℂ) x n)
      (fun x => ∏' n : ℕ, rawFactor (canonicalHeatQ lam : ℂ) x n) univ := by
  apply hasProdLocallyUniformlyOn_of_forall_compact isOpen_univ
  intro K _ hK
  obtain ⟨R, hR, hKnorm⟩ := hK.isBounded.exists_pos_norm_le
  let q := canonicalHeatQ lam
  have hq₀ : 0 ≤ q := (Real.exp_pos _).le
  have hq₁ : q < 1 := q_lt_one h
  simp_rw [raw_factor_deviation]
  apply Summable.hasProdUniformlyOn_nat_one_add hK
    (u := fun n => q^(n+1) * (3 + (1-q)*R^2))
  · have hs : Summable (fun n : ℕ => q^(n+1)) := by
      simpa only [pow_succ] using (summable_geometric_of_lt_one hq₀ hq₁).mul_right q
    exact hs.mul_right _
  · filter_upwards with n x hx
    have hpow : ‖(q : ℂ)^(n+1)‖ = q^(n+1) := by
      rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hq₀]
    have hbase : ‖(1 : ℂ) - (q : ℂ)‖ = 1-q := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_of_nonneg (sub_nonneg.2 hq₁.le)]
    rw [norm_mul, hpow]
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg hq₀ _)
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · refine (norm_add_le _ _).trans ?_
      rw [hpow, show ‖(2 : ℂ)‖ = 2 by simp]
      linarith [pow_le_one₀ hq₀ hq₁.le (n := n+1)]
    · rw [norm_mul, norm_pow, hbase]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (hKnorm x hx) _) (sub_nonneg.2 hq₁.le)
  · intro n
    fun_prop

private theorem raw_factor_multipliable {lam : ℝ} (h : 0 < lam) (x : ℝ) :
    Multipliable (fun n : ℕ => rawFactor (canonicalHeatQ lam) x n) := by
  let q := canonicalHeatQ lam
  have hp := (hasProdLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn.mp
    (raw_factor_locally_uniform h)).tendsto_at (mem_univ (x : ℂ))
  refine ⟨_, (Complex.continuous_re.tendsto _ |>.comp hp).congr' (Eventually.of_forall fun p => ?_)⟩
  change (∏ n ∈ p, rawFactor (q : ℂ) (x : ℂ) n).re = _
  have hc : ∏ n ∈ p, rawFactor (q : ℂ) (x : ℂ) n =
      ((∏ n ∈ p, rawFactor q x n : ℝ) : ℂ) := by
    simp only [rawFactor, Complex.ofReal_prod, Complex.ofReal_sub, Complex.ofReal_pow,
      Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_one]
  rw [hc, Complex.ofReal_re]

theorem bohr_raw_q_profile_smooth {lam : ℝ} (h : 0 < lam) :
    ContDiff ℝ ⊤ (bohrRawQProfile lam) := by
  let q := canonicalHeatQ lam
  have hc : Differentiable ℂ (fun z => ∏' n : ℕ, rawFactor (q : ℂ) z n) := by
    rw [← differentiableOn_univ]
    refine (hasProdLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn.mp
      (raw_factor_locally_uniform h)).differentiableOn
      (Eventually.of_forall fun p => ?_) isOpen_univ
    unfold rawFactor
    fun_prop
  have hmap (x : ℝ) :
      ((∏' n : ℕ, rawFactor (q : ℂ) (x : ℂ) n) : ℂ).re =
        ∏' n : ℕ, rawFactor q x n := by
    have hm := (raw_factor_multipliable h x).map_tprod Complex.ofRealHom Complex.continuous_ofReal
    exact congrArg Complex.re (by simpa [rawFactor] using hm.symm)
  have hd : ContDiff ℝ ⊤ (fun x : ℝ => ∏' n : ℕ, rawFactor q x n) := by
    simpa only [hmap] using (hc.contDiff (n := ⊤)).real_of_complex
  exact contDiff_const.mul hd

theorem bohr_raw_q_profile_differentiable {lam : ℝ} (h : 0 < lam) :
    Differentiable ℝ (bohrRawQProfile lam) :=
  (bohr_raw_q_profile_smooth h).differentiable (by simp)

private theorem raw_factor_edge {lam : ℝ} (h : 0 < lam) (n : ℕ) :
    rawFactor (canonicalHeatQ lam) (bohrRawRadius lam) n =
      (1-(canonicalHeatQ lam)^(n+1))^2 := by
  have hq : 1 - canonicalHeatQ lam ≠ 0 := (sub_pos.2 (q_lt_one h)).ne'
  rw [rawFactor, radius_sq h]
  field_simp
  ring

private theorem pochhammer_multipliable {lam : ℝ} (h : 0 < lam) :
    Multipliable (fun n : ℕ => 1-(canonicalHeatQ lam)^(n+1)) := by
  have hq : 0 ≤ canonicalHeatQ lam := (Real.exp_pos _).le
  have hn (n : ℕ) : ‖-(canonicalHeatQ lam)^(n+1)‖ = (canonicalHeatQ lam)^(n+1) := by
    rw [norm_neg, Real.norm_of_nonneg (pow_nonneg hq _)]
  have hs : Summable (fun n : ℕ => ‖-(canonicalHeatQ lam)^(n+1)‖) := by
    simp_rw [hn]
    simpa only [pow_succ] using
      (summable_geometric_of_lt_one hq (q_lt_one h)).mul_right (canonicalHeatQ lam)
  simpa only [sub_eq_add_neg] using multipliable_one_add_of_summable hs

theorem bohr_raw_q_profile_edge {lam : ℝ} (h : 0 < lam) :
    bohrRawQProfile lam (bohrRawRadius lam) =
      (1 - canonicalHeatQ lam) * (canonicalHeatPochhammer lam)^3 := by
  have hp := pochhammer_multipliable h
  rw [bohrRawQProfile]
  simp_rw [raw_factor_edge h, pow_two]
  rw [hp.tprod_mul hp]
  change (1-canonicalHeatQ lam) * canonicalHeatPochhammer lam *
    (canonicalHeatPochhammer lam * canonicalHeatPochhammer lam) = _
  ring

theorem bohr_raw_q_profile_positive {lam x : ℝ} (h : 0 < lam) (hx : |x| ≤ bohrRawRadius lam) :
    0 < bohrRawQProfile lam x := by
  have hP := (canonical_heat_pochhammer_range lam h).1
  have hq : 0 ≤ canonicalHeatQ lam := (Real.exp_pos _).le
  have hz : x^2 ≤ (bohrRawRadius lam)^2 := sq_le_sq.mpr (hx.trans (le_abs_self _))
  have hle (n : ℕ) : rawFactor (canonicalHeatQ lam) (bohrRawRadius lam) n ≤
      rawFactor (canonicalHeatQ lam) x n :=
    sub_le_sub_left (mul_le_mul_of_nonneg_left hz
      (mul_nonneg (sub_nonneg.2 (q_lt_one h).le) (pow_nonneg hq _))) _
  have he : (∏' n : ℕ, rawFactor (canonicalHeatQ lam) (bohrRawRadius lam) n) ≤
      ∏' n : ℕ, rawFactor (canonicalHeatQ lam) x n :=
    le_of_tendsto_of_tendsto' (raw_factor_multipliable h (bohrRawRadius lam)).hasProd
      (raw_factor_multipliable h x).hasProd fun p => Finset.prod_le_prod
        (fun n _ => by rw [raw_factor_edge h]; exact sq_nonneg _) (fun n _ => hle n)
  have hprod : 0 < ∏' n : ℕ, rawFactor (canonicalHeatQ lam) (bohrRawRadius lam) n := by
    have hp := pochhammer_multipliable h
    simp_rw [raw_factor_edge h, pow_two]
    rw [hp.tprod_mul hp]
    exact mul_pos hP hP
  exact mul_pos (mul_pos (sub_pos.2 (q_lt_one h)) hP) (hprod.trans_le he)

/-- Every factor stays positive on the full interval before the first
exterior zero, which lies beyond the original compact wall. -/
theorem bohr_raw_q_profile_positive_before_root {lam x : ℝ} (h : 0 < lam)
    (hx : |x| < bohrRawRadius lam * Real.cosh (lam/2)) :
    0 < bohrRawQProfile lam x := by
  let q := canonicalHeatQ lam
  let a := bohrRawRadius lam
  let θ := lam/2
  have hq : 0 < q := Real.exp_pos _
  have hq₁ : q < 1 := q_lt_one h
  have hr : 0 < 1-q := sub_pos.2 hq₁
  have hc : 0 < Real.cosh θ := (by norm_num : (0 : ℝ) < 1).trans_le (Real.one_le_cosh _)
  have ha : 0 < a := radius_pos h
  have hcosh : 2*√q*Real.cosh θ = 1+q := by
    rw [show √q = Real.exp (-θ) by
      unfold q θ canonicalHeatQ
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
      congr 1
      ring, Real.cosh_eq]
    calc
      _ = Real.exp (-θ)*Real.exp θ+Real.exp (-θ)*Real.exp (-θ) := by ring
      _ = 1+q := by
        rw [← Real.exp_add, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
        unfold q θ canonicalHeatQ
        congr 2
        ring
  have he : (1-q)*q*(a*Real.cosh θ)^2 = (1+q)^2 := by
    rw [← hcosh]
    simp only [mul_pow, Real.sq_sqrt hq.le]
    change (1-q)*q*((bohrRawRadius lam)^2*Real.cosh θ^2) = 2^2*q*Real.cosh θ^2
    rw [radius_sq h]
    change (1-q)*q*(4/(1-q)*Real.cosh θ^2) = 2^2*q*Real.cosh θ^2
    field_simp [hr.ne']
    ring
  have hxSq : x^2 < (a*Real.cosh θ)^2 :=
    sq_lt_sq.mpr (by simpa only [abs_of_pos (mul_pos ha hc)] using hx)
  have hfirst : 0 < (1+q)^2-(1-q)*q*x^2 := by
    rw [← he]
    exact sub_pos.2 (mul_lt_mul_of_pos_left hxSq (mul_pos hr hq))
  have hf (n : ℕ) : 0 < rawFactor q x n := by
    let t := q^(n+1)
    have ht : 0 < t := pow_pos hq _
    have htq : t ≤ q := by
      unfold t
      rw [pow_succ]
      exact mul_le_of_le_one_left hq.le (pow_le_one₀ hq.le hq₁.le)
    have hqt : 0 ≤ 1-q*t :=
      sub_nonneg.2 (mul_le_one₀ hq₁.le ht.le (htq.trans hq₁.le))
    have hd : q*rawFactor q x n - t*((1+q)^2-(1-q)*q*x^2) = (q-t)*(1-q*t) := by
      change q*((1+t)^2-(1-q)*t*x^2) - t*((1+q)^2-(1-q)*q*x^2) = _
      ring
    have hp : 0 < t*((1+q)^2-(1-q)*q*x^2) := mul_pos ht hfirst
    have hle : t*((1+q)^2-(1-q)*q*x^2) ≤ q*rawFactor q x n := by
      apply sub_nonneg.mp
      rw [hd]
      exact mul_nonneg (sub_nonneg.2 htq) hqt
    exact (mul_pos_iff_of_pos_left hq).mp (hp.trans_le hle)
  have hs : Summable (fun n : ℕ => q^(n+1)) := by
    simpa only [pow_succ] using (summable_geometric_of_lt_one hq.le hq₁).mul_right q
  have hsq : Summable (fun n : ℕ => (q^(n+1))^2) := by
    have he (n : ℕ) : (q^(n+1))^2 = (q^2)^n*q^2 := by
      rw [← pow_mul, mul_comm (n+1) 2, pow_mul, pow_succ]
    have h := (summable_geometric_of_lt_one (sq_nonneg q)
      (pow_lt_one₀ hq.le hq₁ (by decide : (2 : ℕ) ≠ 0))).mul_right (q^2)
    simpa only [he] using h
  have hsum : Summable (fun n : ℕ => q^(n+1)*(2+q^(n+1)-(1-q)*x^2)) := by
    convert (hs.mul_right (2-(1-q)*x^2)).add hsq using 1
    ext n
    ring
  have hl : Summable (fun n : ℕ => Real.log (rawFactor q x n)) := by
    simpa only [raw_factor_deviation] using Real.summable_log_one_add_of_summable hsum
  have hp : 0 < ∏' n : ℕ, rawFactor q x n := by
    rw [← Real.rexp_tsum_eq_tprod hf hl]
    exact Real.exp_pos _
  exact mul_pos (mul_pos hr (canonical_heat_pochhammer_range lam h).1) hp

theorem bohr_raw_q_density_support {lam x : ℝ} (h : 0 < lam) :
    (0 < bohrRawQDensity lam x ↔ |x| < bohrRawRadius lam) ∧
    (bohrRawRadius lam ≤ |x| → bohrRawQDensity lam x = 0) := by
  have hz (hx : bohrRawRadius lam ≤ |x|) : bohrRawQDensity lam x = 0 := by
    have hsq : (bohrRawRadius lam)^2 ≤ x^2 :=
      sq_le_sq.mpr (by simpa only [abs_of_pos (radius_pos h)] using hx)
    rw [bohrRawQDensity, Real.sqrt_eq_zero_of_nonpos (sub_nonpos.2 hsq), mul_zero, zero_div]
  refine ⟨⟨fun hp => lt_of_not_ge fun hx => hp.ne' (hz hx), fun hx => ?_⟩, hz⟩
  have hsq : x^2 < (bohrRawRadius lam)^2 :=
    sq_lt_sq.mpr (by simpa only [abs_of_pos (radius_pos h)] using hx)
  exact div_pos (mul_pos (bohr_raw_q_profile_positive h hx.le)
    (Real.sqrt_pos.2 (sub_pos.2 hsq))) (by positivity)

theorem bohr_raw_q_density_even (lam x : ℝ) :
    bohrRawQDensity lam (-x) = bohrRawQDensity lam x := by
  simp only [bohrRawQDensity, bohrRawQProfile, rawFactor, neg_sq]

def bohrRawQEdgeCoefficient (lam : ℝ) : ℝ :=
  bohrRawQProfile lam (bohrRawRadius lam) * √(2*bohrRawRadius lam) / (2*Real.pi)

def bohrRawQEdgeScale (lam : ℝ) : ℝ := (bohrRawQEdgeCoefficient lam)^(2/3 : ℝ)

theorem bohr_raw_q_edge_coefficient {lam : ℝ} (h : 0 < lam) :
    bohrRawQEdgeCoefficient lam =
      (1-canonicalHeatQ lam)^(3/4 : ℝ) * (canonicalHeatPochhammer lam)^3 / Real.pi := by
  let r := 1-canonicalHeatQ lam
  have hr : 0 < r := sub_pos.2 (q_lt_one h)
  have hs : √(√r) = r^(1/4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hr.le]
    norm_num
  rw [bohrRawQEdgeCoefficient, bohr_raw_q_profile_edge h, bohrRawRadius]
  change r * (canonicalHeatPochhammer lam)^3 * √(2*(2/√r)) / (2*Real.pi) = _
  rw [show 2*(2/√r) = 4/√r by ring, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 4), hs,
    show √(4 : ℝ) = 2 by norm_num]
  change r * (canonicalHeatPochhammer lam)^3 * (2 / r^(1/4 : ℝ)) / (2*Real.pi) =
    r^(3/4 : ℝ) * (canonicalHeatPochhammer lam)^3 / Real.pi
  rw [show r^(3/4 : ℝ) = r / r^(1/4 : ℝ) by
    rw [← show r^(1 : ℝ) / r^(1/4 : ℝ) = r / r^(1/4 : ℝ) by rw [Real.rpow_one],
      ← Real.rpow_sub hr]
    norm_num]
  ring

/-- The literal reflected density, including the Jacobian of the
coordinate `ell = s_q (a - x)`. -/
def bohrReflectedQDensity (lam ell : ℝ) : ℝ :=
  bohrRawQDensity lam (bohrRawRadius lam - ell / bohrRawQEdgeScale lam) /
    bohrRawQEdgeScale lam

theorem bohr_raw_q_reflected_measure {lam : ℝ} (h : 0 < lam) :
    Measure.map (fun x => bohrRawQEdgeScale lam * (bohrRawRadius lam - x))
      (volume.withDensity fun x => ENNReal.ofReal (bohrRawQDensity lam x)) =
    volume.withDensity fun y => ENNReal.ofReal (bohrReflectedQDensity lam y) := by
  let a := bohrRawRadius lam
  let s := bohrRawQEdgeScale lam
  let f (x : ℝ) := s*(a-x)
  let v (y : ℝ) := a-y/s
  have hC : 0 < bohrRawQEdgeCoefficient lam := by
    rw [bohr_raw_q_edge_coefficient h]
    exact div_pos (mul_pos (Real.rpow_pos_of_pos (sub_pos.2 (q_lt_one h)) _)
      (pow_pos (canonical_heat_pochhammer_range lam h).1 _)) Real.pi_pos
  have hs : 0 < s := Real.rpow_pos_of_pos hC _
  have hf : Measurable f := by unfold f; fun_prop
  have hv : Measurable v := by unfold v; fun_prop
  have hinv (x : ℝ) : v (f x) = x := by
    unfold v f
    field_simp [hs.ne']
    ring
  have hρ : Measurable (bohrRawQDensity lam) := by
    unfold bohrRawQDensity
    exact (((bohr_raw_q_profile_differentiable h).continuous.measurable.mul
      ((measurable_const.sub (measurable_id.pow_const 2)).sqrt))).div_const _
  have hD : Measurable (fun y => ENNReal.ofReal (bohrRawQDensity lam (v y))) :=
    (hρ.comp hv).ennreal_ofReal
  have hvol : Measure.map f volume = ENNReal.ofReal s⁻¹ • volume := by
    calc
      _ = Measure.map (fun z => z+s*a) (Measure.map ((-s)*·) volume) := by
        have h₁ : Measurable (fun z : ℝ => z+s*a) := by fun_prop
        have h₂ : Measurable (fun z : ℝ => (-s)*z) := by fun_prop
        rw [Measure.map_map h₁ h₂]
        congr 1
        ext x
        change s*(a-x) = -s*x+s*a
        ring
      _ = _ := by
        rw [Real.map_volume_mul_left (neg_ne_zero.2 hs.ne'), Measure.map_smul,
          map_add_right_eq_self, inv_neg, abs_neg, abs_of_pos (inv_pos.2 hs)]
  ext E hE
  change (Measure.map f (volume.withDensity fun x => ENNReal.ofReal (bohrRawQDensity lam x))) E =
    (volume.withDensity fun y => ENNReal.ofReal (bohrRawQDensity lam (v y) / s)) E
  rw [Measure.map_apply hf hE, withDensity_apply _ (hf hE), withDensity_apply _ hE]
  calc
    _ = ∫⁻ y in E, ENNReal.ofReal (bohrRawQDensity lam (v y)) ∂Measure.map f volume := by
      rw [setLIntegral_map hE hD hf]
      simp only [hinv]
    _ = _ := by
      rw [hvol, Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul, ← lintegral_const_mul _ hD]
      apply lintegral_congr
      intro y
      rw [← ENNReal.ofReal_mul (inv_nonneg.2 hs.le), div_eq_inv_mul]

/-- The original q-loggas equilibrium profile admits the coefficient-one
left-edge normalization with the linear relative error in (2.8) of the
BEY edge theorem. The factorization holds on the full reflected support. -/
theorem bohr_raw_q_reflected_edge {lam : ℝ} (h : 0 < lam) :
    0 < bohrRawQEdgeScale lam ∧
    ∃ R : ℝ → ℝ,
      (fun ell => R ell - 1) =O[𝓝 (0 : ℝ)] (fun ell => ell) ∧
      ∀ ell ∈ Icc 0 (2*bohrRawRadius lam*bohrRawQEdgeScale lam),
        bohrReflectedQDensity lam ell = √ell * R ell := by
  let a := bohrRawRadius lam
  let C := bohrRawQEdgeCoefficient lam
  let s := bohrRawQEdgeScale lam
  have ha : 0 < a := radius_pos h
  have hP : 0 < bohrRawQProfile lam a :=
    bohr_raw_q_profile_positive h (by rw [abs_of_pos ha])
  have hC : 0 < C := div_pos (mul_pos hP (Real.sqrt_pos.2 (by positivity)))
    (by positivity)
  have hs : 0 < s := Real.rpow_pos_of_pos hC _
  have hsC : s * √s = C := by
    change C^(2/3 : ℝ) * √(C^(2/3 : ℝ)) = C
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hC.le, ← Real.rpow_add hC]
    norm_num
  let R (ell : ℝ) := bohrRawQProfile lam (a-ell/s) * √(2*a-ell/s) / (2*Real.pi*C)
  have hR : R 0 = 1 := by
    have hpi := Real.pi_ne_zero
    have he : 2*Real.pi*C = bohrRawQProfile lam a * √(2*a) := by
      unfold C bohrRawQEdgeCoefficient
      change 2*Real.pi*(bohrRawQProfile lam a * √(2*a) / (2*Real.pi)) = _
      field_simp
    simp only [R, zero_div, sub_zero, he]
    exact div_self (mul_ne_zero hP.ne' (Real.sqrt_pos.2 (by positivity : 0 < 2*a)).ne')
  have hdiff : DifferentiableAt ℝ R 0 := by
    have ht : DifferentiableAt ℝ (fun ell : ℝ => 2*a-ell/s) 0 := by fun_prop
    have hx : DifferentiableAt ℝ (fun ell : ℝ => a-ell/s) 0 := by fun_prop
    have hz : 2*a-(0 : ℝ)/s ≠ 0 := by simpa using (mul_pos two_pos ha).ne'
    exact ((bohr_raw_q_profile_differentiable h _).comp 0 hx).mul
      (ht.hasDerivAt.sqrt hz).differentiableAt |>.div_const _
  refine ⟨hs, R, ?_, ?_⟩
  · simpa only [hR, sub_zero] using hdiff.isBigO_sub
  · intro ell hell
    have hz : 0 ≤ ell/s := div_nonneg hell.1 hs.le
    have he : a^2-(a-ell/s)^2 = (ell/s)*(2*a-ell/s) := by ring
    change bohrRawQProfile lam (a-ell/s) * √(a^2-(a-ell/s)^2) / (2*Real.pi) / s = _
    rw [he, Real.sqrt_mul hz, Real.sqrt_div hell.1]
    unfold R
    rw [← hsC]
    ring

#print axioms bohr_raw_q_profile_differentiable
#print axioms bohr_raw_q_profile_smooth
#print axioms bohr_raw_q_profile_edge
#print axioms bohr_raw_q_profile_positive
#print axioms bohr_raw_q_profile_positive_before_root
#print axioms bohr_raw_q_density_support
#print axioms bohr_raw_q_density_even
#print axioms bohr_raw_q_edge_coefficient
#print axioms bohr_raw_q_reflected_measure
#print axioms bohr_raw_q_reflected_edge

end SixBirdsBH.Replica.Gravitational
