import SixBirdsBH.Replica.CanonicalQGammaReal
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-! The complex modulus needed for the real, positive edge kernel.
The logarithmic factors have a summable majorant independent of the
regulator. -/
noncomputable section
open Finset Filter Set
open scoped BigOperators Topology

namespace SixBirdsBH.Replica

private def qGammaLogMode (lam a t : ℝ) (n : ℕ) : ℝ :=
  Real.log (1+(Real.sin (lam*t/2)/Real.sinh (lam*((n : ℝ)+a)/2))^2)

private def gammaLogMode (a t : ℝ) (n : ℕ) : ℝ :=
  Real.log (1+(t/((n : ℝ)+a))^2)

/-- The squared q-Gamma modulus at positive real part, in its
positive product-ratio form. -/
def canonicalQGammaModSq (lam a t : ℝ) : ℝ :=
  Real.exp (2*canonicalLogQGamma lam a-∑' n : ℕ, qGammaLogMode lam a t n)

theorem measurable_canonical_q_gamma_mod_sq (lam a : ℝ) :
    Measurable (canonicalQGammaModSq lam a) := by
  have h (n : ℕ) : Measurable (fun t => ENNReal.ofReal (qGammaLogMode lam a t n)) := by
    apply ENNReal.measurable_ofReal.comp
    unfold qGammaLogMode
    fun_prop
  have hs : Measurable (fun t => ∑' n : ℕ, qGammaLogMode lam a t n) := by
    convert (Measurable.ennreal_tsum h).ennreal_toReal using 1
    ext t
    rw [ENNReal.tsum_toReal_eq (f := fun n => ENNReal.ofReal (qGammaLogMode lam a t n))
      (fun _ => ENNReal.ofReal_ne_top)]
    apply tsum_congr
    intro n
    rw [ENNReal.toReal_ofReal]
    unfold qGammaLogMode
    exact Real.log_nonneg (le_add_of_nonneg_right (sq_nonneg _))
  unfold canonicalQGammaModSq
  fun_prop

/-- The squared modulus of one complex Pochhammer factor. -/
def canonicalQFactorModSq (lam a t : ℝ) (n : ℕ) : ℝ :=
  let r := Real.exp (-lam*((n : ℝ)+a))
  (1-r*Real.cos (lam*t))^2+(r*Real.sin (lam*t))^2

theorem canonical_q_factor_mod_sq (lam a t : ℝ) (n : ℕ) :
    canonicalQFactorModSq lam a t n =
      Complex.normSq (1-Complex.exp (-(lam : ℂ)*((n : ℂ)+(a : ℂ)+(t : ℂ)*Complex.I))) := by
  have he : -(lam : ℂ)*((n : ℂ)+(a : ℂ)+(t : ℂ)*Complex.I) =
      ((-lam*((n : ℝ)+a) : ℝ) : ℂ)+((-lam*t : ℝ) : ℂ)*Complex.I := by
    push_cast
    ring
  rw [he,Complex.exp_add,Complex.exp_mul_I,← Complex.ofReal_exp,← Complex.ofReal_cos,
    ← Complex.ofReal_sin,Complex.normSq_apply]
  simp only [Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,Complex.mul_re,
    Complex.mul_im,Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,
    Complex.I_im,neg_mul,Real.cos_neg,Real.sin_neg]
  unfold canonicalQFactorModSq
  ring_nf

private theorem q_gamma_mode_factor (lam a t : ℝ) (hlam : 0 < lam) (ha : 0 < a) (n : ℕ) :
    canonicalQFactorModSq lam a t n = (qGammaFactor lam a n)^2 *
      (1+(Real.sin (lam*t/2)/Real.sinh (lam*((n : ℝ)+a)/2))^2) := by
  let z := lam*((n : ℝ)+a)/2
  let r := Real.exp (-lam*((n : ℝ)+a))
  let v := lam*t/2
  have hz : 0 < z := by dsimp [z]; positivity
  have hS : Real.sinh z ≠ 0 := (Real.sinh_pos_iff.mpr hz).ne'
  have hr : r = Real.exp (-z)^2 := by
    unfold r z
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hq : (1-r) = 2*Real.exp (-z)*Real.sinh z := by
    rw [hr,Real.sinh_eq,Real.exp_neg]
    field_simp [Real.exp_ne_zero]
  have hcos : Real.cos (lam*t) = 1-2*(Real.sin v)^2 := by
    rw [show lam*t = 2*v by unfold v; ring,Real.cos_two_mul]
    linarith [Real.sin_sq_add_cos_sq v]
  have hsq : (1-r*Real.cos (lam*t))^2+(r*Real.sin (lam*t))^2 =
      (1-r)^2+4*r*Real.sin v^2 := by
    calc
      _ = 1+r^2*(Real.sin (lam*t)^2+Real.cos (lam*t)^2)-2*r*Real.cos (lam*t) := by ring
      _ = _ := by rw [Real.sin_sq_add_cos_sq,hcos]; ring
  change (1-r*Real.cos (lam*t))^2+(r*Real.sin (lam*t))^2 =
    (1-r)^2 * (1+(Real.sin v/Real.sinh z)^2)
  rw [hsq,hq,hr]
  field_simp [hS]
  ring

private theorem q_gamma_log_mode_bound (lam a t : ℝ) (hlam : 0 < lam) (ha : 0 < a) (n : ℕ) :
    0 ≤ qGammaLogMode lam a t n ∧ qGammaLogMode lam a t n ≤ (t/((n : ℝ)+a))^2 := by
  let z := lam*((n : ℝ)+a)/2
  have hz : 0 < z := by dsimp [z]; positivity
  have hzs : z ≤ Real.sinh z := Real.self_le_sinh_iff.mpr hz.le
  have hs : 0 < Real.sinh z := hz.trans_le hzs
  have hr : |Real.sin (lam*t/2)/Real.sinh z| ≤ |t/((n : ℝ)+a)| := by
    rw [abs_div,abs_of_pos hs,abs_div,abs_of_pos (by positivity : 0 < (n : ℝ)+a)]
    calc
      _ ≤ |lam*t/2|/Real.sinh z :=
        div_le_div_of_nonneg_right Real.abs_sin_le_abs hs.le
      _ ≤ |lam*t/2|/z := div_le_div_of_nonneg_left (abs_nonneg _) hz hzs
      _ = _ := by
        rw [abs_div,abs_mul,abs_of_pos hlam,abs_of_pos (by norm_num : (0 : ℝ)<2)]
        unfold z
        field_simp [hlam.ne',show (n : ℝ)+a ≠ 0 by positivity]
  have hpow := sq_le_sq.mpr hr
  constructor
  · unfold qGammaLogMode
    exact Real.log_nonneg (by linarith [sq_nonneg (Real.sin (lam*t/2)/Real.sinh z)])
  · unfold qGammaLogMode
    exact (by linarith [Real.log_le_sub_one_of_pos (show
      0 < 1+(Real.sin (lam*t/2)/Real.sinh z)^2 by positivity)] :
        Real.log (1+(Real.sin (lam*t/2)/Real.sinh z)^2) ≤ _).trans hpow

private theorem gamma_log_mode_summable_bound (a t : ℝ) (ha : 0 < a) :
    Summable (fun n : ℕ => (t/((n : ℝ)+a))^2) := by
  let c := min 1 a
  have hc : 0 < c := lt_min one_pos ha
  have hs : Summable (fun n : ℕ => (|t|/c)^2*(1/((n : ℝ)+1)^2)) := by
    have hbase : Summable (fun n : ℕ => 1/(n : ℝ)^2) :=
      Real.summable_one_div_nat_pow.mpr (by decide)
    have h := hbase.comp_injective (show Function.Injective (fun n : ℕ => n+1) from by
      intro i j h
      exact Nat.add_right_cancel h)
    simpa only [Nat.cast_add,Nat.cast_one,Function.comp_def] using h.mul_left ((|t|/c)^2)
  apply hs.of_nonneg_of_le (fun _ => sq_nonneg _) (fun n => ?_)
  have hden : c*((n : ℝ)+1) ≤ (n : ℝ)+a := by
    rw [mul_add,mul_one]
    exact add_le_add (by simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (min_le_left (1 : ℝ) a) (Nat.cast_nonneg n)) (min_le_right _ _)
  have he : |t/((n : ℝ)+a)| ≤ |t|/(c*((n : ℝ)+1)) := by
    rw [abs_div,abs_of_pos (by positivity : 0 < (n : ℝ)+a)]
    exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hden
  have he' : (t/((n : ℝ)+a))^2 ≤ (|t|/(c*((n : ℝ)+1)))^2 :=
    sq_le_sq.mpr (by simpa only [abs_of_nonneg (by positivity : 0 ≤ |t|/(c*((n : ℝ)+1)))] using he)
  convert he' using 1
  field_simp [hc.ne',show (n : ℝ)+1 ≠ 0 by positivity]

theorem canonical_sin_slope_tendsto (x : ℝ) :
    Tendsto (fun lam : ℝ => lam⁻¹*Real.sin (lam*x)) (𝓝[>] 0) (𝓝 x) := by
  have h : HasDerivAt (fun t : ℝ => Real.sin (t*x)) x 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const x).sin
  simpa only [zero_add,zero_mul,Real.sin_zero,sub_zero,smul_eq_mul] using h.tendsto_slope_zero_right

private theorem q_gamma_log_mode_tendsto (a t : ℝ) (ha : 0 < a) (n : ℕ) :
    Tendsto (fun lam => qGammaLogMode lam a t n) (𝓝[>] (0 : ℝ)) (𝓝 (gammaLogMode a t n)) := by
  let A := ((n : ℝ)+a)/2
  let T := t/2
  have hA : 0 < A := by dsimp [A]; positivity
  have hS := canonical_sin_slope_tendsto T
  have hH : Tendsto (fun x : ℝ => x⁻¹*Real.sinh (x*A)) (𝓝[>] 0) (𝓝 A) := by
    have hh : HasDerivAt (fun x : ℝ => Real.sinh (x*A)) A 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const A).sinh
    simpa only [zero_add,zero_mul,Real.sinh_zero,sub_zero,smul_eq_mul] using hh.tendsto_slope_zero_right
  have hratio : Tendsto (fun lam : ℝ => Real.sin (lam*t/2)/Real.sinh (lam*((n : ℝ)+a)/2)) (𝓝[>] 0)
      (𝓝 (t/((n : ℝ)+a))) := by
    have h := hS.div hH hA.ne'
    have hTA : T/A = t/((n : ℝ)+a) := by
      unfold T A
      field_simp [show (n : ℝ)+a ≠ 0 by positivity]
    rw [hTA] at h
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx' : x ≠ 0 := ne_of_gt (show 0 < x from hx)
    change x⁻¹*Real.sin (x*T)/(x⁻¹*Real.sinh (x*A)) = _
    rw [mul_div_mul_left _ _ (inv_ne_zero hx')]
    simp only [T,A,← mul_div_assoc]
  exact (Real.continuousAt_log (by positivity : 1+(t/((n : ℝ)+a))^2 ≠ 0)).tendsto.comp
    (tendsto_const_nhds.add (hratio.pow 2))

private theorem gamma_log_mode_summable (a t : ℝ) (ha : 0 < a) :
    Summable (gammaLogMode a t) :=
  (gamma_log_mode_summable_bound a t ha).of_nonneg_of_le (fun n => by
      unfold gammaLogMode
      exact Real.log_nonneg (by linarith [sq_nonneg (t/((n : ℝ)+a))]))
    (fun n => by
      unfold gammaLogMode
      linarith [Real.log_le_sub_one_of_pos (show 0 < 1+(t/((n : ℝ)+a))^2 by positivity)])

private theorem canonical_q_factor_mod_hasProd (lam a t : ℝ) (hlam : 0 < lam) (ha : 0 < a) :
    HasProd (canonicalQFactorModSq lam a t)
      (Real.exp (2*(∑' n : ℕ, Real.log (qGammaFactor lam a n))+∑' n : ℕ, qGammaLogMode lam a t n)) := by
  have hs : Summable (qGammaLogMode lam a t) :=
    (gamma_log_mode_summable_bound a t ha).of_nonneg_of_le
      (fun n => (q_gamma_log_mode_bound lam a t hlam ha n).1)
      (fun n => (q_gamma_log_mode_bound lam a t hlam ha n).2)
  have hlog (n : ℕ) :
      Real.log (canonicalQFactorModSq lam a t n) =
        2*Real.log (qGammaFactor lam a n)+qGammaLogMode lam a t n := by
    have hp := q_gamma_factor_pos lam a hlam ha n
    rw [q_gamma_mode_factor lam a t hlam ha n,Real.log_mul (by positivity) (by positivity),Real.log_pow]
    rfl
  have ht := ((q_gamma_factor_log_summable lam a hlam).mul_left 2).add hs
  have hs' : Summable (fun n : ℕ => Real.log (canonicalQFactorModSq lam a t n)) :=
    ht.congr (fun n => (hlog n).symm)
  have hf (n : ℕ) : 0 < canonicalQFactorModSq lam a t n := by
    rw [q_gamma_mode_factor lam a t hlam ha n]
    have hp := q_gamma_factor_pos lam a hlam ha n
    positivity
  have hp := Real.hasProd_of_hasSum_log hf hs'.hasSum
  have he : (∑' n : ℕ, Real.log (canonicalQFactorModSq lam a t n)) =
      2*(∑' n : ℕ, Real.log (qGammaFactor lam a n))+∑' n : ℕ, qGammaLogMode lam a t n := by
    simp_rw [hlog]
    rw [(Summable.mul_left 2 (q_gamma_factor_log_summable lam a hlam)).tsum_add hs,tsum_mul_left]
  rwa [he] at hp

theorem canonical_q_factor_mod_multipliable (lam a t : ℝ) (hlam : 0 < lam) (ha : 0 < a) :
    Multipliable (canonicalQFactorModSq lam a t) :=
  (canonical_q_factor_mod_hasProd lam a t hlam ha).multipliable

theorem canonical_q_factor_mod_product_pos (lam a t : ℝ) (hlam : 0 < lam) (ha : 0 < a) :
    0 < ∏' n : ℕ, canonicalQFactorModSq lam a t n := by
  rw [(canonical_q_factor_mod_hasProd lam a t hlam ha).tprod_eq]
  exact Real.exp_pos _

/-- The logarithmic mode expression is exactly the original modulus
of the q-Gamma Pochhammer quotient. -/
theorem canonical_q_gamma_mod_sq_product (lam a t : ℝ) (hlam : 0 < lam) (ha : 0 < a) :
    canonicalQGammaModSq lam a t =
      (1-canonicalHeatQ lam)^(2*(1-a))*(canonicalHeatPochhammer lam)^2 /
        ∏' n : ℕ, canonicalQFactorModSq lam a t n := by
  have hq : 0 < 1-canonicalHeatQ lam :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hlam))
  have hP (n : ℕ) : qGammaFactor lam 1 n = 1-(canonicalHeatQ lam)^(n+1) := by
    unfold qGammaFactor canonicalHeatQ
    rw [← Real.exp_nat_mul]
    congr 2
    push_cast
    ring
  have hP' : canonicalHeatPochhammer lam = Real.exp (∑' n : ℕ, Real.log (qGammaFactor lam 1 n)) := by
    unfold canonicalHeatPochhammer
    rw [Real.rexp_tsum_eq_tprod (fun n => q_gamma_factor_pos lam 1 hlam one_pos n)
      (q_gamma_factor_log_summable lam 1 hlam)]
    simp only [hP]
  rw [hP',(canonical_q_factor_mod_hasProd lam a t hlam ha).tprod_eq,Real.rpow_def_of_pos hq,
    ← Real.exp_nat_mul,← Real.exp_add, ← Real.exp_sub]
  unfold canonicalQGammaModSq canonicalLogQGamma
  congr 1
  ring

theorem canonical_q_gamma_mode_sum_tendsto (a t : ℝ) (ha : 0 < a) :
    Tendsto (fun lam => ∑' n : ℕ, qGammaLogMode lam a t n) (𝓝[>] (0 : ℝ))
      (𝓝 (∑' n : ℕ, gammaLogMode a t n)) := by
  apply tendsto_tsum_of_dominated_convergence (gamma_log_mode_summable_bound a t ha)
    (fun n => q_gamma_log_mode_tendsto a t ha n)
  filter_upwards [self_mem_nhdsWithin] with lam hlam n
  have h := q_gamma_log_mode_bound lam a t hlam ha n
  rw [Real.norm_of_nonneg h.1]
  exact h.2

private theorem classical_gamma_seq_mode (a t : ℝ) (ha : 0 < a) (n : ℕ) (hn : 0 < n) :
    ‖Complex.GammaSeq ((a : ℂ)+(t : ℂ)*Complex.I) n‖^2 *
        Real.exp (∑ j ∈ range (n+1), gammaLogMode a t j) =
      ‖Complex.GammaSeq (a : ℂ) n‖^2 := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have he : Real.exp (∑ j ∈ range (n+1), gammaLogMode a t j) =
      ∏ j ∈ range (n+1), (1+(t/((j : ℝ)+a))^2) := by
    rw [Real.exp_sum]
    apply Finset.prod_congr rfl
    intro k _
    exact Real.exp_log (by positivity)
  have hd (j : ℕ) : ‖(a : ℂ)+(t : ℂ)*Complex.I+(j : ℂ)‖^2 =
      (a+(j : ℝ))^2*(1+(t/((j : ℝ)+a))^2) := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    simp only [Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,Complex.natCast_re,
      Complex.natCast_im,Complex.mul_I_re,Complex.mul_I_im]
    field_simp [show (j : ℝ)+a ≠ 0 by positivity]
    ring
  have hprod :
      (∏ j ∈ range (n+1), ‖(a : ℂ)+(t : ℂ)*Complex.I+(j : ℂ)‖)^2 =
        (∏ j ∈ range (n+1), (a+(j : ℝ)))^2 * (∏ j ∈ range (n+1), (1+(t/((j : ℝ)+a))^2)) := by
    simp only [← Finset.prod_pow,← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro j _
    exact hd j
  have hab (j : ℕ) : 0 < a+(j : ℝ) := by positivity
  have hR : 0 < ∏ j ∈ range (n+1), (a+(j : ℝ)) := Finset.prod_pos fun _ _ => hab _
  have hC : 0 < ∏ j ∈ range (n+1), (1+(t/((j : ℝ)+a))^2) :=
    Finset.prod_pos fun _ _ => by positivity
  rw [he]
  simp only [Complex.GammaSeq,norm_div,norm_mul,norm_prod,div_pow,mul_pow,
    ← Complex.ofReal_natCast n,Complex.norm_cpow_eq_rpow_re_of_pos hn',
    Complex.add_re,Complex.mul_I_re,Complex.ofReal_im,neg_zero,add_zero,Complex.ofReal_re,
    Complex.norm_natCast]
  rw [hprod]
  have hc (j : ℕ) : ‖(a : ℂ)+(j : ℂ)‖ = a+(j : ℝ) := by
    rw [← Complex.ofReal_natCast,← Complex.ofReal_add,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (hab j)]
  simp_rw [hc]
  field_simp [hR.ne',hC.ne']

/-- The regulator limit of the q-Gamma squared modulus, with the
ordinary Gamma normalization derived from the Euler sequence. -/
theorem canonical_q_gamma_mod_sq_tendsto (a t : ℝ) (ha : 0 < a) (ha₁ : a ≤ 1) :
    Tendsto (fun lam => canonicalQGammaModSq lam a t) (𝓝[>] (0 : ℝ))
      (𝓝 (‖Complex.Gamma ((a : ℂ)+(t : ℂ)*Complex.I)‖^2)) := by
  let z := (a : ℂ)+(t : ℂ)*Complex.I
  let L := ∑' n : ℕ, gammaLogMode a t n
  have hlogs : Tendsto (fun n => ∑ j ∈ range (n+1), gammaLogMode a t j) atTop (𝓝 L) :=
    (gamma_log_mode_summable a t ha).hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hleft := ((Complex.GammaSeq_tendsto_Gamma z).norm.pow 2).mul
    (Real.continuous_exp.continuousAt.tendsto.comp hlogs)
  have hright := (Complex.GammaSeq_tendsto_Gamma (a : ℂ)).norm.pow 2
  have he : ‖Complex.Gamma z‖^2*Real.exp L = ‖Complex.Gamma (a : ℂ)‖^2 := by
    apply tendsto_nhds_unique hleft
    apply hright.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact (classical_gamma_seq_mode a t ha n hn).symm
  have hγ := Real.Gamma_pos_of_pos ha
  rw [Complex.Gamma_ofReal,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hγ] at he
  have hrepr : Real.exp (2*Real.log (Real.Gamma a)-L) = ‖Complex.Gamma z‖^2 := by
    rw [sub_eq_add_neg,Real.exp_add,show (2 : ℝ)*Real.log (Real.Gamma a) =
      (2 : ℕ)*Real.log (Real.Gamma a) by norm_num,Real.exp_nat_mul,Real.exp_log hγ,Real.exp_neg,
      ← he,mul_inv_cancel_right₀ (Real.exp_pos L).ne']
  rw [← hrepr]
  exact Real.continuous_exp.continuousAt.tendsto.comp
    (((canonical_log_q_gamma_tendsto a ha ha₁).const_mul 2).sub
      (canonical_q_gamma_mode_sum_tendsto a t ha))

#print axioms canonical_q_gamma_mode_sum_tendsto
#print axioms canonical_q_gamma_mod_sq_tendsto
#print axioms canonical_q_factor_mod_sq
#print axioms canonical_q_gamma_mod_sq_product
#print axioms measurable_canonical_q_gamma_mod_sq

end SixBirdsBH.Replica
