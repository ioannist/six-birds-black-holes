import SixBirdsBH.Replica.CanonicalQJacobi
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Strict sign of the q-Jacobi series between the spectral band and the first product zero. -/
noncomputable section
namespace SixBirdsBH.Replica.Gravitational.BohrGapSeries
open Filter Real
open scoped Topology

/-- For a real argument below the first positive zero each Pochhammer
factor and the convergent full product are strictly positive. -/
private theorem positive_real_poch {q u : ℝ} (hq : 0 < q) (hq1 : q < 1)
    (hu : 0 ≤ u) (hu1 : u < 1) :
    ∃ p : ℝ, 0 < p ∧ canonicalComplexQPochhammer q u = p := by
  let f (n : ℕ) := 1-u*q^n
  have hs := ((summable_geometric_of_lt_one hq.le hq1).mul_left u).neg
  have hpos (n : ℕ) : 0 < f n := by
    apply sub_pos.mpr
    exact (mul_le_of_le_one_right hu (pow_le_one₀ hq.le hq1.le)).trans_lt hu1
  have hlog : Summable (fun n => Real.log (f n)) := by
    simpa only [f,sub_eq_add_neg] using Real.summable_log_one_add_of_summable hs
  have hm : Multipliable f := by
    simpa only [f,sub_eq_add_neg] using Real.multipliable_one_add_of_summable hs
  refine ⟨∏' n, f n, ?_, ?_⟩
  · rw [← Real.rexp_tsum_eq_tprod hpos hlog]
    exact Real.exp_pos _
  · have h := hm.map_tprod Complex.ofRealHom Complex.continuous_ofReal
    simpa [f,canonicalComplexQPochhammer] using h.symm

/-- Sign of the continued bilateral Jacobi series on the actual exterior
half-annulus. The first factor 1−z is negative and all tail factors have
positive real product. -/
theorem exterior_jacobi_sign {lam z : ℝ} (hl : 0 < lam) (hz : 1 < z)
    (hzq : z*canonicalHeatQ lam < 1) :
    (∑' m : ℤ, (-z:ℂ)^m*(canonicalHeatQ lam : ℂ)^(canonicalQJacobiExponent m)).re < 0 := by
  let q := canonicalHeatQ lam
  have hq : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hz0 : 0 < z := zero_lt_one.trans hz
  have hzInv : z⁻¹ < 1 := (inv_lt_one₀ hz0).mpr hz
  have ha := canonical_q_jacobi_annulus lam hl (z:ℂ)
    (by simpa [abs_of_pos hz0] using hz.le)
    (by simpa [abs_of_pos hz0,mul_comm] using hzq)
  obtain ⟨p,hp,hP⟩ := positive_real_poch hq hq1 (mul_nonneg hz0.le hq.le) hzq
  obtain ⟨s,hs,hS⟩ := positive_real_poch hq hq1 (mul_nonneg (inv_nonneg.mpr hz0.le) hq.le)
    ((mul_le_of_le_one_left hq.le hzInv.le).trans_lt hq1)
  have hm := canonical_complex_q_multipliable hq.le hq1 ((z:ℂ)*(q:ℂ))
  have hm' : Multipliable (fun j : ℕ => 1-(z:ℂ)*(q:ℂ)^(j+1)) := by
    simpa only [pow_succ',mul_assoc] using hm
  have hfactor : canonicalComplexQPochhammer q z = (1-(z:ℂ))*canonicalComplexQPochhammer q (z*q:ℝ) := by
    rw [canonicalComplexQPochhammer,tprod_eq_zero_mul' (f:=fun j : ℕ => 1-(z:ℂ)*(q:ℂ)^j) hm']
    simp only [pow_zero,mul_one,canonicalComplexQPochhammer,Complex.ofReal_mul,pow_succ',mul_assoc]
  simp only [Complex.ofReal_mul,Complex.ofReal_inv] at hS
  change _ * canonicalComplexQPochhammer q z * canonicalComplexQPochhammer q ((z:ℂ)⁻¹*(q:ℂ)) = _ at ha
  rw [← ha,hfactor,hP,hS]
  norm_cast
  exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (canonical_heat_pochhammer_range lam hl).1
    (mul_neg_of_neg_of_pos (sub_neg.mpr hz) hp)) hs

def amplitude (lam : ℝ) (m : ℤ) := (-1:ℝ)^m * canonicalHeatQ lam ^ canonicalQJacobiExponent m
def coeff (lam : ℝ) (m : ℤ) := amplitude lam m - amplitude lam (m+1)
private def term (lam z : ℝ) (m : ℤ) := amplitude lam m * z^m

private theorem flip (lam : ℝ) (m : ℤ) : amplitude lam (-m) = -amplitude lam (m+1) := by
  have he : canonicalQJacobiExponent (-m) = canonicalQJacobiExponent (m+1) := by
    unfold canonicalQJacobiExponent
    congr 1
    ring
  have hunit : ((-1:ℝ)^m)⁻¹ = (-1:ℝ)^m := by
    rw [← inv_zpow]
    norm_num
  rw [amplitude,amplitude,he,zpow_neg,hunit,zpow_add_one₀ (by norm_num : (-1:ℝ) ≠ 0)]
  ring

private theorem coeff_even (lam : ℝ) (m : ℤ) : coeff lam (-m) = coeff lam m := by
  unfold coeff
  rw [flip,show -m+1 = -(m-1) by ring,flip,sub_add_cancel]
  ring

private theorem coeff_zero (lam : ℝ) : coeff lam 0 = 2 := by norm_num [coeff,amplitude,canonicalQJacobiExponent]

private theorem source_sum {lam z : ℝ} (hl : 0 < lam) (hz : 1 < z)
    (hzq : z*canonicalHeatQ lam < 1) :
    Summable (term lam z) ∧ (∑' m : ℤ, term lam z m) < 0 := by
  let f (m : ℤ) := (-z:ℂ)^m*(canonicalHeatQ lam : ℂ)^(canonicalQJacobiExponent m)
  have hc : (∑' m, f m).re < 0 := exterior_jacobi_sign hl hz hzq
  have hs : Summable f := by
    by_contra hn
    rw [tsum_eq_zero_of_not_summable hn] at hc
    exact (lt_irrefl _ hc)
  have hre (m : ℤ) : (f m).re = term lam z m := by
    have hh : f m = ((term lam z m : ℝ):ℂ) := by
      unfold f term amplitude
      push_cast
      rw [show -(z:ℂ) = (-1:ℂ)*z by ring,mul_zpow]
      ring
    rw [hh,Complex.ofReal_re]
  have h := Complex.hasSum_re hs.hasSum
  simp_rw [hre] at h
  exact ⟨h.summable,h.tsum_eq ▸ hc⟩

private theorem full_weight {lam z : ℝ} (hl : 0 < lam) (hz : 1 < z)
    (hzq : z*canonicalHeatQ lam < 1) :
    let g (m : ℤ) := coeff lam m * z^m
    Summable g ∧ (∑' m : ℤ, g m) < 0 := by
  intro g
  obtain ⟨hs,hneg⟩ := source_sum hl hz hzq
  let f := term lam z
  have ht : Summable (fun m : ℤ => f (m+1)) :=
    hs.comp_injective (i:=fun m : ℤ => m+1) (fun _ _ h => add_right_cancel h)
  have hsame : (∑' m : ℤ, f (m+1)) = ∑' m, f m := (Equiv.addRight (1:ℤ)).tsum_eq f
  have hz0 : z ≠ 0 := (zero_lt_one.trans hz).ne'
  have hg (m : ℤ) : g m = f m-z⁻¹*f (m+1) := by
    dsimp only [g,f,coeff,term]
    rw [zpow_add_one₀ hz0]
    field_simp
  have h := hs.hasSum.sub (ht.hasSum.mul_left z⁻¹)
  change HasSum (fun m : ℤ => f m - z⁻¹*f (m+1)) _ at h
  simp_rw [← hg] at h
  rw [hsame] at h
  refine ⟨h.summable,?_⟩
  rw [h.tsum_eq]
  have hinv := (inv_lt_one₀ (zero_lt_one.trans hz)).mpr hz
  change _ - z⁻¹*_ < 0
  nlinarith [mul_neg_of_pos_of_neg (sub_pos.mpr hinv) hneg]

/-- At every 0<t<lambda/2 the derivative of the Euler gap has strictly
positive sign, with the original Jacobi coefficients at all even orders. -/
theorem cosh_gap_sign {lam t : ℝ} (hl : 0 < lam) (ht : 0 < t) (hwall : 2*t < lam) :
    let c (j : ℕ) := coeff lam ((j:ℤ)+1)
    Summable (fun j : ℕ => c j * Real.cosh (2*((j:ℝ)+1)*t)) ∧
    1 + ∑' j : ℕ, c j * Real.cosh (2*((j:ℝ)+1)*t) < 0 := by
  intro c
  let z := Real.exp (2*t)
  have hz : 1 < z := Real.one_lt_exp_iff.mpr (by linarith)
  have hzq : z*canonicalHeatQ lam < 1 := by
    rw [canonicalHeatQ,show z = _ from rfl,← Real.exp_add,Real.exp_lt_one_iff]
    linarith
  let g (m : ℤ) := coeff lam m * z^m
  obtain ⟨hs,hneg⟩ := full_weight hl hz hzq
  change Summable g at hs
  change ∑' m, g m < 0 at hneg
  have hpos : Summable (fun n : ℕ => g (n:ℤ)) := hs.comp_injective Nat.cast_injective
  have hminus : Summable (fun n : ℕ => g (-((n:ℤ)+1))) := hs.comp_injective
    (i:=fun n : ℕ => -((n:ℤ)+1)) (by intro i j h; dsimp at h; omega)
  have hshift := hpos.comp_injective (i:=fun j : ℕ => j+1) Nat.succ_injective
  let p (j : ℕ) := g (j+1) + g (-(j+1))
  have hp : Summable p := by
    simpa [p,Function.comp_def] using hshift.add hminus
  have hpv (j : ℕ) : p j = 2*(c j * Real.cosh (2*((j:ℝ)+1)*t)) := by
    dsimp only [p,c,g,z]
    rw [coeff_even,zpow_neg,show (j:ℤ)+1 = ((j+1:ℕ):ℤ) by exact_mod_cast rfl,
      zpow_natCast,← Real.exp_nat_mul,← Real.exp_neg,Real.cosh_eq]
    push_cast
    rw [show ((j:ℝ)+1)*(2*t) = 2*(j+1)*t by ring]
    ring
  have hc : Summable (fun j : ℕ => c j * Real.cosh (2*((j:ℝ)+1)*t)) := by
    apply (hp.div_const (2:ℝ)).congr
    intro j
    rw [hpv]
    ring
  refine ⟨hc,?_⟩
  have hsplit := tsum_nat_add_neg_add_one hs
  rw [hpos.tsum_add hminus, hpos.tsum_eq_zero_add] at hsplit
  have hpair : (∑' j, p j) = (∑' j : ℕ, g ((j:ℤ)+1)) + (∑' j : ℕ, g (-((j:ℤ)+1))) := by
    apply Summable.tsum_add _ hminus
    simpa [Function.comp_def] using hshift
  have hzero : g 0 = 2 := by simp [g,coeff_zero]
  have hscale : (∑' j, p j) = 2*(∑' j : ℕ, c j * Real.cosh (2*((j:ℝ)+1)*t)) := by
    simp_rw [hpv,tsum_mul_left]
  push_cast at hsplit
  rw [hzero] at hsplit
  linarith

open MeasureTheory Set
/-- Integrated strict sign between the true edge and the first product
zero. Absolute convergence at the outer evaluation point dominates the
whole interval before termwise integration. -/
theorem integrated_gap_negative {lam t : ℝ} (hl : 0 < lam) (ht : 0 < t) (hwall : 2*t < lam) :
    let c (j : ℕ) := coeff lam ((j:ℤ)+1)
    t + ∑' j : ℕ, c j * Real.sinh (2*((j:ℝ)+1)*t) / (2*((j:ℝ)+1)) < 0 := by
  intro c
  let k (j : ℕ) : ℝ := 2*((j:ℝ)+1)
  let F (j : ℕ) (u : ℝ) := c j * Real.cosh (k j*u)
  let b (j : ℕ) := |F j t|
  have hs : Summable b := (cosh_gap_sign hl ht hwall).1.abs
  have hc (j : ℕ) : Continuous (F j) := by unfold F; fun_prop
  have hb (j : ℕ) (u : ℝ) (hu : u ∈ Icc 0 t) : ‖F j u‖ ≤ b j := by
    have hk : 0 ≤ k j := by dsimp [k]; positivity
    simp only [F,b,Real.norm_eq_abs,abs_mul,abs_of_pos (Real.cosh_pos _)]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    apply Real.cosh_le_cosh.mpr
    rw [abs_of_nonneg (mul_nonneg hk hu.1),abs_of_nonneg (mul_nonneg hk ht.le)]
    exact mul_le_mul_of_nonneg_left hu.2 hk
  let S (u : ℝ) := ∑' j, F j u
  have hS : ContinuousOn S (Icc 0 t) := continuousOn_tsum (fun j => (hc j).continuousOn) hs hb
  have hi : IntervalIntegrable S volume 0 t := by
    apply ContinuousOn.intervalIntegrable
    rwa [uIcc_of_le ht.le]
  have hsum : HasSum (fun j => ∫ u in (0:ℝ)..t, F j u) (∫ u in (0:ℝ)..t, S u) := by
    apply intervalIntegral.hasSum_integral_of_dominated_convergence (fun j _ => b j)
      (fun j => (hc j).aestronglyMeasurable)
    · intro j
      apply Eventually.of_forall
      intro u hu
      exact hb j u ⟨(uIoc_of_le ht.le ▸ hu).1.le,(uIoc_of_le ht.le ▸ hu).2⟩
    · exact .of_forall fun _ _ => hs
    · exact intervalIntegrable_const
    · apply Eventually.of_forall
      intro u hu
      have huu : u ∈ Ioc 0 t := (uIoc_of_le ht.le) ▸ hu
      exact (Summable.of_norm_bounded hs (fun j => hb j u ⟨huu.1.le,huu.2⟩)).hasSum
  have hF (j : ℕ) : (∫ u in (0:ℝ)..t, F j u) = c j * Real.sinh (k j*t)/(k j) := by
    have hk : k j ≠ 0 := by dsimp [k]; positivity
    have hd (u : ℝ) : HasDerivAt (fun v => c j * Real.sinh (k j*v)/k j) (F j u) u := by
      convert ((((Real.hasDerivAt_sinh _).comp u ((hasDerivAt_id u).const_mul (k j))).const_mul (c j)).div_const (k j)) using 1
      unfold F
      simp only [mul_one,id_eq]
      field_simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) ((hc j).intervalIntegrable _ _)]
    simp
  simp_rw [hF] at hsum
  have hneg : 0 < ∫ u in (0:ℝ)..t, -(1+S u) := by
    apply intervalIntegral.intervalIntegral_pos_of_pos_on (((intervalIntegrable_const (c:=(1:ℝ))).add hi).neg) _ ht
    intro u hu
    exact neg_pos.mpr (cosh_gap_sign hl hu.1 (by linarith [hu.2])).2
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_add intervalIntegrable_const hi,
    intervalIntegral.integral_const,← hsum.tsum_eq] at hneg
  simpa only [sub_zero,smul_eq_mul,mul_one,neg_pos] using hneg

#print axioms integrated_gap_negative
#print axioms exterior_jacobi_sign
#print axioms cosh_gap_sign

end SixBirdsBH.Replica.Gravitational.BohrGapSeries
