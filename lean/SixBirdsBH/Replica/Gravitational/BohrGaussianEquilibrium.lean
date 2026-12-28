import SixBirdsBH.Replica.Gravitational.BohrLogKernel
import SixBirdsBH.Replica.Gravitational.BohrBeyReflection
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Arcosh

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.BohrGaussianEquilibrium
open Asymptotics Filter MeasureTheory Set BohrLogKernel BohrBeyEquilibrium
open BohrThermalEmissionContinuumReturn
open scoped Asymptotics ENNReal Topology

/-- The probability density in the radius-one Gaussian equilibrium chart. -/
def semicircle (t : ℝ) : ℝ := (2/Real.pi)*Real.sqrt (1-t^2)

private theorem semicircle_continuous : Continuous semicircle := by unfold semicircle; fun_prop

private theorem semicircle_change (F : ℝ → ℝ) (hF : Continuous F) :
    (∫ t in Icc (-1:ℝ) 1, F t*semicircle t) =
      (∫ v in 0..Real.pi, F (Real.cos v)*(2/Real.pi)*Real.sin v^2) := by
  have h := intervalIntegral.integral_comp_mul_deriv (a:=0) (b:=Real.pi)
    (fun x _ => Real.hasDerivAt_cos x) Real.continuous_sin.neg.continuousOn (hF.mul semicircle_continuous)
  rw [Real.cos_zero,Real.cos_pi,intervalIntegral.integral_symm (a:= -1) (b:=1)] at h
  have h' : (∫ v in 0..Real.pi, (F (Real.cos v)*semicircle (Real.cos v))*(-Real.sin v)) =
      ∫ v in 0..Real.pi, -(F (Real.cos v)*(2/Real.pi)*Real.sin v^2) := by
    apply intervalIntegral.integral_congr
    intro v hv
    rw [uIcc_of_le Real.pi_pos.le] at hv
    change F (Real.cos v)*semicircle (Real.cos v)*(-Real.sin v) = _
    rw [semicircle,← Real.sin_sq,Real.sqrt_sq_eq_abs,abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hv.1 hv.2)]
    ring
  simp only [Function.comp_apply,Pi.mul_apply] at h
  rw [h',intervalIntegral.integral_neg,neg_inj] at h
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1)]
  exact h.symm

private theorem integral_cos_freq (u : ℝ) (hu : u ≠ 0) :
    (∫ θ in 0..Real.pi, Real.cos (u*θ)) = Real.sin (u*Real.pi)/u := by
  have hd (θ : ℝ) : HasDerivAt (fun x => Real.sin (u*x)/u) (Real.cos (u*θ)) θ := by
    convert (((Real.hasDerivAt_sin (u*θ)).comp θ ((hasDerivAt_id θ).const_mul u)).div_const u) using 1
    field_simp
  simpa only [mul_zero,Real.sin_zero,zero_div,sub_zero] using
    intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=Real.pi) (fun x _ => hd x)
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)

private theorem integral_cos_nat (n : ℕ) :
    (∫ θ in 0..Real.pi, Real.cos ((n:ℝ)*θ)) = if n = 0 then Real.pi else 0 := by
  by_cases hn : n = 0
  · simp [hn]
  · rw [integral_cos_freq _ (by exact_mod_cast hn),Real.sin_nat_mul_pi,zero_div,if_neg hn]

private theorem integral_cos_shift (n : ℕ) :
    (∫ θ in 0..Real.pi, Real.cos (((n:ℝ)-2)*θ)) = if n = 2 then Real.pi else 0 := by
  by_cases hn : n = 2
  · simp [hn]
  · rw [integral_cos_freq _ (sub_ne_zero.mpr (by exact_mod_cast hn)),if_neg hn]
    have he : Real.sin (((n:ℝ)-2)*Real.pi) = 0 := by
      rw [sub_mul,Real.sin_sub,Real.sin_nat_mul_pi,show (2:ℝ)*Real.pi = (↑(2:ℕ):ℝ)*Real.pi by norm_num,
        Real.sin_nat_mul_pi,zero_mul,mul_zero,sub_zero]
    rw [he,zero_div]

/-- Gaussian semicircle moments in the same Fourier coordinates used to
check the original q-equilibrium. -/
theorem semicircle_moment (n : ℕ) :
    moment semicircle n = if n = 0 then 1 else if n = 2 then -(1/2:ℝ) else 0 := by
  unfold moment
  have hF : Continuous (fun t => Real.cos ((n:ℝ)*Real.arccos t)) :=
    Real.continuous_cos.comp (continuous_const.mul Real.continuous_arccos)
  rw [semicircle_change _ hF]
  have he : (∫ v in 0..Real.pi,
       Real.cos ((n:ℝ)*Real.arccos (Real.cos v))*(2/Real.pi)*Real.sin v^2) =
      (∫ v in 0..Real.pi, (1/Real.pi)*(Real.cos ((n:ℝ)*v) -
        (Real.cos (((n:ℝ)+2)*v)+Real.cos (((n:ℝ)-2)*v))/2)) := by
    apply intervalIntegral.integral_congr
    intro v hv
    rw [uIcc_of_le Real.pi_pos.le] at hv
    dsimp only
    rw [Real.arccos_cos hv.1 hv.2,add_mul,sub_mul,Real.cos_add,Real.cos_sub,Real.cos_two_mul',
      show Real.cos v^2 = 1-Real.sin v^2 by linarith [Real.sin_sq_add_cos_sq v]]
    ring
  rw [he,intervalIntegral.integral_const_mul]
  have hi (r : ℝ) : IntervalIntegrable (fun v => Real.cos (r*v)) volume 0 Real.pi :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  have hsub := intervalIntegral.integral_sub (hi (n:ℝ)) (((hi ((n:ℝ)+2)).add (hi ((n:ℝ)-2))).div_const 2)
  rw [hsub,intervalIntegral.integral_div,intervalIntegral.integral_add (hi _) (hi _),integral_cos_nat,
    integral_cos_shift,← Nat.cast_ofNat (R:=ℝ) (n:=2),← Nat.cast_add,integral_cos_nat]
  simp only [show n+2 ≠ 0 by omega,if_false,zero_add]
  split_ifs with h0 h2 <;> try omega
  all_goals field_simp [Real.pi_ne_zero]; ring

/-- The equilibrium condition on the complete support, with the same
logarithmic-energy convention as the selected q-potential. -/
theorem semicircle_log_inside {x : ℝ} (hx : x ∈ Icc (-1:ℝ) 1) :
    (∫ t in Icc (-1:ℝ) 1, Real.log (2*|x-t|)*semicircle t) = x^2-1/2 := by
  have hz (n : ℕ) (hn : n ≠ 2) : moment semicircle n/(n:ℝ) = 0 := by
    rw [semicircle_moment]
    by_cases h : n = 0 <;> simp [h,hn]
  have he : (fun n : ℕ => |moment semicircle n/(n:ℝ)|) =
      fun n => if n = 2 then 1/4 else 0 := by
    funext n
    by_cases hn : n = 2
    · subst n; norm_num [semicircle_moment]
    · simp [hn,hz n hn]
  have hsum : Summable (fun n : ℕ => |moment semicircle n/(n:ℝ)|) := by
    rw [he]
    refine Summable.of_nonneg_of_le (fun n => by split_ifs <;> norm_num)
      (fun n => ?_) (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))
    by_cases hn : n = 2
    · subst n; norm_num
    · rw [if_neg hn]; positivity
  have H := logarithmic_moment_identity semicircle semicircle_continuous hsum (Real.arccos x)
  rw [Real.cos_arccos hx.1 hx.2,tsum_eq_single 2 (fun n hn => by rw [hz n hn,mul_zero])] at H
  rw [semicircle_moment] at H
  norm_num at H
  rw [Real.cos_two_mul,Real.cos_arccos hx.1 hx.2] at H
  linarith

/-- The selected reference density is normalized on the radius-one band. -/
theorem semicircle_mass : (∫ x in Icc (-1:ℝ) 1, semicircle x) = 1 := by
  simpa [moment] using semicircle_moment 0

private theorem semicircle_log_cosh {u : ℝ} (hu : 0 < u) :
    (∫ t in Icc (-1:ℝ) 1, Real.log (2*|Real.cosh u-t|)*semicircle t) =
      u + Real.exp (-u)^2/2 := by
  let r := Real.exp (-u)
  have hr : r < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu)
  have H := (regularized_moments semicircle semicircle_continuous (Real.exp_pos (-u)).le hr 0).tsum_eq
  rw [tsum_eq_single 2 (fun n hn => by
    rw [semicircle_moment,if_neg hn]
    by_cases hz : n = 0 <;> simp [hz]),semicircle_moment] at H
  norm_num at H
  have hK : (∫ t in Icc (-1:ℝ) 1, pairLog r 0 (Real.arccos t)*semicircle t) =
      ∫ t in Icc (-1:ℝ) 1, (Real.log (2*|Real.cosh u-t|)*semicircle t - u*semicircle t) := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro t ht
    have hb : 0 < |Real.cosh u-t| := abs_pos.mpr (ne_of_gt (sub_pos.mpr
      (ht.2.trans_lt (Real.one_lt_cosh.mpr hu.ne'))))
    change pairLog (Real.exp (-u)) 0 (Real.arccos t)*semicircle t =
      Real.log (2*|Real.cosh u-t|)*semicircle t - u*semicircle t
    rw [exterior_kernel hu (Real.arccos t),Real.cos_arccos ht.1 ht.2,
      Real.log_mul two_ne_zero (Real.exp_pos (-u)).ne',Real.log_exp,Real.log_mul two_ne_zero hb.ne']
    ring
  change -(Real.exp (-u)^2/2*(1/2)) = (-(∫ t in Icc (-1:ℝ) 1, pairLog r 0 (Real.arccos t)*semicircle t))/2 at H
  rw [hK] at H
  have hcont : ContinuousOn (fun t => Real.log (2*|Real.cosh u-t|)*semicircle t) (Icc (-1:ℝ) 1) := by
    apply ContinuousOn.mul _ semicircle_continuous.continuousOn
    apply ContinuousOn.log (by fun_prop)
    intro t ht
    exact mul_ne_zero two_ne_zero (abs_ne_zero.mpr (ne_of_gt (sub_pos.mpr
      (ht.2.trans_lt (Real.one_lt_cosh.mpr hu.ne')))))
  have hcu : Continuous (fun t => u*semicircle t) := continuous_const.mul semicircle_continuous
  have hic := hcu.continuousOn.integrableOn_compact (μ:=volume) (isCompact_Icc (a:=(-1:ℝ)) (b:=1))
  rw [integral_sub (hcont.integrableOn_compact isCompact_Icc) hic,
    integral_const_mul,semicircle_mass,mul_one] at H
  linarith

/-- The strict exterior inequality, including both tails of the full-line
quadratic ensemble. -/
theorem semicircle_log_outside {x : ℝ} (hx : 1 < |x|) :
    (∫ t in Icc (-1:ℝ) 1, Real.log (2*|x-t|)*semicircle t) < x^2-1/2 := by
  have hpos : ∀ y : ℝ, 1 < y →
      (∫ t in Icc (-1:ℝ) 1, Real.log (2*|y-t|)*semicircle t) < y^2-1/2 := by
    intro y hy
    rw [← Real.cosh_arcosh hy.le,semicircle_log_cosh (Real.arcosh_pos hy)]
    let t := Real.arcosh y
    have ht : 0 < t := Real.arcosh_pos hy
    have h := Real.self_lt_sinh_iff.mpr (show 0 < 2*t by positivity)
    have he : Real.exp t*Real.exp (-t) = 1 := by rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]
    change t + Real.exp (-t)^2/2 < (Real.cosh t)^2-1/2
    rw [Real.sinh_eq,show -(2*t) = -t+-t by ring,show 2*t = t+t by ring,Real.exp_add,Real.exp_add] at h
    rw [Real.cosh_eq]
    nlinarith
  rcases le_or_gt 0 x with hp|hn
  · rw [abs_of_nonneg hp] at hx
    exact hpos x hx
  · rw [abs_of_neg hn] at hx
    have h := hpos (-x) hx
    have he : (∫ t in Icc (-1:ℝ) 1, Real.log (2*|-x-t|)*semicircle t) =
        ∫ t in Icc (-1:ℝ) 1, Real.log (2*|x-t|)*semicircle t := by
      let F (t : ℝ) := Real.log (2*|-x-t|)*semicircle t
      change (∫ t in Icc (-1:ℝ) 1, F t) = _
      simp only [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1)]
      calc _ = ∫ t in (-1:ℝ)..1, F (-t) := by
             symm
             simpa only [neg_neg] using (intervalIntegral.integral_comp_neg (f:=F) (a:=(-1:ℝ)) (b:=1))
           _ = _ := by
             apply intervalIntegral.integral_congr
             intro t _
             change F (-t) = _
             simp only [F,semicircle,neg_sq,show -x- -t = -(x-t) by ring,abs_neg]
    simpa [he] using h

/-- The factor on the radius-one semicircle that gives BEY's coefficient
one at the left endpoint after reflection. -/
def leftScale : ℝ := 2 * Real.pi ^ (-(2/3:ℝ))

private theorem leftScale_pos : 0 < leftScale :=
  mul_pos two_pos (Real.rpow_pos_of_pos Real.pi_pos _)

/-- The exact Gaussian coefficient-one density after affine reflection. -/
theorem reflected_density (y : ℝ) :
    semicircle (1-y/leftScale)/leftScale = Real.sqrt y*Real.sqrt (1-y/(2*leftScale)) := by
  let s := leftScale
  have hs : 0 < s := leftScale_pos
  have hu : 2/s = Real.pi ^ (2/3:ℝ) := by
    change 2/(2*Real.pi ^ (-(2/3:ℝ))) = _
    rw [Real.rpow_neg Real.pi_pos.le]
    field_simp [Real.rpow_pos_of_pos Real.pi_pos (2/3:ℝ) |>.ne']
  have hsqrt : Real.sqrt (2/s) = Real.pi ^ (1/3:ℝ) := by
    rw [hu,Real.sqrt_eq_rpow,← Real.rpow_mul Real.pi_pos.le]
    norm_num
  have hC : (2/Real.pi)/s*Real.sqrt (2/s) = 1 := by
    rw [hsqrt,show (2/Real.pi)/s = (2/s)/Real.pi by ring,hu]
    rw [div_mul_eq_mul_div,← Real.rpow_add Real.pi_pos,show (2/3:ℝ)+1/3=1 by norm_num,Real.rpow_one]
    exact div_self Real.pi_ne_zero
  have he : 1-(1-y/s)^2 = (2/s)*(y*(1-y/(2*s))) := by
    field_simp [hs.ne']
    ring
  change (2/Real.pi)*Real.sqrt (1-(1-y/s)^2)/s = _
  rw [he,Real.sqrt_mul (by positivity : 0 ≤ (2:ℝ)/s)]
  by_cases hy : 0 ≤ y
  · rw [Real.sqrt_mul hy,show (2/Real.pi)*(Real.sqrt (2/s)*(Real.sqrt y*Real.sqrt (1-y/(2*s))))/s =
      ((2/Real.pi)/s*Real.sqrt (2/s))*(Real.sqrt y*Real.sqrt (1-y/(2*s))) by ring,hC,one_mul]
  · have hy' : y < 0 := lt_of_not_ge hy
    have H : 0 ≤ 1-y/(2*s) := by linarith [div_neg_of_neg_of_pos hy' (by positivity : 0 < 2*s)]
    rw [Real.sqrt_eq_zero_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hy'.le H),
      Real.sqrt_eq_zero_of_nonpos hy'.le]
    simp only [mul_zero,zero_div,zero_mul]

/-- The Gaussian reflected edge has the same normalized square-root
coefficient and linear relative remainder used by BEY (2.8). -/
theorem reflected_edge_shape :
    ∃ R : ℝ → ℝ, (fun t => R t-1) =O[𝓝 (0:ℝ)] (fun t => t) ∧
      ∀ t ∈ Icc 0 (2*leftScale), semicircle (1-t/leftScale)/leftScale = Real.sqrt t*R t := by
  let R (y : ℝ) := Real.sqrt (1-y/(2*leftScale))
  refine ⟨R,?_,fun t _ => reflected_density t⟩
  have H : DifferentiableAt ℝ R 0 := by
    unfold R
    exact ((differentiableAt_const _).sub (differentiableAt_id.div_const _)).sqrt (by simp)
  simpa [R] using H.isBigO_sub

/-- RRV (1.7) and the clipping convention agree on every positive dimension.
Here λ is an eigenvalue in the unscaled β-Hermite ensemble (1.1),
so its coordinate in the radius-one ensemble is eigenvalue/(2√D). -/
theorem rrv_edge_coordinate {D : ℕ} (hD : 0 < D) (eigenvalue : ℝ) :
    Real.pi^(2/3:ℝ)*(D:ℝ)^(2/3:ℝ)*(leftScale*(1-eigenvalue/(2*Real.sqrt (D:ℝ)))) =
      (D:ℝ)^(1/6:ℝ)*(2*Real.sqrt (D:ℝ)-eigenvalue) := by
  have hd : 0 < (D:ℝ) := by exact_mod_cast hD
  have hd' : 0 < Real.sqrt (D:ℝ) := Real.sqrt_pos.mpr hd
  have hp : Real.pi^(2/3:ℝ)*leftScale = 2 := by
    unfold leftScale
    rw [← mul_left_comm,← Real.rpow_add Real.pi_pos,add_neg_cancel,Real.rpow_zero,mul_one]
  have he : (D:ℝ)^(1/6:ℝ)*Real.sqrt (D:ℝ) = (D:ℝ)^(2/3:ℝ) := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_add hd,show (1/6:ℝ)+1/2 = 2/3 by norm_num]
  calc _ = (Real.pi^(2/3:ℝ)*leftScale)*((D:ℝ)^(2/3:ℝ)*(1-eigenvalue/(2*Real.sqrt (D:ℝ)))) := by ring
       _ = _ := by
         rw [hp,← he]
         field_simp [hd'.ne']

private theorem semicircle_nonneg (x : ℝ) : 0 ≤ semicircle x := by unfold semicircle; positivity

private theorem semicircle_zero {x : ℝ} (hx : 1 ≤ |x|) : semicircle x = 0 := by
  have hsq : 1 ≤ x^2 := by rw [← sq_abs x]; nlinarith [sq_nonneg (|x|-1)]
  rw [semicircle, Real.sqrt_eq_zero_of_nonpos (sub_nonpos.mpr hsq),mul_zero]

/-- The probability law of the semicircle density on the entire real line. -/
def semicircleLaw : ProbabilityMeasure ℝ := by
  have hm : (∫ x, semicircle x) = 1 := by
    rw [← semicircle_mass]
    symm
    exact setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => semicircle_zero (le_of_not_gt fun h => hx (abs_le.mp h.le)))
  have hi := integrable_of_integral_eq_one hm
  refine ⟨volume.withDensity (fun x => ENNReal.ofReal (semicircle x)),⟨?_⟩⟩
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall semicircle_nonneg),hm,ENNReal.ofReal_one]

private theorem semicircleLaw_band :
    ∀ᵐ x ∂(semicircleLaw : Measure ℝ), x ∈ Icc (-1:ℝ) 1 := by
  change ∀ᵐ x ∂volume.withDensity (fun y => ENNReal.ofReal (semicircle y)), _
  rw [ae_withDensity_iff semicircle_continuous.measurable.ennreal_ofReal]
  exact .of_forall fun x hn => abs_le.mp (le_of_not_gt fun hx => hn (by rw [semicircle_zero hx.le,ENNReal.ofReal_zero]))

private theorem semicircle_potential (x : ℝ) :
    (∫ y, Real.log |x-y| ∂(semicircleLaw : Measure ℝ)) =
      (∫ y in Icc (-1:ℝ) 1, Real.log (2*|x-y|)*semicircle y)-Real.log 2 := by
  change (∫ y, Real.log |x-y| ∂volume.withDensity (fun y => ENNReal.ofReal (semicircle y))) = _
  rw [integral_withDensity_eq_integral_toReal_smul semicircle_continuous.measurable.ennreal_ofReal
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (semicircle_nonneg _),smul_eq_mul,mul_comm (semicircle _)]
  have hband : (∫ y, Real.log |x-y| * semicircle y) =
      ∫ y in Icc (-1:ℝ) 1, Real.log |x-y| * semicircle y := by
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    rw [semicircle_zero (le_of_not_gt fun h => hy (abs_le.mp h.le)),mul_zero]
  rw [hband]
  have hi : IntegrableOn (fun y => Real.log |x-y| * semicircle y) (Icc (-1:ℝ) 1) := by
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num : (-1:ℝ) ≤ 1)).mp
    apply IntervalIntegrable.mul_continuousOn _ semicircle_continuous.continuousOn
    simpa [Real.log_abs] using
      (intervalIntegral.intervalIntegrable_log' (a:=x+1) (b:=x-1)).comp_sub_left x
  have hc := (semicircle_continuous.continuousOn.integrableOn_compact (μ:=volume)
    (isCompact_Icc (a:=(-1:ℝ)) (b:=1))).const_mul (Real.log 2)
  have hlog : (∫ y in Icc (-1:ℝ) 1, Real.log (2*|x-y|)*semicircle y) =
      Real.log 2 + ∫ y in Icc (-1:ℝ) 1, Real.log |x-y| * semicircle y := by
    calc _ = ∫ y in Icc (-1:ℝ) 1, (Real.log 2*semicircle y + Real.log |x-y| * semicircle y) := by
            apply integral_congr_ae
            filter_upwards [ae_restrict_of_ae (volume.ae_ne x)] with y hy
            rw [Real.log_mul two_ne_zero (abs_ne_zero.mpr (sub_ne_zero.mpr hy.symm)),add_mul]
         _ = _ := by
            rw [integral_add hc hi,integral_const_mul,semicircle_mass,mul_one]
  linarith

/-- The displayed semicircle is the unique full-line equilibrium of the
radius-one quadratic potential. The comparison includes infinite-energy laws. -/
theorem semicircle_unique_minimizer :
    extendedEnergy (fun x : ℝ => 2*x^2) 0 semicircleLaw ≠ ⊤ ∧
    ∀ ν : ProbabilityMeasure ℝ, ν ≠ semicircleLaw →
      extendedEnergy (fun x : ℝ => 2*x^2) 0 semicircleLaw < extendedEnergy (fun x : ℝ => 2*x^2) 0 ν := by
  let V (x : ℝ) := 2*x^2
  have hV : Continuous V := by unfold V; fun_prop
  have hbound (x : ℝ) : 2*x^2-0 ≤ V x := by simp [V]
  have hVμ : Integrable V (semicircleLaw : Measure ℝ) := by
    obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s:=Icc (-1:ℝ) 1) hV.continuousOn
    exact Integrable.of_bound hV.aestronglyMeasurable M (semicircleLaw_band.mono fun x hx => hM x hx)
  have hm (ν : ProbabilityMeasure ℝ) (hVν : Integrable V (ν : Measure ℝ)) :
      Integrable (fun x : ℝ => |x|) (ν : Measure ℝ) := by
    apply (hVν.add (integrable_const 1)).mono' continuous_abs.aestronglyMeasurable
    apply Filter.Eventually.of_forall
    intro x
    rw [Real.norm_eq_abs,abs_abs]
    change |x| ≤ 2*x^2+1
    nlinarith [sq_abs x,sq_nonneg (|x|-1/2),sq_nonneg x]
  have hcross (ν : ProbabilityMeasure ℝ) (hVν : Integrable V (ν : Measure ℝ)) :
      LogEnergyOverlap.FiniteLogInteraction ν semicircleLaw :=
    finite_cross_of_density rfl semicircle_continuous semicircle_nonneg (fun _ hx => semicircle_zero hx.le)
      ν (hm ν hVν)
  have hμ := hcross semicircleLaw hVμ
  have H := finite_extended_energy_quadratic hV hbound semicircleLaw
  have hfin := H.1.mpr ⟨hVμ,hμ⟩
  refine ⟨hfin,?_⟩
  intro ν hne
  by_cases hv : extendedEnergy V 0 ν = ⊤
  · change extendedEnergy V 0 semicircleLaw < _
    rw [hv]
    exact hfin.lt_top
  · have Hν := finite_extended_energy_quadratic hV hbound ν
    obtain ⟨hVν,hν⟩ := Hν.1.mp hv
    have hb (x : ℝ) : 2*(∫ y, Real.log |x-y| ∂(semicircleLaw : Measure ℝ)) - V x ≤ -1-2*Real.log 2 := by
      rw [semicircle_potential]
      dsimp [V]
      rcases le_or_gt |x| 1 with hx|hx
      · rw [semicircle_log_inside (abs_le.mp hx)]
        linarith
      · linarith [semicircle_log_outside hx]
    have he : ∀ᵐ x ∂(semicircleLaw : Measure ℝ),
        2*(∫ y, Real.log |x-y| ∂(semicircleLaw : Measure ℝ)) - V x = -1-2*Real.log 2 := by
      filter_upwards [semicircleLaw_band] with x hx
      rw [semicircle_potential,semicircle_log_inside hx]
      dsimp [V]
      ring
    have hstrict := finite_energy_comparison_of_variation _ he hb hVμ hVν hμ hν (hcross ν hVν) hne
    obtain ⟨heμ,hge⟩ := H.2 hVμ hμ
    change extendedEnergy V 0 semicircleLaw < extendedEnergy V 0 ν
    rw [heμ,(Hν.2 hVν hν).1]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hge).mpr (by linarith)

/-- The β=2 ordered Gaussian law in the radius-one chart has the actual
finite normalization. -/
def semicircleOrderedLaw (D : ℕ) (hD : 0 < D) : ProbabilityMeasure (Fin D → ℝ) := by
  let V (x : ℝ) := 2*x^2
  have hV : Continuous V := by unfold V; fun_prop
  exact ⟨bohrGlobalRawLaw D V,bohr_global_raw_probability _ _
    (global_raw_partition_ne_zero hD hV) (global_raw_partition_ne_top hD (M:=0) (by intro x; simp [V]))⟩

/-- The potential of the coefficient-one Gaussian reference. -/
def gaussianReferencePotential (y : ℝ) : ℝ := 2*(1-y/leftScale)^2

/-- The original Gaussian Gibbs law transported by the same map that
sets the edge coefficient to one. -/
def gaussianReferenceLaw (D : ℕ) (hD : 0 < D) : ProbabilityMeasure (Fin D → ℝ) :=
  (semicircleOrderedLaw D hD).map
    (f := BohrBeyReflection.reflectedPoints 1 leftScale)
    (Measurable.aemeasurable (by unfold BohrBeyReflection.reflectedPoints; fun_prop))

theorem gaussian_reference_eq22 (D : ℕ) (hD : 0 < D) :
    (gaussianReferenceLaw D hD : Measure (Fin D → ℝ)) =
      BohrBeyRigidity.orderedGibbsLaw 2 gaussianReferencePotential D := by
  change Measure.map (BohrBeyReflection.reflectedPoints 1 leftScale)
    (bohrGlobalRawLaw D (fun x => 2*x^2)) = _
  rw [BohrBeyReflection.reflect_law 1 leftScale_pos (by fun_prop)]
  exact (BohrBeyOrdered.eq22_law hD _).symm

/-- The probability-density Jacobian and coefficient-one endpoint shape
for exactly the Gaussian potential used by the finite-law comparison. -/
def gaussianReferenceDensity (y : ℝ) : ℝ := semicircle (1-y/leftScale)/leftScale

def gaussianReferenceEquilibrium : ProbabilityMeasure ℝ := reflectProb 1 leftScale semicircleLaw

theorem gaussian_reference_regular :
    BohrBeyRigidity.RegularPotential gaussianReferencePotential gaussianReferenceDensity
      gaussianReferenceEquilibrium 0 (2*leftScale) := by
  let s := leftScale
  let W := gaussianReferencePotential
  let ρ := gaussianReferenceDensity
  have hs : 0 < s := leftScale_pos
  have hB : 0 < 2*s := by positivity
  have hW : ContDiff ℝ 4 W := by unfold W gaussianReferencePotential; fun_prop
  have hρ : Continuous ρ :=
    (semicircle_continuous.comp (continuous_const.sub (continuous_id.div_const s))).div_const s
  refine ⟨hB,hW,?_,?_,hρ,?_,?_,?_,?_,?_⟩
  · refine ⟨0,le_rfl,fun x => ?_⟩
    have he : W = fun x : ℝ => (fun t : ℝ => 2*t^2) (1-s⁻¹*x) := by
      funext t
      simp [W,gaussianReferencePotential,s,div_eq_mul_inv,mul_comm]
    have hf : ContDiff ℝ 2 (fun t : ℝ => (fun t : ℝ => 2*t^2) (1-t)) := by fun_prop
    change -2*0 ≤ iteratedDeriv 2 W x
    rw [he,iteratedDeriv_comp_const_mul hf,iteratedDeriv_comp_const_sub 2 (fun t : ℝ => 2*t^2) 1]
    simp only [even_two.neg_pow,one_pow,one_smul,mul_zero]
    have H : iteratedDeriv 2 (fun t : ℝ => 2*t^2) (1-s⁻¹*x) = 4 := by
      rw [iteratedDeriv_const_mul 2 (by fun_prop),iteratedDeriv_pow]
      norm_num
    rw [H]
    positivity
  · let L := s⁻¹^2
    have hL : 0 < L := by dsimp [L]; positivity
    refine ⟨1,one_pos,max 1 (5/L),fun x hx => ?_⟩
    have hx₁ : 1 < |x| := (le_max_left _ _).trans_lt hx
    have hx₂ : 5 < L*|x| := by
      rw [mul_comm]
      exact (div_lt_iff₀ hL).mp ((le_max_right _ _).trans_lt hx)
    have hbound : L*x^2-2 ≤ W x := by
      change s⁻¹^2*x^2-2 ≤ 2*(1-x/s)^2
      rw [div_eq_mul_inv,← mul_pow, mul_comm s⁻¹ x]
      nlinarith [sq_nonneg (x*s⁻¹-2)]
    have hlt : 3*|x| < L*|x|^2-2 := by
      have H := mul_lt_mul_of_pos_right hx₂ (by linarith : 0 < |x|)
      nlinarith
    rw [sq_abs] at hlt
    have H := Real.log_le_sub_one_of_pos (by positivity : 0 < 1+|x|)
    change (2+1)*Real.log (1+|x|) < W x
    linarith
  · exact reflect_density 1 hs semicircle_continuous.measurable
  · intro y hy
    have h₁ : 0 < y := hy.1
    have h₂ : 0 < 1-y/(2*s) := sub_pos.mpr ((div_lt_iff₀ hB).mpr (by simpa using hy.2))
    change 0 < semicircle (1-y/s)/s
    rw [reflected_density]
    exact mul_pos (Real.sqrt_pos.mpr h₁) (Real.sqrt_pos.mpr h₂)
  · intro y hy
    change semicircle (1-y/s)/s = 0
    rw [reflected_density]
    by_cases h : 0 ≤ y
    · have h' : 2*s < y := lt_of_not_ge (fun hb => hy ⟨h,hb⟩)
      rw [Real.sqrt_eq_zero_of_nonpos (sub_nonpos.mpr ((le_div_iff₀ hB).mpr (by simpa using h'.le))),mul_zero]
    · rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_ge h),zero_mul]
  · obtain ⟨R,hR,hRshape⟩ := reflected_edge_shape
    refine ⟨1,1,one_pos,one_pos,R,R,hR,hR,?_⟩
    intro t ht
    simp only [zero_add,sub_zero,one_mul] at ht ⊢
    refine ⟨hRshape t ht,?_⟩
    have he : 1-(2*s-t)/s = -(1-t/s) := by field_simp [hs.ne']; ring
    change semicircle (1-(2*s-t)/s)/s = _
    rw [he]
    simpa only [semicircle,neg_sq] using hRshape t ht
  · let V (t : ℝ) := 2*t^2
    let v (y : ℝ) := 1-y/s
    have hV : Continuous V := by unfold V; fun_prop
    obtain ⟨hfin,hmin⟩ := semicircle_unique_minimizer
    refine ⟨Real.log s,?_,?_,?_⟩
    · intro x y he
      have hxy : v x-v y = -(x-y)/s := by dsimp [v]; ring
      have hb : 0 ≤ V (v x)/2+V (v y)/2-Real.log |v x-v y|+1 := by
        have H := (Real.log_le_self (abs_nonneg (v x-v y))).trans (abs_sub (v x) (v y))
        dsimp [V]
        nlinarith [sq_abs (v x),sq_abs (v y),sq_nonneg (|v x|-1/2),sq_nonneg (|v y|-1/2)]
      rw [hxy,abs_div,abs_neg,abs_of_pos hs,Real.log_div (abs_ne_zero.mpr (sub_ne_zero.mpr he)) hs.ne'] at hb
      change 0 ≤ V (v x)/2+V (v y)/2-Real.log |x-y|+(Real.log s+1)
      linarith
    · change extendedEnergy (fun y => V (1-y/s)) (Real.log s) (reflectProb 1 s semicircleLaw) ≠ ⊤
      rw [← zero_add (Real.log s),extendedEnergy_reflect 1 hs hV]
      exact hfin
    · intro ν hν
      have hν' : unreflectProb 1 s ν ≠ semicircleLaw := by
        intro he
        apply hν
        change ν ≠ _ at hν
        change ν = reflectProb 1 s semicircleLaw
        rw [← he,reflect_unreflect_prob 1 hs.ne']
      have H := hmin _ hν'
      change extendedEnergy (fun y => V (1-y/s)) (Real.log s) (reflectProb 1 s semicircleLaw) <
        extendedEnergy (fun y => V (1-y/s)) (Real.log s) ν
      rw [← zero_add (Real.log s),extendedEnergy_reflect 1 hs hV,← reflect_unreflect_prob 1 hs.ne' ν,
        extendedEnergy_reflect 1 hs hV]
      exact H

#print axioms gaussian_reference_regular

private def referenceMass (x : ℝ) : ℝ := ∫ t in (0:ℝ)..x, gaussianReferenceDensity t

private theorem referenceDensity_nonneg (x : ℝ) : 0 ≤ gaussianReferenceDensity x := by
  change 0 ≤ semicircle (1-x/leftScale)/leftScale
  rw [reflected_density]
  positivity

private theorem referenceDensity_integrable : Integrable gaussianReferenceDensity volume :=
  gaussian_reference_regular.density_continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.intro' isCompact_Icc isClosed_Icc gaussian_reference_regular.outside)

private theorem referenceCDF {x : ℝ} (hx : 0 ≤ x) :
    (gaussianReferenceEquilibrium : Measure ℝ).real (Iic x) = referenceMass x := by
  let ρ := gaussianReferenceDensity
  have hi := referenceDensity_integrable
  rw [Measure.real,gaussian_reference_regular.density,withDensity_apply _ measurableSet_Iic,
    ← ofReal_integral_eq_lintegral_ofReal hi.integrableOn (.of_forall referenceDensity_nonneg),
    ENNReal.toReal_ofReal (integral_nonneg referenceDensity_nonneg),referenceMass,intervalIntegral.integral_of_le hx]
  have he : Iic x = Ioc 0 x ∪ Iic 0 := by
    ext y
    simp only [mem_Iic,mem_union,mem_Ioc]
    constructor
    · intro hy
      exact (le_or_gt y 0).elim Or.inr fun h => Or.inl ⟨h,hy⟩
    · rintro (⟨_,hy⟩|hy)
      · exact hy
      · exact hy.trans hx
  have hd : Disjoint (Ioc 0 x) (Iic (0:ℝ)) :=
    disjoint_left.mpr fun _ hy hy' => (not_le_of_gt hy.1) hy'
  rw [he,setIntegral_union hd measurableSet_Iic hi.integrableOn hi.integrableOn]
  suffices (∫ y in Iic (0:ℝ), ρ y) = 0 by rw [this,add_zero]
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro y hy
  change semicircle (1-y/leftScale)/leftScale = 0
  rw [reflected_density,Real.sqrt_eq_zero_of_nonpos (show y ≤ 0 from hy),zero_mul]

private theorem referenceMass_one : referenceMass (2*leftScale) = 1 := by
  rw [← referenceCDF gaussian_reference_regular.endpoints.le,Measure.real,
    gaussian_reference_regular.density]
  have he : (volume.withDensity (fun y => ENNReal.ofReal (gaussianReferenceDensity y)))
      (Iic (2*leftScale)) = (gaussianReferenceEquilibrium : Measure ℝ) univ := by
    rw [gaussian_reference_regular.density,withDensity_apply _ measurableSet_Iic,withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ, ← lintegral_indicator measurableSet_Iic]
    apply lintegral_congr
    intro y
    by_cases h : y ∈ Iic (2*leftScale)
    · exact indicator_of_mem h _
    · rw [indicator_of_notMem h,gaussian_reference_regular.outside y (fun hy => h hy.2),ENNReal.ofReal_zero]
  rw [he,measure_univ,ENNReal.toReal_one]

private theorem reference_quantile {p : ℝ} (hp : p ∈ Icc 0 1) :
    ∃ x ∈ Icc 0 (2*leftScale), referenceMass x = p := by
  have hc : Continuous referenceMass :=
    intervalIntegral.continuous_primitive (fun _ _ => referenceDensity_integrable.intervalIntegrable) 0
  have hB := gaussian_reference_regular.endpoints
  have hm : MonotoneOn referenceMass (Icc 0 (2*leftScale)) := by
    intro x hx y hy hxy
    change (∫ t in (0:ℝ)..x, gaussianReferenceDensity t) ≤ ∫ t in (0:ℝ)..y, gaussianReferenceDensity t
    apply sub_nonneg.mp
    rw [intervalIntegral.integral_interval_sub_left (referenceDensity_integrable.intervalIntegrable) (referenceDensity_integrable.intervalIntegrable)]
    exact intervalIntegral.integral_nonneg hxy fun _ _ => referenceDensity_nonneg _
  have him := hc.continuousOn.image_Icc_of_monotoneOn hB.le hm
  rw [show referenceMass 0 = 0 by simp [referenceMass],referenceMass_one] at him
  have hmem : p ∈ referenceMass '' Icc 0 (2*leftScale) := him.symm ▸ hp
  exact hmem

/-- The selected reference locations use the exact finite rank, at all
ranks including the upper endpoint. -/
def gaussianReferenceRank (D : ℕ) (i : Fin D) : ℝ :=
  Classical.choose (reference_quantile (p := (i.val+1:ℝ)/D)
    ⟨by positivity, (div_le_one (by exact_mod_cast Nat.zero_lt_of_lt i.isLt)).mpr (by exact_mod_cast i.isLt)⟩)

theorem gaussian_reference_rank (D : ℕ) (i : Fin D) :
    gaussianReferenceRank D i ∈ Icc 0 (2*leftScale) ∧
      (gaussianReferenceEquilibrium : Measure ℝ).real (Iic (gaussianReferenceRank D i)) = (i.val+1:ℝ)/D := by
  have H := Classical.choose_spec (reference_quantile (p := (i.val+1:ℝ)/D)
    ⟨by positivity,(div_le_one (by exact_mod_cast Nat.zero_lt_of_lt i.isLt)).mpr (by exact_mod_cast i.isLt)⟩)
  change gaussianReferenceRank D i ∈ _ ∧ referenceMass (gaussianReferenceRank D i) = _ at H
  exact ⟨H.1,(referenceCDF H.1.1).trans H.2⟩

theorem gaussian_reference_rank_interval (D : ℕ) (i : Fin D) :
    (∫ y in (0 : ℝ)..gaussianReferenceRank D i, gaussianReferenceDensity y) =
      (i.val+1 : ℝ)/D := by
  have h := gaussian_reference_rank D i
  exact (referenceCDF h.1.1).symm.trans h.2

#print axioms gaussian_reference_rank

/-- The selected Gaussian second location has the same edge shift as the
q-law, after matching their endpoint and square-root coefficients. -/
theorem gaussian_reference_second_shift (D : ℕ → ℕ) (hD : ∀ n, 2 ≤ D n)
    (hDlim : Tendsto D atTop atTop) :
    Tendsto (fun n => (D n:ℝ)^(2/3:ℝ)*gaussianReferenceRank (D n) (⟨1,by have := hD n; omega⟩ : Fin (D n)))
      atTop (𝓝 (3^(2/3:ℝ))) := by
  obtain ⟨R,hR,hρ⟩ := reflected_edge_shape
  have H := BohrEdgeMass.fixed_rank_center_of_shape (k:=2) gaussian_reference_regular.endpoints two_pos
    gaussian_reference_regular.density_continuous gaussian_reference_regular.interior hR hρ
    D hDlim (fun n => gaussianReferenceRank (D n) (⟨1,by have := hD n; omega⟩ : Fin (D n))) ?_
  · convert H using 2
    norm_num
  · apply Eventually.of_forall
    intro n
    have H := gaussian_reference_rank (D n) (⟨1,by have := hD n; omega⟩ : Fin (D n))
    refine ⟨H.1,?_⟩
    change referenceMass _ = _
    rw [← referenceCDF H.1.1,H.2]
    norm_num

#print axioms gaussian_reference_second_shift

#print axioms gaussian_reference_eq22

#print axioms semicircle_unique_minimizer

#print axioms rrv_edge_coordinate

#print axioms reflected_density
#print axioms reflected_edge_shape

#print axioms semicircle_mass
#print axioms semicircle_log_outside

#print axioms semicircle_log_inside

#print axioms semicircle_moment
end SixBirdsBH.Replica.Gravitational.BohrGaussianEquilibrium
