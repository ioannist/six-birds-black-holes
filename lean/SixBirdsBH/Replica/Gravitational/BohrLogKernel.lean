import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Abel regularization of the logarithmic kernel on the closed cosine band. -/
noncomputable section
namespace SixBirdsBH.Replica.Gravitational.BohrLogKernel
open Complex Real Filter MeasureTheory Set
open scoped Topology

def character (v : ℝ) : ℂ := Complex.exp ((v:ℂ)*I)
def radialLog (r θ : ℝ) := Real.log ‖1-(r:ℂ)*character θ‖

private theorem character_unimodular (v : ℝ) : ‖character v‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

private theorem single_series {r : ℝ} (hr : 0 ≤ r) (h1 : r < 1) (v : ℝ) :
    HasSum (fun n : ℕ => r^n/(n:ℝ) * Real.cos (n*v)) (-radialLog r v) := by
  let z := (r:ℂ)*character v
  have hz : ‖z‖ < 1 := by simp [z,character_unimodular,abs_of_nonneg hr,h1]
  have h := Complex.hasSum_re (Complex.hasSum_taylorSeries_neg_log hz)
  have he (n : ℕ) : (character v)^n = character (n*v) := by
    unfold character
    rw [← Complex.exp_nat_mul]
    push_cast
    ring_nf
  convert h using 1
  · funext n
    change _ = (((r:ℂ)*character v)^n / (n:ℂ)).re
    have e (t : ℝ) : (character t).re = Real.cos t := Complex.exp_ofReal_mul_I_re t
    rw [mul_pow,he,← Complex.ofReal_pow,← Complex.ofReal_natCast,Complex.div_ofReal_re,
      Complex.re_ofReal_mul,e]
    ring
  · simp [radialLog,Complex.log_re,z]

def pairLog (r θ v : ℝ) := radialLog r (θ+v) + radialLog r (θ-v)

/-- The logarithmic kernel against an arbitrary angle on the original band,
regularized on the unit disk. -/
theorem pair_series {r : ℝ} (hr : 0 ≤ r) (h1 : r < 1) (θ v : ℝ) :
    HasSum (fun n : ℕ => (r^n/(n:ℝ)*Real.cos (n*θ))*Real.cos (n*v))
      (-(pairLog r θ v)/2) := by
  have h := ((single_series hr h1 (θ+v)).add (single_series hr h1 (θ-v))).mul_left (1/2:ℝ)
  convert h using 1
  · funext n
    simp only [mul_add,mul_sub,Real.cos_add,Real.cos_sub]
    ring
  · unfold pairLog
    ring

private theorem log_norm_sq (r v : ℝ) :
    ‖1-(r:ℂ)*character v‖^2 = (1-r)^2 + 2*r*(1-Real.cos v) := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp only [Complex.sub_re,Complex.one_re,Complex.sub_im,Complex.one_im,zero_sub,
    Complex.re_ofReal_mul,Complex.im_ofReal_mul,character,
    Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im]
  nlinarith [Real.sin_sq_add_cos_sq v, congrArg (fun x : ℝ => r^2*x) (Real.sin_sq_add_cos_sq v)]

private theorem norm_pair_at_one (θ v : ℝ) :
    ‖1-(1:ℂ)*character (θ+v)‖ * ‖1-(1:ℂ)*character (θ-v)‖ =
      2 * |Real.cos θ-Real.cos v| := by
  have h : (‖1-(1:ℂ)*character (θ+v)‖ * ‖1-(1:ℂ)*character (θ-v)‖)^2 =
      (2 * |Real.cos θ-Real.cos v|)^2 := by
    have e (x : ℝ) : ‖1-(1:ℂ)*character x‖^2 = 2*(1-Real.cos x) := by simpa using log_norm_sq 1 x
    rw [mul_pow,mul_pow,e,e,sq_abs,Real.cos_sub,Real.cos_add]
    nlinarith [Real.sin_sq_add_cos_sq θ,Real.sin_sq_add_cos_sq v,
      congrArg (fun x : ℝ => Real.sin θ^2*x) (Real.sin_sq_add_cos_sq v),
      congrArg (fun x : ℝ => Real.cos v^2*x) (Real.sin_sq_add_cos_sq θ)]
  exact (sq_eq_sq₀ (by positivity) (by positivity)).mp h

private def factor (r v : ℝ) := ‖1-(r:ℂ)*character v‖

private theorem factor_le_two {r : ℝ} (hr : 0 ≤ r) (h1 : r ≤ 1) (v : ℝ) :
    factor r v ≤ 2 := by
  calc factor r v ≤ ‖(1:ℂ)‖ + ‖(r:ℂ)*character v‖ := norm_sub_le _ _
       _ ≤ 2 := by simp [character_unimodular,abs_of_nonneg hr]; linarith

private theorem lower_square {r : ℝ} (v : ℝ) : r * (factor 1 v)^2 ≤ (factor r v)^2 := by
  simp only [factor, log_norm_sq]
  nlinarith [sq_nonneg (1-r)]

private theorem pair_bounds {r : ℝ} (hr : 1/2 ≤ r) (h1 : r ≤ 1) (θ v : ℝ) :
    |Real.cos θ-Real.cos v| ≤ factor r (θ+v) * factor r (θ-v) ∧
    factor r (θ+v) * factor r (θ-v) ≤ 4 := by
  have h0 : 0 ≤ r := by linarith
  have he : factor 1 (θ+v) * factor 1 (θ-v) = 2*|Real.cos θ-Real.cos v| :=
    norm_pair_at_one θ v
  have hs : (r*(factor 1 (θ+v)*factor 1 (θ-v)))^2 ≤
      (factor r (θ+v)*factor r (θ-v))^2 := by
    calc _ = (r*factor 1 (θ+v)^2)*(r*factor 1 (θ-v)^2) := by ring
         _ ≤ _ := by
           rw [mul_pow]
           exact mul_le_mul (lower_square _) (lower_square _) (by positivity) (sq_nonneg _)
  have hlo : r*(factor 1 (θ+v)*factor 1 (θ-v)) ≤ factor r (θ+v)*factor r (θ-v) :=
    (sq_le_sq₀ (by dsimp [factor]; positivity) (by dsimp [factor]; positivity)).mp hs
  rw [he] at hlo
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr hr) (abs_nonneg (Real.cos θ-Real.cos v))]
  · have := mul_le_mul (factor_le_two h0 h1 (θ+v)) (factor_le_two h0 h1 (θ-v))
        (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 2)
    linarith

/-- Uniform integrable logarithmic price off the diagonal in the cosine coordinate. -/
theorem pair_price {r : ℝ} (hr : 1/2 ≤ r) (h1 : r ≤ 1) {θ v : ℝ}
    (hne : Real.cos θ ≠ Real.cos v) :
    |pairLog r θ v| ≤ Real.log 4 + abs (Real.log |Real.cos θ-Real.cos v|) := by
  have hp := pair_bounds hr h1 θ v
  have hd := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hpos := hd.trans_le hp.1
  have hprod : pairLog r θ v = Real.log (factor r (θ+v)*factor r (θ-v)) := by
    apply (Real.log_mul _ _).symm
    · exact (mul_ne_zero_iff.mp hpos.ne').1
    · exact (mul_ne_zero_iff.mp hpos.ne').2
  rw [hprod,abs_le]
  have hhi := Real.log_le_log hpos hp.2
  have hlo := Real.log_le_log hd hp.1
  have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  constructor
  · linarith [neg_abs_le (Real.log |Real.cos θ-Real.cos v|)]
  · linarith [abs_nonneg (Real.log |Real.cos θ-Real.cos v|)]

theorem pair_limit {θ v : ℝ} (hne : Real.cos θ ≠ Real.cos v) :
    Tendsto (fun r : ℝ => pairLog r θ v) (𝓝 1) (𝓝 (Real.log (2*|Real.cos θ-Real.cos v|))) := by
  have he := norm_pair_at_one θ v
  have hz : (2:ℝ)*|Real.cos θ-Real.cos v| ≠ 0 :=
    mul_ne_zero (by norm_num) (abs_ne_zero.mpr (sub_ne_zero.mpr hne))
  have hs := mul_ne_zero_iff.mp (he.trans_ne hz)
  have hc (t : ℝ) : Continuous (fun r : ℝ => ‖1-(r:ℂ)*character t‖) := by fun_prop
  have h (t : ℝ) (ht : ‖1-(1:ℂ)*character t‖ ≠ 0) : ContinuousAt (fun r : ℝ => radialLog r t) 1 :=
    (hc t).continuousAt.log ht
  have hh := ((h _ hs.1).add (h _ hs.2)).tendsto
  convert hh using 1
  change 𝓝 _ = 𝓝 (Real.log _ + Real.log _)
  simp only [Complex.ofReal_one]
  rw [← Real.log_mul hs.1 hs.2,he]

/-- Removal of the radial regularization, including evaluation at the two
edges. The integration variable is the cosine coordinate and the density
is allowed to be any continuous weight on the physical compact band. -/
theorem integrated_pair_limit (θ : ℝ) (w : ℝ → ℝ) (hw : Continuous w)
    (r : ℕ → ℝ) (hr : ∀ k, r k ∈ Icc (1/2) 1) (hlim : Tendsto r atTop (𝓝 1)) :
    Tendsto (fun k => ∫ t in Icc (-1:ℝ) 1, pairLog (r k) θ (Real.arccos t) * w t)
      atTop (𝓝 (∫ t in Icc (-1:ℝ) 1, Real.log (2*|Real.cos θ-t|) * w t)) := by
  let c := Real.cos θ
  let I := Icc (-1:ℝ) 1
  let bound (t : ℝ) := (Real.log 4 + |Real.log (c-t)|) * |w t|
  have hi : IntervalIntegrable (fun t => Real.log (c-t)) volume (-1) 1 := by
    have := (intervalIntegral.intervalIntegrable_log' (a:=c+1) (b:=c-1)).comp_sub_left c
    simpa using this
  have hib : IntegrableOn bound I := by
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num : (-1:ℝ) ≤ 1)).mp
    apply IntervalIntegrable.mul_continuousOn _ hw.abs.continuousOn
    exact (intervalIntegrable_const (c:=Real.log 4)).add hi.abs
  have ha : ∀ᵐ t : ℝ ∂volume.restrict I, t ∈ I ∧ t ≠ c :=
    (ae_restrict_mem measurableSet_Icc).and (ae_restrict_of_ae (volume.ae_ne c))
  apply tendsto_integral_of_dominated_convergence bound _ hib
  · intro k
    filter_upwards [ha] with t ht
    have hcos := Real.cos_arccos ht.1.1 ht.1.2
    have hp := pair_price (hr k).1 (hr k).2 (θ:=θ) (v:=Real.arccos t)
      (by rw [hcos]; exact ht.2.symm)
    rw [hcos,Real.log_abs] at hp
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_right hp (abs_nonneg _)
  · filter_upwards [ha] with t ht
    have hcos := Real.cos_arccos ht.1.1 ht.1.2
    have hp := pair_limit (θ:=θ) (v:=Real.arccos t) (by rw [hcos]; exact ht.2.symm)
    rw [hcos] at hp
    exact (hp.comp hlim).mul tendsto_const_nhds
  · intro k
    have hm (a : ℝ → ℝ) (ha : Continuous a) :
        Measurable (fun t => radialLog (r k) (a t)) := by
      unfold radialLog character
      apply Real.measurable_log.comp
      fun_prop
    exact (((hm _ (continuous_const.add Real.continuous_arccos)).add
      (hm _ (continuous_const.sub Real.continuous_arccos))).mul hw.measurable).aestronglyMeasurable

def moment (w : ℝ → ℝ) (n : ℕ) :=
  ∫ t in Icc (-1:ℝ) 1, Real.cos (n*Real.arccos t) * w t

theorem regularized_moments (w : ℝ → ℝ) (hw : Continuous w)
    {r : ℝ} (hr : 0 ≤ r) (h1 : r < 1) (θ : ℝ) :
    HasSum (fun n : ℕ => r^n/(n:ℝ)*Real.cos (n*θ)*moment w n)
      (-(∫ t in Icc (-1:ℝ) 1, pairLog r θ (Real.arccos t)*w t)/2) := by
  let I := Icc (-1:ℝ) 1
  let A (n : ℕ) (t : ℝ) := r^n/(n:ℝ)*Real.cos (n*θ)*Real.cos (n*Real.arccos t)*w t
  let b (n : ℕ) (t : ℝ) := r^n*|w t|
  have hg := summable_geometric_of_lt_one hr h1
  have ha (n : ℕ) : Continuous (A n) := by unfold A; fun_prop
  have hb (n : ℕ) (t : ℝ) : ‖A n t‖ ≤ b n t := by
    have hd : r^n/(n:ℝ) ≤ r^n := by
      cases n with
      | zero => simp
      | succ k =>
        apply div_le_self (by positivity)
        exact_mod_cast Nat.succ_pos k
    unfold A b
    rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ r^n/(n:ℝ))]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    calc _ ≤ (r^n/(n:ℝ)*1)*1 :=
           mul_le_mul (mul_le_mul_of_nonneg_left (abs_le.mpr ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩) (by positivity))
             (abs_le.mpr ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩) (abs_nonneg _) (by positivity)
         _ = _ := by simp
         _ ≤ _ := hd
  have hsum : HasSum (fun n => ∫ t in I, A n t)
      (∫ t in I, (-(pairLog r θ (Real.arccos t))/2)*w t) := by
    apply hasSum_integral_of_dominated_convergence b (fun n => (ha n).aestronglyMeasurable)
      (fun n => .of_forall (hb n)) (.of_forall (fun t => hg.mul_right |w t|))
    · have hwi := hw.abs.continuousOn.integrableOn_compact (μ:=volume) (isCompact_Icc (a:=(-1:ℝ)) (b:=1))
      simpa only [b,tsum_mul_right] using hwi.const_mul (∑' n : ℕ, r^n)
    · apply Eventually.of_forall
      intro t
      exact (pair_series hr h1 θ (Real.arccos t)).mul_right (w t)
  convert hsum using 1
  · funext n
    unfold A moment I
    rw [← integral_const_mul]
    congr 1
    funext t
    ring
  · calc _ = (-1/2:ℝ)*(∫ t in I, pairLog r θ (Real.arccos t)*w t) := by dsimp [I]; ring
         _ = _ := by
           rw [← integral_const_mul]
           congr 1
           funext t
           ring

/-- Fourier evaluation of the singular potential for an actual continuous
weight, assuming absolute summability only of its divided moments. -/
theorem logarithmic_moment_identity (w : ℝ → ℝ) (hw : Continuous w)
    (hs : Summable (fun n : ℕ => |moment w n/(n:ℝ)|)) (θ : ℝ) :
    (-(∫ t in Icc (-1:ℝ) 1, Real.log (2*|Real.cos θ-t|)*w t)/2) =
      ∑' n : ℕ, Real.cos (n*θ)*(moment w n/(n:ℝ)) := by
  let r (k : ℕ) : ℝ := 1 - (1/2)*(1/(k+1:ℝ))
  have hr (k : ℕ) : r k ∈ Ico (1/2) 1 := by
    have hu : 1/(k+1:ℝ) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α:=ℝ) k])
    have hl : 0 < 1/(k+1:ℝ) := by positivity
    constructor <;> dsimp [r] <;> linarith
  have ht : Tendsto r atTop (𝓝 1) := by
    simpa [r] using (tendsto_const_nhds (x:=(1:ℝ))).sub
      ((tendsto_const_nhds (x:=(1/2:ℝ))).mul tendsto_one_div_add_atTop_nhds_zero_nat)
  let A (k n : ℕ) := r k^n*Real.cos (n*θ)*(moment w n/(n:ℝ))
  have ha (k : ℕ) : (∑' n, A k n) = -(∫ t in Icc (-1:ℝ) 1, pairLog (r k) θ (Real.arccos t)*w t)/2 := by
    rw [← (regularized_moments w hw (by linarith [(hr k).1] : 0 ≤ r k) (hr k).2 θ).tsum_eq]
    apply tsum_congr
    intro n
    dsimp [A]
    ring
  have hL := integrated_pair_limit θ w hw r (fun k => ⟨(hr k).1,(hr k).2.le⟩) ht
  have hT : Tendsto (fun k => ∑' n, A k n) atTop (𝓝 (∑' n : ℕ, Real.cos (n*θ)*(moment w n/(n:ℝ)))) := by
    apply tendsto_tsum_of_dominated_convergence hs
    · intro n
      simpa only [one_pow,one_mul,A] using
        (((ht.pow n).mul_const (Real.cos (n*θ))).mul_const (moment w n/(n:ℝ)))
    · apply Eventually.of_forall
      intro k n
      dsimp [A]
      rw [abs_mul,abs_mul,abs_of_nonneg (pow_nonneg (by linarith [(hr k).1]) n)]
      apply mul_le_of_le_one_left (abs_nonneg _)
      exact mul_le_one₀ (pow_le_one₀ (by linarith [(hr k).1]) (hr k).2.le) (abs_nonneg _)
        (abs_le.mpr ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩)
  simp_rw [ha] at hT
  exact tendsto_nhds_unique (hL.neg.div_const 2) hT

/-- The same disk kernel evaluated at a point outside the support. -/
theorem exterior_kernel {t : ℝ} (ht : 0 < t) (v : ℝ) :
    pairLog (Real.exp (-t)) 0 v =
    Real.log (2*Real.exp (-t)) + Real.log |Real.cosh t - Real.cos v| := by
  let r := Real.exp (-t)
  have hr : 0 < r := Real.exp_pos _
  have h1 : r < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)
  let d := Real.cosh t - Real.cos v
  have hd : 0 < d := sub_pos.mpr ((Real.cos_le_one _).trans_lt (Real.one_lt_cosh.mpr ht.ne'))
  have hex : r * Real.exp t = 1 := by rw [← Real.exp_add,neg_add_cancel,Real.exp_zero]
  have hsq : ∀ w : ℝ, Real.cos w = Real.cos v → ‖1-(r:ℂ)*character w‖^2 = (2*r)*d := by
    intro w hw
    rw [log_norm_sq,hw]
    dsimp only [d]
    rw [Real.cosh_eq]
    change (1-r)^2+2*r*(1-Real.cos v) = 2*r*((Real.exp t+r)/2-Real.cos v)
    nlinarith
  have hp := hsq v rfl
  have hm := hsq (-v) (Real.cos_neg v)
  have eqn : ‖1-(r:ℂ)*character (-v)‖ = ‖1-(r:ℂ)*character v‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hm.trans hp.symm)
  have hn : ‖1-(r:ℂ)*character v‖ ≠ 0 := by
    by_contra h
    rw [h] at hp
    nlinarith [mul_pos (by positivity : 0 < 2*r) hd]
  change pairLog r 0 v = Real.log (2*r)+Real.log |d|
  simp only [pairLog,zero_add,zero_sub,radialLog,eqn]
  rw [← Real.log_mul hn hn,← pow_two,hp,Real.log_mul (by positivity) hd.ne',abs_of_pos hd]

#print axioms exterior_kernel
#print axioms pair_series
#print axioms integrated_pair_limit
#print axioms logarithmic_moment_identity

end SixBirdsBH.Replica.Gravitational.BohrLogKernel
