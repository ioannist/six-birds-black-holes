import SixBirdsBH.Singularity.FormationPass

noncomputable section
namespace SixBirdsBH.Singularity.Formation
open scoped NNReal Topology
open Filter Set
set_option maxHeartbeats 1300000

namespace Plant
def Budget (d₂ D L l b total r₀ stock J c K a : ℝ) : Prop :=
  0 < a ∧ K*a ≤ 1/2 ∧ D*a^2 ≤ c*a/2 ∧ d₂*a < 1 ∧ L*a ≤ Real.sqrt a ∧
  Real.sqrt a ≤ r₀ ∧ a*total ≤ r₀/100 ∧
  travel L l a K ≤ 12 ∧ error b L l total J a K < 2*stock

/-- After fixing the diffuse-only field and hence J, choose slow
and fast constants once. All sufficiently small positive radii
then work simultaneously with any later geometric cutoff. -/
theorem choose {d₁ d₂ D L l b total r₀ stock J : ℝ}
    (hw : d₁ < d₂) (hb : 0 < b) (hr : 0 < r₀) (hs : 0 < stock) :
    ∃ c K, 0 < c ∧ c < K ∧ b*c*6 < d₂-d₁ ∧
    ∀ᶠ a in 𝓝[>] (0:ℝ), Budget d₂ D L l b total r₀ stock J c K a := by
  let c := (d₂-d₁)/(12*b)
  have hc : 0 < c := div_pos (sub_pos.mpr hw) (by positivity)
  have x : Tendsto (fun K : ℝ => travel L l 0 K) atTop (𝓝 0) := by
    have h := tendsto_inv_atTop_zero.const_mul (4*L/l)
    rw [mul_zero] at h
    refine h.congr fun K => ?_
    simp only [travel,Real.sqrt_zero,mul_zero,zero_div,add_zero]
    ring
  have y : Tendsto (fun K : ℝ => error b L l total J 0 K) atTop (𝓝 0) := by
    have h := ((x.const_mul b).div_const 2).mul_const (Real.exp (J*12))
    simpa only [error,velocityGap,distIn,Real.sqrt_zero,mul_zero,zero_div,add_zero,
      zero_add,zero_mul] using h
  obtain ⟨K,hK,hx,hy⟩ := ((eventually_gt_atTop c).and
    ((x.eventually (gt_mem_nhds (show (0:ℝ)<12 by norm_num))).and
      (y.eventually (gt_mem_nhds (show 0 < 2*stock by positivity))))).exists
  refine ⟨c,K,hc,hK,?_,?_⟩
  · have : b*c*6 = (d₂-d₁)/2 := by unfold c; field_simp; ring
    linarith
  have cont {f : ℝ → ℝ} {a : ℝ} (hf : Continuous f) (h : f 0 < a) :
      ∀ᶠ z in 𝓝[>] (0:ℝ), f z < a :=
    (hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds h)
  have t := cont (f:=fun a => travel L l a K) (by unfold travel; fun_prop) hx
  have e := cont (f:=fun a => error b L l total J a K)
    (by unfold error distIn travel velocityGap; fun_prop) hy
  filter_upwards [self_mem_nhdsWithin,t,e,
    cont (f:=fun a => K*a) (a:=1/2) (by fun_prop) (by norm_num),
    cont (f:=fun a => D*a) (a:=c/2) (by fun_prop) (by simpa using half_pos hc),
    cont (f:=fun a => d₂*a) (a:=1) (by fun_prop) (by norm_num),
    cont (f:=fun a => L*Real.sqrt a) (a:=1) (by fun_prop) (by norm_num),
    cont Real.continuous_sqrt (by simpa using hr : Real.sqrt 0 < r₀),
    cont (f:=fun a => a*total) (a:=r₀/100) (by fun_prop) (by simp; positivity)]
    with a ha ht he hk hd h₁ h₂ h₃ h₄
  have hap : 0 < a := ha
  refine ⟨hap,hk.le,?_,h₁,?_,h₃.le,h₄.le,ht.le,he⟩
  · linarith only [mul_le_mul_of_nonneg_right hd.le hap.le]
  · have hz := mul_le_mul_of_nonneg_right h₂.le (Real.sqrt_nonneg a)
    rwa [mul_assoc,Real.mul_self_sqrt hap.le,one_mul] at hz
end Plant

#print axioms Plant.choose
end SixBirdsBH.Singularity.Formation
