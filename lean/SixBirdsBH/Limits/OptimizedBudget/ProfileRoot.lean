import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-! The actual q=4 optimized one-diary classical exponent root.
The root is constructed from continuity and strict monotonicity, not supplied
as a profile field. No physical law, finite-volume rate or budget convergence
is a premise or conclusion here. -/
noncomputable section
namespace SixBirdsBH.Limits.OptimizedBudget
open Set

def profileCap (tau : ℝ) : ℝ := 3*(1-tau)/4

def profileExponent (tau kappa beta : ℝ) : ℝ :=
  (2*tau-1-kappa)*Real.log 2+(1-tau)*Real.qaryEntropy 4 (beta/(1-tau))

theorem log_four_eq_two_log_two : Real.log 4=2*Real.log 2 := by
  rw [show (4 : ℝ)=(2 : ℝ)^2 by norm_num,Real.log_pow]
  norm_num

/-- The maximum is DERIVED from the actual entropy formula. -/
theorem qary_four_peak : Real.qaryEntropy 4 (3/4)=Real.log 4 := by
  have hd : Real.log ((4 : ℝ)/3)=Real.log 4-Real.log 3 :=
    Real.log_div (by norm_num) (by norm_num)
  norm_num [Real.qaryEntropy,Real.binEntropy]
  rw [hd]
  ring

theorem profile_exponent_continuous (tau kappa : ℝ) :
    Continuous (profileExponent tau kappa) := by
  unfold profileExponent
  fun_prop

theorem profile_exponent_zero (tau kappa : ℝ) :
    profileExponent tau kappa 0=(2*tau-1-kappa)*Real.log 2 := by
  simp [profileExponent]

theorem profile_exponent_cap (tau kappa : ℝ) (ht:tau<1) :
    profileExponent tau kappa (profileCap tau)=(1-kappa)*Real.log 2 := by
  have ha : 1-tau≠0 := ne_of_gt (sub_pos.mpr ht)
  have hr : profileCap tau/(1-tau)=(3/4 : ℝ) := by
    unfold profileCap
    field_simp [ha]
    <;> ring
  rw [profileExponent,hr,qary_four_peak,log_four_eq_two_log_two]
  ring

/-- Strict monotonicity holds on the increasing qary4 branch only. -/
theorem profile_exponent_strictMono (tau kappa : ℝ) (ht:tau<1) :
    StrictMonoOn (profileExponent tau kappa) (Icc 0 (profileCap tau)) := by
  intro x hx y hy hxy
  have ha : 0<1-tau := sub_pos.mpr ht
  have hmem (z : ℝ) (hz:z∈Icc 0 (profileCap tau)) :
      z/(1-tau)∈Icc (0 : ℝ) (1-1/4) := by
    constructor
    · exact div_nonneg hz.1 ha.le
    · apply (div_le_iff₀ ha).mpr
      unfold profileCap at hz
      nlinarith [hz.2]
  have hh := (Real.qaryEntropy_strictMonoOn (q:=4) (by norm_num))
    (hmem x hx) (hmem y hy) ((div_lt_div_iff_of_pos_right ha).mpr hxy)
  exact add_lt_add_of_le_of_lt le_rfl (mul_lt_mul_of_pos_left hh ha)

/-- Subcritical time has ONE positive zero before the qary4 maximizer. -/
theorem profile_root_exists_unique (tau kappa : ℝ) (ht:tau<1) (hk:kappa<1)
    (hslow:2*tau<1+kappa) :
    ∃! beta : ℝ,0<beta ∧ beta<profileCap tau ∧ profileExponent tau kappa beta=0 := by
  have hl : 0<Real.log 2 := Real.log_pos (by norm_num)
  have ha : 0<1-tau := sub_pos.mpr ht
  have hc : 0<profileCap tau := by unfold profileCap; positivity
  have hzero : profileExponent tau kappa 0<0 := by
    rw [profile_exponent_zero]
    exact mul_neg_of_neg_of_pos (by linarith) hl
  have htop : 0<profileExponent tau kappa (profileCap tau) := by
    rw [profile_exponent_cap tau kappa ht]
    exact mul_pos (by linarith) hl
  obtain ⟨beta,hbeta,hg⟩ := intermediate_value_Icc hc.le
    (profile_exponent_continuous tau kappa).continuousOn ⟨hzero.le,htop.le⟩
  have hb0 : 0<beta := by
    by_contra hn
    have he : beta=0 := le_antisymm (le_of_not_gt hn) hbeta.1
    rw [he] at hg
    linarith
  have hb1 : beta<profileCap tau := by
    by_contra hn
    have he : beta=profileCap tau := le_antisymm hbeta.2 (le_of_not_gt hn)
    rw [he] at hg
    linarith
  refine ⟨beta,⟨hb0,hb1,hg⟩,?_⟩
  intro b hb
  exact (profile_exponent_strictMono tau kappa ht).injOn
    ⟨hb.1.le,hb.2.1.le⟩ hbeta (hb.2.2.trans hg.symm)

/-- Total definition; the legal parameter-domain theorems below earn its root.
The fallback outside that domain claims no physical profile. -/
def classicalProfile (tau kappa : ℝ) : ℝ := by
  classical
  exact if 1+kappa≤2*tau then 0 else
    if h : ∃ beta : ℝ,0<beta ∧ beta<profileCap tau ∧ profileExponent tau kappa beta=0
    then Classical.choose h else 0

theorem classical_profile_zero (tau kappa : ℝ) (hfast:1+kappa≤2*tau) :
    classicalProfile tau kappa=0 := by
  simp [classicalProfile,hfast]

theorem classical_profile_positive_spec (tau kappa : ℝ) (ht:tau<1) (hk:kappa<1)
    (hslow:2*tau<1+kappa) :
    0<classicalProfile tau kappa ∧ classicalProfile tau kappa<profileCap tau ∧
      profileExponent tau kappa (classicalProfile tau kappa)=0 := by
  classical
  have he := (profile_root_exists_unique tau kappa ht hk hslow).exists
  unfold classicalProfile
  rw [if_neg (not_le.mpr hslow),dif_pos he]
  exact Classical.choose_spec he

theorem classical_profile_range (tau kappa : ℝ) (ht:tau<1) (hk:kappa<1) :
    0≤classicalProfile tau kappa ∧ classicalProfile tau kappa<profileCap tau := by
  have ha : 0<1-tau := sub_pos.mpr ht
  by_cases hh:1+kappa≤2*tau
  · rw [classical_profile_zero tau kappa hh]
    constructor
    · exact le_rfl
    · unfold profileCap
      positivity
  · have hs := classical_profile_positive_spec tau kappa ht hk (lt_of_not_ge hh)
    exact ⟨hs.1.le,hs.2.1⟩

/-- Below the positive root, the actual mean exponent is negative. -/
theorem exponent_below_profile (tau kappa beta : ℝ) (ht:tau<1) (hk:kappa<1)
    (hb:0≤beta) (hlt:beta<classicalProfile tau kappa) :
    profileExponent tau kappa beta<0 := by
  have hslow : 2*tau<1+kappa := by
    by_contra hn
    rw [classical_profile_zero tau kappa (le_of_not_gt hn)] at hlt
    linarith
  have hs := classical_profile_positive_spec tau kappa ht hk hslow
  have he := profile_exponent_strictMono tau kappa ht
    ⟨hb,(hlt.trans hs.2.1).le⟩ ⟨hs.1.le,hs.2.1.le⟩ hlt
  rw [hs.2.2] at he
  exact he

/-- Above the profile the exponent is positive, also in the zero-profile regime. -/
theorem exponent_above_profile (tau kappa beta : ℝ) (ht:tau<1) (hk:kappa<1)
    (hlt:classicalProfile tau kappa<beta) (hb:beta≤profileCap tau) :
    0<profileExponent tau kappa beta := by
  have ha : 0<1-tau := sub_pos.mpr ht
  by_cases hh:1+kappa≤2*tau
  · rw [classical_profile_zero tau kappa hh] at hlt
    have he := profile_exponent_strictMono tau kappa ht
      ⟨le_rfl,by unfold profileCap; positivity⟩ ⟨hlt.le,hb⟩ hlt
    have hz : 0≤profileExponent tau kappa 0 := by
      rw [profile_exponent_zero]
      exact mul_nonneg (by linarith) (Real.log_pos (by norm_num)).le
    exact lt_of_le_of_lt hz he
  · have hs := classical_profile_positive_spec tau kappa ht hk (lt_of_not_ge hh)
    have he := profile_exponent_strictMono tau kappa ht
      ⟨hs.1.le,hs.2.1.le⟩ ⟨hs.1.le.trans hlt.le,hb⟩ hlt
    rw [hs.2.2] at he
    exact he

/-- Do not assert a zero at beta=0 in the strictly fast regime: G(0)>0 there. -/
theorem fast_exponent_zero_positive (tau kappa : ℝ) (hfast:1+kappa<2*tau) :
    0<profileExponent tau kappa 0 := by
  rw [profile_exponent_zero]
  exact mul_pos (by linarith) (Real.log_pos (by norm_num))

end SixBirdsBH.Limits.OptimizedBudget
