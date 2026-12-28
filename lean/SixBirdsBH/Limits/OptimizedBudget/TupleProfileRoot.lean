import SixBirdsBH.Limits.OptimizedBudget.CoherentProfileRoot

/-! Scalar entropy-root profile for an arbitrary fixed POSITIVE row count.
The root and its branch/range/sign laws are constructed from the actual
4^ell alphabet entropy, rather than supplied as a profile or mean field.
The one- and two-row selectors are the accepted q4/q16 profiles exactly.
No physical ensemble, budget-rate or probability assertion is made here. -/
noncomputable section
namespace SixBirdsBH.Limits.OptimizedBudget
open Set

def tupleProfileCap (ell : ℕ) (tau : ℝ) : ℝ := (1-1/(4 : ℝ)^ell)*(1-tau)

def tupleProfileExponent (ell : ℕ) (tau kappa beta : ℝ) : ℝ :=
  (ell : ℝ)*(2*tau-1-kappa)*Real.log 2+
    (1-tau)*Real.qaryEntropy (4^ell) (beta/(1-tau))

/-- General finite-alphabet maximum, earned from the logarithmic formula.
The unique name avoids duplicating accepted q4/q16 endpoint declarations. -/
theorem tuple_qary_entropy_peak (q : ℕ) (hq : 2≤q) :
    Real.qaryEntropy q (1-1/(q : ℝ))=Real.log (q : ℝ) := by
  have hqpos : (0 : ℝ)<q := by exact_mod_cast (show 0<q by omega)
  have hqge : (2 : ℝ)≤q := by exact_mod_cast hq
  have hqm : (0 : ℝ)<(q : ℝ)-1 := by linarith
  have hcast : ((q-1 : ℤ) : ℝ)=(q : ℝ)-1 := by push_cast <;> rfl
  have hx : 1-1/(q : ℝ)=((q : ℝ)-1)/q := by field_simp [ne_of_gt hqpos]
  have hc : 1-(1-1/(q : ℝ))=1/(q : ℝ) := by ring
  have hl : Real.log (1-1/(q : ℝ))=Real.log ((q : ℝ)-1)-Real.log (q : ℝ) := by
    rw [hx,Real.log_div (ne_of_gt hqm) (ne_of_gt hqpos)]
  have hi : Real.log (1-(1-1/(q : ℝ)))= -Real.log (q : ℝ) := by rw [hc]; simp
  simp only [Real.qaryEntropy,Real.binEntropy,Real.log_inv]
  rw [hcast,hl,hi]
  field_simp [ne_of_gt hqpos]
  <;> ring

private theorem tuple_alphabet_two (ell : ℕ) (hell : 0<ell) : 2≤(4 : ℕ)^ell := by
  have h4 : (4 : ℕ)≤4^ell := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 1≤(4 : ℕ)) (by omega : 1≤ell)
  omega

private theorem tuple_cap_pos (ell : ℕ) (hell : 0<ell) (tau : ℝ) (ht : tau<1) :
    0<tupleProfileCap ell tau := by
  have hq : (1 : ℝ)<(4 : ℝ)^ell := by
    have hh : (2 : ℝ)≤(4 : ℝ)^ell := by exact_mod_cast tuple_alphabet_two ell hell
    linarith
  have hpos : 0<(4 : ℝ)^ell := by positivity
  have hi : 1/(4 : ℝ)^ell<1 := (div_lt_one hpos).mpr hq
  exact mul_pos (by linarith) (sub_pos.mpr ht)

theorem tuple_exponent_continuous (ell : ℕ) (tau kappa : ℝ) :
    Continuous (tupleProfileExponent ell tau kappa) := by
  unfold tupleProfileExponent
  fun_prop

theorem tuple_exponent_zero (ell : ℕ) (tau kappa : ℝ) :
    tupleProfileExponent ell tau kappa 0=(ell : ℝ)*(2*tau-1-kappa)*Real.log 2 := by
  simp [tupleProfileExponent]

theorem tuple_exponent_cap (ell : ℕ) (hell : 0<ell) (tau kappa : ℝ) (ht : tau<1) :
    tupleProfileExponent ell tau kappa (tupleProfileCap ell tau)=
      (ell : ℝ)*(1-kappa)*Real.log 2 := by
  have ha : 1-tau≠0 := ne_of_gt (sub_pos.mpr ht)
  have hr : tupleProfileCap ell tau/(1-tau)=1-1/(4 : ℝ)^ell := by
    unfold tupleProfileCap
    field_simp [ha]
  have hp : Real.qaryEntropy (4^ell) (1-1/(4 : ℝ)^ell)=Real.log ((4 : ℝ)^ell) := by
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using
      tuple_qary_entropy_peak (4^ell) (tuple_alphabet_two ell hell)
  rw [tupleProfileExponent,hr,hp,Real.log_pow,log_four_eq_two_log_two]
  ring

/-- The increasing entropy branch is exactly the declared tuple cap. -/
theorem tuple_exponent_strictMono (ell : ℕ) (hell : 0<ell) (tau kappa : ℝ) (ht : tau<1) :
    StrictMonoOn (tupleProfileExponent ell tau kappa) (Icc 0 (tupleProfileCap ell tau)) := by
  intro x hx y hy hxy
  have ha : 0<1-tau := sub_pos.mpr ht
  have hm (z : ℝ) (hz : z∈Icc 0 (tupleProfileCap ell tau)) :
      z/(1-tau)∈Icc (0 : ℝ) (1-1/((4^ell : ℕ) : ℝ)) := by
    constructor
    · exact div_nonneg hz.1 ha.le
    · apply (div_le_iff₀ ha).mpr
      simpa only [Nat.cast_pow,Nat.cast_ofNat,tupleProfileCap] using hz.2
  have hh := (Real.qaryEntropy_strictMonoOn (q:=4^ell) (tuple_alphabet_two ell hell))
    (hm x hx) (hm y hy) ((div_lt_div_iff_of_pos_right ha).mpr hxy)
  exact add_lt_add_of_le_of_lt le_rfl (mul_lt_mul_of_pos_left hh ha)

/-- Every positive row count has a unique positive subcritical root.
No lower time bound is needed: tau=0 is included whenever the slow condition holds. -/
theorem tuple_root_exists_unique (ell : ℕ) (hell : 0<ell) (tau kappa : ℝ)
    (ht : tau<1) (hk : kappa<1) (hslow : 2*tau<1+kappa) :
    ∃! beta : ℝ,0<beta ∧ beta<tupleProfileCap ell tau ∧ tupleProfileExponent ell tau kappa beta=0 := by
  have hl : 0<Real.log 2 := Real.log_pos (by norm_num)
  have he : (0 : ℝ)<ell := by exact_mod_cast hell
  have hc := tuple_cap_pos ell hell tau ht
  have hzero : tupleProfileExponent ell tau kappa 0<0 := by
    rw [tuple_exponent_zero]
    exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg he (by linarith)) hl
  have htop : 0<tupleProfileExponent ell tau kappa (tupleProfileCap ell tau) := by
    rw [tuple_exponent_cap ell hell tau kappa ht]
    exact mul_pos (mul_pos he (by linarith)) hl
  obtain ⟨beta,hbeta,hg⟩ := intermediate_value_Icc hc.le
    (tuple_exponent_continuous ell tau kappa).continuousOn ⟨hzero.le,htop.le⟩
  have hb0 : 0<beta := by
    by_contra hn
    have heq : beta=0 := le_antisymm (le_of_not_gt hn) hbeta.1
    rw [heq] at hg
    linarith
  have hb1 : beta<tupleProfileCap ell tau := by
    by_contra hn
    have heq : beta=tupleProfileCap ell tau := le_antisymm hbeta.2 (le_of_not_gt hn)
    rw [heq] at hg
    linarith
  refine ⟨beta,⟨hb0,hb1,hg⟩,?_⟩
  intro b hb
  exact (tuple_exponent_strictMono ell hell tau kappa ht).injOn
    ⟨hb.1.le,hb.2.1.le⟩ hbeta (hb.2.2.trans hg.symm)

/-- The fallback outside the earned positive-row parameter domain makes
this a total scalar definition; it asserts no profile outside that domain. -/
def tupleProfile (ell : ℕ) (tau kappa : ℝ) : ℝ := by
  classical
  exact if 1+kappa≤2*tau then 0 else
    if h : ∃ beta : ℝ,0<beta ∧ beta<tupleProfileCap ell tau ∧ tupleProfileExponent ell tau kappa beta=0
    then Classical.choose h else 0

theorem tuple_profile_zero (ell : ℕ) (tau kappa : ℝ) (hfast : 1+kappa≤2*tau) :
    tupleProfile ell tau kappa=0 := by simp [tupleProfile,hfast]

theorem tuple_profile_positive_spec (ell : ℕ) (hell : 0<ell) (tau kappa : ℝ)
    (ht : tau<1) (hk : kappa<1) (hslow : 2*tau<1+kappa) :
    0<tupleProfile ell tau kappa ∧ tupleProfile ell tau kappa<tupleProfileCap ell tau ∧
      tupleProfileExponent ell tau kappa (tupleProfile ell tau kappa)=0 := by
  classical
  have he := (tuple_root_exists_unique ell hell tau kappa ht hk hslow).exists
  unfold tupleProfile
  rw [if_neg (not_le.mpr hslow),dif_pos he]
  exact Classical.choose_spec he

theorem tuple_profile_range (ell : ℕ) (hell : 0<ell) (tau kappa : ℝ)
    (ht : tau<1) (hk : kappa<1) :
    0≤tupleProfile ell tau kappa ∧ tupleProfile ell tau kappa<tupleProfileCap ell tau := by
  by_cases hf : 1+kappa≤2*tau
  · rw [tuple_profile_zero ell tau kappa hf]
    exact ⟨le_rfl,tuple_cap_pos ell hell tau ht⟩
  · have hs := tuple_profile_positive_spec ell hell tau kappa ht hk (lt_of_not_ge hf)
    exact ⟨hs.1.le,hs.2.1⟩

theorem tuple_exponent_below_profile (ell : ℕ) (hell : 0<ell) (tau kappa beta : ℝ)
    (ht : tau<1) (hk : kappa<1) (hb : 0≤beta) (hlt : beta<tupleProfile ell tau kappa) :
    tupleProfileExponent ell tau kappa beta<0 := by
  have hslow : 2*tau<1+kappa := by
    by_contra hn
    rw [tuple_profile_zero ell tau kappa (le_of_not_gt hn)] at hlt
    linarith
  have hs := tuple_profile_positive_spec ell hell tau kappa ht hk hslow
  have he := tuple_exponent_strictMono ell hell tau kappa ht
    ⟨hb,(hlt.trans hs.2.1).le⟩ ⟨hs.1.le,hs.2.1.le⟩ hlt
  rw [hs.2.2] at he
  exact he

theorem tuple_exponent_above_profile (ell : ℕ) (hell : 0<ell) (tau kappa beta : ℝ)
    (ht : tau<1) (hk : kappa<1) (hlt : tupleProfile ell tau kappa<beta)
    (hb : beta≤tupleProfileCap ell tau) : 0<tupleProfileExponent ell tau kappa beta := by
  by_cases hf : 1+kappa≤2*tau
  · rw [tuple_profile_zero ell tau kappa hf] at hlt
    have he := tuple_exponent_strictMono ell hell tau kappa ht
      ⟨le_rfl,(tuple_cap_pos ell hell tau ht).le⟩ ⟨hlt.le,hb⟩ hlt
    have hz : 0≤tupleProfileExponent ell tau kappa 0 := by
      rw [tuple_exponent_zero]
      exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith))
        (Real.log_pos (by norm_num)).le
    exact lt_of_le_of_lt hz he
  · have hs := tuple_profile_positive_spec ell hell tau kappa ht hk (lt_of_not_ge hf)
    have he := tuple_exponent_strictMono ell hell tau kappa ht
      ⟨hs.1.le,hs.2.1.le⟩ ⟨hs.1.le.trans hlt.le,hb⟩ hlt
    rw [hs.2.2] at he
    exact he

/-- Strictly fast time has G(0)>0; the zero-profile branch is not falsely
asserted to be an exponent root there. -/
theorem tuple_fast_exponent_zero_positive (ell : ℕ) (hell : 0<ell) (tau kappa : ℝ)
    (hfast : 1+kappa<2*tau) : 0<tupleProfileExponent ell tau kappa 0 := by
  rw [tuple_exponent_zero]
  have he : (0 : ℝ)<ell := by exact_mod_cast hell
  exact mul_pos (mul_pos he (by linarith)) (Real.log_pos (by norm_num))

private theorem tuple_cap_one (tau : ℝ) : tupleProfileCap 1 tau=profileCap tau := by
  norm_num [tupleProfileCap,profileCap] <;> ring

private theorem tuple_exponent_one (tau kappa : ℝ) :
    tupleProfileExponent 1 tau kappa=profileExponent tau kappa := by
  funext beta
  norm_num [tupleProfileExponent,profileExponent]

private theorem tuple_cap_two (tau : ℝ) : tupleProfileCap 2 tau=coherentProfileCap tau := by
  norm_num [tupleProfileCap,coherentProfileCap] <;> ring

private theorem tuple_exponent_two (tau kappa : ℝ) :
    tupleProfileExponent 2 tau kappa=coherentProfileExponent tau kappa := by
  funext beta
  norm_num [tupleProfileExponent,coherentProfileExponent] <;> ring

/-- Exact equality of the explicit selectors, also outside the legal parameter
domain: no additional physical or uniqueness premise is introduced. -/
private def positiveRootSelector (cap : ℝ) (f : ℝ→ℝ) : ℝ := by
  classical
  exact if h : ∃ beta : ℝ,0<beta ∧ beta<cap ∧ f beta=0 then Classical.choose h else 0

theorem tuple_profile_one_eq_classical (tau kappa : ℝ) :
    tupleProfile 1 tau kappa=classicalProfile tau kappa := by
  classical
  change (if 1+kappa≤2*tau then 0 else
    positiveRootSelector (tupleProfileCap 1 tau) (tupleProfileExponent 1 tau kappa))=
    (if 1+kappa≤2*tau then 0 else positiveRootSelector (profileCap tau) (profileExponent tau kappa))
  rw [tuple_cap_one,tuple_exponent_one]

theorem tuple_profile_two_eq_coherent (tau kappa : ℝ) :
    tupleProfile 2 tau kappa=coherentProfile tau kappa := by
  classical
  change (if 1+kappa≤2*tau then 0 else
    positiveRootSelector (tupleProfileCap 2 tau) (tupleProfileExponent 2 tau kappa))=
    (if 1+kappa≤2*tau then 0 else
      positiveRootSelector (coherentProfileCap tau) (coherentProfileExponent tau kappa))
  rw [tuple_cap_two,tuple_exponent_two]

end SixBirdsBH.Limits.OptimizedBudget
