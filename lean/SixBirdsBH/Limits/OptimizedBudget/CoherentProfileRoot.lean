import SixBirdsBH.Limits.OptimizedBudget.ProfileRoot
import SixBirdsBH.Limits.OptimizedBudget.PairMeanRate

/-! The actual increasing-branch q16 coherent entropy root, and the scalar
marginal implication needed by the coherent pair construction. The entropy
comparison is earned from a literal normalized sixteen-letter law and its
four-letter marginals, not supplied as a profile or probability premise.
No finite-word ensemble, physical budget limit or asymptotic law is claimed. -/
noncomputable section
namespace SixBirdsBH.Limits.OptimizedBudget
open Set

def coherentProfileCap (tau : ℝ) : ℝ := 15*(1-tau)/16

def coherentProfileExponent (tau kappa beta : ℝ) : ℝ :=
  (4*tau-2-2*kappa)*Real.log 2+(1-tau)*Real.qaryEntropy 16 (beta/(1-tau))

theorem coherent_exponent_continuous (tau kappa : ℝ) :
    Continuous (coherentProfileExponent tau kappa) := by
  unfold coherentProfileExponent
  fun_prop

theorem coherent_exponent_zero (tau kappa : ℝ) :
    coherentProfileExponent tau kappa 0=(4*tau-2-2*kappa)*Real.log 2 := by
  simp [coherentProfileExponent]

theorem coherent_exponent_cap (tau kappa : ℝ) (ht:tau<1) :
    coherentProfileExponent tau kappa (coherentProfileCap tau)=(2-2*kappa)*Real.log 2 := by
  have ha : 1-tau≠0 := ne_of_gt (sub_pos.mpr ht)
  have hr : coherentProfileCap tau/(1-tau)=(15/16 : ℝ) := by
    unfold coherentProfileCap
    field_simp [ha]
    <;> ring
  rw [coherentProfileExponent,hr,qary_sixteen_peak,log_sixteen_eq_four_log_two]
  ring

/-- Strict monotonicity holds on the increasing qary16 branch only. -/
theorem coherent_exponent_strictMono (tau kappa : ℝ) (ht:tau<1) :
    StrictMonoOn (coherentProfileExponent tau kappa) (Icc 0 (coherentProfileCap tau)) := by
  intro x hx y hy hxy
  have ha : 0<1-tau := sub_pos.mpr ht
  have hmem (z : ℝ) (hz:z∈Icc 0 (coherentProfileCap tau)) :
      z/(1-tau)∈Icc (0 : ℝ) (1-1/16) := by
    constructor
    · exact div_nonneg hz.1 ha.le
    · apply (div_le_iff₀ ha).mpr
      unfold coherentProfileCap at hz
      nlinarith [hz.2]
  have hh := (Real.qaryEntropy_strictMonoOn (q:=16) (by norm_num))
    (hmem x hx) (hmem y hy) ((div_lt_div_iff_of_pos_right ha).mpr hxy)
  exact add_lt_add_of_le_of_lt le_rfl (mul_lt_mul_of_pos_left hh ha)

/-- Subcritical time has ONE positive zero before the qary16 maximizer. -/
theorem coherent_root_exists_unique (tau kappa : ℝ) (ht:tau<1) (hk:kappa<1)
    (hslow:2*tau<1+kappa) :
    ∃! beta : ℝ,0<beta ∧ beta<coherentProfileCap tau ∧ coherentProfileExponent tau kappa beta=0 := by
  have hl : 0<Real.log 2 := Real.log_pos (by norm_num)
  have ha : 0<1-tau := sub_pos.mpr ht
  have hc : 0<coherentProfileCap tau := by unfold coherentProfileCap; positivity
  have hzero : coherentProfileExponent tau kappa 0<0 := by
    rw [coherent_exponent_zero]
    exact mul_neg_of_neg_of_pos (by linarith) hl
  have htop : 0<coherentProfileExponent tau kappa (coherentProfileCap tau) := by
    rw [coherent_exponent_cap tau kappa ht]
    exact mul_pos (by linarith) hl
  obtain ⟨beta,hbeta,hg⟩ := intermediate_value_Icc hc.le
    (coherent_exponent_continuous tau kappa).continuousOn ⟨hzero.le,htop.le⟩
  have hb0 : 0<beta := by
    by_contra hn
    have he : beta=0 := le_antisymm (le_of_not_gt hn) hbeta.1
    rw [he] at hg
    linarith
  have hb1 : beta<coherentProfileCap tau := by
    by_contra hn
    have he : beta=coherentProfileCap tau := le_antisymm hbeta.2 (le_of_not_gt hn)
    rw [he] at hg
    linarith
  refine ⟨beta,⟨hb0,hb1,hg⟩,?_⟩
  intro b hb
  exact (coherent_exponent_strictMono tau kappa ht).injOn
    ⟨hb.1.le,hb.2.1.le⟩ hbeta (hb.2.2.trans hg.symm)

/-- Total definition; the legal parameter-domain theorems below earn its root.
The fallback outside that domain claims no physical profile. -/
def coherentProfile (tau kappa : ℝ) : ℝ := by
  classical
  exact if 1+kappa≤2*tau then 0 else
    if h : ∃ beta : ℝ,0<beta ∧ beta<coherentProfileCap tau ∧ coherentProfileExponent tau kappa beta=0
    then Classical.choose h else 0

theorem coherent_profile_zero (tau kappa : ℝ) (hfast:1+kappa≤2*tau) :
    coherentProfile tau kappa=0 := by
  simp [coherentProfile,hfast]

theorem coherent_profile_positive_spec (tau kappa : ℝ) (ht:tau<1) (hk:kappa<1)
    (hslow:2*tau<1+kappa) :
    0<coherentProfile tau kappa ∧ coherentProfile tau kappa<coherentProfileCap tau ∧
      coherentProfileExponent tau kappa (coherentProfile tau kappa)=0 := by
  classical
  have he := (coherent_root_exists_unique tau kappa ht hk hslow).exists
  unfold coherentProfile
  rw [if_neg (not_le.mpr hslow),dif_pos he]
  exact Classical.choose_spec he

theorem coherent_profile_range (tau kappa : ℝ) (ht:tau<1) (hk:kappa<1) :
    0≤coherentProfile tau kappa ∧ coherentProfile tau kappa<coherentProfileCap tau := by
  have ha : 0<1-tau := sub_pos.mpr ht
  by_cases hh:1+kappa≤2*tau
  · rw [coherent_profile_zero tau kappa hh]
    constructor
    · exact le_rfl
    · unfold coherentProfileCap
      positivity
  · have hs := coherent_profile_positive_spec tau kappa ht hk (lt_of_not_ge hh)
    exact ⟨hs.1.le,hs.2.1⟩

/-- Below the positive root, the actual mean exponent is negative. -/
theorem coherent_exponent_below_profile (tau kappa beta : ℝ) (ht:tau<1) (hk:kappa<1)
    (hb:0≤beta) (hlt:beta<coherentProfile tau kappa) :
    coherentProfileExponent tau kappa beta<0 := by
  have hslow : 2*tau<1+kappa := by
    by_contra hn
    rw [coherent_profile_zero tau kappa (le_of_not_gt hn)] at hlt
    linarith
  have hs := coherent_profile_positive_spec tau kappa ht hk hslow
  have he := coherent_exponent_strictMono tau kappa ht
    ⟨hb,(hlt.trans hs.2.1).le⟩ ⟨hs.1.le,hs.2.1.le⟩ hlt
  rw [hs.2.2] at he
  exact he

/-- Above the profile the exponent is positive, also in the zero-profile regime. -/
theorem coherent_exponent_above_profile (tau kappa beta : ℝ) (ht:tau<1) (hk:kappa<1)
    (hlt:coherentProfile tau kappa<beta) (hb:beta≤coherentProfileCap tau) :
    0<coherentProfileExponent tau kappa beta := by
  have ha : 0<1-tau := sub_pos.mpr ht
  by_cases hh:1+kappa≤2*tau
  · rw [coherent_profile_zero tau kappa hh] at hlt
    have he := coherent_exponent_strictMono tau kappa ht
      ⟨le_rfl,by unfold coherentProfileCap; positivity⟩ ⟨hlt.le,hb⟩ hlt
    have hz : 0≤coherentProfileExponent tau kappa 0 := by
      rw [coherent_exponent_zero]
      exact mul_nonneg (by linarith) (Real.log_pos (by norm_num)).le
    exact lt_of_le_of_lt hz he
  · have hs := coherent_profile_positive_spec tau kappa ht hk (lt_of_not_ge hh)
    have he := coherent_exponent_strictMono tau kappa ht
      ⟨hs.1.le,hs.2.1.le⟩ ⟨hs.1.le.trans hlt.le,hb⟩ hlt
    rw [hs.2.2] at he
    exact he

/-- Do not assert a zero at beta=0 in the strictly fast regime: G(0)>0 there. -/
theorem coherent_fast_exponent_zero_positive (tau kappa : ℝ) (hfast:1+kappa<2*tau) :
    0<coherentProfileExponent tau kappa 0 := by
  rw [coherent_exponent_zero]
  exact mul_pos (by linarith) (Real.log_pos (by norm_num))


/- The entropy comparison is a finite sixteen-atom construction. The labels
are pairs of four-letter symbols, with (0,0) distinguished. The actual two
marginals are computed below, and need not be presumed independent. -/
open scoped BigOperators

private def pairAtom (x : ℝ) (i j : Fin 4) : ℝ :=
  if i=0 ∧ j=0 then 1-x else x/15

private def pairMarginal (x : ℝ) (i : Fin 4) : ℝ :=
  if i=0 then 1-4*x/5 else 4*x/15

private theorem pair_atom_symm (x : ℝ) (i j : Fin 4) : pairAtom x i j=pairAtom x j i := by
  simp [pairAtom,and_comm]

private theorem pair_atom_row (x : ℝ) (i : Fin 4) :
    (∑ j : Fin 4,pairAtom x i j)=pairMarginal x i := by
  fin_cases i <;> norm_num [pairAtom,pairMarginal,Fin.sum_univ_succ] <;> ring

private theorem pair_atom_column (x : ℝ) (j : Fin 4) :
    (∑ i : Fin 4,pairAtom x i j)=pairMarginal x j := by
  simp_rw [pair_atom_symm x]
  exact pair_atom_row x j

private theorem pair_marginal_total (x : ℝ) : (∑ i : Fin 4,pairMarginal x i)=1 := by
  norm_num [pairMarginal,Fin.sum_univ_succ] <;> ring

private theorem pair_atom_pos (x : ℝ) (hx : 0<x) (hx1 : x<1) (i j : Fin 4) :
    0<pairAtom x i j := by
  unfold pairAtom
  split_ifs
  · exact sub_pos.mpr hx1
  · exact div_pos hx (by norm_num)

private theorem pair_marginal_pos (x : ℝ) (hx : 0<x) (hx1 : x<1) (i : Fin 4) :
    0<pairMarginal x i := by
  unfold pairMarginal
  split_ifs <;> linarith

/-- The scalar log inequality used in the actual finite relative entropy.
It is proved for arbitrary positive p,r and therefore does not presume the
entropy comparison that it will subsequently earn. -/
private theorem weighted_log_ratio (p r : ℝ) (hp : 0<p) (hr : 0<r) :
    p-r≤p*Real.log (p/r) := by
  have hh := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (div_pos hr hp)) hp.le
  have hm : p*(r/p-1)=r-p := by field_simp [ne_of_gt hp] <;> ring
  rw [hm] at hh
  have hl : Real.log (p/r)= -Real.log (r/p) := by
    rw [Real.log_div (ne_of_gt hp) (ne_of_gt hr),
      Real.log_div (ne_of_gt hr) (ne_of_gt hp)]
    ring
  rw [hl]
  linarith

private theorem pair_atom_entropy (x : ℝ) (hx : 0<x) :
    -(∑ i : Fin 4,∑ j : Fin 4,pairAtom x i j*Real.log (pairAtom x i j))=
      Real.qaryEntropy 16 x := by
  have he : (∑ i : Fin 4,∑ j : Fin 4,pairAtom x i j*Real.log (pairAtom x i j))=
      (1-x)*Real.log (1-x)+x*Real.log (x/15) := by
    norm_num [pairAtom,Fin.sum_univ_succ] <;> ring
  rw [he,Real.log_div (ne_of_gt hx) (by norm_num : (15 : ℝ)≠0)]
  norm_num [Real.qaryEntropy,Real.binEntropy,Real.log_inv] <;> ring

private theorem pair_marginal_entropy (x : ℝ) (hx : 0<x) :
    -(∑ i : Fin 4,pairMarginal x i*Real.log (pairMarginal x i))=
      Real.qaryEntropy 4 (4*x/5) := by
  have he : (∑ i : Fin 4,pairMarginal x i*Real.log (pairMarginal x i))=
      (1-4*x/5)*Real.log (1-4*x/5)+(4*x/5)*Real.log (4*x/15) := by
    norm_num [pairMarginal,Fin.sum_univ_succ] <;> ring
  have hf : 4*x/15=(4*x/5)/3 := by ring
  have hl : Real.log (4*x/15)=Real.log (4*x/5)-Real.log 3 := by
    rw [hf,Real.log_div (by positivity : (4*x/5 : ℝ)≠0) (by norm_num : (3 : ℝ)≠0)]
  rw [he,hl]
  simp only [Real.qaryEntropy,Real.binEntropy,Real.log_inv]
  norm_num only [Nat.reduceSub,Nat.cast_ofNat]
  <;> ring

/-- Actual entropy subadditivity for the sixteen-letter symmetric law:
its four-letter marginals have nonzero-symbol mass 4x/5. Zero mass at x=0
is handled explicitly rather than by division or an almost-everywhere claim. -/
theorem qary_sixteen_le_twice_four (x : ℝ) (hx : 0≤x) (hcap : x≤15/16) :
    Real.qaryEntropy 16 x≤2*Real.qaryEntropy 4 (4*x/5) := by
  rcases hx.eq_or_lt with hx | hx
  · subst x
    norm_num
  have hx1 : x<1 := by linarith
  have hp (i j : Fin 4) : 0<pairAtom x i j := pair_atom_pos x hx hx1 i j
  have hm (i : Fin 4) : 0<pairMarginal x i := pair_marginal_pos x hx hx1 i
  have htotal : (∑ i : Fin 4,∑ j : Fin 4,pairAtom x i j)=1 := by
    simp_rw [pair_atom_row]
    exact pair_marginal_total x
  have hprod : (∑ i : Fin 4,∑ j : Fin 4,pairMarginal x i*pairMarginal x j)=1 := by
    simp_rw [←Finset.mul_sum,pair_marginal_total,mul_one]
    exact pair_marginal_total x
  have hnonneg : 0≤∑ i : Fin 4,∑ j : Fin 4,
      pairAtom x i j*Real.log (pairAtom x i j/(pairMarginal x i*pairMarginal x j)) := by
    have hh : (∑ i : Fin 4,∑ j : Fin 4,(pairAtom x i j-pairMarginal x i*pairMarginal x j))≤
        ∑ i : Fin 4,∑ j : Fin 4,
          pairAtom x i j*Real.log (pairAtom x i j/(pairMarginal x i*pairMarginal x j)) := by
      apply Finset.sum_le_sum
      intro i hi
      apply Finset.sum_le_sum
      intro j hj
      exact weighted_log_ratio (pairAtom x i j) (pairMarginal x i*pairMarginal x j)
        (hp i j) (mul_pos (hm i) (hm j))
    simp_rw [Finset.sum_sub_distrib] at hh
    rw [htotal,hprod] at hh
    simpa only [sub_self] using hh
  have hlog (i j : Fin 4) :
      Real.log (pairAtom x i j/(pairMarginal x i*pairMarginal x j))=
      Real.log (pairAtom x i j)-Real.log (pairMarginal x i)-Real.log (pairMarginal x j) := by
    rw [Real.log_div (ne_of_gt (hp i j)) (ne_of_gt (mul_pos (hm i) (hm j))),
      Real.log_mul (ne_of_gt (hm i)) (ne_of_gt (hm j))]
    ring
  have hrow : (∑ i : Fin 4,∑ j : Fin 4,pairAtom x i j*Real.log (pairMarginal x i))=
      ∑ i : Fin 4,pairMarginal x i*Real.log (pairMarginal x i) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [←Finset.sum_mul,pair_atom_row]
  have hcolumn : (∑ i : Fin 4,∑ j : Fin 4,pairAtom x i j*Real.log (pairMarginal x j))=
      ∑ j : Fin 4,pairMarginal x j*Real.log (pairMarginal x j) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j hj
    rw [←Finset.sum_mul,pair_atom_column]
  have hexpand : (∑ i : Fin 4,∑ j : Fin 4,
      pairAtom x i j*Real.log (pairAtom x i j/(pairMarginal x i*pairMarginal x j)))=
      (∑ i : Fin 4,∑ j : Fin 4,pairAtom x i j*Real.log (pairAtom x i j))-
        2*(∑ i : Fin 4,pairMarginal x i*Real.log (pairMarginal x i)) := by
    simp_rw [hlog,mul_sub,Finset.sum_sub_distrib]
    rw [hrow,hcolumn]
    ring
  rw [hexpand] at hnonneg
  have hJ := pair_atom_entropy x hx
  have hM := pair_marginal_entropy x hx
  linarith

/-- The q16 joint exponent is bounded by twice the ACTUAL marginal exponent.
The beta chart is 4beta/5, reflecting the computed marginal of the joint law. -/
theorem coherent_exponent_le_twice_marginal (tau kappa beta : ℝ) (ht : tau<1)
    (hb : 0≤beta) (hcap : beta≤coherentProfileCap tau) :
    coherentProfileExponent tau kappa beta≤2*profileExponent tau kappa (4*beta/5) := by
  have ha : 0<1-tau := sub_pos.mpr ht
  have hx : 0≤beta/(1-tau) := div_nonneg hb ha.le
  have hc : beta/(1-tau)≤15/16 := by
    apply (div_le_iff₀ ha).mpr
    unfold coherentProfileCap at hcap
    linarith
  have he := mul_le_mul_of_nonneg_left
    (qary_sixteen_le_twice_four (beta/(1-tau)) hx hc) ha.le
  have hchart : (4*beta/5)/(1-tau)=4*(beta/(1-tau))/5 := by ring
  unfold coherentProfileExponent profileExponent
  rw [hchart]
  nlinarith

theorem coherent_positive_implies_marginal_positive (tau kappa beta : ℝ) (ht : tau<1)
    (hb : 0≤beta) (hcap : beta≤coherentProfileCap tau)
    (hg : 0<coherentProfileExponent tau kappa beta) :
    0<profileExponent tau kappa (4*beta/5) := by
  have hh := coherent_exponent_le_twice_marginal tau kappa beta ht hb hcap
  linarith

/-- This is the scalar exponent gap needed for sqrt(4^N)/P decay, not a
claim about any unproved P sequence: the actual marginal volume exponent
exceeds log2 whenever the coherent exponent is positive and kappa>=0. -/
theorem coherent_positive_marginal_rate_gap (tau kappa beta : ℝ) (ht : tau<1)
    (hk : 0≤kappa) (hb : 0≤beta) (hcap : beta≤coherentProfileCap tau)
    (hg : 0<coherentProfileExponent tau kappa beta) :
    Real.log 2 < 2*tau*Real.log 2+
      (1-tau)*Real.qaryEntropy 4 ((4*beta/5)/(1-tau)) := by
  have hm := coherent_positive_implies_marginal_positive tau kappa beta ht hb hcap hg
  have hklog : 0≤kappa*Real.log 2 :=
    mul_nonneg hk (Real.log_pos (by norm_num)).le
  unfold profileExponent at hm
  nlinarith

end SixBirdsBH.Limits.OptimizedBudget
