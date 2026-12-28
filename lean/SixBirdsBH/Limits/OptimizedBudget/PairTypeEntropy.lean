import SixBirdsBH.Limits.OptimizedBudget.PairTypeCard
import SixBirdsBH.Limits.OptimizedBudget.WordTypeEntropy
import SixBirdsBH.Limits.OptimizedBudget.PairEntropy

/-! Entropy rates of the ACTUAL rounded/parity-repaired pair tables and
their three actual pushforward tables. Count limits pay every remainder and
the two unit edits. Global normalization handles tau=0 without assuming a
growing radiation block, and continuous negMulLog retains all zero letters. -/
noncomputable section
open scoped BigOperators Topology
open Filter
namespace SixBirdsBH.Limits.OptimizedBudget.PairType

private theorem remainder_rate (N x : ℕ→ℕ) (q : ℕ) (hq : 0<q)
    (hN : Tendsto N atTop atTop) :
    Tendsto (fun j=>((x j%q : ℕ) : ℝ)/(N j : ℝ)) atTop (𝓝 0) := by
  have hi : Tendsto (fun j=>(N j : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hN)
  have hu : Tendsto (fun j=>(q : ℝ)/(N j : ℝ)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero] using hi.const_mul (q : ℝ)
  apply squeeze_zero (fun _=>by positivity) _ hu
  intro j
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast (Nat.mod_lt (x j) hq).le

private theorem quotient_rate (N x : ℕ→ℕ) (q : ℕ) (hq : 0<q) (xi : ℝ)
    (hN : Tendsto N atTop atTop)
    (hx : Tendsto (fun j=>(x j : ℝ)/(N j : ℝ)) atTop (𝓝 xi)) :
    Tendsto (fun j=>((x j/q : ℕ) : ℝ)/(N j : ℝ)) atTop (𝓝 (xi/q)) := by
  have hm := (hx.div_const (q : ℝ)).sub ((remainder_rate N x q hq hN).div_const (q : ℝ))
  simp only [zero_div,sub_zero] at hm
  apply hm.congr
  intro j
  have he : (x j : ℝ)=(q : ℝ)*((x j/q : ℕ) : ℝ)+((x j%q : ℕ) : ℝ) := by
    exact_mod_cast (Nat.div_add_mod (x j) q).symm
  by_cases hn : N j=0
  · simp [hn]
  have hqR : (q : ℝ)≠0 := by exact_mod_cast Nat.ne_of_gt hq
  have hnR : (N j : ℝ)≠0 := by exact_mod_cast hn
  field_simp
  nlinarith

private theorem sub_one_rate (N x : ℕ→ℕ) (xi : ℝ) (hN : Tendsto N atTop atTop)
    (hx : Tendsto (fun j=>(x j : ℝ)/(N j : ℝ)) atTop (𝓝 xi)) :
    Tendsto (fun j=>((x j-1 : ℕ) : ℝ)/(N j : ℝ)) atTop (𝓝 xi) := by
  have hi : Tendsto (fun j=>(1 : ℝ)/(N j : ℝ)) atTop (𝓝 0) := by
    simpa only [one_div] using
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hN)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le
    (by simpa only [sub_zero] using hx.sub hi) hx
  · intro j
    change (x j : ℝ)/(N j : ℝ)-1/(N j : ℝ)≤((x j-1 : ℕ) : ℝ)/(N j : ℝ)
    rw [←sub_div]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    have h : x j≤(x j-1)+1 := by omega
    have hR : (x j : ℝ)≤((x j-1 : ℕ) : ℝ)+1 := by exact_mod_cast h
    linarith
  · intro j
    exact div_le_div_of_nonneg_right
      (show ((x j-1 : ℕ) : ℝ)≤(x j : ℝ) by exact_mod_cast Nat.sub_le (x j) 1)
      (Nat.cast_nonneg _)

def jointProfile (alpha beta : ℝ) (a : Letter) : ℝ :=
  if a=0 then alpha-beta else beta/15

def marginalProfile (alpha beta : ℝ) (v : MarginalLetter) : ℝ :=
  if v=0 then alpha-4*beta/5 else 4*beta/15

theorem radiation_letter_rate (N t : ℕ→ℕ) (tau : ℝ) (hN : Tendsto N atTop atTop)
    (ht : Tendsto (fun j=>(t j : ℝ)/(N j : ℝ)) atTop (𝓝 tau)) (a : Letter) :
    Tendsto (fun j=>(radiationCounts (t j) a : ℝ)/(N j : ℝ)) atTop (𝓝 (tau/16)) := by
  have hq := quotient_rate N t 16 (by decide) tau hN ht
  by_cases ha : a=0
  · simpa only [radiationCounts,ha,if_pos rfl,Nat.cast_add,add_div,add_zero] using
      hq.add (remainder_rate N t 16 (by decide) hN)
  · simpa only [radiationCounts,if_neg ha,Nat.add_zero] using hq

private theorem eventual_budget_fits (N h b : ℕ→ℕ) (alpha beta : ℝ)
    (hh : Tendsto (fun j=>(h j : ℝ)/(N j : ℝ)) atTop (𝓝 alpha))
    (hb : Tendsto (fun j=>(b j : ℝ)/(N j : ℝ)) atTop (𝓝 beta)) (hba : beta<alpha) :
    ∀ᶠ j in atTop,b j≤h j := by
  have hd := (hh.sub hb).eventually (lt_mem_nhds (sub_pos.mpr hba))
  filter_upwards [hd] with j hj
  by_contra hn
  have hle : (h j : ℝ)/(N j : ℝ)≤(b j : ℝ)/(N j : ℝ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast (Nat.lt_of_not_ge hn).le) (Nat.cast_nonneg _)
  linarith

theorem interior_letter_rate (N h b : ℕ→ℕ) (alpha beta : ℝ) (hN : Tendsto N atTop atTop)
    (hh : Tendsto (fun j=>(h j : ℝ)/(N j : ℝ)) atTop (𝓝 alpha))
    (hb : Tendsto (fun j=>(b j : ℝ)/(N j : ℝ)) atTop (𝓝 beta)) (hba : beta<alpha) (a : Letter) :
    Tendsto (fun j=>(interiorCounts (h j) (b j) a : ℝ)/(N j : ℝ))
      atTop (𝓝 (jointProfile alpha beta a)) := by
  have hq := quotient_rate N b 15 (by decide) beta hN hb
  have hr := remainder_rate N b 15 (by decide) hN
  by_cases ha : a=0
  · simp only [jointProfile,if_pos ha]
    have hm := hh.sub hb
    apply hm.congr'
    filter_upwards [eventual_budget_fits N h b alpha beta hh hb hba] with j hj
    simp only [interiorCounts,if_pos ha,jointProfile,if_pos ha,Nat.cast_sub hj,sub_div]
  by_cases hx : a=x0
  · have hs : Tendsto (fun j=>((b j/15+b j%15 : ℕ) : ℝ)/(N j : ℝ))
        atTop (𝓝 (beta/15)) := by
      simpa only [Nat.cast_add,add_div,add_zero] using hq.add hr
    simpa only [interiorCounts,if_neg ha,if_pos hx,jointProfile,if_neg ha] using
      sub_one_rate N (fun j=>b j/15+b j%15) (beta/15) hN hs
  by_cases hz : a=xz
  · have hi : Tendsto (fun j=>(1 : ℝ)/(N j : ℝ)) atTop (𝓝 0) := by
      simpa only [one_div] using
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hN)
    simpa only [interiorCounts,if_neg ha,if_neg hx,if_pos hz,jointProfile,if_neg ha,
      Nat.cast_add,Nat.cast_one,add_div,add_zero] using hq.add hi
  · simpa only [interiorCounts,if_neg ha,if_neg hx,if_neg hz,jointProfile,if_neg ha] using hq

private theorem marginal_zero (a : Fin 3) : marginalLetter a (0 : Letter)=0 := by
  fin_cases a <;> rfl

private theorem marginal_fiber_card (a : Fin 3) (v : MarginalLetter) :
    Fintype.card {u : Letter // marginalLetter a u=v}=4 := by
  fin_cases a
  all_goals rcases v with ⟨x,z⟩; fin_cases x <;> fin_cases z <;> decide

private theorem sum_special {A : Type*} [Fintype A] [DecidableEq A] (a0 : A) (x y : ℝ) :
    (∑a : A,if a=a0 then x else y)=(Fintype.card A : ℝ)*y+x-y := by
  have he (a : A) : (if a=a0 then x else y)=y+(if a=a0 then x-y else 0) := by
    by_cases h : a=a0 <;> simp [h] <;> ring
  simp_rw [he]
  rw [Finset.sum_add_distrib]
  simp
  <;> ring

private theorem projected_profile_sum (a : Fin 3) (v : MarginalLetter) (alpha beta : ℝ) :
    (∑u : {u : Letter // marginalLetter a u=v},jointProfile alpha beta u.val)=
      marginalProfile alpha beta v := by
  by_cases hv : v=0
  · subst v
    let z : {u : Letter // marginalLetter a u=0} := ⟨0,marginal_zero a⟩
    have he (u : {u : Letter // marginalLetter a u=0}) :
        jointProfile alpha beta u.val=if u=z then alpha-beta else beta/15 := by
      have hz : u.val=0 ↔ u=z := ⟨fun h=>Subtype.ext h,fun h=>congrArg Subtype.val h⟩
      simp only [jointProfile,hz]
    simp_rw [he]
    rw [sum_special]
    simp only [marginal_fiber_card,marginalProfile,ite_true]
    ring
  · have he (u : {u : Letter // marginalLetter a u=v}) : u.val≠0 := by
      intro h
      have hp := u.property
      rw [h,marginal_zero] at hp
      exact hv hp.symm
    simp only [jointProfile,if_neg (he _),Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
      marginal_fiber_card,marginalProfile,if_neg hv]
    ring

theorem projected_radiation_letter_rate (a : Fin 3) (v : MarginalLetter)
    (N t : ℕ→ℕ) (tau : ℝ) (hN : Tendsto N atTop atTop)
    (ht : Tendsto (fun j=>(t j : ℝ)/(N j : ℝ)) atTop (𝓝 tau)) :
    Tendsto (fun j=>(projectedCounts a (radiationCounts (t j)) v : ℝ)/(N j : ℝ))
      atTop (𝓝 (tau/4)) := by
  have hm := tendsto_finset_sum Finset.univ
    (fun (u : {u : Letter // marginalLetter a u=v}) (_ : u∈Finset.univ)=>
      radiation_letter_rate N t tau hN ht u.val)
  have he : (∑ _u : {u : Letter // marginalLetter a u=v},tau/16)=tau/4 := by
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,marginal_fiber_card]
    norm_num
    <;> ring
  rw [he] at hm
  simpa only [projectedCounts,Nat.cast_sum,Finset.sum_div] using hm

theorem projected_interior_letter_rate (a : Fin 3) (v : MarginalLetter)
    (N h b : ℕ→ℕ) (alpha beta : ℝ) (hN : Tendsto N atTop atTop)
    (hh : Tendsto (fun j=>(h j : ℝ)/(N j : ℝ)) atTop (𝓝 alpha))
    (hb : Tendsto (fun j=>(b j : ℝ)/(N j : ℝ)) atTop (𝓝 beta)) (hba : beta<alpha) :
    Tendsto (fun j=>(projectedCounts a (interiorCounts (h j) (b j)) v : ℝ)/(N j : ℝ))
      atTop (𝓝 (marginalProfile alpha beta v)) := by
  have hm := tendsto_finset_sum Finset.univ
    (fun (u : {u : Letter // marginalLetter a u=v}) (_ : u∈Finset.univ)=>
      interior_letter_rate N h b alpha beta hN hh hb hba u.val)
  simpa only [projectedCounts,Nat.cast_sum,Finset.sum_div,projected_profile_sum] using hm

private theorem composition_eq_sum {A : Type*} [Fintype A] (c : A→ℕ) (s : ℕ) :
    compositionEntropy c s=∑a,Real.negMulLog ((c a : ℝ)/s) := by
  simp only [compositionEntropy,Real.negMulLog,neg_mul,Finset.sum_neg_distrib]

private theorem entropy_scale {A : Type*} [Fintype A] (alpha : ℝ) (p : A→ℝ)
    (hp : (∑a,p a)=1) :
    (∑a,Real.negMulLog (alpha*p a))-Real.negMulLog alpha =
      alpha*(∑a,Real.negMulLog (p a)) := by
  simp_rw [Real.negMulLog_mul]
  rw [Finset.sum_add_distrib,←Finset.sum_mul,←Finset.mul_sum,hp]
  ring

private theorem weighted_composition_identity {A : Type*} [Fintype A]
    (N s : ℕ) (c : A→ℕ) (htotal : (∑a,c a)=s) :
    (s : ℝ)/N*compositionEntropy c s =
      (∑a,Real.negMulLog ((c a : ℝ)/N))-Real.negMulLog ((s : ℝ)/N) := by
  classical
  by_cases hs : s=0
  · have hc (a : A) : c a=0 := by
      have h := Finset.single_le_sum (f:=c) (fun _ _=>Nat.zero_le _) (Finset.mem_univ a)
      rw [htotal,hs] at h
      omega
    simp only [hs,Nat.cast_zero,zero_div,zero_mul]
    simp_rw [hc]
    simp
  have hsR : (s : ℝ)≠0 := by exact_mod_cast hs
  have hp : (∑a,(c a : ℝ)/s)=1 := by
    rw [←Finset.sum_div,←Nat.cast_sum,htotal,div_self hsR]
  have he := entropy_scale ((s : ℝ)/N) (fun a=>(c a : ℝ)/s) hp
  have hf (a : A) : ((s : ℝ)/N)*((c a : ℝ)/s)=(c a : ℝ)/N := by
    by_cases hn : N=0
    · simp [hn]
    have hnR : (N : ℝ)≠0 := by exact_mod_cast hn
    field_simp
  simpa only [hf,composition_eq_sum] using he.symm

private theorem entropy_rate_of_letters {A : Type*} [Fintype A]
    (N s : ℕ→ℕ) (counts : ℕ→A→ℕ) (p : A→ℝ) (sigma : ℝ)
    (hsize : ∀ᶠ j in atTop,(∑a,counts j a)=s j)
    (hc : ∀a,Tendsto (fun j=>(counts j a : ℝ)/(N j : ℝ)) atTop (𝓝 (p a)))
    (hs : Tendsto (fun j=>(s j : ℝ)/(N j : ℝ)) atTop (𝓝 sigma)) :
    Tendsto (fun j=>(s j : ℝ)/(N j : ℝ)*compositionEntropy (counts j) (s j)) atTop
      (𝓝 ((∑a,Real.negMulLog (p a))-Real.negMulLog sigma)) := by
  have hm := (tendsto_finset_sum Finset.univ (fun a (_ : a∈Finset.univ)=>
    Real.continuous_negMulLog.continuousAt.tendsto.comp (hc a))).sub
      (Real.continuous_negMulLog.continuousAt.tendsto.comp hs)
  apply hm.congr'
  filter_upwards [hsize] with j hj
  exact (weighted_composition_identity (N j) (s j) (counts j) hj).symm

private theorem uniform_entropy {A : Type*} [Fintype A] (q : ℕ)
    (hq : 0<q) (hcard : Fintype.card A=q) (tau : ℝ) :
    (∑ _a : A,Real.negMulLog (tau/q))-Real.negMulLog tau=tau*Real.log q := by
  have hqR : (q : ℝ)≠0 := by exact_mod_cast Nat.ne_of_gt hq
  have hs : (∑ _a : A,(1 : ℝ)/q)=1 := by
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hcard]
    field_simp
  have hp : (∑ _a : A,Real.negMulLog ((1 : ℝ)/q))=Real.log q := by
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hcard,Real.negMulLog,
      one_div,Real.log_inv]
    field_simp
    <;> ring
  have he := entropy_scale tau (fun _ : A=>(1 : ℝ)/q) hs
  simpa only [mul_one_div,hp] using he

private def symmetricJoint (x : ℝ) (a : Letter) : ℝ := if a=0 then 1-x else x/15
private def symmetricMarginal (x : ℝ) (v : MarginalLetter) : ℝ := if v=0 then 1-x else x/3

private theorem joint_total (x : ℝ) : (∑a : Letter,symmetricJoint x a)=1 := by
  rw [show (∑a : Letter,symmetricJoint x a)=
    (Fintype.card Letter : ℝ)*(x/15)+(1-x)-x/15 from sum_special 0 (1-x) (x/15)]
  norm_num [Letter,Fintype.card_prod,ZMod.card]
  <;> ring

private theorem marginal_total (x : ℝ) : (∑v : MarginalLetter,symmetricMarginal x v)=1 := by
  rw [show (∑v : MarginalLetter,symmetricMarginal x v)=
    (Fintype.card MarginalLetter : ℝ)*(x/3)+(1-x)-x/3 from sum_special 0 (1-x) (x/3)]
  norm_num [MarginalLetter,Fintype.card_prod,ZMod.card]
  <;> ring

private theorem joint_entropy (x : ℝ) :
    (∑a : Letter,Real.negMulLog (symmetricJoint x a))=Real.qaryEntropy 16 x := by
  have hs : (∑a : Letter,Real.negMulLog (symmetricJoint x a))=
      Real.negMulLog (1-x)+15*Real.negMulLog (x/15) := by
    simp only [symmetricJoint,apply_ite]
    rw [sum_special]
    norm_num [Letter,Fintype.card_prod,ZMod.card]
    <;> ring
  rw [hs,show x/15=x*(15 : ℝ)⁻¹ by ring,Real.negMulLog_mul]
  rw [Real.qaryEntropy,Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  norm_num only [Int.reduceSub,Int.cast_ofNat]
  simp only [Real.negMulLog,one_div,Real.log_inv]
  ring

private theorem marginal_entropy (x : ℝ) :
    (∑v : MarginalLetter,Real.negMulLog (symmetricMarginal x v))=Real.qaryEntropy 4 x := by
  have hs : (∑v : MarginalLetter,Real.negMulLog (symmetricMarginal x v))=
      Real.negMulLog (1-x)+3*Real.negMulLog (x/3) := by
    simp only [symmetricMarginal,apply_ite]
    rw [sum_special]
    norm_num [MarginalLetter,Fintype.card_prod,ZMod.card]
    <;> ring
  rw [hs,show x/3=x*(3 : ℝ)⁻¹ by ring,Real.negMulLog_mul]
  rw [Real.qaryEntropy,Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  norm_num only [Int.reduceSub,Int.cast_ofNat]
  simp only [Real.negMulLog,one_div,Real.log_inv]
  ring

private theorem joint_profile_entropy (alpha beta : ℝ) (ha : alpha≠0) :
    (∑a : Letter,Real.negMulLog (jointProfile alpha beta a))-Real.negMulLog alpha =
      alpha*Real.qaryEntropy 16 (beta/alpha) := by
  have hf (a : Letter) : jointProfile alpha beta a=alpha*symmetricJoint (beta/alpha) a := by
    by_cases hz : a=0 <;> simp only [jointProfile,symmetricJoint,hz,if_true,if_false]
    all_goals field_simp [ha] <;> ring
  simp_rw [hf]
  rw [entropy_scale alpha _ (joint_total _),joint_entropy]

private theorem marginal_profile_entropy (alpha beta : ℝ) (ha : alpha≠0) :
    (∑v : MarginalLetter,Real.negMulLog (marginalProfile alpha beta v))-Real.negMulLog alpha =
      alpha*Real.qaryEntropy 4 (4*beta/(5*alpha)) := by
  have hf (v : MarginalLetter) : marginalProfile alpha beta v=
      alpha*symmetricMarginal (4*beta/(5*alpha)) v := by
    by_cases hz : v=0 <;> simp only [marginalProfile,symmetricMarginal,hz,if_true,if_false]
    all_goals field_simp [ha] <;> ring
  simp_rw [hf]
  rw [entropy_scale alpha _ (marginal_total _),marginal_entropy]

private theorem eventual_budget_large (N b : ℕ→ℕ) (beta : ℝ) (hN : Tendsto N atTop atTop)
    (hb : Tendsto (fun j=>(b j : ℝ)/(N j : ℝ)) atTop (𝓝 beta)) (hbeta : 0<beta) :
    ∀ᶠ j in atTop,15≤b j := by
  have hm := hb.pos_mul_atTop hbeta (tendsto_natCast_atTop_atTop.comp hN)
  have hbtop : Tendsto (fun j=>(b j : ℝ)) atTop atTop := by
    apply hm.congr'
    filter_upwards [hN.eventually (eventually_ge_atTop 1)] with j hj
    have hn : (N j : ℝ)≠0 := by exact_mod_cast (show N j≠0 by omega)
    field_simp [hn]
    <;> rfl
  filter_upwards [hbtop.eventually (eventually_ge_atTop (15 : ℝ))] with j hj
  exact_mod_cast hj

/-- Actual radiation-table entropy rate, INCLUDING tau=0 and bounded t. -/
theorem radiation_entropy_rate (N t : ℕ→ℕ) (tau : ℝ) (hN : Tendsto N atTop atTop)
    (ht : Tendsto (fun j=>(t j : ℝ)/(N j : ℝ)) atTop (𝓝 tau)) :
    Tendsto (fun j=>(t j : ℝ)/(N j : ℝ)*compositionEntropy (radiationCounts (t j)) (t j))
      atTop (𝓝 (4*tau*Real.log 2)) := by
  have hm := entropy_rate_of_letters N t (fun j=>radiationCounts (t j)) (fun _ : Letter=>tau/16) tau
    (Eventually.of_forall (fun j=>radiation_total (t j)))
    (fun a=>radiation_letter_rate N t tau hN ht a) ht
  have he := uniform_entropy (A:=Letter) 16 (by decide)
    (by simp [Letter,Fintype.card_prod,ZMod.card]) tau
  norm_num only [Nat.cast_ofNat] at he
  dsimp only at hm
  rw [he,log_sixteen_eq_four_log_two] at hm
  convert hm using 1 <;> ring

/-- All rounding and parity edits are paid by the actual letter limits. -/
theorem interior_entropy_rate (N h b : ℕ→ℕ) (tau beta : ℝ) (hN : Tendsto N atTop atTop)
    (hh : Tendsto (fun j=>(h j : ℝ)/(N j : ℝ)) atTop (𝓝 (1-tau)))
    (hb : Tendsto (fun j=>(b j : ℝ)/(N j : ℝ)) atTop (𝓝 beta)) (htau : tau<1)
    (hfracpos : 0<beta/(1-tau)) (hfractop : beta/(1-tau)<15/16) :
    Tendsto (fun j=>(h j : ℝ)/(N j : ℝ)*compositionEntropy (interiorCounts (h j) (b j)) (h j))
      atTop (𝓝 ((1-tau)*Real.qaryEntropy 16 (beta/(1-tau)))) := by
  have ha : 0<1-tau := sub_pos.mpr htau
  have hbpos : 0<beta := by
    have h := (lt_div_iff₀ ha).mp hfracpos
    simpa only [zero_mul] using h
  have hba : beta<1-tau := by
    have h := (div_lt_iff₀ ha).mp hfractop
    nlinarith
  have hs : ∀ᶠ j in atTop,(∑a : Letter,interiorCounts (h j) (b j) a)=h j := by
    filter_upwards [eventual_budget_large N b beta hN hb hbpos,
      eventual_budget_fits N h b (1-tau) beta hh hb hba] with j hj hfit
    exact (interior_totals (h j) (b j) hj hfit).1
  have hm := entropy_rate_of_letters N h (fun j=>interiorCounts (h j) (b j))
    (jointProfile (1-tau) beta) (1-tau) hs
    (fun a=>interior_letter_rate N h b (1-tau) beta hN hh hb hba a) hh
  rwa [joint_profile_entropy (1-tau) beta (ne_of_gt ha)] at hm

/-- EACH actual X/Z/X+Z pushed radiation table, with no positive-tau premise. -/
theorem projected_radiation_entropy_rate (a : Fin 3) (N t : ℕ→ℕ) (tau : ℝ)
    (hN : Tendsto N atTop atTop)
    (ht : Tendsto (fun j=>(t j : ℝ)/(N j : ℝ)) atTop (𝓝 tau)) :
    Tendsto (fun j=>(t j : ℝ)/(N j : ℝ)*
      compositionEntropy (projectedCounts a (radiationCounts (t j))) (t j))
      atTop (𝓝 (2*tau*Real.log 2)) := by
  have hs : ∀j,(∑v : MarginalLetter,projectedCounts a (radiationCounts (t j)) v)=t j := by
    intro j
    rw [projected_counts_total,radiation_total]
  have hm := entropy_rate_of_letters N t (fun j=>projectedCounts a (radiationCounts (t j)))
    (fun _ : MarginalLetter=>tau/4) tau (Eventually.of_forall hs)
    (fun v=>projected_radiation_letter_rate a v N t tau hN ht) ht
  have he := uniform_entropy (A:=MarginalLetter) 4 (by decide)
    (by simp [MarginalLetter,Fintype.card_prod,ZMod.card]) tau
  norm_num only [Nat.cast_ofNat] at he
  dsimp only at hm
  rw [he,log_four_eq_two_log_two] at hm
  convert hm using 1 <;> ring

/-- Each projection has the DERIVED nonzero mass 4 beta/(5(1-tau));
the actual repaired tables, rather than ideal independent rows, are used. -/
theorem projected_interior_entropy_rate (a : Fin 3) (N h b : ℕ→ℕ) (tau beta : ℝ)
    (hN : Tendsto N atTop atTop)
    (hh : Tendsto (fun j=>(h j : ℝ)/(N j : ℝ)) atTop (𝓝 (1-tau)))
    (hb : Tendsto (fun j=>(b j : ℝ)/(N j : ℝ)) atTop (𝓝 beta)) (htau : tau<1)
    (hfracpos : 0<beta/(1-tau)) (hfractop : beta/(1-tau)<15/16) :
    Tendsto (fun j=>(h j : ℝ)/(N j : ℝ)*
      compositionEntropy (projectedCounts a (interiorCounts (h j) (b j))) (h j))
      atTop (𝓝 ((1-tau)*Real.qaryEntropy 4 (4*beta/(5*(1-tau))))) := by
  have ha : 0<1-tau := sub_pos.mpr htau
  have hbpos : 0<beta := by
    have h := (lt_div_iff₀ ha).mp hfracpos
    simpa only [zero_mul] using h
  have hba : beta<1-tau := by
    have h := (div_lt_iff₀ ha).mp hfractop
    nlinarith
  have hs : ∀ᶠ j in atTop,(∑v : MarginalLetter,
      projectedCounts a (interiorCounts (h j) (b j)) v)=h j := by
    filter_upwards [eventual_budget_large N b beta hN hb hbpos,
      eventual_budget_fits N h b (1-tau) beta hh hb hba] with j hj hfit
    rw [projected_counts_total]
    exact (interior_totals (h j) (b j) hj hfit).1
  have hm := entropy_rate_of_letters N h (fun j=>projectedCounts a (interiorCounts (h j) (b j)))
    (marginalProfile (1-tau) beta) (1-tau) hs
    (fun v=>projected_interior_letter_rate a v N h b (1-tau) beta hN hh hb hba) hh
  rwa [marginal_profile_entropy (1-tau) beta (ne_of_gt ha)] at hm

end SixBirdsBH.Limits.OptimizedBudget.PairType


