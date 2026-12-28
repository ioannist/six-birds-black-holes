import SixBirdsBH.Limits.OptimizedBudget.TupleTypeFibers
import SixBirdsBH.Limits.OptimizedBudget.RadialProjectionEntropy
import SixBirdsBH.Limits.OptimizedBudget.WordTypeEntropy
import SixBirdsBH.Limits.OptimizedBudget.VolumeRate
import SixBirdsBH.Limits.OptimizedBudget.TupleProfileRoot

/-! Actual rounded/edited tuple histogram and WordType logarithmic rates.
Every letter limit, every fixed-rank projected radial law and every vanishing
polynomial error is earned. No mean, cardinality-rate, entropy-rate or physical
independent-row law is supplied. Empty radiation and rank-zero outputs remain. -/
noncomputable section
open scoped BigOperators Topology
open Filter
namespace SixBirdsBH.Limits.OptimizedBudget.TupleTypeRates
attribute [local instance] Classical.propDecidable
open TupleSupport TupleType TupleTypeFibers RadialProjectionEntropy
private theorem remainder_rate (N x : ℕ→ℕ) (q : ℕ) (hq : 0 < q)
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

private theorem quotient_rate (N x : ℕ→ℕ) (q : ℕ) (hq : 0 < q) (xi : ℝ)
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
    change (x j : ℝ)/(N j : ℝ)-1/(N j : ℝ) ≤ ((x j-1 : ℕ) : ℝ)/(N j : ℝ)
    rw [←sub_div]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    have h : x j ≤ (x j-1)+1 := by omega
    have hR : (x j : ℝ) ≤ ((x j-1 : ℕ) : ℝ)+1 := by exact_mod_cast h
    linarith
  · intro j
    exact div_le_div_of_nonneg_right
      (show ((x j-1 : ℕ) : ℝ) ≤ (x j : ℝ) by exact_mod_cast Nat.sub_le (x j) 1)
      (Nat.cast_nonneg _)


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


private theorem word_type_log_bounds {T A : Type*} [Fintype T] [DecidableEq T]
    [Fintype A] [DecidableEq A] (c : A → ℕ) (hc : (∑ a,c a)=Fintype.card T) :
    (Fintype.card T : ℝ)*compositionEntropy c (Fintype.card T)-
        (Fintype.card A : ℝ)*Real.log ((Fintype.card T : ℝ)+1) ≤ Real.log (Fintype.card (WordType T c) : ℝ) ∧
    Real.log (Fintype.card (WordType T c) : ℝ) ≤ (Fintype.card T : ℝ)*compositionEntropy c (Fintype.card T) := by
  have hpos : (0 : ℝ) < Fintype.card (WordType T c) := by
    exact_mod_cast Fintype.card_pos_iff.mpr (word_type_nonempty (T:=T) c hc)
  have hd : (0 : ℝ) < (Fintype.card T : ℝ)+1 := by positivity
  have hs := word_type_entropy_bounds (T:=T) c hc
  have hl := Real.log_le_log (div_pos (Real.exp_pos _) (pow_pos hd _)) hs.1
  have hu := Real.log_le_log hpos hs.2
  rw [Real.log_div (Real.exp_ne_zero _) (pow_ne_zero _ (ne_of_gt hd)),
    Real.log_exp,Real.log_pow] at hl
  rw [Real.log_exp] at hu
  exact ⟨hl,hu⟩


def rowCount (m : ℕ) (quantum : Bool) : ℕ := if quantum then 2*m else m

def actualInterior (m : ℕ) (quantum : Bool) (h b : ℕ) : Letter (rowCount m quantum)→ℕ := by
  cases quantum
  · exact interiorBase m h b
  · exact quantumCounts m h b

def jointProfile (ell : ℕ) (alpha beta : ℝ) (a : Letter ell) : ℝ :=
  if a=0 then alpha-beta else beta/((4 : ℝ)^ell-1)

def mixtureWeight (ell : ℕ) (alpha beta : ℝ) : ℝ := beta/(alpha*(1-1/(4 : ℝ)^ell))

def wordCard (m : ℕ) (quantum : Bool) (T U : Type*) [Fintype T] [DecidableEq T]
    [Fintype U] [DecidableEq U] (b : ℕ) : ℕ :=
  Fintype.card (WordType T (actualInterior m quantum (Fintype.card T) b))*
    Fintype.card (WordType U (radiationCounts (rowCount m quantum) (Fintype.card U)))

def projectedWordCard (m : ℕ) (quantum : Bool) {s : ℕ}
    (L : Matrix (Fin s) (Fin (rowCount m quantum)) (ZMod 2))
    (T U : Type*) [Fintype T] [DecidableEq T] [Fintype U] [DecidableEq U] (b : ℕ) : ℕ :=
  Fintype.card (WordType T (projectedCounts L (actualInterior m quantum (Fintype.card T) b)))*
    Fintype.card (WordType U (projectedCounts L (radiationCounts (rowCount m quantum) (Fintype.card U))))

private theorem row_positive (m : ℕ) (hm : 0 < m) (quantum : Bool) : 0 < rowCount m quantum := by
  cases quantum <;> simp only [rowCount,Bool.false_eq_true,ite_false,ite_true] <;> omega

private theorem alphabet_gt_one (ell : ℕ) (hell : 0 < ell) : (1 : ℝ) < (4 : ℝ)^ell := by
  exact one_lt_pow₀ (by norm_num) (by omega)

private theorem first_ne_zero (ell : ℕ) (hell : 0 < ell) : firstX ell≠0 := by
  intro h
  have he := congrArg (fun a : Letter ell=>(a ⟨0,hell⟩).1) h
  simpa [firstX] using he

private theorem eventual_fits (N h b : ℕ→ℕ) (alpha beta : ℝ)
    (hh : Tendsto (fun j=>(h j : ℝ)/(N j : ℝ)) atTop (𝓝 alpha))
    (hb : Tendsto (fun j=>(b j : ℝ)/(N j : ℝ)) atTop (𝓝 beta)) (hba : beta < alpha) :
    ∀ᶠ j in atTop,b j ≤ h j := by
  filter_upwards [(hh.sub hb).eventually (lt_mem_nhds (sub_pos.mpr hba))] with j hj
  by_contra hn
  have he := div_le_div_of_nonneg_right
    (show (h j : ℝ) ≤ b j by exact_mod_cast (Nat.lt_of_not_ge hn).le) (Nat.cast_nonneg (α:=ℝ) (N j))
  linarith

private theorem eventual_large (N b : ℕ→ℕ) (beta : ℝ) (hN : Tendsto N atTop atTop)
    (hb : Tendsto (fun j=>(b j : ℝ)/(N j : ℝ)) atTop (𝓝 beta)) (hbeta : 0 < beta) (c : ℕ) :
    ∀ᶠ j in atTop,c ≤ b j := by
  have hm := hb.pos_mul_atTop hbeta (tendsto_natCast_atTop_atTop.comp hN)
  have ht : Tendsto (fun j=>(b j : ℝ)) atTop atTop := by
    apply hm.congr'
    filter_upwards [hN.eventually_ge_atTop 1] with j hj
    have hn : (N j : ℝ)≠0 := by exact_mod_cast (show N j≠0 by omega)
    dsimp only [Function.comp_apply]
    field_simp [hn]
  filter_upwards [ht.eventually_ge_atTop (c : ℝ)] with j hj
  exact_mod_cast hj

/-- Every remainder is bounded uniformly; no growing radiation assumption. -/
theorem radiation_letter_rate (ell : ℕ) (N t : ℕ→ℕ) (tau : ℝ)
    (hN : Tendsto N atTop atTop)
    (ht : Tendsto (fun j=>(t j : ℝ)/(N j : ℝ)) atTop (𝓝 tau)) (a : Letter ell) :
    Tendsto (fun j=>(radiationCounts ell (t j) a : ℝ)/(N j : ℝ))
      atTop (𝓝 (tau/(4 : ℝ)^ell)) := by
  have hq := quotient_rate N t (4^ell) (by positivity) tau hN ht
  have hr := remainder_rate N t (4^ell) (by positivity) hN
  by_cases ha : a=0
  · simpa only [radiationCounts,if_pos ha,Nat.cast_add,add_div,add_zero,Nat.cast_pow,Nat.cast_ofNat] using hq.add hr
  · simpa only [radiationCounts,if_neg ha,Nat.add_zero,Nat.cast_pow,Nat.cast_ofNat] using hq

private theorem base_letter_rate (ell : ℕ) (hell : 0 < ell) (N h b : ℕ→ℕ)
    (alpha beta : ℝ) (hN : Tendsto N atTop atTop)
    (hh : Tendsto (fun j=>(h j : ℝ)/(N j : ℝ)) atTop (𝓝 alpha))
    (hb : Tendsto (fun j=>(b j : ℝ)/(N j : ℝ)) atTop (𝓝 beta)) (hba : beta < alpha)
    (a : Letter ell) : Tendsto (fun j=>(interiorBase ell (h j) (b j) a : ℝ)/(N j : ℝ))
      atTop (𝓝 (jointProfile ell alpha beta a)) := by
  have hd : 0 < (4 : ℕ)^ell-1 := by
    have he := alphabet_gt_one ell hell
    have he' : (1 : ℕ) < 4^ell := by exact_mod_cast he
    omega
  have hcast : ((4^ell-1 : ℕ) : ℝ)=(4 : ℝ)^ell-1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ (4 : ℕ)^ell)]
    norm_num
  have hq := quotient_rate N b (4^ell-1) hd beta hN hb
  rw [hcast] at hq
  have hr := remainder_rate N b (4^ell-1) hd hN
  by_cases ha : a=0
  · have hm := hh.sub hb
    simp only [jointProfile,if_pos ha]
    apply hm.congr'
    filter_upwards [eventual_fits N h b alpha beta hh hb hba] with j hj
    simp only [interiorBase,if_pos ha,show a≠firstX ell from fun h=>first_ne_zero ell hell (h.symm.trans ha),
      if_false,Nat.add_zero,Nat.cast_sub hj,sub_div,jointProfile,if_pos ha]
  · by_cases hf : a=firstX ell
    · simpa only [interiorBase,if_neg ha,if_pos hf,Nat.cast_add,add_div,jointProfile,if_neg ha,add_zero] using hq.add hr
    · simpa only [interiorBase,if_neg ha,if_neg hf,Nat.add_zero,jointProfile,if_neg ha] using hq

/-- The fixed m quantum unit edits cost at most one count at each atom;
the literal Nat subtraction is paid even before b is large enough. -/
theorem interior_letter_rate (m : ℕ) (hm : 0 < m) (quantum : Bool) (N h b : ℕ→ℕ)
    (alpha beta : ℝ) (hN : Tendsto N atTop atTop)
    (hh : Tendsto (fun j=>(h j : ℝ)/(N j : ℝ)) atTop (𝓝 alpha))
    (hb : Tendsto (fun j=>(b j : ℝ)/(N j : ℝ)) atTop (𝓝 beta)) (hba : beta < alpha)
    (a : Letter (rowCount m quantum)) :
    Tendsto (fun j=>(actualInterior m quantum (h j) (b j) a : ℝ)/(N j : ℝ))
      atTop (𝓝 (jointProfile (rowCount m quantum) alpha beta a)) := by
  cases quantum
  · exact base_letter_rate m hm N h b alpha beta hN hh hb hba a
  · have hbase := base_letter_rate (2*m) (by omega) N h b alpha beta hN hh hb hba a
    have hone : Tendsto (fun j=>(1 : ℝ)/(N j : ℝ)) atTop (𝓝 0) := by
      simpa only [one_div] using tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hN)
    by_cases hs : a∈sourceLetters m <;> by_cases he : a∈editedLetters m
    · simpa only [actualInterior,quantumCounts,if_pos hs,if_pos he,Nat.cast_add,Nat.cast_one,add_div,add_zero] using
        (sub_one_rate N (fun j=>interiorBase (2*m) (h j) (b j) a) _ hN hbase).add hone
    · simpa only [actualInterior,quantumCounts,if_pos hs,if_neg he,Nat.add_zero] using
        sub_one_rate N (fun j=>interiorBase (2*m) (h j) (b j) a) _ hN hbase
    · simpa only [actualInterior,quantumCounts,if_neg hs,if_pos he,Nat.sub_zero,Nat.cast_add,Nat.cast_one,add_div,add_zero] using hbase.add hone
    · simpa only [actualInterior,quantumCounts,if_neg hs,if_neg he,Nat.sub_zero,Nat.add_zero] using hbase

private theorem actual_total (m : ℕ) (hm : 0 < m) (quantum : Bool) (h b : ℕ)
    (hb : 4^(rowCount m quantum)-1 ≤ b) (hbh : b ≤ h) :
    (∑a,actualInterior m quantum h b a)=h := by
  cases quantum
  · exact classical_interior_total m h b hm hbh
  · exact quantum_interior_total m h b hm hb hbh

private theorem mixture_bounds (ell : ℕ) (hell : 0 < ell) (alpha beta : ℝ)
    (ha : 0 < alpha) (hb : 0 ≤ beta) (htop : beta < (1-1/(4 : ℝ)^ell)*alpha) :
    0 ≤ mixtureWeight ell alpha beta ∧ mixtureWeight ell alpha beta ≤ 1 := by
  have hp : 0 < 1-1/(4 : ℝ)^ell := sub_pos.mpr ((div_lt_one (by positivity)).mpr (alphabet_gt_one ell hell))
  have hd : 0 < alpha*(1-1/(4 : ℝ)^ell) := mul_pos ha hp
  exact ⟨div_nonneg hb hd.le,((div_lt_one hd).mpr (by nlinarith)).le⟩

private theorem profile_radial (ell : ℕ) (hell : 0 < ell) (alpha beta : ℝ) (ha : 0 < alpha)
    (hy0 : 0 ≤ mixtureWeight ell alpha beta) (hy1 : mixtureWeight ell alpha beta ≤ 1) (a : Letter ell) :
    jointProfile ell alpha beta a=alpha*(radialLaw ell (mixtureWeight ell alpha beta) hy0 hy1).mass a := by
  have hq : (4 : ℝ)^ell≠0 := by positivity
  have hqm : (4 : ℝ)^ell-1≠0 := ne_of_gt (sub_pos.mpr (alphabet_gt_one ell hell))
  unfold jointProfile radialLaw mixtureWeight
  by_cases hz : a=0 <;> simp only [hz,if_true,if_false,mul_one,mul_zero,zero_add]
  all_goals field_simp [ne_of_gt ha,hq,hqm] <;> ring

private theorem mass_entropy {A : Type*} [Fintype A] (p : FiniteLaw A) :
    (∑a,Real.negMulLog (p.mass a))=p.entropy := by
  simp only [FiniteLaw.entropy,Real.negMulLog,neg_mul,Finset.sum_neg_distrib]

private theorem entropy_rate_of_law {A : Type*} [Fintype A] (N t : ℕ→ℕ) (counts : ℕ→A→ℕ)
    (law : FiniteLaw A) (sigma : ℝ)
    (hs : ∀ᶠ j in atTop,(∑a,counts j a)=t j)
    (hc : ∀a,Tendsto (fun j=>(counts j a : ℝ)/(N j : ℝ)) atTop (𝓝 (sigma*law.mass a)))
    (ht : Tendsto (fun j=>(t j : ℝ)/(N j : ℝ)) atTop (𝓝 sigma)) :
    Tendsto (fun j=>(t j : ℝ)/(N j : ℝ)*compositionEntropy (counts j) (t j))
      atTop (𝓝 (sigma*law.entropy)) := by
  have hm := entropy_rate_of_letters N t counts (fun a=>sigma*law.mass a) sigma hs hc ht
  rw [entropy_scale sigma law.mass law.total,mass_entropy] at hm
  exact hm

private theorem word_log_rate_of_law {A : Type*} [Fintype A] [DecidableEq A]
    (T : ℕ→Type*) [∀j,Fintype (T j)] [∀j,DecidableEq (T j)]
    (N : ℕ→ℕ) (counts : ℕ→A→ℕ) (law : FiniteLaw A) (sigma : ℝ)
    (hN : Tendsto N atTop atTop) (hle : ∀j,Fintype.card (T j) ≤ N j)
    (hs : ∀ᶠ j in atTop,(∑a,counts j a)=Fintype.card (T j))
    (hc : ∀a,Tendsto (fun j=>(counts j a : ℝ)/(N j : ℝ)) atTop (𝓝 (sigma*law.mass a)))
    (ht : Tendsto (fun j=>(Fintype.card (T j) : ℝ)/(N j : ℝ)) atTop (𝓝 sigma)) :
    Tendsto (fun j=>Real.log (Fintype.card (WordType (T j) (counts j)) : ℝ)/(N j : ℝ))
      atTop (𝓝 (sigma*law.entropy)) := by
  have hmain := entropy_rate_of_law N (fun j=>Fintype.card (T j)) counts law sigma hs hc ht
  have hpoly := (polynomial_log_rate N (fun j=>Fintype.card (T j)) hN hle).const_mul (Fintype.card A : ℝ)
  have hbound : ∀ᶠ j in atTop,
      (Fintype.card (T j) : ℝ)/(N j : ℝ)*compositionEntropy (counts j) (Fintype.card (T j))-
        (Fintype.card A : ℝ)*(Real.log ((Fintype.card (T j) : ℝ)+1)/(N j : ℝ)) ≤ Real.log (Fintype.card (WordType (T j) (counts j)) : ℝ)/(N j : ℝ) ∧
      Real.log (Fintype.card (WordType (T j) (counts j)) : ℝ)/(N j : ℝ) ≤ (Fintype.card (T j) : ℝ)/(N j : ℝ)*compositionEntropy (counts j) (Fintype.card (T j)) := by
    filter_upwards [hs] with j hj
    have hb := word_type_log_bounds (T:=T j) (counts j) hj
    constructor
    · convert div_le_div_of_nonneg_right hb.1 (Nat.cast_nonneg (α:=ℝ) (N j)) using 1 <;> ring
    · convert div_le_div_of_nonneg_right hb.2 (Nat.cast_nonneg (α:=ℝ) (N j)) using 1 <;> ring
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa only [sub_zero,mul_zero] using hmain.sub hpoly) hmain
    (hbound.mono (fun _ h=>h.1)) (hbound.mono (fun _ h=>h.2))

private def projectionLinear {ell s : ℕ} (L : Matrix (Fin s) (Fin ell) (ZMod 2)) :
    Letter ell→ₗ[ZMod 2] Letter s := rowProjection L.mulVecLin

private theorem projection_linear_apply {ell s : ℕ} (L : Matrix (Fin s) (Fin ell) (ZMod 2))
    (a : Letter ell) : projectionLinear L a=letterProjection L a := by
  funext i
  apply Prod.ext
  · change (∑j,L i j*(a j).1)=(LinearMap.fst (ZMod 2) (ZMod 2) (ZMod 2)) (∑j,L i j • a j)
    simp only [map_sum,map_smul,LinearMap.fst_apply,smul_eq_mul,RingHom.id_apply]
  · change (∑j,L i j*(a j).2)=(LinearMap.snd (ZMod 2) (ZMod 2) (ZMod 2)) (∑j,L i j • a j)
    simp only [map_sum,map_smul,LinearMap.snd_apply,smul_eq_mul,RingHom.id_apply]

private theorem projection_surjective {ell s : ℕ} (L : Matrix (Fin s) (Fin ell) (ZMod 2))
    (hL : L.rank=s) : Function.Surjective (projectionLinear L) := by
  have hs : Function.Surjective L.mulVecLin := by
    apply LinearMap.range_eq_top.mp
    apply Submodule.eq_top_of_finrank_eq
    change L.rank=Module.finrank (ZMod 2) (Fin s→ZMod 2)
    simpa only [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] using hL
  exact row_projection_surjective L.mulVecLin hs

private theorem projected_rate {ell s : ℕ} (L : Matrix (Fin s) (Fin ell) (ZMod 2))
    (N : ℕ→ℕ) (counts : ℕ→Letter ell→ℕ) (law : FiniteLaw (Letter ell)) (sigma : ℝ)
    (hc : ∀a,Tendsto (fun j=>(counts j a : ℝ)/(N j : ℝ)) atTop (𝓝 (sigma*law.mass a)))
    (v : Letter s) : Tendsto (fun j=>(projectedCounts L (counts j) v : ℝ)/(N j : ℝ))
      atTop (𝓝 (sigma*(law.push (letterProjection L)).mass v)) := by
  have hm := tendsto_finset_sum Finset.univ
    (fun (a : {a : Letter ell // letterProjection L a=v}) _=>hc a.val)
  have he : (∑a : {a : Letter ell // letterProjection L a=v},sigma*law.mass a.val)=
      sigma*(law.push (letterProjection L)).mass v := by
    rw [←Finset.mul_sum]
    congr 1
    change (∑a : {a : Letter ell // letterProjection L a=v},law.mass a.val)=
      ∑a : Letter ell,if letterProjection L a=v then law.mass a else 0
    rw [←Finset.sum_filter]
    simpa only [Finset.subtype_univ] using
      (Finset.sum_subtype_eq_sum_filter (s:=Finset.univ)
        (p:=fun a : Letter ell=>letterProjection L a=v) law.mass)
  rw [he] at hm
  simpa only [projectedCounts,Nat.cast_sum,Finset.sum_div] using hm

private theorem push_radial {ell s : ℕ} (L : Matrix (Fin s) (Fin ell) (ZMod 2))
    (hL : L.rank=s) (y : ℝ) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    (radialLaw ell y hy0 hy1).push (letterProjection L)=radialLaw s y hy0 hy1 := by
  have he : (projectionLinear L : Letter ell→Letter s)=letterProjection L := funext (projection_linear_apply L)
  rw [←he]
  exact radial_projection_law (projectionLinear L) (projection_surjective L hL) y hy0 hy1

private theorem uniform_radial_entropy (s : ℕ) : (radialLaw s 1 (by norm_num) le_rfl).entropy=Real.log ((4 : ℝ)^s) := by
  rw [←mass_entropy]
  have he (a : Letter s) : (radialLaw s 1 (by norm_num) le_rfl).mass a=1/(4 : ℝ)^s := by simp [radialLaw]
  simp_rw [he]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,letter_card,Nat.cast_pow,Nat.cast_ofNat,
    Real.negMulLog,one_div,Real.log_inv]
  field_simp
  <;> ring

private theorem projected_radial_entropy (ell s : ℕ) (alpha beta : ℝ)
    (hy0 : 0 ≤ mixtureWeight ell alpha beta) (hy1 : mixtureWeight ell alpha beta ≤ 1) :
    (radialLaw s (mixtureWeight ell alpha beta) hy0 hy1).entropy=
      Real.qaryEntropy (4^s) (((1-1/(4 : ℝ)^s)/(1-1/(4 : ℝ)^ell))*(beta/alpha)) := by
  rw [radial_law_entropy,closed_entropy_qary]
  congr 1
  simp only [mixtureWeight,div_eq_mul_inv,mul_inv_rev]
  ring

private theorem join_word_log_rates {A : Type*} [Fintype A] [DecidableEq A]
    (T U : ℕ→Type*) [∀j,Fintype (T j)] [∀j,DecidableEq (T j)]
    [∀j,Fintype (U j)] [∀j,DecidableEq (U j)]
    (N : ℕ→ℕ) (c d : ℕ→A→ℕ) (LC LR : ℝ)
    (hc : ∀ᶠ j in atTop,(∑a,c j a)=Fintype.card (T j))
    (hd : ∀ᶠ j in atTop,(∑a,d j a)=Fintype.card (U j))
    (hC : Tendsto (fun j=>Real.log (Fintype.card (WordType (T j) (c j)) : ℝ)/(N j : ℝ)) atTop (𝓝 LC))
    (hR : Tendsto (fun j=>Real.log (Fintype.card (WordType (U j) (d j)) : ℝ)/(N j : ℝ)) atTop (𝓝 LR)) :
    Tendsto (fun j=>Real.log ((Fintype.card (WordType (T j) (c j))*
      Fintype.card (WordType (U j) (d j)) : ℕ) : ℝ)/(N j : ℝ)) atTop (𝓝 (LC+LR)) := by
  apply (hC.add hR).congr'
  filter_upwards [hc,hd] with j hj hk
  have hp : (0 : ℝ) < Fintype.card (WordType (T j) (c j)) := by
    exact_mod_cast Fintype.card_pos_iff.mpr (word_type_nonempty (c j) hj)
  have hq : (0 : ℝ) < Fintype.card (WordType (U j) (d j)) := by
    exact_mod_cast Fintype.card_pos_iff.mpr (word_type_nonempty (d j) hk)
  rw [Nat.cast_mul,Real.log_mul (ne_of_gt hp) (ne_of_gt hq),add_div]

universe u
variable (T U : ℕ→Type u) [∀j,Fintype (T j)] [∀j,DecidableEq (T j)]
  [∀j,Fintype (U j)] [∀j,DecidableEq (U j)]

/-- Actual rounded/edited table cardinal rates, on ANY two finite wire blocks.
quantum=false is the isotropic m-row table; true is the hyperbolic 2m-row table. -/
theorem word_card_log_rate (m : ℕ) (hm : 0 < m) (quantum : Bool) (N b : ℕ→ℕ)
    (tau beta : ℝ) (hN : Tendsto N atTop atTop)
    (hTle : ∀j,Fintype.card (T j) ≤ N j) (hUle : ∀j,Fintype.card (U j) ≤ N j)
    (ht : Tendsto (fun j=>(Fintype.card (U j) : ℝ)/(N j : ℝ)) atTop (𝓝 tau))
    (hh : Tendsto (fun j=>(Fintype.card (T j) : ℝ)/(N j : ℝ)) atTop (𝓝 (1-tau)))
    (hb : Tendsto (fun j=>(b j : ℝ)/(N j : ℝ)) atTop (𝓝 beta))
    (htau : tau < 1) (hbeta : 0 < beta) (hcap : beta < tupleProfileCap (rowCount m quantum) tau) :
    Tendsto (fun j=>Real.log (wordCard m quantum (T j) (U j) (b j) : ℝ)/(N j : ℝ)) atTop
      (𝓝 (2*(rowCount m quantum : ℝ)*tau*Real.log 2+
        (1-tau)*Real.qaryEntropy (4^(rowCount m quantum)) (beta/(1-tau)))) := by
  let ell := rowCount m quantum
  have hell := row_positive m hm quantum
  have ha : 0 < 1-tau := sub_pos.mpr htau
  have hba : beta < 1-tau := by
    have hi : 0 < 1/(4 : ℝ)^ell := by positivity
    unfold tupleProfileCap at hcap
    nlinarith
  have hy := mixture_bounds ell hell (1-tau) beta ha hbeta.le hcap
  let law := radialLaw ell (mixtureWeight ell (1-tau) beta) hy.1 hy.2
  have hs : ∀ᶠ j in atTop,(∑a,actualInterior m quantum (Fintype.card (T j)) (b j) a)=Fintype.card (T j) := by
    filter_upwards [eventual_large N b beta hN hb hbeta (4^ell-1),
      eventual_fits N (fun j=>Fintype.card (T j)) b (1-tau) beta hh hb hba] with j hj hk
    exact actual_total m hm quantum _ _ hj hk
  have hc (a : Letter ell) : Tendsto (fun j=>(actualInterior m quantum (Fintype.card (T j)) (b j) a : ℝ)/(N j : ℝ))
      atTop (𝓝 ((1-tau)*law.mass a)) := by
    have he := interior_letter_rate m hm quantum N (fun j=>Fintype.card (T j)) b (1-tau) beta hN hh hb hba a
    rwa [profile_radial ell hell (1-tau) beta ha hy.1 hy.2 a] at he
  have hI := word_log_rate_of_law T N _ law (1-tau) hN hTle hs hc hh
  have hrad (a : Letter ell) : Tendsto (fun j=>(radiationCounts ell (Fintype.card (U j)) a : ℝ)/(N j : ℝ))
      atTop (𝓝 (tau*(radialLaw ell 1 (by norm_num) le_rfl).mass a)) := by
    simpa only [radialLaw,sub_self,zero_mul,zero_add,mul_one_div] using radiation_letter_rate ell N
      (fun j=>Fintype.card (U j)) tau hN ht a
  have hrs : ∀ᶠ j in atTop,(∑a,radiationCounts ell (Fintype.card (U j)) a)=Fintype.card (U j) :=
    Eventually.of_forall (fun j=>radiation_total ell _)
  have hR := word_log_rate_of_law U N _ (radialLaw ell 1 (by norm_num) le_rfl) tau hN hUle hrs hrad ht
  have hJ := join_word_log_rates T U N _ _ _ _ hs hrs hI hR
  have hE : law.entropy=Real.qaryEntropy (4^ell) (beta/(1-tau)) := by
    rw [show law=radialLaw ell (mixtureWeight ell (1-tau) beta) hy.1 hy.2 from rfl,
      projected_radial_entropy ell ell]
    congr 1
    have hp : (1-1/(4 : ℝ)^ell)≠0 := ne_of_gt (sub_pos.mpr ((div_lt_one (by positivity)).mpr (alphabet_gt_one ell hell)))
    rw [div_self hp,one_mul]
  rw [hE,uniform_radial_entropy,Real.log_pow,log_four_eq_two_log_two] at hJ
  convert hJ using 1
  congr 1
  dsimp only [ell]
  ring

/-- EVERY full-row-rank projection, including s=0, has its calibrated radial
rate. The SAME L acts on local X and Z; no output-uniformity premise is supplied. -/
theorem projected_word_card_log_rate (m : ℕ) (hm : 0 < m) (quantum : Bool) {s : ℕ}
    (L : Matrix (Fin s) (Fin (rowCount m quantum)) (ZMod 2)) (hL : L.rank=s) (N b : ℕ→ℕ)
    (tau beta : ℝ) (hN : Tendsto N atTop atTop)
    (hTle : ∀j,Fintype.card (T j) ≤ N j) (hUle : ∀j,Fintype.card (U j) ≤ N j)
    (ht : Tendsto (fun j=>(Fintype.card (U j) : ℝ)/(N j : ℝ)) atTop (𝓝 tau))
    (hh : Tendsto (fun j=>(Fintype.card (T j) : ℝ)/(N j : ℝ)) atTop (𝓝 (1-tau)))
    (hb : Tendsto (fun j=>(b j : ℝ)/(N j : ℝ)) atTop (𝓝 beta))
    (htau : tau < 1) (hbeta : 0 < beta) (hcap : beta < tupleProfileCap (rowCount m quantum) tau) :
    Tendsto (fun j=>Real.log (projectedWordCard m quantum L (T j) (U j) (b j) : ℝ)/(N j : ℝ)) atTop
      (𝓝 (2*(s : ℝ)*tau*Real.log 2+(1-tau)*Real.qaryEntropy (4^s)
        (((1-1/(4 : ℝ)^s)/(1-1/(4 : ℝ)^(rowCount m quantum)))*(beta/(1-tau))))) := by
  let ell := rowCount m quantum
  have hell := row_positive m hm quantum
  have ha : 0 < 1-tau := sub_pos.mpr htau
  have hba : beta < 1-tau := by
    have hi : 0 < 1/(4 : ℝ)^ell := by positivity
    unfold tupleProfileCap at hcap
    nlinarith
  have hy := mixture_bounds ell hell (1-tau) beta ha hbeta.le hcap
  let law := radialLaw ell (mixtureWeight ell (1-tau) beta) hy.1 hy.2
  let plaw := radialLaw s (mixtureWeight ell (1-tau) beta) hy.1 hy.2
  have hs0 : ∀ᶠ j in atTop,(∑a,actualInterior m quantum (Fintype.card (T j)) (b j) a)=Fintype.card (T j) := by
    filter_upwards [eventual_large N b beta hN hb hbeta (4^ell-1),
      eventual_fits N (fun j=>Fintype.card (T j)) b (1-tau) beta hh hb hba] with j hj hk
    exact actual_total m hm quantum _ _ hj hk
  have hs : ∀ᶠ j in atTop,(∑v,projectedCounts L (actualInterior m quantum (Fintype.card (T j)) (b j)) v)=Fintype.card (T j) := by
    filter_upwards [hs0] with j hj
    rw [projected_counts_total,hj]
  have hc0 (a : Letter ell) : Tendsto (fun j=>(actualInterior m quantum (Fintype.card (T j)) (b j) a : ℝ)/(N j : ℝ))
      atTop (𝓝 ((1-tau)*law.mass a)) := by
    have he := interior_letter_rate m hm quantum N (fun j=>Fintype.card (T j)) b (1-tau) beta hN hh hb hba a
    rwa [profile_radial ell hell (1-tau) beta ha hy.1 hy.2 a] at he
  have hc (v : Letter s) : Tendsto (fun j=>(projectedCounts L (actualInterior m quantum (Fintype.card (T j)) (b j)) v : ℝ)/(N j : ℝ))
      atTop (𝓝 ((1-tau)*plaw.mass v)) := by
    have he := projected_rate L N _ law (1-tau) hc0 v
    rwa [push_radial L hL] at he
  have hI := word_log_rate_of_law T N _ plaw (1-tau) hN hTle hs hc hh
  have hrad0 (a : Letter ell) : Tendsto (fun j=>(radiationCounts ell (Fintype.card (U j)) a : ℝ)/(N j : ℝ))
      atTop (𝓝 (tau*(radialLaw ell 1 (by norm_num) le_rfl).mass a)) := by
    simpa only [radialLaw,sub_self,zero_mul,zero_add,mul_one_div] using radiation_letter_rate ell N
      (fun j=>Fintype.card (U j)) tau hN ht a
  have hrad (v : Letter s) : Tendsto (fun j=>(projectedCounts L (radiationCounts ell (Fintype.card (U j))) v : ℝ)/(N j : ℝ))
      atTop (𝓝 (tau*(radialLaw s 1 (by norm_num) le_rfl).mass v)) := by
    have he := projected_rate L N _ (radialLaw ell 1 (by norm_num) le_rfl) tau hrad0 v
    rwa [push_radial L hL] at he
  have hrs : ∀ᶠ j in atTop,(∑v,projectedCounts L (radiationCounts ell (Fintype.card (U j))) v)=Fintype.card (U j) :=
    Eventually.of_forall (fun j=>by rw [projected_counts_total,radiation_total])
  have hR := word_log_rate_of_law U N _ (radialLaw s 1 (by norm_num) le_rfl) tau hN hUle hrs hrad ht
  have hJ := join_word_log_rates T U N _ _ _ _ hs hrs hI hR
  rw [show plaw.entropy=Real.qaryEntropy (4^s)
      (((1-1/(4 : ℝ)^s)/(1-1/(4 : ℝ)^ell))*(beta/(1-tau))) from projected_radial_entropy ell s _ _ hy.1 hy.2,
    uniform_radial_entropy,Real.log_pow,log_four_eq_two_log_two] at hJ
  convert hJ using 1
  congr 1
  dsimp only [ell]
  ring


section ActualTargets
variable {W : ℕ→Type u} [∀j,Fintype (W j)] [∀j,DecidableEq (W j)]

private theorem target_geometry (ell : ℕ) (I : (j : ℕ)→Finset (W j)) (b : ℕ→ℕ)
    (hN : Tendsto (fun j=>Fintype.card (W j)) atTop atTop) (tau beta : ℝ) (htau : tau < 1)
    (ht : Tendsto (fun j=>((I j)ᶜ.card : ℝ)/(Fintype.card (W j) : ℝ)) atTop (𝓝 tau))
    (hb : Tendsto (fun j=>(b j : ℝ)/(Fintype.card (W j) : ℝ)) atTop (𝓝 beta))
    (hbeta : 0 < beta) (hcap : beta < tupleProfileCap ell tau) :
    Tendsto (fun j=>((I j).card : ℝ)/(Fintype.card (W j) : ℝ)) atTop (𝓝 (1-tau)) ∧
      ∀ᶠ j in atTop,4^ell-1 ≤ b j ∧ b j ≤ (I j).card := by
  have hh : Tendsto (fun j=>((I j).card : ℝ)/(Fintype.card (W j) : ℝ)) atTop (𝓝 (1-tau)) := by
    have hr := hole_fraction_limit (fun j=>Fintype.card (W j)) (fun j=>(I j)ᶜ.card)
      hN (fun j=>Finset.card_le_univ _) tau ht
    have he (j : ℕ) : Fintype.card (W j)-(I j)ᶜ.card=(I j).card := by
      rw [Finset.card_compl,Nat.sub_sub_self (Finset.card_le_univ _)]
    simpa only [he] using hr
  have hba : beta < 1-tau := by
    have ha : 0 < 1-tau := sub_pos.mpr htau
    have hi : 0 < 1/(4 : ℝ)^ell := by positivity
    unfold tupleProfileCap at hcap
    nlinarith
  exact ⟨hh,(eventual_large (fun j=>Fintype.card (W j)) b beta hN hb hbeta (4^ell-1)).and
    (eventual_fits _ _ _ (1-tau) beta hh hb hba)⟩

/-- Actual isotropic target, after the finite histogram/Gram/source return. -/
theorem classical_set_log_rate (m : ℕ) (hm : 0 < m) (I : (j : ℕ)→Finset (W j)) (b : ℕ→ℕ)
    (hN : Tendsto (fun j=>Fintype.card (W j)) atTop atTop) (tau beta : ℝ) (htau : tau < 1)
    (ht : Tendsto (fun j=>((I j)ᶜ.card : ℝ)/(Fintype.card (W j) : ℝ)) atTop (𝓝 tau))
    (hb : Tendsto (fun j=>(b j : ℝ)/(Fintype.card (W j) : ℝ)) atTop (𝓝 beta))
    (hbeta : 0 < beta) (hcap : beta < tupleProfileCap m tau) :
    Tendsto (fun j=>Real.log ((classicalSet m (I j) (b j)).card : ℝ)/(Fintype.card (W j) : ℝ)) atTop
      (𝓝 (2*(m : ℝ)*tau*Real.log 2+(1-tau)*Real.qaryEntropy (4^m) (beta/(1-tau)))) := by
  have hg := target_geometry m I b hN tau beta htau ht hb hbeta hcap
  have hr := word_card_log_rate (fun j=>↥(I j)) (fun j=>↥((I j)ᶜ : Finset (W j))) m hm false
    (fun j=>Fintype.card (W j)) b tau beta hN (fun j=>by simpa using Finset.card_le_univ (I j))
    (fun j=>by simpa using Finset.card_le_univ ((I j)ᶜ))
    (by simpa only [Fintype.card_coe] using ht) (by simpa only [Fintype.card_coe] using hg.1) hb htau hbeta hcap
  simp only [rowCount,Bool.false_eq_true,ite_false,ite_true] at hr
  apply hr.congr'
  filter_upwards [hg.2] with j hj
  rw [classical_set_card m hm (I j) (b j) hj.1 hj.2]
  dsimp only [wordCard,actualInterior,rowCount]
  simp only [←Nat.card_eq_fintype_card]
  have hci : Nat.card ↥(I j)=(I j).card := by rw [Nat.card_eq_fintype_card,Fintype.card_coe]
  have hcr : Nat.card ↥((I j)ᶜ : Finset (W j))=(I j)ᶜ.card := by rw [Nat.card_eq_fintype_card,Fintype.card_coe]
  simp only [hci,hcr,if_pos rfl,Bool.false_eq_true,if_false,ite_false]
  rfl

/-- Actual hyperbolic target, including every one of its fixed m unit edits. -/
theorem quantum_set_log_rate (m : ℕ) (hm : 0 < m) (I : (j : ℕ)→Finset (W j)) (b : ℕ→ℕ)
    (hN : Tendsto (fun j=>Fintype.card (W j)) atTop atTop) (tau beta : ℝ) (htau : tau < 1)
    (ht : Tendsto (fun j=>((I j)ᶜ.card : ℝ)/(Fintype.card (W j) : ℝ)) atTop (𝓝 tau))
    (hb : Tendsto (fun j=>(b j : ℝ)/(Fintype.card (W j) : ℝ)) atTop (𝓝 beta))
    (hbeta : 0 < beta) (hcap : beta < tupleProfileCap (2*m) tau) :
    Tendsto (fun j=>Real.log ((quantumSet m (I j) (b j)).card : ℝ)/(Fintype.card (W j) : ℝ)) atTop
      (𝓝 (2*((2*m : ℕ) : ℝ)*tau*Real.log 2+(1-tau)*Real.qaryEntropy (4^(2*m)) (beta/(1-tau)))) := by
  have hg := target_geometry (2*m) I b hN tau beta htau ht hb hbeta hcap
  have hr := word_card_log_rate (fun j=>↥(I j)) (fun j=>↥((I j)ᶜ : Finset (W j))) m hm true
    (fun j=>Fintype.card (W j)) b tau beta hN (fun j=>by simpa using Finset.card_le_univ (I j))
    (fun j=>by simpa using Finset.card_le_univ ((I j)ᶜ))
    (by simpa only [Fintype.card_coe] using ht) (by simpa only [Fintype.card_coe] using hg.1) hb htau hbeta hcap
  simp only [rowCount,Bool.false_eq_true,ite_false,ite_true] at hr
  apply hr.congr'
  filter_upwards [hg.2] with j hj
  rw [quantum_set_card m hm (I j) (b j) hj.1 hj.2]
  dsimp only [wordCard,actualInterior,rowCount]
  simp only [←Nat.card_eq_fintype_card]
  have hci : Nat.card ↥(I j)=(I j).card := by rw [Nat.card_eq_fintype_card,Fintype.card_coe]
  have hcr : Nat.card ↥((I j)ᶜ : Finset (W j))=(I j)ᶜ.card := by rw [Nat.card_eq_fintype_card,Fintype.card_coe]
  simp only [hci,hcr,if_pos rfl,Bool.false_eq_true,if_false,ite_false]
  rfl

/-- Each FULL classical projected image, not a prescribed subfamily of it. -/
theorem classical_projection_log_rate (m : ℕ) (hm : 0 < m) {s : ℕ}
    (L : Matrix (Fin s) (Fin m) (ZMod 2)) (hL : L.rank=s)
    (I : (j : ℕ)→Finset (W j)) (b : ℕ→ℕ)
    (hN : Tendsto (fun j=>Fintype.card (W j)) atTop atTop) (tau beta : ℝ) (htau : tau < 1)
    (ht : Tendsto (fun j=>((I j)ᶜ.card : ℝ)/(Fintype.card (W j) : ℝ)) atTop (𝓝 tau))
    (hb : Tendsto (fun j=>(b j : ℝ)/(Fintype.card (W j) : ℝ)) atTop (𝓝 beta))
    (hbeta : 0 < beta) (hcap : beta < tupleProfileCap m tau) :
    Tendsto (fun j=>Real.log ((projectionImage (classicalSet m (I j) (b j)) L).card : ℝ)/
      (Fintype.card (W j) : ℝ)) atTop (𝓝 (2*(s : ℝ)*tau*Real.log 2+
        (1-tau)*Real.qaryEntropy (4^s) (((1-1/(4 : ℝ)^s)/(1-1/(4 : ℝ)^m))*(beta/(1-tau))))) := by
  have hg := target_geometry m I b hN tau beta htau ht hb hbeta hcap
  have hr := projected_word_card_log_rate (fun j=>↥(I j)) (fun j=>↥((I j)ᶜ : Finset (W j))) m hm false
    L hL (fun j=>Fintype.card (W j)) b tau beta hN (fun j=>by simpa using Finset.card_le_univ (I j))
    (fun j=>by simpa using Finset.card_le_univ ((I j)ᶜ))
    (by simpa only [Fintype.card_coe] using ht) (by simpa only [Fintype.card_coe] using hg.1) hb htau hbeta hcap
  simp only [rowCount,Bool.false_eq_true,ite_false,ite_true] at hr
  apply hr.congr'
  filter_upwards [hg.2] with j hj
  rw [classical_projection_card m hm (I j) (b j) hj.1 hj.2 L]
  dsimp only [projectedWordCard,actualInterior,rowCount]
  simp only [←Nat.card_eq_fintype_card]
  have hci : Nat.card ↥(I j)=(I j).card := by rw [Nat.card_eq_fintype_card,Fintype.card_coe]
  have hcr : Nat.card ↥((I j)ᶜ : Finset (W j))=(I j)ᶜ.card := by rw [Nat.card_eq_fintype_card,Fintype.card_coe]
  simp only [hci,hcr,if_pos rfl,Bool.false_eq_true,if_false,ite_false]
  rfl

/-- Each FULL hyperbolic projected image, for every rank including zero. -/
theorem quantum_projection_log_rate (m : ℕ) (hm : 0 < m) {s : ℕ}
    (L : Matrix (Fin s) (Fin (2*m)) (ZMod 2)) (hL : L.rank=s)
    (I : (j : ℕ)→Finset (W j)) (b : ℕ→ℕ)
    (hN : Tendsto (fun j=>Fintype.card (W j)) atTop atTop) (tau beta : ℝ) (htau : tau < 1)
    (ht : Tendsto (fun j=>((I j)ᶜ.card : ℝ)/(Fintype.card (W j) : ℝ)) atTop (𝓝 tau))
    (hb : Tendsto (fun j=>(b j : ℝ)/(Fintype.card (W j) : ℝ)) atTop (𝓝 beta))
    (hbeta : 0 < beta) (hcap : beta < tupleProfileCap (2*m) tau) :
    Tendsto (fun j=>Real.log ((projectionImage (quantumSet m (I j) (b j)) L).card : ℝ)/
      (Fintype.card (W j) : ℝ)) atTop (𝓝 (2*(s : ℝ)*tau*Real.log 2+
        (1-tau)*Real.qaryEntropy (4^s) (((1-1/(4 : ℝ)^s)/(1-1/(4 : ℝ)^(2*m)))*(beta/(1-tau))))) := by
  have hg := target_geometry (2*m) I b hN tau beta htau ht hb hbeta hcap
  have hr := projected_word_card_log_rate (fun j=>↥(I j)) (fun j=>↥((I j)ᶜ : Finset (W j))) m hm true
    L hL (fun j=>Fintype.card (W j)) b tau beta hN (fun j=>by simpa using Finset.card_le_univ (I j))
    (fun j=>by simpa using Finset.card_le_univ ((I j)ᶜ))
    (by simpa only [Fintype.card_coe] using ht) (by simpa only [Fintype.card_coe] using hg.1) hb htau hbeta hcap
  simp only [rowCount,Bool.false_eq_true,ite_false,ite_true] at hr
  apply hr.congr'
  filter_upwards [hg.2] with j hj
  rw [quantum_projection_card m hm (I j) (b j) hj.1 hj.2 L]
  dsimp only [projectedWordCard,actualInterior,rowCount]
  simp only [←Nat.card_eq_fintype_card]
  have hci : Nat.card ↥(I j)=(I j).card := by rw [Nat.card_eq_fintype_card,Fintype.card_coe]
  have hcr : Nat.card ↥((I j)ᶜ : Finset (W j))=(I j)ᶜ.card := by rw [Nat.card_eq_fintype_card,Fintype.card_coe]
  simp only [hci,hcr,if_pos rfl,Bool.false_eq_true,if_false,ite_false]
  rfl

end ActualTargets
end SixBirdsBH.Limits.OptimizedBudget.TupleTypeRates
