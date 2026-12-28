import SixBirdsBH.Limits.OrderingStrictFinite
import SixBirdsBH.Limits.OrderingParitySeries
import SixBirdsBH.Limits.OrderingKernelLimit
import SixBirdsBH.Limits.OrderingMarkLimit
import Mathlib.Analysis.Normed.Group.Tannery

/-! Parity-resolved limit of the ORIGINAL finite strict-order probability.
The finite crossing sum is reindexed by its actual radiation rank. Bounds,
summability and convergence are earned from the positive product laws. No
joint-CDF limit, all-N limit, or new source distribution is asserted here. -/
noncomputable section
open scoped BigOperators Topology
open Filter
namespace SixBirdsBH.Limits.OrderingStrictLimit
attribute [local instance] Classical.propDecidable
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Prediction
open SixBirdsBH.Evaporation.UniformNormalizerChannels SixBirdsBH.Evaporation.FinalChannelSource
open SixBirdsBH.Prediction.OriginalSaturation SixBirdsBH.Limits.EarlyClassical
open SixBirdsBH.Limits.OrderingIsotropic SixBirdsBH.Limits.OrderingJointFinite
open SixBirdsBH.Limits.OrderingCutDistribution SixBirdsBH.Limits.OrderingProductLimit
open SixBirdsBH.Limits.OrderingStrictFinite SixBirdsBH.Limits.OrderingParitySeries
open SixBirdsBH.Limits.OrderingKernelLimit SixBirdsBH.Limits.OrderingMarkLimit
open SixBirdsBH.Limits.OrderingHistory

def finiteStrictSum (N : ℕ) : ℝ := ∑c : Fin N,finiteStrictTerm N c.val

private def exitCoefficient (h d : ℕ) : ℝ :=
  if d=2 then 1-p0 h 2 else p2 h 3

private def limitingCoefficient (d : ℕ) : ℝ := if d=2 then 15/16 else 21/32

private def eligible (N d r : ℕ) : Prop := r+d≤N ∧ (r+d)%2=N%2

private def rankTerm (N d r : ℕ) : ℝ :=
  if eligible N d r then
    let e := (N-r-d)/2
    cutMass N (r+e) d*exitCoefficient (d+e) d*markGain N r
  else 0

private theorem eligible_coordinates (N d r : ℕ) (h : eligible N d r) :
    N=r+d+2*((N-r-d)/2) := by
  unfold eligible at h
  omega

private theorem rankTerm_zero_outside (N d r : ℕ) (hd : 2≤d) (hr : r∉Finset.range N) :
    rankTerm N d r=0 := by
  have hn : ¬eligible N d r := by unfold eligible; simp only [Finset.mem_range] at hr; omega
  simp [rankTerm,hn]

/-- Exact finite reindexing: no clipped negative r is identified with r=0. -/
private theorem reindex_one (N d : ℕ) (hd : d=2 ∨d=3) :
    (∑c∈Finset.range N,if feasible N c d then
      cutMass N c d*exitCoefficient (N-c) d*markGain N (2*c+d-N) else 0)=
      ∑'r : ℕ,rankTerm N d r := by
  have hd' : 2≤d := by omega
  rw [tsum_eq_sum (s:=Finset.range N) (fun r hr=>rankTerm_zero_outside N d r hd' hr)]
  rw [←Finset.sum_filter]
  have hrw : (∑r∈Finset.range N,rankTerm N d r)=
      ∑r∈(Finset.range N).filter (eligible N d),
        cutMass N (r+(N-r-d)/2) d*exitCoefficient (d+(N-r-d)/2) d*markGain N r := by
    simp only [rankTerm]
    rw [Finset.sum_filter]
  rw [hrw]
  apply Finset.sum_bij (fun c _=>2*c+d-N)
  · intro c hc
    have hcn := Finset.mem_range.mp (Finset.mem_filter.mp hc).1
    have hf := (Finset.mem_filter.mp hc).2
    unfold feasible at hf
    apply Finset.mem_filter.mpr
    constructor
    · apply Finset.mem_range.mpr; omega
    · unfold eligible; omega
  · intro c hc c' hc' he
    have hf := (Finset.mem_filter.mp hc).2
    have hf' := (Finset.mem_filter.mp hc').2
    unfold feasible at hf hf'
    omega
  · intro r hr
    have he := (Finset.mem_filter.mp hr).2
    have hN := eligible_coordinates N d r he
    let c := r+(N-r-d)/2
    refine ⟨c,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_,?_⟩,?_⟩
    · dsimp [c]; omega
    · unfold feasible; dsimp [c]; omega
    · dsimp [c]; omega
  · intro c hc
    have hf := (Finset.mem_filter.mp hc).2
    unfold feasible at hf
    have he : (N-(2*c+d-N)-d)/2=N-c-d := by omega
    rw [he]
    have hc' : 2*c+d-N+(N-c-d)=c := by omega
    have hh : d+(N-c-d)=N-c := by omega
    rw [hc',hh]

private theorem finite_sum_reindexed (N : ℕ) :
    finiteStrictSum N=(∑'r : ℕ,rankTerm N 2 r)+(∑'r : ℕ,rankTerm N 3 r) := by
  unfold finiteStrictSum
  rw [Fin.sum_univ_eq_sum_range (fun c : ℕ => finiteStrictTerm N c) N]
  simp only [finiteStrictTerm]
  rw [Finset.sum_add_distrib]
  rw [←reindex_one N 2 (Or.inl rfl),←reindex_one N 3 (Or.inr rfl)]
  simp only [exitCoefficient,if_true,show ¬(3 : ℕ)=2 by decide,if_false]

private theorem exitCoefficient_bounds (d e : ℕ) (hd : d=2 ∨d=3) :
    0≤exitCoefficient (d+e) d ∧exitCoefficient (d+e) d≤1 := by
  have hq : (4 : ℝ)^d≤(4 : ℝ)^(d+e) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  rcases hd with rfl|rfl
  · have hden : 0<(16 : ℝ)*((4 : ℝ)^(2+e)-1) := by nlinarith
    unfold exitCoefficient p0
    norm_num only [ite_true,pow_succ,pow_zero] at hq ⊢
    constructor
    · apply sub_nonneg.mpr
      apply (div_le_one hden).mpr
      nlinarith
    · apply sub_le_self
      exact div_nonneg (by nlinarith) hden.le
  · have hden : 0<(64 : ℝ)*((4 : ℝ)^(3+e)-1) := by norm_num at hq; nlinarith
    unfold exitCoefficient p2
    norm_num only [show ¬(3 : ℕ)=2 by decide,if_false,show (2 : ℝ)^3=8 by norm_num,
      show (4 : ℝ)^3=64 by norm_num]
    constructor
    · exact div_nonneg (by positivity) hden.le
    · apply (div_le_one hden).mpr
      norm_num at hq
      nlinarith

private theorem rankTerm_bound (N d r : ℕ) (hd : d=2 ∨d=3) :
    ‖rankTerm N d r‖≤(1/(A*C^2))*(1/4 : ℝ)^r := by
  by_cases he:eligible N d r
  · let e := (N-r-d)/2
    have hN := eligible_coordinates N d r he
    have hd' : 2≤d := by omega
    have hc := local_cutMass_le_geometric r d e
    have hp := exitCoefficient_bounds d e hd
    have hm := markGain_bounds N r (by unfold eligible at he; omega) (by unfold eligible at he; omega)
    have hz := cutMass_nonnegative (r+d+2*e) (r+e) d
    have hh : (2 : ℝ)⁻¹^(r*d)≤(1/4 : ℝ)^r := by
      rw [show (1/4 : ℝ)=((2 : ℝ)⁻¹)^2 by norm_num,←pow_mul]
      apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
      nlinarith
    rw [rankTerm,if_pos he]
    change ‖cutMass N (r+e) d*exitCoefficient (d+e) d*markGain N r‖≤_
    rw [hN] at hm ⊢
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (mul_nonneg hz hp.1) hm.1)]
    calc
      _≤cutMass (r+d+2*e) (r+e) d := by nlinarith [mul_nonneg hz hp.1,mul_nonneg hz (sub_nonneg.mpr hp.2)]
      _≤(2 : ℝ)⁻¹^(r*d)/(A*C^2) := hc
      _≤_ := by
        rw [div_eq_mul_inv,one_div]
        simpa only [mul_comm] using mul_le_mul_of_nonneg_right hh
          (inv_nonneg.mpr (mul_nonneg A_pos.le (sq_nonneg C)))
  · simp only [rankTerm,if_neg he,norm_zero]
    exact mul_nonneg (div_nonneg (by norm_num) (mul_nonneg A_pos.le (sq_nonneg C)))
      (pow_nonneg (by norm_num) _)

private theorem local_exit_limit (d : ℕ) (hd : d=2 ∨d=3) :
    Tendsto (fun e : ℕ=>exitCoefficient (d+e) d) atTop (𝓝 (limitingCoefficient d)) := by
  have ht : Tendsto (fun e : ℕ => d+e) atTop atTop :=
    tendsto_atTop_mono (fun e => by change e ≤ d+e; omega) tendsto_id
  rcases hd with rfl|rfl
  · have h := (tendsto_const_nhds (x:=(1 : ℝ))).sub
      ((transitionProbability_limit 2 0).comp ht)
    norm_num [exitCoefficient,limitingCoefficient,transitionProbability,limitTransition] at h ⊢
    exact h
  · have h := (transitionProbability_limit 3 2).comp ht
    norm_num [exitCoefficient,limitingCoefficient,transitionProbability,limitTransition] at h ⊢
    exact h

private theorem local_mark_limit (r d : ℕ) :
    Tendsto (fun e : ℕ=>markGain (r+d+2*e) r) atTop (𝓝 (1-(2 : ℝ)⁻¹^r)) := by
  apply markGain_limit r
  exact tendsto_atTop_mono (fun e => by change e ≤ r+d+2*e; omega) tendsto_id

private def limitTerm (delta d r : ℕ) : ℝ :=
  if (r+d)%2=delta then C*(2 : ℝ)⁻¹^(r*d)/(cProd r*cProd d)*
    limitingCoefficient d*(1-(2 : ℝ)⁻¹^r) else 0

private theorem rankTerm_limit (delta : ℕ) (hdelta : delta≤1) (d r : ℕ)
    (hd : d=2 ∨d=3) :
    Tendsto (fun M : ℕ=>rankTerm (2*M+delta) d r) atTop (𝓝 (limitTerm delta d r)) := by
  by_cases hp:(r+d)%2=delta
  · let e : ℕ→ℕ := fun M=>(2*M+delta-r-d)/2
    have he : Tendsto e atTop atTop := by
      apply tendsto_atTop.2
      intro b
      filter_upwards [eventually_ge_atTop (b+r+d)] with M hM
      dsimp [e]
      omega
    have hl := (((local_cutMass_limit r d).mul (local_exit_limit d hd)).mul (local_mark_limit r d)).comp he
    change Tendsto _ atTop (𝓝 (limitTerm delta d r))
    simp only [limitTerm,if_pos hp]
    apply hl.congr'
    filter_upwards [eventually_ge_atTop (r+d)] with M hM
    have hc : eligible (2*M+delta) d r := by unfold eligible; omega
    have hN := eligible_coordinates (2*M+delta) d r hc
    simp only [rankTerm,if_pos hc]
    change cutMass (r+d+2*e M) (r+e M) d*exitCoefficient (d+e M) d*
      markGain (r+d+2*e M) r =
      cutMass (2*M+delta) (r+e M) d*exitCoefficient (d+e M) d*markGain (2*M+delta) r
    rw [←hN]
  · have hn (M : ℕ) : ¬eligible (2*M+delta) d r := by unfold eligible; omega
    simpa only [rankTerm,if_neg (hn _),limitTerm,if_neg hp] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ=>(0 : ℝ)) atTop (𝓝 0))

private theorem rank_sum_limit (delta : ℕ) (hdelta : delta≤1) (d : ℕ) (hd : d=2 ∨d=3) :
    Tendsto (fun M : ℕ=>∑'r : ℕ,rankTerm (2*M+delta) d r) atTop
      (𝓝 (∑'r : ℕ,limitTerm delta d r)) := by
  have hs : Summable (fun r : ℕ=>(1/(A*C^2))*(1/4 : ℝ)^r) :=
    (summable_geometric_of_abs_lt_one (by norm_num : |(1/4 : ℝ)|<1)).mul_left _
  exact tendsto_tsum_of_dominated_convergence hs (fun r=>rankTerm_limit delta hdelta d r hd)
    (Eventually.of_forall (fun M r=>rankTerm_bound (2*M+delta) d r hd))

private theorem dyadic_difference (r k : ℕ) :
    (2 : ℝ)⁻¹^(r*k)*(1-(2 : ℝ)⁻¹^r)=
      (((2 : ℝ)⁻¹)^k)^r-(((2 : ℝ)⁻¹)^(k+1))^r := by
  rw [mul_sub,mul_one,←pow_add,show r*k+r=r*(k+1) by ring]
  have hp (a : ℕ) : (2 : ℝ)⁻¹^(r*a)=(((2 : ℝ)⁻¹)^a)^r := by
    rw [←pow_mul]
    congr 1
    ring
  rw [hp,hp]

private theorem limiting_sums_eq_series (delta : ℕ) (hdelta : delta≤1) :
    (∑'r : ℕ,limitTerm delta 2 r)+(∑'r : ℕ,limitTerm delta 3 r)=strictSeries delta := by
  have hc2 : cProd 2=3/8 := by norm_num [cProd_succ,cProd_zero]
  have hc3 : cProd 3=21/64 := by norm_num [cProd_succ,cProd_zero]
  have h2 (r : ℕ) : limitTerm delta 2 r=
      C*(5/2)*(if r%2=delta then ((1/4 : ℝ)^r-(1/8 : ℝ)^r)/cProd r else 0) := by
    have hp : (r+2)%2=delta ↔r%2=delta := by omega
    unfold limitTerm limitingCoefficient
    simp only [hp]
    split_ifs
    · rw [hc2]
      norm_num only [if_true]
      have hv : (2 : ℝ)⁻¹^(r*2)*(1-(2 : ℝ)⁻¹^r)=(1/4 : ℝ)^r-(1/8 : ℝ)^r := by
        simpa only [show ((2 : ℝ)⁻¹)^2=1/4 by norm_num,
          show ((2 : ℝ)⁻¹)^3=1/8 by norm_num] using dyadic_difference r 2
      calc
        _ = C*(5/2)*((2 : ℝ)⁻¹^(r*2)*(1-(2 : ℝ)⁻¹^r))/cProd r := by
          field_simp [ne_of_gt (cProd_pos r)]
          <;> ring
        _ = _ := by rw [hv]; ring
    · simp
  have h3 (r : ℕ) : limitTerm delta 3 r=
      C*2*(if r%2=1-delta then ((1/8 : ℝ)^r-(1/16 : ℝ)^r)/cProd r else 0) := by
    have hp : (r+3)%2=delta ↔r%2=1-delta := by omega
    unfold limitTerm limitingCoefficient
    simp only [hp,show ¬(3 : ℕ)=2 by decide,if_false]
    split_ifs
    · rw [hc3]
      norm_num only [show ¬(3 : ℕ)=2 by decide,if_false]
      have hv : (2 : ℝ)⁻¹^(r*3)*(1-(2 : ℝ)⁻¹^r)=(1/8 : ℝ)^r-(1/16 : ℝ)^r := by
        simpa only [show ((2 : ℝ)⁻¹)^3=1/8 by norm_num,
          show ((2 : ℝ)⁻¹)^4=1/16 by norm_num] using dyadic_difference r 3
      calc
        _ = C*2*((2 : ℝ)⁻¹^(r*3)*(1-(2 : ℝ)⁻¹^r))/cProd r := by
          field_simp [ne_of_gt (cProd_pos r)]
          <;> ring
        _ = _ := by rw [hv]; ring
    · simp
  simp_rw [h2,h3]
  rw [tsum_mul_left,tsum_mul_left]
  unfold strictSeries parityDifference
  ring

/-- Exact parity-resolved scalar limit of the finite ORIGINAL crossing sum.
No convergence or summability conclusion is a parameter. -/
theorem finite_strict_parity_limit (delta : ℕ) (hdelta : delta≤1) :
    Tendsto (fun M : ℕ=>finiteStrictSum (2*M+delta)) atTop
      (𝓝 ((13-(-1 : ℝ)^delta*15*C/B)/64)) := by
  have h := (rank_sum_limit delta hdelta 2 (Or.inl rfl)).add
    (rank_sum_limit delta hdelta 3 (Or.inr rfl))
  rw [limiting_sums_eq_series delta hdelta,strictSeries_closed delta hdelta] at h
  exact h.congr' (Eventually.of_forall (fun M=>(finite_sum_reindexed (2*M+delta)).symm))

/-- Physical ORIGINAL schedules, N=2(M+1)+delta. The harmless initial size
shift avoids an impossible zero-wire one-diary carrier at M=0,delta=0. -/
theorem original_strict_parity_limit
    (delta : ℕ) (hdelta : delta≤1)
    (Z : ℕ→Type*) [∀M,Fintype (Z M)] [∀M,DecidableEq (Z M)]
    (order : ∀M,EarlyWires (Z M)≃Fin (2*M+delta+2))
    (d : Unit→Bool) (f : Fin 0→Bool) :
    Tendsto (fun M : ℕ=>
      ((scheduleLaw (order:=order M)).push (fun x=>decide
        (operationalCollapseTime (sampledSchedule x.1 x.2)<
          classicalSaturationTime (sampledSchedule x.1 x.2)
            (by omega : 0<2*M+delta+2) d f))).mass true) atTop
      (𝓝 ((13-(-1 : ℝ)^delta*15*C/B)/64)) := by
  have hs : Tendsto (fun M : ℕ=>M+1) atTop atTop :=
    tendsto_atTop_mono (fun M=>by change M ≤ M+1; omega) tendsto_id
  have h := (finite_strict_parity_limit delta hdelta).comp hs
  apply h.congr'
  filter_upwards [] with M
  rw [original_strict_order_probability d f]
  change finiteStrictSum (2*(M+1)+delta)=finiteStrictSum (2*M+delta+1+1)
  congr 1
  omega

/-- The two parity sectors exclude a single limit along all system sizes. -/
theorem finite_strict_no_common_limit :
    ¬ ∃ p : ℝ, Tendsto finiteStrictSum atTop (𝓝 p) := by
  rintro ⟨p,hp⟩
  have ht (δ : ℕ) : Tendsto (fun M : ℕ => 2*M+δ) atTop atTop :=
    tendsto_atTop_mono (fun M => by change M ≤ 2*M+δ; omega) tendsto_id
  have he := tendsto_nhds_unique (hp.comp (ht 0)) (finite_strict_parity_limit 0 (by omega))
  have ho := tendsto_nhds_unique (hp.comp (ht 1)) (finite_strict_parity_limit 1 (by omega))
  have hgap : (13-(-1 : ℝ)^0*15*C/B)/64 < (13-(-1 : ℝ)^1*15*C/B)/64 := by
    rw [←strictSeries_closed 0 (by omega),←strictSeries_closed 1 (by omega)]
    exact strictSeries_odd_gt_even
  rw [←he,←ho] at hgap
  exact (lt_irrefl p) hgap

#print axioms finite_strict_parity_limit
#print axioms original_strict_parity_limit
#print axioms finite_strict_no_common_limit

end SixBirdsBH.Limits.OrderingStrictLimit
