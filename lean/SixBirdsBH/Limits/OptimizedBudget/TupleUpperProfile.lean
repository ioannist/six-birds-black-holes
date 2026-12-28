import SixBirdsBH.Limits.OptimizedBudget.TupleTypeRates
import SixBirdsBH.Limits.OptimizedBudget.TupleTypeReturn

/-! Actual fixed-diary upper thresholds at kappa < 1. Every target and
projection rate is the actual rounded/edited type rate. The radial entropy
inequality earns every rank gap; refined Gram-card normalization then pays
the complete same-channel envelope. The original current prefix and all
reference/formation conventions are retained by the finite type return.
Only upper thresholds strictly below the entropy cap are asserted here. -/
noncomputable section
open scoped BigOperators Topology Matrix
open Filter
namespace SixBirdsBH.Limits.OptimizedBudget.TupleUpperProfile
attribute [local instance] Classical.propDecidable
open SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Decoding.PartialCut
open SixBirdsBH.Evaporation.NormalizerFrames
open SixBirdsBH.Evaporation.FinalChannelSource SixBirdsBH.Evaporation.UniformNormalizerChannels
open SixBirdsBH.Limits.EarlyClassical SixBirdsBH.Limits.RecoveryFailure
open TupleSupport TupleWalsh TupleTypeFibers TupleTypeRates TupleTypeReturn TupleEnvelopeLimit
open TupleCorrectionKernels RadialProjectionEntropy
open TupleMoments
universe u

private def selectedSet {W : Type u} [Fintype W] [DecidableEq W]
    (m : ℕ) (quantum : Bool) (I : Finset W) (b : ℕ) :
    Finset (RowTuple W (rowCount m quantum)) := by
  cases quantum
  · exact classicalSet m I b
  · exact quantumSet m I b

private def baseGram (m : ℕ) (quantum : Bool) :
    Fin (rowCount m quantum) → Fin (rowCount m quantum) → ZMod 2 := by
  cases quantum
  · exact isotropicGram m
  · exact hyperbolicGram m

private def augmentedGram (m : ℕ) (quantum : Bool) (r : ℕ) :
    Fin (rowCount m quantum+r) → Fin (rowCount m quantum+r) → ZMod 2 := by
  cases quantum
  · exact isotropicGram (m+r)
  · exact mixedGram m r

private theorem baseGram_alternating (m : ℕ) (quantum : Bool) :
    AlternatingGram (baseGram m quantum) := by
  cases quantum
  · exact ⟨fun _=>rfl,fun _ _=>rfl⟩
  · constructor
    · intro i
      simp [baseGram,hyperbolicGram,axisGram]
    · intro i j
      simp [baseGram,hyperbolicGram,axisGram,eq_comm,and_comm]

private theorem augmentedGram_alternating (m : ℕ) (quantum : Bool) (r : ℕ) :
    AlternatingGram (augmentedGram m quantum r) := by
  cases quantum
  · exact ⟨fun _=>rfl,fun _ _=>rfl⟩
  · exact mixedGram_alternating m r

private def rankRate (ell : ℕ) (tau beta : ℝ) (s : ℕ) : ℝ :=
  2*(s : ℝ)*tau*Real.log 2+(1-tau)*Real.qaryEntropy (4^s)
    (((1-1/(4 : ℝ)^s)/(1-1/(4 : ℝ)^ell))*(beta/(1-tau)))

private theorem rankRate_full (ell : ℕ) (hell : 0 < ell) (tau beta : ℝ) :
    rankRate ell tau beta ell=
      2*(ell : ℝ)*tau*Real.log 2+(1-tau)*Real.qaryEntropy (4^ell) (beta/(1-tau)) := by
  have hq : (1 : ℝ) < (4 : ℝ)^ell := one_lt_pow₀ (by norm_num) (by omega)
  have hp : 0 < 1-1/(4 : ℝ)^ell := sub_pos.mpr ((div_lt_one (by positivity)).mpr hq)
  simp only [rankRate,div_self (ne_of_gt hp),one_mul]

private theorem selectedSet_nonempty {W : Type u} [Fintype W] [DecidableEq W]
    (m : ℕ) (hm : 0 < m) (quantum : Bool) (I : Finset W) (b : ℕ)
    (hb : 4^(rowCount m quantum)-1 ≤ b) (hbh : b ≤ I.card) :
    (selectedSet m quantum I b).Nonempty := by
  cases quantum
  · exact (TupleType.classical_target_nonempty m hm I b hb hbh).image Subtype.val
  · exact (TupleType.quantum_target_nonempty m hm I b hb hbh).image Subtype.val

private theorem selectedSet_rate {W : ℕ → Type u} [∀j,Fintype (W j)] [∀j,DecidableEq (W j)]
    (m : ℕ) (hm : 0 < m) (quantum : Bool) (I : (j : ℕ) → Finset (W j)) (b : ℕ → ℕ)
    (hN : Tendsto (fun j=>Fintype.card (W j)) atTop atTop) (tau beta : ℝ) (htau : tau < 1)
    (ht : Tendsto (fun j=>((I j)ᶜ.card : ℝ)/(Fintype.card (W j) : ℝ)) atTop (𝓝 tau))
    (hb : Tendsto (fun j=>(b j : ℝ)/(Fintype.card (W j) : ℝ)) atTop (𝓝 beta))
    (hbeta : 0 < beta) (hcap : beta < tupleProfileCap (rowCount m quantum) tau) :
    Tendsto (fun j=>Real.log ((selectedSet m quantum (I j) (b j)).card : ℝ)/
      (Fintype.card (W j) : ℝ)) atTop (𝓝 (rankRate (rowCount m quantum) tau beta (rowCount m quantum))) := by
  have hell : 0 < rowCount m quantum := by
    cases quantum
    · simpa only [rowCount,Bool.false_eq_true,if_false] using hm
    · simpa only [rowCount,if_true] using Nat.mul_pos (by decide : 0 < 2) hm
  rw [rankRate_full _ hell]
  cases quantum
  · exact classical_set_log_rate m hm I b hN tau beta htau ht hb hbeta hcap
  · exact quantum_set_log_rate m hm I b hN tau beta htau ht hb hbeta hcap

private theorem selectedProjection_rate {W : ℕ → Type u} [∀j,Fintype (W j)] [∀j,DecidableEq (W j)]
    (m : ℕ) (hm : 0 < m) (quantum : Bool) {s : ℕ}
    (L : Matrix (Fin s) (Fin (rowCount m quantum)) (ZMod 2)) (hL : L.rank=s)
    (I : (j : ℕ) → Finset (W j)) (b : ℕ → ℕ)
    (hN : Tendsto (fun j=>Fintype.card (W j)) atTop atTop) (tau beta : ℝ) (htau : tau < 1)
    (ht : Tendsto (fun j=>((I j)ᶜ.card : ℝ)/(Fintype.card (W j) : ℝ)) atTop (𝓝 tau))
    (hb : Tendsto (fun j=>(b j : ℝ)/(Fintype.card (W j) : ℝ)) atTop (𝓝 beta))
    (hbeta : 0 < beta) (hcap : beta < tupleProfileCap (rowCount m quantum) tau) :
    Tendsto (fun j=>Real.log (projectionCard (selectedSet m quantum (I j) (b j)) s L)/
      (Fintype.card (W j) : ℝ)) atTop (𝓝 (rankRate (rowCount m quantum) tau beta s)) := by
  cases quantum
  · exact classical_projection_log_rate m hm L hL I b hN tau beta htau ht hb hbeta hcap
  · exact quantum_projection_log_rate m hm L hL I b hN tau beta htau ht hb hbeta hcap

variable {D : Type u} [Fintype D] [DecidableEq D]
  {F Z : ℕ → Type u} [∀j,Fintype (F j)] [∀j,DecidableEq (F j)]
  [∀j,Fintype (Z j)] [∀j,DecidableEq (Z j)]
  {n : ℕ → ℕ} {order : ∀j,ClassicalWires D (F j) (Z j)≃Fin (n j+1)}
include order

private theorem physical_card (j : ℕ) :
    Fintype.card (ClassicalWires D (F j) (Z j))=n j+1 := by
  simpa only [Fintype.card_fin] using Fintype.card_congr (order j)

private theorem blank_fraction (kappa : ℝ)
    (hN : Tendsto (fun j=>n j+1) atTop atTop)
    (hF : Tendsto (fun j=>(Fintype.card (F j) : ℝ)/(n j+1 : ℕ)) atTop (𝓝 kappa)) :
    Tendsto (fun j=>(Fintype.card (Z j) : ℝ)/(n j+1 : ℕ)) atTop (𝓝 (1-kappa)) := by
  have hi : Tendsto (fun j=>((n j+1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hN)
  have hD : Tendsto (fun j=>(Fintype.card D : ℝ)/(n j+1 : ℕ)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero] using hi.const_mul (Fintype.card D : ℝ)
  have hr := ((tendsto_const_nhds : Tendsto (fun _ : ℕ=>(1 : ℝ)) atTop (𝓝 1)).sub hD).sub hF
  simp only [sub_zero] at hr
  apply hr.congr
  intro j
  have hsize : n j+1=Fintype.card D+Fintype.card (F j)+Fintype.card (Z j) := by
    rw [←physical_card (order:=order) j]
    simp [ClassicalWires,Fintype.card_sum,Nat.add_assoc]
  have hs : ((n j+1 : ℕ) : ℝ)=(Fintype.card D : ℝ)+Fintype.card (F j)+Fintype.card (Z j) := by
    exact_mod_cast hsize
  have hn : ((n j+1 : ℕ) : ℝ)≠0 := by positivity
  field_simp [hn]
  linarith

private def chosenBudget (quantum : Bool) (j : ℕ) (S : LegalSchedule (order j))
    (c : EvaporationClock (n j+1)) : ℕ :=
  if quantum then coherentBudget S c else descriptiveBudget S c

private def chosenEnvelope (quantum : Bool) (j : ℕ)
    (I : Finset (ClassicalWires D (F j) (Z j))) (b : ℕ) : ℝ :=
  if quantum then quantumTypeEnvelope (Fintype.card D) I b else classicalTypeEnvelope (Fintype.card D) I b

private theorem chosen_finite_upper (quantum : Bool) (j : ℕ) (hm : 0 < Fintype.card D)
    (hsize : Fintype.card D+rowCount (Fintype.card D) quantum ≤ n j+1)
    (c : EvaporationClock (n j+1)) (hc : 0 < c.val) (b : ℕ)
    (hb : 4^(rowCount (Fintype.card D) quantum)-1 ≤ b)
    (hbh : b ≤ (interiorSet (order:=order j) c).card) :
    eventMass (scheduleLaw (order:=order j))
      (fun x=>b < chosenBudget quantum j (sampledSchedule x.1 x.2) c) ≤ chosenEnvelope quantum j (interiorSet (order:=order j) c) b := by
  cases quantum
  · exact original_classical_type_factorized (Fintype.equivFin D) hm hsize c hc b hb hbh
  · exact original_coherent_type_factorized (Fintype.equivFin D) hm hsize c hc b hb hbh

private theorem chosen_upper_tail (quantum : Bool) (hm : 0 < Fintype.card D)
    (c : ∀j,EvaporationClock (n j+1)) (hc : ∀j,0 < (c j).val)
    (b : ℕ → ℕ) (tau kappa beta : ℝ)
    (hN : Tendsto (fun j=>n j+1) atTop atTop) (htau : tau < 1) (hkappa : kappa < 1)
    (ht : Tendsto (fun j=>((c j).val : ℝ)/(n j+1 : ℕ)) atTop (𝓝 tau))
    (hF : Tendsto (fun j=>(Fintype.card (F j) : ℝ)/(n j+1 : ℕ)) atTop (𝓝 kappa))
    (hb : Tendsto (fun j=>(b j : ℝ)/(n j+1 : ℕ)) atTop (𝓝 beta))
    (habove : tupleProfile (rowCount (Fintype.card D) quantum) tau kappa < beta)
    (hcap : beta < tupleProfileCap (rowCount (Fintype.card D) quantum) tau) :
    Tendsto (fun j=>eventMass (scheduleLaw (order:=order j))
      (fun x=>b j < chosenBudget quantum j (sampledSchedule x.1 x.2) (c j))) atTop (𝓝 0) := by
  let m := Fintype.card D
  let ell := rowCount m quantum
  let W (j : ℕ) := ClassicalWires D (F j) (Z j)
  let I (j : ℕ) : Finset (W j) := interiorSet (order:=order j) (c j)
  let H (j : ℕ) : ℕ := (I j).card
  have hell : 0 < ell := by
    cases quantum
    · simpa only [ell,rowCount,Bool.false_eq_true,if_false,m] using hm
    · simpa only [ell,rowCount,if_true,m] using Nat.mul_pos (by decide : 0 < 2) hm
  have ha : 0 < 1-tau := sub_pos.mpr htau
  have hk0 : 0 ≤ kappa := ge_of_tendsto' hF (fun j=>div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  have hbeta : 0 < beta := (tuple_profile_range ell hell tau kappa htau hkappa).1.trans_lt habove
  have hpeak : 1-1/(4 : ℝ)^ell < 1 := by
    have hp : 0 < 1/(4 : ℝ)^ell := by positivity
    linarith
  have hba : beta < 1-tau :=
    hcap.trans (by simpa only [tupleProfileCap,ell,m,one_mul] using
      mul_lt_mul_of_pos_right hpeak ha)
  have hNW : Tendsto (fun j=>Fintype.card (W j)) atTop atTop := by
    simpa only [W,physical_card (order:=order)] using hN
  have hZ : Tendsto (fun j=>(Fintype.card (Z j) : ℝ)/(Fintype.card (W j) : ℝ))
      atTop (𝓝 (1-kappa)) := by
    simpa only [W,physical_card (order:=order)] using blank_fraction (order:=order) kappa hN hF
  have hbW : Tendsto (fun j=>(b j : ℝ)/(Fintype.card (W j) : ℝ)) atTop (𝓝 beta) := by
    simpa only [W,physical_card (order:=order)] using hb
  have hcomp (j : ℕ) : (I j)ᶜ.card=(c j).val := by
    rw [Finset.card_compl]
    simp only [I,interiorSet_card,W,physical_card (order:=order)]
    exact Nat.sub_sub_self (Nat.le_of_lt_succ (c j).isLt)
  have htW : Tendsto (fun j=>((I j)ᶜ.card : ℝ)/(Fintype.card (W j) : ℝ)) atTop (𝓝 tau) := by
    simpa only [hcomp,W,physical_card (order:=order)] using ht
  have hH : Tendsto (fun j=>(H j : ℝ)/(n j+1 : ℕ)) atTop (𝓝 (1-tau)) := by
    simpa only [H,I,interiorSet_card] using hole_fraction_limit (fun j=>n j+1)
      (fun j=>(c j).val) hN (fun j=>Nat.le_of_lt_succ (c j).isLt) tau ht
  have hHp : ∀ᶠ j in atTop,0 < H j := by
    filter_upwards [hH.eventually (lt_mem_nhds ha)] with j hj
    by_contra hn
    have hz : H j=0 := Nat.eq_zero_of_not_pos hn
    simp [hz] at hj
  have hfits : ∀ᶠ j in atTop,b j ≤ H j := by
    filter_upwards [(hH.sub hb).eventually (lt_mem_nhds (sub_pos.mpr hba))] with j hj
    have hNj : (0 : ℝ) < (n j+1 : ℕ) := by positivity
    have hd : (0 : ℝ) < ((H j : ℝ)-(b j : ℝ))/(n j+1 : ℕ) := by
      simpa only [Pi.sub_apply,sub_div] using hj
    have hpos := (lt_div_iff₀ hNj).mp hd
    have hle : (b j : ℝ) ≤ H j := by linarith
    exact_mod_cast hle
  have hbInf : Tendsto (fun j=>(b j : ℝ)) atTop atTop := by
    have h := hb.pos_mul_atTop hbeta (tendsto_natCast_atTop_atTop.comp hN)
    apply h.congr
    intro j
    dsimp only [Function.comp_apply]
    field_simp [show ((n j+1 : ℕ) : ℝ)≠0 by positivity]
  have hlarge : ∀ᶠ j in atTop,4^ell-1 ≤ b j := by
    filter_upwards [hbInf.eventually_ge_atTop ((4^ell-1 : ℕ) : ℝ)] with j hj
    exact_mod_cast hj
  have hsize : ∀ᶠ j in atTop,m+ell ≤ n j+1 := hN.eventually_ge_atTop (m+ell)
  have hMpos : ∀ᶠ j in atTop,0 < ((selectedSet m quantum (I j) (b j)).card : ℝ) := by
    filter_upwards [hlarge,hfits] with j hbj hbh
    exact_mod_cast Finset.card_pos.mpr (selectedSet_nonempty m hm quantum (I j) (b j) hbj hbh)
  have hM := selectedSet_rate m hm quantum I b hNW tau beta htau htW hbW hbeta hcap
  have hPpos (s : ℕ) (L : Matrix (Fin s) (Fin ell) (ZMod 2)) (_hL : L.rank=s) (_hs : 0 < s) :
      ∀ᶠ j in atTop,0 < projectionCard (selectedSet m quantum (I j) (b j)) s L := by
    filter_upwards [hlarge,hfits] with j hbj hbh
    have hn := selectedSet_nonempty m hm quantum (I j) (b j) hbj hbh
    change (0 : ℝ) < ((projectionImage (selectedSet m quantum (I j) (b j)) L).card : ℝ)
    exact_mod_cast Finset.card_pos.mpr (hn.image (TupleWalsh.projection L))
  have hP (s : ℕ) (L : Matrix (Fin s) (Fin ell) (ZMod 2)) (hL : L.rank=s) (_hs : 0 < s) :
      Tendsto (fun j=>Real.log (projectionCard (selectedSet m quantum (I j) (b j)) s L)/
        (Fintype.card (W j) : ℝ)) atTop (𝓝 (rankRate ell tau beta s)) :=
    selectedProjection_rate m hm quantum L hL I b hNW tau beta htau htW hbW hbeta hcap
  have hJ : (ell : ℝ)*(1+kappa)*Real.log 2 < 2*ell*tau*Real.log 2+(1-tau)*Real.qaryEntropy (4^ell) (beta/(1-tau)) := by
    have he := tuple_exponent_above_profile ell hell tau kappa beta htau hkappa habove hcap.le
    unfold tupleProfileExponent at he
    nlinarith
  have hx : 0 ≤ beta/(1-tau) := div_nonneg hbeta.le ha.le
  have hxc : beta/(1-tau) ≤ 1-1/(4 : ℝ)^ell := by
    apply (div_le_iff₀ ha).mpr
    exact hcap.le
  have hgap (s : ℕ) (hs : 0 < s) (hsl : s ≤ ell) :
      (s : ℝ)*(1+kappa)*Real.log 2 < rankRate ell tau beta s :=
    projection_rate_gap s ell (by omega) hsl tau kappa (beta/(1-tau)) htau.le hx hxc hJ
  have hlimit := actual_gram_envelope_limit ell hell W
    (fun _=>baseGram m quantum) (fun r _=>augmentedGram m quantum r)
    (fun _=>baseGram_alternating m quantum) (fun r _=>augmentedGram_alternating m quantum r)
    (fun j=>Fintype.card (Z j)) (fun j=>((selectedSet m quantum (I j) (b j)).card : ℝ))
    (fun s L j=>projectionCard (selectedSet m quantum (I j) (b j)) s L)
    (rankRate ell tau beta) kappa hNW hZ hk0 hkappa hMpos hM hPpos hP hgap
  have henvelope : Tendsto (fun j=>chosenEnvelope quantum j (I j) (b j)) atTop (𝓝 0) := by
    cases quantum
    · simpa only [ell,rowCount,Bool.false_eq_true,if_false,selectedSet,baseGram,augmentedGram,
        gramCard,chosenEnvelope,classicalTypeEnvelope,classicalOrbitCard,m,W] using hlimit
    · simpa only [ell,rowCount,if_true,selectedSet,baseGram,augmentedGram,
        gramCard,chosenEnvelope,quantumTypeEnvelope,coherentOrbitCard,m,W] using hlimit
  apply squeeze_zero' (Eventually.of_forall (fun j=>event_mass_nonneg _ _)) _ henvelope
  filter_upwards [hHp,hsize,hlarge,hfits] with j _hj hsj hbj hbh
  exact chosen_finite_upper quantum j hm hsj (c j) (hc j) (b j) hbj hbh

/-- The actual original descriptive budget exceeds any interior-cap threshold
strictly above its tuple profile with probability tending to zero. -/
theorem original_fixed_diary_classical_upper_tail (hm : 0 < Fintype.card D)
    (c : ∀j,EvaporationClock (n j+1)) (hc : ∀j,0 < (c j).val)
    (b : ℕ → ℕ) (tau kappa beta : ℝ)
    (hN : Tendsto (fun j=>n j+1) atTop atTop) (htau : tau < 1) (hkappa : kappa < 1)
    (ht : Tendsto (fun j=>((c j).val : ℝ)/(n j+1 : ℕ)) atTop (𝓝 tau))
    (hF : Tendsto (fun j=>(Fintype.card (F j) : ℝ)/(n j+1 : ℕ)) atTop (𝓝 kappa))
    (hb : Tendsto (fun j=>(b j : ℝ)/(n j+1 : ℕ)) atTop (𝓝 beta))
    (habove : tupleProfile (Fintype.card D) tau kappa < beta)
    (hcap : beta < tupleProfileCap (Fintype.card D) tau) :
    Tendsto (fun j=>eventMass (scheduleLaw (order:=order j))
      (fun x=>b j < descriptiveBudget (sampledSchedule x.1 x.2) (c j))) atTop (𝓝 0) := by
  simpa only [rowCount,chosenBudget,Bool.false_eq_true,if_false] using
    chosen_upper_tail (order:=order) false hm c hc b tau kappa beta hN htau hkappa ht hF hb habove hcap

theorem original_fixed_diary_operational_upper_tail (hm : 0 < Fintype.card D)
    (c : ∀j,EvaporationClock (n j+1)) (hc : ∀j,0 < (c j).val)
    (b : ℕ → ℕ) (tau kappa beta : ℝ)
    (hN : Tendsto (fun j=>n j+1) atTop atTop) (htau : tau < 1) (hkappa : kappa < 1)
    (ht : Tendsto (fun j=>((c j).val : ℝ)/(n j+1 : ℕ)) atTop (𝓝 tau))
    (hF : Tendsto (fun j=>(Fintype.card (F j) : ℝ)/(n j+1 : ℕ)) atTop (𝓝 kappa))
    (hb : Tendsto (fun j=>(b j : ℝ)/(n j+1 : ℕ)) atTop (𝓝 beta))
    (habove : tupleProfile (Fintype.card D) tau kappa < beta)
    (hcap : beta < tupleProfileCap (Fintype.card D) tau) :
    Tendsto (fun j=>eventMass (scheduleLaw (order:=order j))
      (fun x=>b j < operationalBudget (sampledSchedule x.1 x.2) (c j))) atTop (𝓝 0) := by
  simpa only [classical_budgets_equal] using original_fixed_diary_classical_upper_tail
    (order:=order) hm c hc b tau kappa beta hN htau hkappa ht hF hb habove hcap

/-- The coherent event uses ALL X/Z diary rows and the SAME optimized access
subset; its finite return retains the original reference/formation criterion. -/
theorem original_fixed_diary_coherent_upper_tail (hm : 0 < Fintype.card D)
    (c : ∀j,EvaporationClock (n j+1)) (hc : ∀j,0 < (c j).val)
    (b : ℕ → ℕ) (tau kappa beta : ℝ)
    (hN : Tendsto (fun j=>n j+1) atTop atTop) (htau : tau < 1) (hkappa : kappa < 1)
    (ht : Tendsto (fun j=>((c j).val : ℝ)/(n j+1 : ℕ)) atTop (𝓝 tau))
    (hF : Tendsto (fun j=>(Fintype.card (F j) : ℝ)/(n j+1 : ℕ)) atTop (𝓝 kappa))
    (hb : Tendsto (fun j=>(b j : ℝ)/(n j+1 : ℕ)) atTop (𝓝 beta))
    (habove : tupleProfile (2*Fintype.card D) tau kappa < beta)
    (hcap : beta < tupleProfileCap (2*Fintype.card D) tau) :
    Tendsto (fun j=>eventMass (scheduleLaw (order:=order j))
      (fun x=>b j < coherentBudget (sampledSchedule x.1 x.2) (c j))) atTop (𝓝 0) := by
  simpa only [rowCount,chosenBudget,if_true] using
    chosen_upper_tail (order:=order) true hm c hc b tau kappa beta hN htau hkappa ht hF hb habove hcap

end SixBirdsBH.Limits.OptimizedBudget.TupleUpperProfile

