import SixBirdsBH.Limits.OrderingKernelLimit
import SixBirdsBH.Limits.OrderingStrictFinite
import SixBirdsBH.Limits.OrderingMarkLimit

/-! Exact original finite joint timing CDFs in both cut orders. All atoms
refer to ONE final channel and ONE diary mark. The finite kernel's physical
return is earned in OrderingKernelLimit; the mark average is earned in
OrderingStrictFinite. At fixed gap L the forward sum truncates at 2L+1,
so a subsequent centered limit needs only a FIXED FINITE sum, not a supplied
tail law. The final theorem returns the resulting centered finite-sum limit
to the ORIGINAL pair of timing observables on any actual growing wire family. -/
noncomputable section
open scoped BigOperators Matrix CharTwo
namespace SixBirdsBH.Limits.OrderingJointCDF
attribute [local instance] Classical.propDecidable
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Prediction
open SixBirdsBH.Decoding.PartialCut
open SixBirdsBH.Evaporation.UniformNormalizerChannels SixBirdsBH.Evaporation.FinalChannelSource
open SixBirdsBH.Prediction.OriginalSaturation
open SixBirdsBH.Limits.EarlyClassical SixBirdsBH.Limits.OrderingRank
open SixBirdsBH.Limits.OrderingSupport SixBirdsBH.Limits.OrderingMark
open SixBirdsBH.Limits.OrderingIsotropic SixBirdsBH.Limits.OrderingMarkedLaw
open SixBirdsBH.Limits.OrderingEvents SixBirdsBH.Limits.OrderingJointFinite
open SixBirdsBH.Limits.OrderingStrictFinite SixBirdsBH.Limits.OrderingCutDistribution
open SixBirdsBH.Limits.OrderingKernelLimit

private theorem finite_rank_partition {T : Type*} [Fintype T]
    (mu : FiniteLaw T) (P : T→Prop) (u v : T→ℕ) (K : ℕ)
    (hu : ∀x,u x<K) :
    eventMass mu (fun x=>P x ∧v x≤1)=
      ∑i∈Finset.range K,∑j∈Finset.range 2,
        eventMass mu (fun x=>P x ∧u x=i ∧v x=j) := by
  unfold eventMass
  symm
  calc
    _ = ∑i∈Finset.range K,∑x : T,∑j∈Finset.range 2,
        if P x ∧u x=i ∧v x=j then mu.mass x else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro j _
      dsimp only
      by_cases hx : P x ∧ u x=i ∧ v x=j <;> simp [hx]
    _ = ∑x : T,∑i∈Finset.range K,∑j∈Finset.range 2,
        if P x ∧u x=i ∧v x=j then mu.mass x else 0 := by
      rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro x _
      by_cases hP : P x
      · rw [Finset.sum_eq_single_of_mem (u x) (Finset.mem_range.mpr (hu x))]
        · by_cases hv : v x≤1
          · rw [Finset.sum_eq_single_of_mem (v x) (Finset.mem_range.mpr (by omega))]
            · simp [hP,hv]
            · intro j hj hne
              simp [hP,Ne.symm hne]
          · have hneq (j : ℕ) (hj : j∈Finset.range 2) : v x≠j := by
              have := Finset.mem_range.mp hj
              omega
            simp only [hP,hv,and_false,if_false]
            apply Finset.sum_eq_zero
            intro j hj
            simp [hneq j hj]
        · intro i hi hne
          apply Finset.sum_eq_zero
          intro j _
          simp [Ne.symm hne]
      · simp [hP]

private theorem bool_mass {T : Type*} [Fintype T]
    (mu : FiniteLaw T) (f : T→Bool) :
    (mu.push f).mass true=eventMass mu (fun x=>f x=true) := by
  unfold FiniteLaw.push eventMass
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : f x=true <;> simp only [hx,ite_true,ite_false]

variable {Z : Type*} [Fintype Z] [DecidableEq Z]
  {n : ℕ} {physicalOrder : EarlyWires Z ≃ Fin (n+1)}

/-- Original source probability, with both ORIGINAL timing observables. -/
def originalJointCDF (d : Unit→Bool) (f : Fin 0→Bool)
    (a b : EvaporationClock (n+1)) : ℝ :=
  ((scheduleLaw (order:=physicalOrder)).push (fun x=>decide
    (operationalCollapseTime (sampledSchedule x.1 x.2)≤a.val ∧
      classicalSaturationTime (sampledSchedule x.1 x.2) (Nat.succ_pos n) d f≤b.val))).mass true

theorem original_joint_cdf_as_event (d : Unit→Bool) (f : Fin 0→Bool)
    (a b : EvaporationClock (n+1)) :
    originalJointCDF (physicalOrder:=physicalOrder) d f a b=
      eventMass (uniformChannelLaw (W:=EarlyWires Z)) (fun C=>
        radiationFunctional (order:=physicalOrder) C a≠0 ∧holeRank physicalOrder C b.val≤1) := by
  unfold originalJointCDF
  rw [original_joint_cdf_law d f a b,bool_mass]
  simp only [decide_eq_true_eq]

private theorem local_hole (C : PhysicalNormalizerChannel (EarlyWires Z))
    (a : EvaporationClock (n+1)) :
    localRank (actualMarked (.inl ()) C).1 (interiorSet (order:=physicalOrder) a)=
      holeRank physicalOrder C a.val :=
  (holeRank_eq_finrank_intersection C a).symm

private theorem local_radiation (C : PhysicalNormalizerChannel (EarlyWires Z))
    (a : EvaporationClock (n+1)) :
    localRank (actualMarked (.inl ()) C).1 (radiationSet (order:=physicalOrder) a)=
      radiationRank physicalOrder C a.val :=
  (radiationRank_eq_finrank_intersection C a).symm

private theorem radiation_from_hole (C : PhysicalNormalizerChannel (EarlyWires Z))
    (a : EvaporationClock (n+1)) :
    radiationRank physicalOrder C a.val=2*a.val+holeRank physicalOrder C a.val-(n+1) := by
  have h := signedDeficit_eq_holeRank physicalOrder C a.val (by omega)
  unfold signedDeficit at h
  omega

private theorem actual_hole_le (C : PhysicalNormalizerChannel (EarlyWires Z))
    (a : EvaporationClock (n+1)) : holeRank physicalOrder C a.val≤n+1 := by
  have h := localRank_le (actualMarked (.inl ()) C).1 (interiorSet (order:=physicalOrder) a)
  rw [local_hole] at h
  exact h.trans_eq ((Fintype.card_congr physicalOrder).trans (Fintype.card_fin _))

/-- The SAME marked event factors on a joint two-rank atom. The radiation
dimension is derived from the actual complementary-rank identity. -/
theorem marked_rank_atom (a b : EvaporationClock (n+1)) (d e : ℕ) :
    eventMass (uniformChannelLaw (W:=EarlyWires Z)) (fun C=>
      radiationFunctional (order:=physicalOrder) C a≠0 ∧
        holeRank physicalOrder C a.val=d ∧holeRank physicalOrder C b.val=e)=
      markGain (n+1) (2*a.val+d-(n+1))*
        eventMass (uniformChannelLaw (W:=EarlyWires Z)) (fun C=>
          holeRank physicalOrder C a.val=d ∧holeRank physicalOrder C b.val=e) := by
  let B : IsoSubspace (EarlyWires Z) (Fintype.card (EarlyWires Z))→Prop := fun K=>
    localRank K (interiorSet (order:=physicalOrder) a)=d ∧
    localRank K (interiorSet (order:=physicalOrder) b)=e ∧
    localRank K (radiationSet (order:=physicalOrder) a)=2*a.val+d-(n+1)
  have hr (K) (h : B K) :
      localRank K (radiationSet (order:=physicalOrder) a)=2*a.val+d-(n+1) := h.2.2
  have hb (C : PhysicalNormalizerChannel (EarlyWires Z)) :
      B (actualMarked (.inl ()) C).1 ↔
        holeRank physicalOrder C a.val=d ∧holeRank physicalOrder C b.val=e := by
    dsimp only [B]
    rw [local_hole,local_hole,local_radiation]
    constructor
    · intro h
      exact ⟨h.1,h.2.1⟩
    · intro h
      exact ⟨h.1,h.2,by simpa only [h.1] using radiation_from_hole (physicalOrder:=physicalOrder) C a⟩
  have h := constant_mark_factor (.inl () : EarlyWires Z)
    (radiationSet (order:=physicalOrder) a) B (2*a.val+d-(n+1)) hr
  simp_rw [actual_detects_iff,hb] at h
  have hN : Fintype.card (EarlyWires Z)=n+1 :=
    (Fintype.card_congr physicalOrder).trans (Fintype.card_fin _)
  simpa only [hN] using h

private theorem joint_rank_forward (a b : EvaporationClock (n+1))
    (hab : a.val≤b.val) (d e : ℕ) :
    eventMass (uniformChannelLaw (W:=EarlyWires Z)) (fun C=>
      holeRank physicalOrder C a.val=d ∧holeRank physicalOrder C b.val=e)=
      cutMass (n+1) a.val d*finiteKernel (n+1-a.val) (b.val-a.val) d e := by
  have he : a.val+(b.val-a.val)=b.val := Nat.add_sub_of_le hab
  have h := actual_two_cut_rank_mass physicalOrder a.val (b.val-a.val) d e (by omega)
  simpa only [twoCutMass,he] using h

private theorem joint_rank_backward (a b : EvaporationClock (n+1))
    (hba : b.val≤a.val) (d e : ℕ) :
    eventMass (uniformChannelLaw (W:=EarlyWires Z)) (fun C=>
      holeRank physicalOrder C a.val=d ∧holeRank physicalOrder C b.val=e)=
      cutMass (n+1) b.val e*finiteKernel (n+1-b.val) (a.val-b.val) e d := by
  have h := joint_rank_forward (physicalOrder:=physicalOrder) b a hba e d
  have he : eventMass (uniformChannelLaw (W:=EarlyWires Z)) (fun C=>
      holeRank physicalOrder C a.val=d ∧holeRank physicalOrder C b.val=e)=
      eventMass (uniformChannelLaw (W:=EarlyWires Z)) (fun C=>
        holeRank physicalOrder C b.val=e ∧holeRank physicalOrder C a.val=d) := by
    simp only [and_comm]
  exact he.trans h

private theorem cdf_partition (d : Unit→Bool) (f : Fin 0→Bool)
    (a b : EvaporationClock (n+1)) :
    originalJointCDF (physicalOrder:=physicalOrder) d f a b=
      ∑i∈Finset.range (n+2),∑j∈Finset.range 2,
        eventMass (uniformChannelLaw (W:=EarlyWires Z)) (fun C=>
          radiationFunctional (order:=physicalOrder) C a≠0 ∧
            holeRank physicalOrder C a.val=i ∧holeRank physicalOrder C b.val=j) := by
  rw [original_joint_cdf_as_event]
  exact finite_rank_partition _ _ _ _ _ (fun C=>by have := actual_hole_le (physicalOrder:=physicalOrder) C a; omega)

/-- Exact original joint timing CDF, detection cut no later than saturation
cut. The rank sum includes every possible starting hole rank and both final
saturated ranks, with the same actual finite kernel throughout. -/
theorem original_joint_cdf_forward (d : Unit→Bool) (f : Fin 0→Bool)
    (a b : EvaporationClock (n+1)) (hab : a.val≤b.val) :
    originalJointCDF (physicalOrder:=physicalOrder) d f a b=
      ∑i∈Finset.range (n+2),
        markGain (n+1) (2*a.val+i-(n+1))*cutMass (n+1) a.val i*
          (finiteKernel (n+1-a.val) (b.val-a.val) i 0+
            finiteKernel (n+1-a.val) (b.val-a.val) i 1) := by
  rw [cdf_partition d f a b]
  apply Finset.sum_congr rfl
  intro i _
  simp_rw [marked_rank_atom a b i,joint_rank_forward a b hab i]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add]
  ring

/-- Reverse cut order has an even shorter exact sum: rank can only decrease,
so the later detection rank i is at most the earlier saturated rank j≤1. -/
theorem original_joint_cdf_backward (d : Unit→Bool) (f : Fin 0→Bool)
    (a b : EvaporationClock (n+1)) (hba : b.val≤a.val) :
    originalJointCDF (physicalOrder:=physicalOrder) d f a b=
      ∑j∈Finset.range 2,cutMass (n+1) b.val j*
        ∑i∈Finset.range (j+1),markGain (n+1) (2*a.val+i-(n+1))*
          finiteKernel (n+1-b.val) (a.val-b.val) j i := by
  rw [cdf_partition d f a b,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := Finset.mem_range.mp hj
  simp_rw [marked_rank_atom a b,joint_rank_backward a b hba]
  have hs : (∑i∈Finset.range (n+2),markGain (n+1) (2*a.val+i-(n+1))*
      finiteKernel (n+1-b.val) (a.val-b.val) j i)=
      ∑i∈Finset.range (j+1),markGain (n+1) (2*a.val+i-(n+1))*
        finiteKernel (n+1-b.val) (a.val-b.val) j i := by
    symm
    apply Finset.sum_subset (Finset.range_mono (by omega : j+1≤n+2))
    intro i hi hnot
    have hi' : j < i := by
      have : ¬ (i < j+1) := by simpa only [Finset.mem_range] using hnot
      omega
    rw [finiteKernel_eq_zero_of_unreachable _ _ _ _ (Or.inl hi'),mul_zero]
  calc
    _ = cutMass (n+1) b.val j*
        ∑i∈Finset.range (n+2),markGain (n+1) (2*a.val+i-(n+1))*
          finiteKernel (n+1-b.val) (a.val-b.val) j i := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by rw [hs]

/-- Fixed-gap forward formula. The number of terms is independent of N.
The extra size assumption is automatic along every centered growing family. -/
theorem original_joint_cdf_forward_bounded (d : Unit→Bool) (f : Fin 0→Bool)
    (a b : EvaporationClock (n+1)) (hab : a.val≤b.val)
    (hsize : 2*(b.val-a.val)+1≤n+1) :
    originalJointCDF (physicalOrder:=physicalOrder) d f a b=
      ∑i∈Finset.range (2*(b.val-a.val)+2),
        markGain (n+1) (2*a.val+i-(n+1))*cutMass (n+1) a.val i*
          (finiteKernel (n+1-a.val) (b.val-a.val) i 0+
            finiteKernel (n+1-a.val) (b.val-a.val) i 1) := by
  rw [original_joint_cdf_forward d f a b hab]
  symm
  apply Finset.sum_subset (Finset.range_mono (by omega))
  intro i hi hnot
  have hi' : 2*(b.val-a.val)+2 ≤ i := by
    have : ¬ (i < 2*(b.val-a.val)+2) := by simpa only [Finset.mem_range] using hnot
    omega
  have h0 := finiteKernel_eq_zero_of_unreachable (n+1-a.val) (b.val-a.val) i 0
    (Or.inr (by omega))
  have h1 := finiteKernel_eq_zero_of_unreachable (n+1-a.val) (b.val-a.val) i 1
    (Or.inr (by omega))
  rw [h0,h1,zero_add,mul_zero]

open scoped Topology
open Filter SixBirdsBH.Limits.OrderingProductLimit SixBirdsBH.Limits.OrderingMarkLimit

/-- N=2(M+1)+δ, written with an explicit final successor for the original
clock API. This starts at positive physical size even in the even sector. -/
def centeredN (δ M : ℕ) : ℕ := 2*M+δ+2

/-- The clamp only makes the finitely many small-size clocks lawful. Its
eventual value is exactly floor(N/2)+s within the chosen parity sector. -/
def centeredClock (δ M : ℕ) (s : ℤ) : EvaporationClock (centeredN δ M) :=
  ⟨min (centeredCut (M+1) s) (centeredN δ M),by omega⟩

def centeredIndex (δ : ℕ) (s : ℤ) (d : ℕ) : ℕ := (2*s-(δ : ℤ)+(d : ℤ)).toNat

/-- Infeasible negative integer dimensions contribute zero, rather than
being mistaken for the nonzero limiting r=0 atom. -/
def centeredRankLimit (δ : ℕ) (s : ℤ) (d : ℕ) : ℝ :=
  if 0≤2*s-(δ : ℤ)+(d : ℤ) then
    C*(2 : ℝ)⁻¹^(centeredIndex δ s d*d)/(cProd (centeredIndex δ s d)*cProd d)
  else 0

def centeredMarkLimit (δ : ℕ) (s : ℤ) (d : ℕ) : ℝ :=
  1-(2 : ℝ)⁻¹^(centeredIndex δ s d)

/-- Explicit limiting joint CDF. Every sum is finite at fixed integer
offsets s,t; the two branches reflect the actual order of the two cuts. -/
def centeredCDF (δ : ℕ) (s t : ℤ) : ℝ :=
  if s≤t then
    ∑d∈Finset.range (2*(t-s).toNat+2),
      centeredMarkLimit δ s d*centeredRankLimit δ s d*
        (limitKernel (t-s).toNat d 0+limitKernel (t-s).toNat d 1)
  else
    ∑e∈Finset.range 2,centeredRankLimit δ t e*
      ∑d∈Finset.range (e+1),centeredMarkLimit δ s d*limitKernel (s-t).toNat e d

private theorem neg_abs_le (s : ℤ) : -(s.natAbs : ℤ)≤s := by
  have h : -s≤((-s).natAbs : ℤ) := Int.le_natAbs
  rw [Int.natAbs_neg] at h
  omega

private theorem centered_clock_eventually (δ : ℕ) (s : ℤ) :
    ∀ᶠ M : ℕ in atTop,
      (centeredClock δ M s).val=centeredCut (M+1) s ∧
      ((centeredClock δ M s).val : ℤ)=((M+1 : ℕ) : ℤ)+s := by
  filter_upwards [eventually_ge_atTop (s.natAbs+δ+1)] with M hM
  have hs : s≤(s.natAbs : ℤ) := Int.le_natAbs
  have hs' : -(s.natAbs : ℤ)≤s := neg_abs_le s
  have hnonneg : 0≤((M+1 : ℕ) : ℤ)+s := by omega
  have hcast := Int.toNat_of_nonneg hnonneg
  have hle : centeredCut (M+1) s≤centeredN δ M := by
    dsimp [centeredCut,centeredN]
    omega
  change min (centeredCut (M+1) s) (centeredN δ M)=centeredCut (M+1) s ∧ _
  refine ⟨min_eq_left hle,?_⟩
  change ((min (centeredCut (M+1) s) (centeredN δ M) : ℕ) : ℤ)=_
  rw [min_eq_left hle]
  exact hcast

private theorem centeredN_tendsto (δ : ℕ) : Tendsto (centeredN δ) atTop atTop := by
  apply tendsto_atTop_mono (fun M=>by change M≤centeredN δ M; dsimp [centeredN]; omega)
  exact tendsto_id

private theorem centered_hole_tendsto (δ : ℕ) (s : ℤ) :
    Tendsto (fun M=>(centeredN δ M)-(centeredClock δ M s).val) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [centered_clock_eventually δ s,eventually_ge_atTop (b+s.natAbs+1)]
    with M hc hM
  have hs : s≤(s.natAbs : ℤ) := Int.le_natAbs
  dsimp only [centeredN]
  omega

private theorem centered_gap_eventually (δ : ℕ) (s t : ℤ) (hst : s≤t) :
    ∀ᶠ M : ℕ in atTop,
      (centeredClock δ M s).val≤(centeredClock δ M t).val ∧
      (centeredClock δ M t).val-(centeredClock δ M s).val=(t-s).toNat := by
  filter_upwards [centered_clock_eventually δ s,centered_clock_eventually δ t]
    with M hs ht
  have hcast := Int.toNat_of_nonneg (sub_nonneg.mpr hst)
  constructor <;> omega

private theorem centered_index_eventually (δ : ℕ) (s : ℤ) (d : ℕ) :
    ∀ᶠ M : ℕ in atTop,
      2*(centeredClock δ M s).val+d-centeredN δ M=centeredIndex δ s d := by
  filter_upwards [centered_clock_eventually δ s] with M hs
  dsimp only [centeredIndex,centeredN]
  omega

private theorem centered_rank_limit (δ : ℕ) (hδ : δ≤1) (s : ℤ) (d : ℕ) :
    Tendsto (fun M=>cutMass (centeredN δ M) (centeredClock δ M s).val d) atTop
      (𝓝 (centeredRankLimit δ s d)) := by
  have hshift : Tendsto (fun M : ℕ=>M+1) atTop atTop := tendsto_add_atTop_nat 1
  by_cases hr : 0≤2*s-(δ : ℤ)+(d : ℤ)
  · have hr' : (centeredIndex δ s d : ℤ)=2*s-(δ : ℤ)+(d : ℤ) :=
      Int.toNat_of_nonneg hr
    have h := (centered_cutMass_limit δ hδ s d (centeredIndex δ s d) hr').comp hshift
    rw [centeredRankLimit,if_pos hr]
    apply h.congr'
    filter_upwards [centered_clock_eventually δ s] with M hc
    have hN : 2*(M+1)+δ=centeredN δ M := by dsimp [centeredN]; omega
    simp only [Function.comp_apply,hN,hc.1]
  · have h := (centered_cutMass_limit_of_negative δ s d (by omega)).comp hshift
    rw [centeredRankLimit,if_neg hr]
    apply h.congr'
    filter_upwards [centered_clock_eventually δ s] with M hc
    have hN : 2*(M+1)+δ=centeredN δ M := by dsimp [centeredN]; omega
    simp only [Function.comp_apply,hN,hc.1]

private theorem centered_mark_limit (δ : ℕ) (s : ℤ) (d : ℕ) :
    Tendsto (fun M=>markGain (centeredN δ M)
      (2*(centeredClock δ M s).val+d-centeredN δ M)) atTop
      (𝓝 (centeredMarkLimit δ s d)) := by
  have h := markGain_limit (centeredIndex δ s d) (centeredN_tendsto δ)
  apply h.congr'
  filter_upwards [centered_index_eventually δ s d] with M hi
  rw [hi]

/-- Full centered ORIGINAL joint timing CDF for arbitrary fixed integer
offsets, either parity, and any actual original growing wire/order family.
No desired limit, tail estimate, Markov law or normalization is a premise.
Zero-mass and infeasible-rank atoms are retained in the finite formulas. -/
theorem original_centered_joint_cdf_limit (δ : ℕ) (hδ : δ≤1) (s t : ℤ)
    (Zs : ℕ→Type*) [∀M,Fintype (Zs M)] [∀M,DecidableEq (Zs M)]
    (orders : ∀M,EarlyWires (Zs M)≃Fin (centeredN δ M))
    (d : Unit→Bool) (f : Fin 0→Bool) :
    Tendsto (fun M=>originalJointCDF (physicalOrder:=orders M) d f
      (centeredClock δ M s) (centeredClock δ M t)) atTop (𝓝 (centeredCDF δ s t)) := by
  by_cases hst : s≤t
  · rw [centeredCDF,if_pos hst]
    have hterm (i : ℕ) :
        Tendsto (fun M=>markGain (centeredN δ M)
          (2*(centeredClock δ M s).val+i-centeredN δ M)*
          cutMass (centeredN δ M) (centeredClock δ M s).val i*
          (finiteKernel (centeredN δ M-(centeredClock δ M s).val) (t-s).toNat i 0+
            finiteKernel (centeredN δ M-(centeredClock δ M s).val) (t-s).toNat i 1)) atTop
          (𝓝 (centeredMarkLimit δ s i*centeredRankLimit δ s i*
            (limitKernel (t-s).toNat i 0+limitKernel (t-s).toNat i 1))) := by
      exact ((centered_mark_limit δ s i).mul (centered_rank_limit δ hδ s i)).mul
        (((finiteKernel_limit (t-s).toNat i 0).comp (centered_hole_tendsto δ s)).add
          ((finiteKernel_limit (t-s).toNat i 1).comp (centered_hole_tendsto δ s)))
    have hsum := tendsto_finset_sum (Finset.range (2*(t-s).toNat+2)) (fun i _=>hterm i)
    apply hsum.congr'
    filter_upwards [centered_gap_eventually δ s t hst,
      (centeredN_tendsto δ).eventually_ge_atTop (2*(t-s).toNat+1)] with M hg hsize
    have h := original_joint_cdf_forward_bounded (physicalOrder:=orders M) d f
      (centeredClock δ M s) (centeredClock δ M t) hg.1 (by simpa only [hg.2] using hsize)
    simpa only [hg.2] using h.symm
  · rw [centeredCDF,if_neg hst]
    have hts : t≤s := by omega
    have hterm (e : ℕ) :
        Tendsto (fun M=>cutMass (centeredN δ M) (centeredClock δ M t).val e*
          ∑i∈Finset.range (e+1),markGain (centeredN δ M)
            (2*(centeredClock δ M s).val+i-centeredN δ M)*
            finiteKernel (centeredN δ M-(centeredClock δ M t).val) (s-t).toNat e i) atTop
          (𝓝 (centeredRankLimit δ t e*
            ∑i∈Finset.range (e+1),centeredMarkLimit δ s i*limitKernel (s-t).toNat e i)) := by
      exact (centered_rank_limit δ hδ t e).mul
        (tendsto_finset_sum (Finset.range (e+1)) (fun i _=>
          (centered_mark_limit δ s i).mul ((finiteKernel_limit (s-t).toNat e i).comp
            (centered_hole_tendsto δ t))))
    have hsum := tendsto_finset_sum (Finset.range 2) (fun e _=>hterm e)
    apply hsum.congr'
    filter_upwards [centered_gap_eventually δ t s hts] with M hg
    have h := original_joint_cdf_backward (physicalOrder:=orders M) d f
      (centeredClock δ M s) (centeredClock δ M t) hg.1
    simpa only [hg.2] using h.symm

#print axioms original_joint_cdf_as_event
#print axioms marked_rank_atom
#print axioms original_joint_cdf_forward
#print axioms original_joint_cdf_backward
#print axioms original_joint_cdf_forward_bounded
#print axioms original_centered_joint_cdf_limit

end SixBirdsBH.Limits.OrderingJointCDF
