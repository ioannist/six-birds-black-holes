import SixBirdsBH.Limits.OrderingHistory
import SixBirdsBH.Limits.OrderingCutDistribution
import SixBirdsBH.Limits.OrderingMark

/-! Exact one-cut rank probabilities of ONE actual uniform final channel.
The initial condition and three-term recurrence are proved from actual local
rank loss and the history-conditioned physical return. Scalar uniqueness then
identifies the earned probabilities with the explicit finite cutMass formula.
No Markov, count, or conditional-probability premise is supplied. -/
noncomputable section
open scoped BigOperators Matrix CharTwo
namespace SixBirdsBH.Limits.OrderingMarginalReturn
attribute [local instance] Classical.propDecidable
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
open SixBirdsBH.Decoding.PartialCut
open SixBirdsBH.Evaporation.UniformNormalizerChannels SixBirdsBH.Evaporation.FinalChannelSource
open SixBirdsBH.Limits.EarlyClassical SixBirdsBH.Limits.OrderingIsotropic
open SixBirdsBH.Limits.OrderingSupport SixBirdsBH.Limits.OrderingRank
open SixBirdsBH.Limits.OrderingHistory SixBirdsBH.Limits.OrderingMark
open SixBirdsBH.Limits.OrderingCutDistribution

variable {W : Type*} [Fintype W] [DecidableEq W]

private def identityChannel (T : Type*) [Fintype T] [DecidableEq T] :
    PhysicalNormalizerChannel T :=
  normalizerChannel (cliffordCircuitMatrix ([] : List (CliffordGate T))) (cliffordCircuit_isClifford _)

private theorem identity_label {T : Type*} [Fintype T] [DecidableEq T]
    (v : BinaryLabel T) : labelImage (identityChannel T) v=v := by
  rw [identityChannel,labelImage_word]
  rfl

private theorem lift_identity_label (A : Finset W) (v : BinaryLabel W) :
    labelImage (liftChannel A (identityChannel ↥A)) v=v := by
  have hr := lift_restrict A (identityChannel ↥A) v
  rw [identity_label] at hr
  apply Prod.ext
  · funext w
    by_cases hw:w∈A
    · exact congrArg (fun p : BinaryLabel ↥A=>p.1 ⟨w,hw⟩) hr
    · exact (lift_outside A (identityChannel ↥A) v w hw).1
  · funext w
    by_cases hw:w∈A
    · exact congrArg (fun p : BinaryLabel ↥A=>p.2 ⟨w,hw⟩) hr
    · exact (lift_outside A (identityChannel ↥A) v w hw).2

private theorem lifted_identity_transported (A : Finset W) (C : PhysicalNormalizerChannel W) :
    transportedZ (channelMul (liftChannel A (identityChannel ↥A)) C)=transportedZ C := by
  ext v
  rw [mem_transportedZ,mem_transportedZ]
  simp_rw [labelImage_mul,lift_identity_label]

/-- A deterministic one-wire rank loss is in {0,1,2}. This is earned from
actual coordinate rank-nullity, including boundaries of the isotropic rank. -/
theorem cut_dimension_one_wire (A : Finset W) (w : ↥A) (C : PhysicalNormalizerChannel W) :
    cutDimension (A.erase w.val) C≤cutDimension A C ∧
      cutDimension A C≤cutDimension (A.erase w.val) C+2 := by
  have h := next_dimension_add_emission A w (identityChannel ↥A) C
  have hb := planeRank_le_two (localIso A C)
    (inverseAnti (identityChannel ↥A) (canonicalPlane w))
  rw [←emission_rank_eq_plane] at hb
  have ht := lifted_identity_transported A C
  have he : cutDimension (A.erase w.val)
      (channelMul (liftChannel A (identityChannel ↥A)) C)=cutDimension (A.erase w.val) C := by
    unfold cutDimension
    rw [ht]
  rw [he] at h
  omega

variable {n : ℕ} (order : W ≃ Fin (n+1))

private def currentSet (c : ℕ) (hc : c≤n+1) : Finset W :=
  interiorSet (order:=order) ⟨c,by omega⟩

private def currentWire (c : ℕ) (hc : c<n+1) : ↥(currentSet order c (by omega)) :=
  ⟨order.symm ⟨c,hc⟩,by simp [currentSet,interiorSet]⟩

private theorem current_card (c : ℕ) (hc : c≤n+1) :
    (currentSet order c hc).card=n+1-c := interiorSet_card _

private theorem next_set (c : ℕ) (hc : c<n+1) :
    (currentSet order c (by omega)).erase (currentWire order c hc).val=
      currentSet order (c+1) (by omega) := by
  ext w
  have he : w=order.symm ⟨c,hc⟩ ↔ (order w).val=c := by
    constructor
    · intro h; subst w; simp
    · intro h; apply order.injective; apply Fin.ext; simpa using h
  simp only [currentSet,currentWire,interiorSet,Finset.mem_erase,Finset.mem_filter,
    Finset.mem_univ,true_and]
  simp only [ne_eq,he]
  omega

private theorem current_dimension (c : ℕ) (hc : c≤n+1) (C : PhysicalNormalizerChannel W) :
    cutDimension (currentSet order c hc) C=holeRank order C c :=
  (holeRank_eq_finrank_intersection C ⟨c,by omega⟩).symm

/-- The actual same-channel rank path can lose at most two stabilizers per
emitted qubit; it cannot gain a hole-supported stabilizer. -/
theorem hole_rank_one_step (c : ℕ) (hc : c<n+1) (C : PhysicalNormalizerChannel W) :
    holeRank order C (c+1)≤holeRank order C c ∧
      holeRank order C c≤holeRank order C (c+1)+2 := by
  have h := cut_dimension_one_wire (currentSet order c (by omega)) (currentWire order c hc) C
  rw [next_set,current_dimension,current_dimension] at h
  exact h

/-- Natural clock indexing is total; the returned formula below is restricted
only to the original legal cut interval. -/
def cutRankMass (c d : ℕ) : ℝ :=
  eventMass (uniformChannelLaw (W:=W)) (fun C=>holeRank order C c=d)

/-- Original source initial condition: the entire transported-Z space is in
the initial hole, of dimension exactly N. -/
theorem hole_rank_initial (C : PhysicalNormalizerChannel W) : holeRank order C 0=n+1 := by
  rw [holeRank_eq_finrank_intersection C (⟨0,by omega⟩ : EvaporationClock (n+1))]
  have hi : interiorSet (order:=order) (⟨0,by omega⟩ : EvaporationClock (n+1))=Finset.univ := by
    ext w
    simp [interiorSet]
  have hs : supportedOn (Finset.univ : Finset W)=⊤ := by
    ext v
    simp [supportedOn,zeroOn]
  rw [hi,hs,inf_top_eq,transportedZ_finrank]
  exact (Fintype.card_congr order).trans (Fintype.card_fin (n+1))

theorem cutRankMass_initial (d : ℕ) : cutRankMass order 0 d=if d=n+1 then 1 else 0 := by
  unfold cutRankMass eventMass
  simp_rw [hole_rank_initial]
  by_cases hd:d=n+1
  · simp [hd,uniformChannelLaw.total]
  · simp [hd,Ne.symm hd]

private theorem incoming_atom (c : ℕ) (hc : c<n+1) (d : ℕ) (j : Fin 3) :
    eventMass (uniformChannelLaw (W:=W)) (fun C=>holeRank order C c=d+j.val ∧
      holeRank order C (c+1)=d)=
      transitionProbability (n+1-c) (d+j.val) j.val*cutRankMass order c (d+j.val) := by
  have h := invariant_history_transition (currentSet order c (by omega)) (currentWire order c hc)
    (fun _=>True) (fun _ _=>Iff.rfl) (d+j.val) j.val
  rw [current_card,next_set] at h
  have he (C : PhysicalNormalizerChannel W) :
      (True ∧cutDimension (currentSet order c (by omega)) C=d+j.val ∧
        cutDimension (currentSet order (c+1) (by omega)) C+j.val=d+j.val) ↔
      (holeRank order C c=d+j.val ∧holeRank order C (c+1)=d) := by
    simp only [current_dimension,true_and,Nat.add_right_cancel_iff]
  have he' (C : PhysicalNormalizerChannel W) :
      (True ∧cutDimension (currentSet order c (by omega)) C=d+j.val) ↔
      holeRank order C c=d+j.val := by rw [current_dimension]; simp
  simpa only [he,he',cutRankMass] using h

/-- The scalar forward recurrence is a return from the actual physical
three-way event partition; it is not an input distribution/Markov assumption. -/
theorem cutRankMass_recurrence (c : ℕ) (hc : c<n+1) (d : ℕ) :
    cutRankMass order (c+1) d=cutRankMass order c d*p0 (n+1-c) d+
      cutRankMass order c (d+1)*p1 (n+1-c) (d+1)+
      cutRankMass order c (d+2)*p2 (n+1-c) (d+2) := by
  have hp : cutRankMass order (c+1) d=
      eventMass (uniformChannelLaw (W:=W)) (fun C=>holeRank order C c=d ∧holeRank order C (c+1)=d)+
      eventMass (uniformChannelLaw (W:=W)) (fun C=>holeRank order C c=d+1 ∧holeRank order C (c+1)=d)+
      eventMass (uniformChannelLaw (W:=W)) (fun C=>holeRank order C c=d+2 ∧holeRank order C (c+1)=d) := by
    unfold cutRankMass eventMass
    rw [←Finset.sum_add_distrib,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro C _
    have hl := hole_rank_one_step order c hc C
    by_cases hn:holeRank order C (c+1)=d
    · have hj : holeRank order C c=d ∨holeRank order C c=d+1 ∨holeRank order C c=d+2 := by omega
      rcases hj with hj|hj|hj <;> simp [hn,hj]
    · simp [hn]
  have h0 := incoming_atom order c hc d (0 : Fin 3)
  have h1 := incoming_atom order c hc d (1 : Fin 3)
  have h2 := incoming_atom order c hc d (2 : Fin 3)
  simp only [Fin.val_zero,Nat.add_zero,transitionProbability,if_true] at h0
  norm_num only [Fin.val_one,transitionProbability] at h1
  norm_num only [show (2 : Fin 3).val=2 from rfl,transitionProbability] at h2
  simp only [ite_false,ite_true] at h1 h2
  rw [hp,h0,h1,h2]
  ring

/-- Exact finite one-cut law under the actual uniform final-channel source,
including both boundary cuts and every infeasible rank (whose mass is zero). -/
theorem actual_cut_rank_mass (c : ℕ) (hc : c≤n+1) (d : ℕ) :
    cutRankMass order c d=cutMass (n+1) c d := by
  exact cutMass_unique (n+1) (cutRankMass order) (cutRankMass_initial order)
    (fun c hc d=>cutRankMass_recurrence order c hc d) c hc d

/-- The finite isotropic-count expression is therefore an actual source
probability, rather than a scalar-consistency certificate alone. -/
theorem actual_cut_rank_mass_as_counts (c d : ℕ) (hf : feasible (n+1) c d) :
    cutRankMass order c d=(OrderingLocalCounts.isotropicCount c (c-((n+1)-c-d)) : ℝ)*
      (OrderingLocalCounts.isotropicCount ((n+1)-c) d : ℝ)*
      symplecticFactor ((n+1)-c-d)/(OrderingLocalCounts.lagrangianCount (n+1) : ℝ) := by
  rw [actual_cut_rank_mass order c hf.1 d]
  exact cutMass_as_counts (n+1) c d hf

#print axioms cut_dimension_one_wire
#print axioms hole_rank_one_step
#print axioms hole_rank_initial
#print axioms cutRankMass_initial
#print axioms cutRankMass_recurrence
#print axioms actual_cut_rank_mass
#print axioms actual_cut_rank_mass_as_counts

end SixBirdsBH.Limits.OrderingMarginalReturn
