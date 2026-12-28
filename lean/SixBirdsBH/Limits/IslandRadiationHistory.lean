import SixBirdsBH.Limits.IslandCriticalReturn
import SixBirdsBH.Limits.OrderingHistory

/-! Nested radiation cuts on one physical isotropic subspace. At a fixed
cut, physical Cliffords on the radiation preserve every later rank, and
the same action on the current local restriction determines earlier ranks. -/
noncomputable section
open scoped BigOperators CharTwo

namespace SixBirdsBH.Limits.IslandRadiationHistory
open SixBirdsBH.Evaporation SixBirdsBH.Decoding.PartialCut
open UniformNormalizerChannels FinalChannelSource
open OrderingIsotropic OrderingHistory EarlyClassical IslandCriticalOrbit
open OrderingSupport IslandCriticalSource IslandCriticalSupport
open SixBirdsBH.Prediction

variable {W : Type*} [Fintype W] [DecidableEq W]

def radiationRank (A : Finset W) (K : Submodule (ZMod 2) (BinaryLabel W)) : ℕ :=
  Module.finrank (ZMod 2) ↥(K ⊓ supportedOn A)

private def localRestriction (A : Finset W) (K : Submodule (ZMod 2) (BinaryLabel W)) :
    Submodule (ZMod 2) (BinaryLabel ↥A) := K.comap (extendLabel A)

omit [Fintype W] in
private theorem restrict_extend' (A : Finset W) (u : BinaryLabel ↥A) :
    restrictLabel A (extendLabel A u) = u := by
  apply Prod.ext <;> funext w <;> simp [extendLabel, restrictLabel]

private theorem extend_supported' (A : Finset W) (u : BinaryLabel ↥A) :
    extendLabel A u ∈ supportedOn A := by
  intro w hw
  simp [extendLabel, Finset.mem_compl.mp hw]

private theorem extend_restrict' (A : Finset W) (u : BinaryLabel W) (hu : u ∈ supportedOn A) :
    extendLabel A (restrictLabel A u) = u := by
  apply Prod.ext <;> funext w <;> by_cases hw : w ∈ A
  · simp [extendLabel, restrictLabel, hw]
  · simpa [extendLabel, restrictLabel, hw] using (hu w (Finset.mem_compl.mpr hw)).1.symm
  · simp [extendLabel, restrictLabel, hw]
  · simpa [extendLabel, restrictLabel, hw] using (hu w (Finset.mem_compl.mpr hw)).2.symm

omit [Fintype W] in
private theorem extend_injective (A : Finset W) : Function.Injective (extendLabel A) := by
  intro u v h
  simpa only [restrict_extend'] using congrArg (restrictLabel A) h

private theorem restriction_extend (A : Finset W) (K : Submodule (ZMod 2) (BinaryLabel W)) :
    (localRestriction A K).map (extendLabel A) = K ⊓ supportedOn A := by
  ext v
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨hu, extend_supported' A u⟩
  · intro hv
    refine Submodule.mem_map.mpr ⟨restrictLabel A v, ?_, extend_restrict' A v hv.2⟩
    change extendLabel A (restrictLabel A v) ∈ K
    rw [extend_restrict' A v hv.2]
    exact hv.1

private theorem earlier_rank (A J : Finset W) (hJA : J ⊆ A)
    (K : Submodule (ZMod 2) (BinaryLabel W)) :
    radiationRank J ((localRestriction A K).map (extendLabel A)) = radiationRank J K := by
  have hs : supportedOn J ≤ supportedOn A := by
    intro u hu w hw
    exact hu w (Finset.mem_compl.mpr (fun hj => Finset.mem_compl.mp hw (hJA hj)))
  rw [radiationRank, radiationRank, restriction_extend, inf_assoc, inf_eq_right.mpr hs]

private theorem lift_supports (A J : Finset W) (hAJ : A ⊆ J) (U : PhysicalNormalizerChannel ↥A)
    (v : BinaryLabel W) : labelImage (liftChannel A U) v ∈ supportedOn J ↔ v ∈ supportedOn J := by
  constructor <;> intro hv w hw
  · have hwa : w ∉ A := fun ha => (Finset.mem_compl.mp hw) (hAJ ha)
    simpa only [(lift_outside A U v w hwa).1, (lift_outside A U v w hwa).2] using hv w hw
  · have hwa : w ∉ A := fun ha => (Finset.mem_compl.mp hw) (hAJ ha)
    rw [(lift_outside A U v w hwa).1, (lift_outside A U v w hwa).2]
    exact hv w hw

private theorem lift_extend' (A : Finset W) (U : PhysicalNormalizerChannel ↥A) (u : BinaryLabel ↥A) :
    labelImage (liftChannel A U) (extendLabel A u) = extendLabel A (labelImage U u) := by
  have hf := (lift_supports A A Finset.Subset.rfl U _).mpr (extend_supported' A u)
  rw [← extend_restrict' A _ hf, lift_restrict, restrict_extend']

private theorem lift_action (A : Finset W) (U : PhysicalNormalizerChannel ↥A)
    (K : Submodule (ZMod 2) (BinaryLabel W)) :
    localRestriction A (K.map (labelImage (liftChannel A U)).toLinearMap) =
      (localRestriction A K).map (labelImage U).toLinearMap := by
  ext v
  constructor
  · intro hv
    obtain ⟨u, hu, he⟩ := Submodule.mem_map.mp hv
    have hp : labelImage (liftChannel A U) u = extendLabel A v := he
    have hUs : u ∈ supportedOn A := (lift_supports A A Finset.Subset.rfl U u).mp
      (hp ▸ extend_supported' A v)
    refine Submodule.mem_map.mpr ⟨restrictLabel A u, ?_, ?_⟩
    · change extendLabel A (restrictLabel A u) ∈ K
      rwa [extend_restrict' A u hUs]
    · simpa only [lift_restrict, restrict_extend'] using congrArg (restrictLabel A) hp
  · rintro ⟨u, hu, rfl⟩
    change extendLabel A (labelImage U u) ∈ K.map (labelImage (liftChannel A U)).toLinearMap
    rw [← lift_extend']
    exact Submodule.mem_map.mpr ⟨extendLabel A u, hu, rfl⟩

private theorem later_rank (A J : Finset W) (hAJ : A ⊆ J)
    (U : PhysicalNormalizerChannel ↥A) (K : Submodule (ZMod 2) (BinaryLabel W)) :
    radiationRank J (K.map (labelImage (liftChannel A U)).toLinearMap) = radiationRank J K := by
  let g := labelImage (liftChannel A U)
  have he : (K ⊓ supportedOn J).map g.toLinearMap = K.map g.toLinearMap ⊓ supportedOn J := by
    ext v
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨Submodule.mem_map.mpr ⟨u, hu.1, rfl⟩, (lift_supports A J hAJ U u).mpr hu.2⟩
    · intro hv
      obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.mp hv.1
      exact Submodule.mem_map.mpr ⟨u, ⟨hu, (lift_supports A J hAJ U u).mp hv.2⟩, rfl⟩
  change Module.finrank (ZMod 2) ↥(K.map g.toLinearMap ⊓ supportedOn J) = _
  rw [← he]
  exact g.finrank_map_eq _

private theorem extend_pairing (A : Finset W) (u v : BinaryLabel ↥A) :
    labelPairing (extendLabel A u) (extendLabel A v) = labelPairing u v := by
  rw [labelPairing_apply, labelPairing_apply, dotProduct, dotProduct, dotProduct, dotProduct,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  let term (w : W) := (extendLabel A u).1 w * (extendLabel A v).2 w +
    (extendLabel A u).2 w * (extendLabel A v).1 w
  change (∑ w, term w) = _
  have hs : (∑ w ∈ A, term w) = ∑ w, term w := by
    apply Finset.sum_subset (Finset.subset_univ A)
    intro w _ hw
    simp [term, extendLabel, hw]
  rw [← hs]
  rw [Finset.sum_subtype (p:=fun w => w ∈ A) A (fun _ => Iff.rfl) term]
  apply Finset.sum_congr rfl
  intro w _
  simp [term, extendLabel, w.property]

private def localIso {d : ℕ} (A : Finset W) (K : IsoSubspace W d) :
    IsoSubspace ↥A (radiationRank A K.val) :=
  ⟨localRestriction A K.val, by
    constructor
    · change _ = Module.finrank (ZMod 2) ↥(K.val ⊓ supportedOn A)
      rw [← restriction_extend]
      symm
      calc
        _ = Module.finrank (ZMod 2) ↥(LinearMap.range
            ((extendLabel A).comp (localRestriction A K.val).subtype)) := by
          rw [LinearMap.range_comp, Submodule.range_subtype]
        _ = _ := LinearMap.finrank_range_of_inj ((extend_injective A).comp Subtype.val_injective)
    · intro u hu v hv
      rw [← extend_pairing A u v]
      exact K.property.2 _ hu _ hv⟩

private theorem local_rank_le {d : ℕ} (K : IsoSubspace W d) : d ≤ Fintype.card W := by
  have h := Submodule.finrank_mono (isotropic_le_perp K)
  rw [K.property.1, perp,
    LinearMap.BilinForm.finrank_orthogonal pairing_nondegenerate pairing_refl,
    K.property.1] at h
  have hw : Module.finrank (ZMod 2) (BinaryLabel W) = 2 * Fintype.card W := by
    simp [BinaryLabel, Module.finrank_prod, Module.finrank_fintype_fun_eq_card, two_mul]
  rw [hw] at h
  omega

private theorem event_twirl (A : Finset W) (P : PhysicalNormalizerChannel W → Prop) :
    eventMass uniformChannelLaw P = ∑ C : PhysicalNormalizerChannel W, uniformChannelLaw.mass C *
      eventMass (uniformChannelLaw (W:=↥A)) (fun U => P (channelMul (liftChannel A U) C)) := by
  classical
  have h (U : PhysicalNormalizerChannel ↥A) :
      eventMass uniformChannelLaw P = eventMass uniformChannelLaw (fun C => P (channelMul (liftChannel A U) C)) := by
    rw [← eventMass_push uniformChannelLaw (channelMul (liftChannel A U)) P, uniform_left_translation]
  calc
    _ = ∑ U : PhysicalNormalizerChannel ↥A, uniformChannelLaw.mass U * eventMass uniformChannelLaw P := by
      rw [← Finset.sum_mul, uniformChannelLaw.total, one_mul]
    _ = ∑ U : PhysicalNormalizerChannel ↥A, uniformChannelLaw.mass U *
        eventMass uniformChannelLaw (fun C => P (channelMul (liftChannel A U) C)) := by simp_rw [← h]
    _ = _ := by
      unfold eventMass
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro C _
      apply Finset.sum_congr rfl
      intro U _
      by_cases hp : P (channelMul (liftChannel A U) C) <;> simp [hp, mul_comm]

private theorem factor_after_twirl (A : Finset W) (P G Q : PhysicalNormalizerChannel W → Prop)
    (hG : ∀ U C, G (channelMul (liftChannel A U) C) ↔ G C)
    (hQ : ∀ U C, Q (channelMul (liftChannel A U) C) ↔ Q C)
    (p : ℝ) (hp : ∀ C, G C →
      eventMass uniformChannelLaw (fun U => P (channelMul (liftChannel A U) C)) = p) :
    eventMass uniformChannelLaw (fun C => P C ∧ G C ∧ Q C) =
      p * eventMass uniformChannelLaw (fun C => G C ∧ Q C) := by
  classical
  rw [event_twirl A (fun C => P C ∧ G C ∧ Q C)]
  unfold eventMass at ⊢
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro C _
  by_cases hgq : G C ∧ Q C
  · have hInner : eventMass uniformChannelLaw (fun U =>
        P (channelMul (liftChannel A U) C) ∧ G (channelMul (liftChannel A U) C) ∧
          Q (channelMul (liftChannel A U) C)) = p := by
      simp_rw [hG, hQ, hgq.1, hgq.2, and_self, and_true]
      exact hp C hgq.1
    unfold eventMass at hInner
    rw [hInner, if_pos hgq, mul_comm]
  · have hInner (U : PhysicalNormalizerChannel ↥A) :
        ¬(P (channelMul (liftChannel A U) C) ∧ G (channelMul (liftChannel A U) C) ∧
          Q (channelMul (liftChannel A U) C)) := fun h => hgq ⟨(hG U C).mp h.2.1, (hQ U C).mp h.2.2⟩
    simp [hgq, hInner]

/-- Conditioning complete earlier rank observations on the current rank
does not change any joint event of future ranks on the same Clifford output.
The product form also covers an unsupported current rank. -/
theorem radiation_history_factorization {d : ℕ} (K : IsoSubspace W d) (A : Finset W)
    {I J : Type*} (earlier : I → Finset W) (later : J → Finset W)
    (hEarlier : ∀ i, earlier i ⊆ A) (hLater : ∀ j, A ⊆ later j)
    (past : (I → ℕ) → Prop) (future : (J → ℕ) → Prop) (r : ℕ) :
    let P (C : PhysicalNormalizerChannel W) := past (fun i => radiationRank (earlier i) (subspaceAction C K).val)
    let G (C : PhysicalNormalizerChannel W) := radiationRank A (subspaceAction C K).val = r
    let Q (C : PhysicalNormalizerChannel W) := future (fun j => radiationRank (later j) (subspaceAction C K).val)
    eventMass uniformChannelLaw (fun C => P C ∧ G C ∧ Q C) * eventMass uniformChannelLaw G =
      eventMass uniformChannelLaw (fun C => P C ∧ G C) * eventMass uniformChannelLaw (fun C => G C ∧ Q C) := by
  classical
  let P (C : PhysicalNormalizerChannel W) := past (fun i => radiationRank (earlier i) (subspaceAction C K).val)
  let G (C : PhysicalNormalizerChannel W) := radiationRank A (subspaceAction C K).val = r
  let Q (C : PhysicalNormalizerChannel W) := future (fun j => radiationRank (later j) (subspaceAction C K).val)
  have hG (U : PhysicalNormalizerChannel ↥A) (C : PhysicalNormalizerChannel W) :
      G (channelMul (liftChannel A U) C) ↔ G C := by
    simp only [G, subspaceAction_mul]
    exact congrArg (· = r) (later_rank A A Finset.Subset.rfl U (subspaceAction C K).val) |>.to_iff
  have hQ (U : PhysicalNormalizerChannel ↥A) (C : PhysicalNormalizerChannel W) :
      Q (channelMul (liftChannel A U) C) ↔ Q C := by
    simp only [Q, subspaceAction_mul]
    have he (j : J) := later_rank A (later j) (hLater j) U (subspaceAction C K).val
    simp_rw [show ∀ j, radiationRank (later j) (subspaceAction (liftChannel A U) (subspaceAction C K)).val =
      radiationRank (later j) (subspaceAction C K).val from he]
  have hCommon : ∃ p : ℝ, ∀ C, G C →
      eventMass uniformChannelLaw (fun U => P (channelMul (liftChannel A U) C)) = p := by
    by_cases h : ∃ C, G C
    · obtain ⟨C₀, h₀⟩ := h
      let restr (C : PhysicalNormalizerChannel W) (hc : G C) : IsoSubspace ↥A r :=
        ⟨(localIso A (subspaceAction C K)).val,
          ⟨(localIso A (subspaceAction C K)).property.1.trans hc,
            (localIso A (subspaceAction C K)).property.2⟩⟩
      letI : Nonempty (IsoSubspace ↥A r) := ⟨restr C₀ h₀⟩
      let event (L : IsoSubspace ↥A r) : Prop :=
        past (fun i => radiationRank (earlier i) (L.val.map (extendLabel A)))
      refine ⟨eventMass (FiniteLaw.uniform (IsoSubspace ↥A r)) event, fun C hc => ?_⟩
      let sites := (Fin.castLEEmb (local_rank_le (restr C hc))).trans (Fintype.equivFin ↥A).symm.toEmbedding
      rw [← uniform_channel_subspace sites (restr C hc), eventMass_push]
      have he (U : PhysicalNormalizerChannel ↥A) : P (channelMul (liftChannel A U) C) ↔
          event (subspaceAction U (restr C hc)) := by
        unfold P event
        simp only [subspaceAction_mul]
        have hView : (fun i => radiationRank (earlier i) (subspaceAction (liftChannel A U)
            (subspaceAction C K)).val) =
            (fun i => radiationRank (earlier i) ((subspaceAction U (restr C hc)).val.map (extendLabel A))) := by
          funext i
          change radiationRank (earlier i) ((subspaceAction C K).val.map (labelImage (liftChannel A U)).toLinearMap) = _
          rw [← earlier_rank A (earlier i) (hEarlier i), lift_action]
          rfl
        exact (congrArg past hView).to_iff
      simp_rw [he]
    · exact ⟨0, fun C hc => (h ⟨C, hc⟩).elim⟩
  obtain ⟨p, hp⟩ := hCommon
  have h₁ := factor_after_twirl A P G Q hG hQ p hp
  have h₂ := factor_after_twirl A P G (fun _ => True) hG (by simp) p hp
  simp only [and_true] at h₂
  change eventMass _ (fun C => P C ∧ G C ∧ Q C) * eventMass _ G =
    eventMass _ (fun C => P C ∧ G C) * eventMass _ (fun C => G C ∧ Q C)
  rw [h₁, h₂]
  ring

variable {D F Z : Type*} [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]
  [Fintype Z] [DecidableEq Z] {n : ℕ} {order : ClassicalWires D F Z ≃ Fin (n+1)}

private theorem radiation_set_nested {a b : ℕ} (h : a ≤ b) :
    leftSet (physicalCut order a) ⊆ leftSet (physicalCut order b) := by
  have hm (t : ℕ) (w : ClassicalWires D F Z) :
      w ∈ leftSet (physicalCut order t) ↔ (order w).val < t := by
    by_cases hw : (order w).val < t <;> simp [leftSet, physicalCut, hw]
  intro w hw
  exact (hm b w).mpr (lt_of_lt_of_le ((hm a w).mp hw) h)

/-- The Markov factorization for the original conditioned Bell-reference
entropy path, with unrestricted events of earlier and later entropy values.
All readings use the same schedule. Dividing the two sides by positive row
masses yields equality of the history-conditioned and current-only rows. -/
theorem original_quantum_entropy_history_factorization (f : F → Bool) (t : EvaporationClock (n+1))
    (s : ℝ) {I J : Type*} (earlier : I → EvaporationClock (n+1)) (later : J → EvaporationClock (n+1))
    (hEarlier : ∀ i, (earlier i).val ≤ t.val) (hLater : ∀ j, t.val ≤ (later j).val)
    (past : (I → ℝ) → Prop) (future : (J → ℝ) → Prop) :
    let μ := scheduleLaw (order:=order)
    let ρ := quantumScheduleInitial (D:=D) (Z:=Z) f
    let entropy (x : PhysicalNormalizerChannel (ClassicalWires D F Z) × SuffixChannels order)
        (u : EvaporationClock (n+1)) := (sampledSchedule x.1 x.2).entropy ρ u.val
    let P x := past (fun i => entropy x (earlier i))
    let G x := entropy x t = s
    let Q x := future (fun j => entropy x (later j))
    eventMass μ (fun x => P x ∧ G x ∧ Q x) * eventMass μ G =
      eventMass μ (fun x => P x ∧ G x) * eventMass μ (fun x => G x ∧ Q x) := by
  classical
  let ρ := quantumScheduleInitial (D:=D) (Z:=Z) f
  let P (p : EvaporationClock (n+1) → ℝ) := past (fun i => p (earlier i))
  let G (p : EvaporationClock (n+1) → ℝ) := p t = s
  let Q (p : EvaporationClock (n+1) → ℝ) := future (fun j => p (later j))
  let path C := pathEntropy (finalPath (order:=order) C ρ)
  let actual (x : PhysicalNormalizerChannel (ClassicalWires D F Z) × SuffixChannels order)
      (u : EvaporationClock (n+1)) := (sampledSchedule x.1 x.2).entropy ρ u.val
  have hEvent (event : (EvaporationClock (n+1) → ℝ) → Prop) :
      eventMass (scheduleLaw (order:=order)) (fun x => event (actual x)) =
      eventMass uniformChannelLaw (fun C => event (path C)) := by
    have h := original_entropy_path_law (order:=order) ρ (fun ent => decide (event ent))
    have he := congrArg (fun law : SixBirdsBH.FiniteLaw Bool => eventMass law (fun b => b = true)) h
    simpa only [eventMass_push, decide_eq_true_eq] using he
  change eventMass _ (fun x => (fun p => P p ∧ G p ∧ Q p) (actual x)) *
      eventMass _ (fun x => G (actual x)) =
      eventMass _ (fun x => (fun p => P p ∧ G p) (actual x)) *
        eventMass _ (fun x => (fun p => G p ∧ Q p) (actual x))
  rw [hEvent (fun p => P p ∧ G p ∧ Q p), hEvent G,
    hEvent (fun p => P p ∧ G p), hEvent (fun p => G p ∧ Q p)]
  let A (u : EvaporationClock (n+1)) := leftSet (physicalCut order u.val)
  let K := fixedInputSpace (D:=D) (T:=F ⊕ Z)
  have hpath (C : PhysicalNormalizerChannel (ClassicalWires D F Z)) (u : EvaporationClock (n+1)) :
      path C u = (u.val : ℝ) - radiationRank (A u) (subspaceAction C K).val := by
    have hu : u.val ≤ n+1 := by have := u.isLt; omega
    dsimp only [path, ρ]
    rw [quantum_final_path_physical_entropy, quantum_physical_entropy_rank, radiation_card order u.val hu]
    rfl
  dsimp only [P, G, Q]
  simp_rw [hpath]
  by_cases hs : ∃ r : ℕ, (t.val : ℝ) - r = s
  · obtain ⟨r, hr⟩ := hs
    have hg (C : PhysicalNormalizerChannel (ClassicalWires D F Z)) :
        (t.val : ℝ) - radiationRank (A t) (subspaceAction C K).val = s ↔
        radiationRank (A t) (subspaceAction C K).val = r := by
      rw [← hr, sub_right_inj, Nat.cast_inj]
    simp_rw [hg]
    exact radiation_history_factorization K (A t) (A ∘ earlier) (A ∘ later)
      (fun i => radiation_set_nested (hEarlier i)) (fun j => radiation_set_nested (hLater j))
      (fun p => past (fun i => ((earlier i).val : ℝ) - p i))
      (fun q => future (fun j => ((later j).val : ℝ) - q j)) r
  · have hg (C : PhysicalNormalizerChannel (ClassicalWires D F Z)) :
        (t.val : ℝ) - radiationRank (A t) (subspaceAction C K).val ≠ s :=
      fun h => hs ⟨_, h⟩
    simp [eventMass, hg]

#print axioms radiation_history_factorization
#print axioms original_quantum_entropy_history_factorization

end SixBirdsBH.Limits.IslandRadiationHistory
