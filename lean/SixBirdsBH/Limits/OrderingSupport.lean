import SixBirdsBH.Limits.OrderingRank
import SixBirdsBH.Limits.EarlyClassical.Action
import SixBirdsBH.Recovery.InputKernel.CollisionBridge

/-! Actual operator-support ranks and transported all-Z label intersections.

The coefficient-to-label map below transports the SAME all-input-Z Pauli
through the SAME channelWord. Its locality is proved through actual signed
Pauli conjugation and relabeling, before constructing the linear equivalence.
There are no rank, cardinality, intersection, entropy or recovery hypotheses.
The physical radiation/interior corollaries use the original cut and wire sets.
This file supplies no stopping law or isotropic-space counting assertion.
-/
noncomputable section
open scoped Matrix
namespace SixBirdsBH.Limits.OrderingSupport
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
open SixBirdsBH.Decoding.PartialCut
open SixBirdsBH.Evaporation.UniformNormalizerChannels
open SixBirdsBH.Evaporation.FinalChannelSource
open SixBirdsBH.Limits.EarlyClassical SixBirdsBH.Limits.OrderingRank

variable {W R H : Type*} [Fintype W] [DecidableEq W]
  [Fintype R] [DecidableEq R] [Fintype H] [DecidableEq H]

/-- The actual image of the canonical full input-Z subspace, including zero.
This is not a uniform-state or random-subspace replacement of the channel. -/
def transportedZ (C : PhysicalNormalizerChannel W) : Submodule (ZMod 2) (BinaryLabel W) :=
  (CollisionBridge.allZLabels (W:=W)).map (labelImage C).toLinearMap

theorem mem_transportedZ (C : PhysicalNormalizerChannel W) (v : BinaryLabel W) :
    v ∈ transportedZ C ↔ ∃ z : W → ZMod 2,labelImage C (0,z) = v := by
  constructor
  · intro hv
    obtain ⟨a,ha,he⟩ := Submodule.mem_map.mp hv
    have ha0 : a = (0,a.2) := Prod.ext (funext ha) rfl
    exact ⟨a.2,(congrArg (labelImage C) ha0).symm.trans he⟩
  · rintro ⟨z,hz⟩
    exact Submodule.mem_map.mpr ⟨(0,z),(by intro w; rfl),hz⟩

/-- The physical wires assigned to the left side of an arbitrary actual cut. -/
def leftSet (cut : W ≃ R ⊕ H) : Finset W :=
  Finset.univ.filter (fun w => ∃ r : R,cut w = Sum.inl r)

private theorem outside_leftSet (cut : W ≃ R ⊕ H) (w : W) :
    w ∉ leftSet cut ↔ ∃ h : H,cut w = Sum.inr h := by
  classical
  cases he : cut w with
  | inl r => simp [leftSet,he]
  | inr h => simp [leftSet,he]

private theorem relabel_right_trivial (cut : W ≃ R ⊕ H) (p : Pauli W) :
    (p.relabel cut).rightPart.TrivialBits ↔ p.binary ∈ supportedOn (leftSet cut) := by
  classical
  constructor
  · intro hp w hw
    obtain ⟨h,hh⟩ := (outside_leftSet cut w).mp (Finset.mem_compl.mp hw)
    have hi : cut.symm (Sum.inr h) = w := by rw [← hh,cut.symm_apply_apply]
    constructor
    · change bitValue (p.x w) = 0
      apply (bitValue_zero _).mpr
      simpa only [Pauli.rightPart,Pauli.relabel,Function.comp_apply,hi] using hp.1 h
    · change bitValue (p.z w) = 0
      apply (bitValue_zero _).mpr
      simpa only [Pauli.rightPart,Pauli.relabel,Function.comp_apply,hi] using hp.2 h
  · intro hp
    constructor
    · intro h
      have hw : cut.symm (Sum.inr h) ∈ (leftSet cut)ᶜ :=
        Finset.mem_compl.mpr ((outside_leftSet cut _).mpr
          ⟨h,cut.apply_symm_apply _⟩)
      exact (bitValue_zero _).mp (hp _ hw).1
    · intro h
      have hw : cut.symm (Sum.inr h) ∈ (leftSet cut)ᶜ :=
        Finset.mem_compl.mpr ((outside_leftSet cut _).mpr
          ⟨h,cut.apply_symm_apply _⟩)
      exact (bitValue_zero _).mp (hp _ hw).2

private theorem zPauli_binary (z : W → ZMod 2) :
    (zPauli (coefficientEquiv W z)).binary = (0,z) := by
  apply Prod.ext
  · funext w
    rfl
  · funext w
    exact bitValue_finTwo (z w)

private theorem zPauli_relabel (cut : W ≃ R ⊕ H) (u : (R ⊕ H) → ZMod 2) :
    (zPauli (coefficientEquiv W (fun w => u (cut w)))).relabel cut =
      zPauli (coefficientEquiv (R ⊕ H) u) := by
  apply Pauli.ext_labels
  · rfl
  · intro x
    rfl
  · intro x
    change finTwoEquiv (u (cut (cut.symm x))) = finTwoEquiv (u x)
    rw [cut.apply_symm_apply]

private theorem stabilizerFamily_after (word : List (CliffordGate W)) (z : W → Bool) :
    stabilizerFamily word z = pauliAfter word (zPauli z) := by
  apply pauli_matrix_injective
  exact (stabilizerFamily_conjugation word z).symm.trans (pauliAfter_matrix word (zPauli z))

/-- This is the exact substantive locality bridge: the old operator-locality
coefficient condition is equivalent to support of the actual transported label. -/
theorem coefficient_support_iff (C : PhysicalNormalizerChannel W) (cut : W ≃ R ⊕ H)
    (u : (R ⊕ H) → ZMod 2) :
    u ∈ coefficientSupport ((channelWord C).map (CliffordGate.map cut.toEmbedding)) ↔
      labelImage C (0,fun w => u (cut w)) ∈ supportedOn (leftSet cut) := by
  rw [coefficientSupport_mem]
  simp only [supportedZ,Finset.mem_filter,Finset.mem_univ,true_and]
  rw [stabilizerFamily_after,← zPauli_relabel cut u,
    FrameSynthesis.word_relabel,relabel_right_trivial,← wordBinary_actual,zPauli_binary]
  rfl

private def coefficientImage (C : PhysicalNormalizerChannel W) (cut : W ≃ R ⊕ H) :
    ((R ⊕ H) → ZMod 2) →ₗ[ZMod 2] BinaryLabel W where
  toFun u := labelImage C (0,fun w => u (cut w))
  map_add' u v := by
    rw [← map_add]
    apply congrArg (labelImage C)
    apply Prod.ext
    · simp
    · rfl
  map_smul' a u := by
    rw [← map_smul]
    apply congrArg (labelImage C)
    apply Prod.ext
    · simp
    · rfl

private theorem coefficientImage_injective (C : PhysicalNormalizerChannel W) (cut : W ≃ R ⊕ H) :
    Function.Injective (coefficientImage C cut) := by
  intro u v he
  have hh := congrArg Prod.snd ((labelImage C).injective he)
  funext x
  have hx := congrFun hh (cut.symm x)
  simpa only [cut.apply_symm_apply] using hx

private def supportMap (C : PhysicalNormalizerChannel W) (cut : W ≃ R ⊕ H) :
    coefficientSupport ((channelWord C).map (CliffordGate.map cut.toEmbedding)) →ₗ[ZMod 2]
      ↥(transportedZ C ⊓ supportedOn (leftSet cut)) where
  toFun u := ⟨coefficientImage C cut u.val,by
    constructor
    · exact (mem_transportedZ C _).mpr ⟨fun w => u.val (cut w),rfl⟩
    · exact (coefficient_support_iff C cut u.val).mp u.property⟩
  map_add' u v := by
    apply Subtype.ext
    exact map_add (coefficientImage C cut) u.val v.val
  map_smul' a u := by
    apply Subtype.ext
    exact map_smul (coefficientImage C cut) a u.val

/-- An earned linear equivalence, not just equality of two numerical ranks.
Its inverse is the unique input-Z coefficient recovered from the channel image. -/
def coefficientSupportEquiv (C : PhysicalNormalizerChannel W) (cut : W ≃ R ⊕ H) :
    coefficientSupport ((channelWord C).map (CliffordGate.map cut.toEmbedding)) ≃ₗ[ZMod 2]
      ↥(transportedZ C ⊓ supportedOn (leftSet cut)) :=
  LinearEquiv.ofBijective (supportMap C cut) (by
    constructor
    · intro u v huv
      apply Subtype.ext
      exact coefficientImage_injective C cut (congrArg Subtype.val huv)
    · intro v
      obtain ⟨z,hz⟩ := (mem_transportedZ C v.val).mp v.property.1
      let u : (R ⊕ H) → ZMod 2 := fun x => z (cut.symm x)
      have hu : coefficientImage C cut u = v.val := by
        change labelImage C (0,fun w => z (cut.symm (cut w))) = v.val
        simpa only [cut.symm_apply_apply] using hz
      have hs : u ∈ coefficientSupport
          ((channelWord C).map (CliffordGate.map cut.toEmbedding)) := by
        apply (coefficient_support_iff C cut u).mpr
        change coefficientImage C cut u ∈ supportedOn (leftSet cut)
        rw [hu]
        exact v.property.2
      refine ⟨⟨u,hs⟩,?_⟩
      apply Subtype.ext
      exact hu)

theorem cutRank_eq_finrank_intersection (C : PhysicalNormalizerChannel W) (cut : W ≃ R ⊕ H) :
    cutRank C cut = Module.finrank (ZMod 2) ↥(transportedZ C ⊓ supportedOn (leftSet cut)) :=
  (coefficientSupportEquiv C cut).finrank_eq

variable {n : ℕ} {order : W ≃ Fin (n+1)}

private theorem radiation_leftSet (c : EvaporationClock (n+1)) :
    leftSet (physicalCut order c.val) = radiationSet (order:=order) c := by
  classical
  ext w
  by_cases hw : (order w).val < c.val <;>
    simp [leftSet,physicalCut,radiationSet,hw]

private theorem interior_leftSet (c : EvaporationClock (n+1)) :
    leftSet ((physicalCut order c.val).trans
      (Equiv.sumComm (Radiation order c.val) (Hole order c.val))) =
      interiorSet (order:=order) c := by
  classical
  ext w
  by_cases hw : (order w).val < c.val
  · have hn : ¬ c.val ≤ (order w).val := by omega
    simp [leftSet,physicalCut,interiorSet,hw,hn]
  · have hn : c.val ≤ (order w).val := by omega
    simp [leftSet,physicalCut,interiorSet,hw,hn]

theorem radiationRank_eq_finrank_intersection (C : PhysicalNormalizerChannel W)
    (c : EvaporationClock (n+1)) :
    radiationRank order C c.val = Module.finrank (ZMod 2)
      ↥(transportedZ C ⊓ supportedOn (radiationSet (order:=order) c)) := by
  rw [radiationRank,cutRank_eq_finrank_intersection,radiation_leftSet]

theorem holeRank_eq_finrank_intersection (C : PhysicalNormalizerChannel W)
    (c : EvaporationClock (n+1)) :
    holeRank order C c.val = Module.finrank (ZMod 2)
      ↥(transportedZ C ⊓ supportedOn (interiorSet (order:=order) c)) := by
  rw [holeRank,cutRank_eq_finrank_intersection,interior_leftSet]

#print axioms mem_transportedZ
#print axioms coefficient_support_iff
#print axioms coefficientSupportEquiv
#print axioms cutRank_eq_finrank_intersection
#print axioms radiationRank_eq_finrank_intersection
#print axioms holeRank_eq_finrank_intersection

end SixBirdsBH.Limits.OrderingSupport
