import SixBirdsBH.Limits.NativeDegreeForms

/-! No component of the projective closure is gained or lost under
a split linear embedding, including components meeting infinity. -/
noncomputable section
namespace SixBirdsBH.Limits.NativeDegree
open NativeEscapeSource

variable {I K : Type}

theorem closed_close (S : Set (Pt I)) : ClosedProjective (close S) :=
  ⟨{p | (∃ n, p.IsHomogeneous n) ∧ S ⊆ zeros {p}},fun _ hp => hp.1,rfl⟩

theorem subset_close (S : Set (Pt I)) : S ⊆ close S :=
  fun _ hw v hv he p hp => hp.2 hw v hv he p rfl

theorem close_min {S T : Set (Pt I)} (h : S ⊆ T) (hc : ClosedProjective T) :
    close S ⊆ T := by
  obtain ⟨F,hF,rfl⟩ := hc
  intro w hw v hv he p hp
  exact hw v hv he p ⟨hF p hp,fun _ hu x hx hx' _ he' =>
    h hu x hx hx' _ ((Set.mem_singleton_iff.mp he').symm ▸ hp)⟩

namespace Split

variable [Fintype I] [Fintype K] (L : Split I K)

theorem close_image (S : Set (Pt I)) : close (L.embed '' S) = L.embed '' close S := by
  apply Set.Subset.antisymm
  · exact close_min (Set.image_mono (subset_close _)) (L.image_closed (closed_close _))
  · rw [Set.image_subset_iff]
    exact close_min (Set.image_subset_iff.mp (subset_close _)) (L.preimage_closed (closed_close _))

theorem image_irreducible {A : Set (Pt I)} (ha : NativeEscapeSource.Irreducible A) :
    NativeEscapeSource.Irreducible (L.embed '' A) := by
  refine ⟨ha.1.image _,L.image_closed ha.2.1,?_⟩
  intro B C hb hc hs
  rw [Set.image_subset_iff] at hs
  rw [Set.image_subset_iff,Set.image_subset_iff]
  exact ha.2.2 _ _ (L.preimage_closed hb) (L.preimage_closed hc) hs

omit [Fintype I] [Fintype K] in
theorem image_pre {A : Set (Pt I)} {S : Set (Pt K)} (hs : S ⊆ L.embed '' A) :
    L.embed '' (L.embed ⁻¹' S) = S :=
  Set.image_preimage_eq_of_subset (hs.trans (Set.image_subset_range _ _))

theorem pre_irreducible {A : Set (Pt I)} {S : Set (Pt K)}
    (hs : S ⊆ L.embed '' A) (hir : NativeEscapeSource.Irreducible S) :
    NativeEscapeSource.Irreducible (L.embed ⁻¹' S) := by
  have he := L.image_pre hs
  refine ⟨?_, L.preimage_closed hir.2.1,?_⟩
  · obtain ⟨w,hw⟩ := hir.1
    obtain ⟨u,_,rfl⟩ := hs hw
    exact ⟨u,hw⟩
  intro B C hb hc h
  have hu : S ⊆ L.embed '' B ∪ L.embed '' C := by
    conv_lhs => rw [← he]
    rw [← Set.image_union]
    exact Set.image_mono h
  have hh := hir.2.2 _ _ (L.image_closed hb) (L.image_closed hc) hu
  exact hh.imp (fun hB => (Set.preimage_mono hB).trans_eq
    (Set.preimage_image_eq _ L.embed_injective)) (fun hC => (Set.preimage_mono hC).trans_eq
    (Set.preimage_image_eq _ L.embed_injective))

theorem component_image {S A : Set (Pt I)} (ha : Component S A) :
    Component (L.embed '' S) (L.embed '' A) := by
  refine ⟨L.image_irreducible ha.1,Set.image_mono ha.2.1,?_⟩
  intro B hb hh hs
  have hu : L.embed ⁻¹' B ⊆ S := by
    have := Set.preimage_mono (f:=L.embed) hs
    rwa [Set.preimage_image_eq _ L.embed_injective] at this
  have he := ha.2.2 _ (L.pre_irreducible hs hb) (Set.image_subset_iff.mp hh) hu
  exact (L.image_pre hs).symm.trans (congrArg (Set.image L.embed) he)

theorem component_pre {S : Set (Pt I)} {B : Set (Pt K)}
    (hb : Component (L.embed '' S) B) : Component S (L.embed ⁻¹' B) := by
  have hs := hb.2.1
  refine ⟨L.pre_irreducible hs hb.1,?_,?_⟩
  · have := Set.preimage_mono (f:=L.embed) hs
    rwa [Set.preimage_image_eq _ L.embed_injective] at this
  intro C hc hh hC
  have ht := Set.image_mono (f:=L.embed) hh
  rw [L.image_pre hs] at ht
  have he := hb.2.2 _ (L.image_irreducible hc) ht (Set.image_mono hC)
  rw [← he,Set.preimage_image_eq _ L.embed_injective]

end Split

#print axioms Split.close_image
#print axioms Split.component_image
#print axioms Split.component_pre
end SixBirdsBH.Limits.NativeDegree
