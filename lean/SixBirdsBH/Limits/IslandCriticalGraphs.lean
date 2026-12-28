import SixBirdsBH.Limits.IslandCriticalFrameCount
import SixBirdsBH.Limits.OrderingIsotropic
import Mathlib.LinearAlgebra.Basis.Bilinear

/-! The success count on the isotropic-subspace carrier at the critical cut.
Projection onto the hole is invertible exactly on the graph class counted
here. The identification with the original source's entropy event is separate. -/
noncomputable section
open scoped BigOperators CharTwo

namespace SixBirdsBH.Limits.IslandCriticalGraphs
open SixBirdsBH.Evaporation SixBirdsBH.Decoding.PartialCut
open SixBirdsBH.Evaporation.NormalizerFrames SixBirdsBH.Limits.OptimizedBudget
open SixBirdsBH.Limits.OrderingIsotropic SixBirdsBH.Limits.IslandCriticalFrameCount
attribute [local instance] Classical.propDecidable

variable {R B : Type*} [Fintype R] [DecidableEq R] [Fintype B] [DecidableEq B]

private def splitLabels : BinaryLabel (R ⊕ B) ≃ₗ[ZMod 2] (BinaryLabel R × BinaryLabel B) where
  toFun x := ((fun r => x.1 (.inl r), fun r => x.2 (.inl r)),
              (fun b => x.1 (.inr b), fun b => x.2 (.inr b)))
  invFun x := (Sum.elim x.1.1 x.2.1, Sum.elim x.1.2 x.2.2)
  left_inv x := by
    apply Prod.ext <;> funext w <;> cases w <;> rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem split_pairing (x y : BinaryLabel (R ⊕ B)) :
    labelPairing x y = labelPairing (splitLabels x).1 (splitLabels y).1 +
      labelPairing (splitLabels x).2 (splitLabels y).2 := by
  simp only [labelPairing_apply, dotProduct, Fintype.sum_sum_type]
  dsimp [splitLabels]
  ring

/-- Restriction to the physical hole coordinates. Its kernel is the space
of labels supported entirely on the radiation. -/
def holeProjection : BinaryLabel (R ⊕ B) →ₗ[ZMod 2] BinaryLabel B :=
  (LinearMap.snd _ _ _).comp splitLabels.toLinearMap

private def radiationProjection : BinaryLabel (R ⊕ B) →ₗ[ZMod 2] BinaryLabel R :=
  (LinearMap.fst _ _ _).comp splitLabels.toLinearMap

private theorem label_finrank (T : Type*) [Fintype T] :
    Module.finrank (ZMod 2) (BinaryLabel T) = 2 * Fintype.card T := by
  simp [BinaryLabel, Module.finrank_prod, Module.finrank_fintype_fun_eq_card, two_mul]

def TransverseIsotropic (R B : Type*) [Fintype R] [DecidableEq R] [Fintype B] [DecidableEq B] :=
  {K : IsoSubspace (R ⊕ B) (2 * Fintype.card B) //
    Function.Injective (holeProjection.comp K.val.subtype)}

def SymplecticEmbedding (R B : Type*) [Fintype R] [DecidableEq R] [Fintype B] [DecidableEq B] :=
  {e : BinaryLabel B →ₗ[ZMod 2] BinaryLabel R //
    ∀ x y, labelPairing (e x) (e y) = labelPairing x y}

instance : Fintype (TransverseIsotropic R B) := by unfold TransverseIsotropic; infer_instance
instance : Fintype (SymplecticEmbedding R B) := by
  unfold SymplecticEmbedding
  letI : Fintype (BinaryLabel B →ₗ[ZMod 2] BinaryLabel R) := Fintype.ofInjective _ DFunLike.coe_injective
  infer_instance

private def holeEquiv (K : TransverseIsotropic R B) : K.val.val ≃ₗ[ZMod 2] BinaryLabel B :=
  LinearEquiv.ofInjectiveOfFinrankEq (holeProjection.comp K.val.val.subtype) K.property
    (K.val.property.1.trans (label_finrank B).symm)

private def transverseToEmbedding (K : TransverseIsotropic R B) : SymplecticEmbedding R B := by
  let e := holeEquiv K
  let L := radiationProjection.comp (K.val.val.subtype.comp e.symm.toLinearMap)
  refine ⟨L, fun x y => ?_⟩
  have hx : holeProjection (e.symm x).val = x := e.apply_symm_apply x
  have hy : holeProjection (e.symm y).val = y := e.apply_symm_apply y
  have hz := K.val.property.2 _ (e.symm x).property _ (e.symm y).property
  rw [split_pairing] at hz
  change labelPairing (L x) (L y) + labelPairing (holeProjection (e.symm x).val)
    (holeProjection (e.symm y).val) = 0 at hz
  rw [hx, hy] at hz
  simpa only [CharTwo.neg_eq] using add_eq_zero_iff_eq_neg.mp hz

private def embeddingGraph (e : SymplecticEmbedding R B) : BinaryLabel B →ₗ[ZMod 2] BinaryLabel (R ⊕ B) :=
  splitLabels.symm.toLinearMap.comp (e.val.prod LinearMap.id)

private theorem graph_hole (e : SymplecticEmbedding R B) (x : BinaryLabel B) :
    holeProjection (embeddingGraph e x) = x := by
  exact congrArg Prod.snd (splitLabels.apply_symm_apply (e.val x, x))

private theorem graph_radiation (e : SymplecticEmbedding R B) (x : BinaryLabel B) :
    radiationProjection (embeddingGraph e x) = e.val x := by
  exact congrArg Prod.fst (splitLabels.apply_symm_apply (e.val x, x))

private def embeddingToTransverse (e : SymplecticEmbedding R B) : TransverseIsotropic R B := by
  let L := embeddingGraph e
  have hinj : Function.Injective L := fun x y h => (graph_hole e x).symm.trans
    ((congrArg holeProjection h).trans (graph_hole e y))
  refine ⟨⟨L.range, ?_, ?_⟩, ?_⟩
  · rw [LinearMap.finrank_range_of_inj hinj, label_finrank]
  · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    rw [split_pairing]
    change labelPairing (radiationProjection (L x)) (radiationProjection (L y)) +
      labelPairing (holeProjection (L x)) (holeProjection (L y)) = 0
    rw [graph_hole, graph_hole, graph_radiation, graph_radiation, e.property, CharTwo.add_self_eq_zero]
  · rintro ⟨u, x, rfl⟩ ⟨v, y, rfl⟩ hv
    change holeProjection (L x) = holeProjection (L y) at hv
    rw [graph_hole, graph_hole] at hv
    subst y
    rfl

/-- Every transverse isotropic subspace is the graph of a unique
pairing-preserving map from the hole into the radiation. -/
def transverse_graph_equiv : TransverseIsotropic R B ≃ SymplecticEmbedding R B where
  toFun := transverseToEmbedding
  invFun := embeddingToTransverse
  left_inv K := by
    let e := holeEquiv K
    have he (x : BinaryLabel B) : embeddingGraph (transverseToEmbedding K) x = (e.symm x).val := by
      apply splitLabels.injective
      apply Prod.ext
      · exact graph_radiation _ x
      · exact (graph_hole _ x).trans (e.apply_symm_apply x).symm
    apply Subtype.ext
    apply Subtype.ext
    ext v
    change (∃ x, embeddingGraph (transverseToEmbedding K) x = v) ↔ v ∈ K.val.val
    constructor
    · rintro ⟨x, rfl⟩
      rw [he]
      exact (e.symm x).property
    · intro hv
      refine ⟨e ⟨v, hv⟩, ?_⟩
      rw [he, e.symm_apply_apply]
  right_inv e := by
    let K := embeddingToTransverse e
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    have hx : (holeEquiv K).symm x = ⟨embeddingGraph e x, ⟨x, rfl⟩⟩ := by
      apply (holeEquiv K).injective
      rw [LinearEquiv.apply_symm_apply]
      exact (graph_hole e x).symm
    change radiationProjection ((holeEquiv K).symm x).val = e.val x
    rw [hx, graph_radiation]

private def holeAxes : Fin (2*Fintype.card B) ≃ Bool × B :=
  (hyperbolicIndex (Fintype.card B)).trans (Equiv.prodCongr (Equiv.refl _) (Fintype.equivFin B).symm)

private def holeBasis : Module.Basis (Fin (2*Fintype.card B)) (ZMod 2) (BinaryLabel B) := by
  have hi := gram_linearIndependent (W:=B) inputAxis (fun i j => by
    rw [inputAxis_binary, inputAxis_binary, inputAxis_pairing])
  simp only [inputAxis_binary] at hi
  have hd := hi.comp (holeAxes (B:=B)) (holeAxes (B:=B)).injective
  exact Module.Basis.mk hd (hd.span_eq_top_of_card_eq_finrank' (by simp [two_mul])).ge

private theorem holeBasis_gram (i j : Fin (2*Fintype.card B)) :
    labelPairing (holeBasis i) (holeBasis j) = hyperbolicGram (Fintype.card B) i j := by
  simp only [holeBasis, Module.Basis.coe_mk, Function.comp_apply, inputAxis_pairing]
  simp [holeAxes, hyperbolicGram, axisGram]

private theorem embedding_injective (e : SymplecticEmbedding R B) : Function.Injective e.val := by
  apply LinearMap.ker_eq_bot.mp
  rw [LinearMap.ker_eq_bot']
  intro x hx
  apply (pairing_nondegenerate (W:=B)).1 x
  intro y
  rw [← e.property x y, hx, map_zero, LinearMap.zero_apply]

private def embedding_frame_equiv : SymplecticEmbedding R B ≃
    GramTuple R (2*Fintype.card B) (hyperbolicGram (Fintype.card B)) := by
  let b := holeBasis (B:=B)
  refine ⟨fun e => ⟨e.val ∘ b, b.linearIndependent.map' _ (LinearMap.ker_eq_bot.mpr (embedding_injective e)),
    fun i j => (e.property _ _).trans (holeBasis_gram i j)⟩, ?_, ?_, ?_⟩
  · intro p
    let L := b.constr (ZMod 2) p.val
    refine ⟨L, fun x y => ?_⟩
    have he : (labelPairing (W:=R)).comp L L = labelPairing (W:=B) := by
      apply LinearMap.ext_basis b b
      intro i j
      change labelPairing (L (b i)) (L (b j)) = labelPairing (b i) (b j)
      rw [Module.Basis.constr_basis, Module.Basis.constr_basis, p.property.2, holeBasis_gram]
    exact congrFun (congrArg DFunLike.coe (congrFun (congrArg DFunLike.coe he) x)) y
  · intro e
    apply Subtype.ext
    apply b.ext
    intro i
    exact Module.Basis.constr_basis _ _ _ i
  · intro p
    apply Subtype.ext
    funext i
    exact Module.Basis.constr_basis _ _ _ i

/-- The successful graph count on the critical-cut binary subspace carrier. -/
theorem critical_transverse_card : Fintype.card (TransverseIsotropic R B) =
    ∏ j ∈ Finset.range (Fintype.card B),
      ((4^Fintype.card R / 2^(2*j) - 1) * (4^Fintype.card R / 2^(2*j+1))) := by
  rw [Fintype.card_congr (transverse_graph_equiv (R:=R) (B:=B)),
    Fintype.card_congr embedding_frame_equiv, hyperbolic_frame_count]

#print axioms transverse_graph_equiv
#print axioms critical_transverse_card

end SixBirdsBH.Limits.IslandCriticalGraphs
