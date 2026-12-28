import SixBirdsBH.Limits.IslandCriticalProbability

/-! The exact subspace law from one uniform same-wire physical Clifford.
The ordered-basis transitivity proof acts on the entire subspace at once. -/
noncomputable section
open scoped BigOperators CharTwo

namespace SixBirdsBH.Limits.IslandCriticalOrbit
open SixBirdsBH.Evaporation SixBirdsBH.Decoding.PartialCut SixBirdsBH.Information
open UniformNormalizerChannels FinalChannelSource
open EarlyClassical OptimizedBudget OrderingIsotropic
open IslandCriticalGraphs IslandCriticalProbability IslandCriticalLimit

variable {W : Type*} [Fintype W] [DecidableEq W] {d : ℕ}

/-- Transport a fixed isotropic subspace by the physical Clifford action. -/
def subspaceAction (C : PhysicalNormalizerChannel W) (K : IsoSubspace W d) : IsoSubspace W d :=
  ⟨K.val.map (labelImage C).toLinearMap, by
    constructor
    · exact ((labelImage C).finrank_map_eq K.val).trans K.property.1
    · intro u hu v hv
      obtain ⟨a, ha, rfl⟩ := Submodule.mem_map.mp hu
      obtain ⟨b, hb, rfl⟩ := Submodule.mem_map.mp hv
      exact (wordBinary_pairing (channelWord C) a b).trans (K.property.2 a ha b hb)⟩

theorem subspaceAction_mul (A C : PhysicalNormalizerChannel W) (K : IsoSubspace W d) :
    subspaceAction (channelMul A C) K = subspaceAction A (subspaceAction C K) := by
  apply Subtype.ext
  change K.val.map (labelImage (channelMul A C)).toLinearMap =
      (K.val.map (labelImage C).toLinearMap).map (labelImage A).toLinearMap
  rw [← Submodule.map_comp]
  congr 1
  apply LinearMap.ext
  intro x
  exact labelImage_mul A C x

private theorem action_injective (A : PhysicalNormalizerChannel W) :
    Function.Injective (subspaceAction (d:=d) A) := by
  intro K L h
  apply Subtype.ext
  have hm := congrArg Subtype.val h
  exact (Submodule.map_injective_of_injective (labelImage A).injective) hm

private def basisFrame (K : IsoSubspace W d) : GramTuple W d (isotropicGram d) :=
  let b := Module.finBasisOfFinrankEq (ZMod 2) K.val K.property.1
  ⟨fun i => (b i).val, ⟨b.linearIndependent.map' K.val.subtype K.val.ker_subtype,
    fun i j => K.property.2 _ (b i).property _ (b j).property⟩⟩

omit [DecidableEq W] in
private theorem basisFrame_span (K : IsoSubspace W d) :
    Submodule.span (ZMod 2) (Set.range (basisFrame K).val) = K.val := by
  let b := Module.finBasisOfFinrankEq (ZMod 2) K.val K.property.1
  change Submodule.span _ (Set.range (K.val.subtype ∘ b)) = _
  rw [Set.range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_top, Submodule.range_subtype]

set_option maxHeartbeats 1000000 in
private theorem action_transitive (sites : Fin d ↪ W) (K L : IsoSubspace W d) :
    ∃ C : PhysicalNormalizerChannel W, subspaceAction C K = L := by
  obtain ⟨C, hC⟩ := actual_isotropic_tuple_transitive d sites (basisFrame K) (basisFrame L)
  refine ⟨C, Subtype.ext ?_⟩
  change K.val.map (labelImage C).toLinearMap = L.val
  rw [← basisFrame_span K, ← basisFrame_span L, Submodule.map_span, ← Set.range_comp]
  have he := congrArg Subtype.val hC
  change (labelImage C) ∘ (basisFrame K).val = (basisFrame L).val at he
  exact congrArg (fun rows => Submodule.span (ZMod 2) (Set.range rows)) he

/-- The distribution of a single transported subspace is uniform, at any
rank with an embedding of its ordered basis indices into the wires. -/
theorem uniform_channel_subspace (sites : Fin d ↪ W) (K : IsoSubspace W d) :
    letI : Nonempty (IsoSubspace W d) := ⟨K⟩
    uniformChannelLaw.push (fun C => subspaceAction C K) = FiniteLaw.uniform (IsoSubspace W d) := by
  classical
  letI : Nonempty (IsoSubspace W d) := ⟨K⟩
  let μ := uniformChannelLaw.push (fun C => subspaceAction C K)
  have he (L L' : IsoSubspace W d) : μ.mass L = μ.mass L' := by
    obtain ⟨A, hA⟩ := action_transitive sites L L'
    have hc (C : PhysicalNormalizerChannel W) :
        subspaceAction (channelMul A C) K = L' ↔ subspaceAction C K = L := by
      rw [subspaceAction_mul, ← hA]
      exact (action_injective A).eq_iff
    change (∑ C, if subspaceAction C K = L then _ else 0) =
      ∑ C, if subspaceAction C K = L' then _ else 0
    simp_rw [uniformChannel_mass]
    calc
      _ = ∑ C : PhysicalNormalizerChannel W, if subspaceAction (channelMul A C) K = L' then
          (Fintype.card (PhysicalNormalizerChannel W) : ℝ)⁻¹ else 0 := by simp_rw [hc]
      _ = _ := Equiv.sum_comp (channelLeftEquiv A) (fun C => if subspaceAction C K = L' then
          (Fintype.card (PhysicalNormalizerChannel W) : ℝ)⁻¹ else 0)
  apply FiniteLaw.ext
  intro L
  have ht := μ.total
  simp_rw [fun L' => he L' L] at ht
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at ht
  change μ.mass L = (Fintype.card (IsoSubspace W d) : ℝ)⁻¹
  rw [← one_div]
  exact (eq_div_iff (by exact_mod_cast Fintype.card_ne_zero)).mpr (by simpa only [mul_comm] using ht)

set_option maxHeartbeats 1000000 in
/-- Apply the exact orbit law and the count ratio to one physical Clifford on
the joint radiation and hole wire set. -/
theorem uniform_channel_transverse_event {R B : Type*} [Fintype R] [DecidableEq R]
    [Fintype B] [DecidableEq B] (m : ℕ) (hR : Fintype.card R = Fintype.card B + m)
    (K : IsoSubspace (R ⊕ B) (2 * Fintype.card B)) :
    eventMass uniformChannelLaw (fun C =>
      Function.Injective (holeProjection.comp (subspaceAction C K).val.subtype)) =
      criticalSuccess (Fintype.card B) m := by
  classical
  letI : Nonempty (IsoSubspace (R ⊕ B) (2 * Fintype.card B)) := ⟨K⟩
  have hle : 2 * Fintype.card B ≤ Fintype.card (R ⊕ B) := by
    rw [Fintype.card_sum, hR]
    omega
  let sites := (Fin.castLEEmb hle).trans (Fintype.equivFin (R ⊕ B)).symm.toEmbedding
  let success (L : IsoSubspace (R ⊕ B) (2 * Fintype.card B)) : Prop :=
    Function.Injective (holeProjection.comp L.val.subtype)
  letI : DecidablePred success := fun L => Classical.propDecidable (success L)
  change eventMass uniformChannelLaw (fun C => success (subspaceAction C K)) = _
  rw [← eventMass_push uniformChannelLaw (fun C => subspaceAction C K) success,
    uniform_channel_subspace sites K,
    eventMass_constant _ _ ((Fintype.card (IsoSubspace (R ⊕ B) (2 * Fintype.card B)) : ℝ)⁻¹)
      (by intro _; rfl)]
  calc
    _ = (Fintype.card (TransverseIsotropic R B) : ℝ) *
        (Fintype.card (IsoSubspace (R ⊕ B) (2 * Fintype.card B)) : ℝ)⁻¹ := by
      apply congrArg (fun k : ℕ => (k : ℝ) * _)
      exact Fintype.card_congr
        { toFun := fun L => (⟨L.val, L.property⟩ : TransverseIsotropic R B)
          invFun := fun L => ⟨L.val, L.property⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    _ = _ := (div_eq_mul_inv _ _).symm.trans (critical_transverse_fraction (Fintype.card B) m rfl hR)

#print axioms uniform_channel_subspace
#print axioms uniform_channel_transverse_event

end SixBirdsBH.Limits.IslandCriticalOrbit
