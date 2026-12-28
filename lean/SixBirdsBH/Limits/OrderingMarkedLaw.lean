import SixBirdsBH.Limits.OrderingMark
import SixBirdsBH.Limits.OrderingFunctional
import SixBirdsBH.Limits.OrderingIsotropic
import SixBirdsBH.Limits.OptimizedBudget.GramTupleCompletion
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-! Actual uniform-channel law of the marked full input-Z space.

The carrier contains an actual maximal isotropic label subspace and a nonzero
linear functional on that subspace. Neither a distribution, an orbit, nor a
recovery/cardinality fact occurs in its fields. Clifford transitivity is earned
by matching bases through an actual mark-preserving linear equivalence and the
accepted same-wire isotropic-tuple construction. The source map is the literal
input-Z space with its diary coordinate, acted on by the physical channel.
-/
noncomputable section
open scoped BigOperators Matrix
namespace SixBirdsBH.Limits.OrderingMarkedLaw
attribute [local instance] Classical.propDecidable
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
open SixBirdsBH.Decoding.PartialCut
open SixBirdsBH.Evaporation.UniformNormalizerChannels
open SixBirdsBH.Evaporation.FinalChannelSource
open SixBirdsBH.Limits.EarlyClassical SixBirdsBH.Limits.OrderingSupport
open SixBirdsBH.Limits.OrderingMark SixBirdsBH.Limits.OrderingIsotropic
open SixBirdsBH.Limits.OptimizedBudget

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- A mark is an actual nonzero functional, not a marked orbit or a law. -/
def MarkedLagrangian (W : Type*) [Fintype W] :=
  Σ K : IsoSubspace W (Fintype.card W),{f : K.val →ₗ[ZMod 2] ZMod 2 // f ≠ 0}

private instance functionalFintype (K : Submodule (ZMod 2) (BinaryLabel W)) :
    Fintype (K →ₗ[ZMod 2] ZMod 2) :=
  Fintype.ofInjective (fun f : K →ₗ[ZMod 2] ZMod 2 => (f : K → ZMod 2)) DFunLike.coe_injective

instance : Fintype (MarkedLagrangian W) := by
  unfold MarkedLagrangian
  infer_instance

instance : DecidableEq (MarkedLagrangian W) := Classical.decEq _

private def markValue (p : MarkedLagrangian W) (v : BinaryLabel W) : ZMod 2 :=
  if hv : v ∈ p.1.val then p.2.val ⟨v,hv⟩ else 0

private theorem markValue_of_mem (p : MarkedLagrangian W) (v : BinaryLabel W)
    (hv : v ∈ p.1.val) : markValue p v = p.2.val ⟨v,hv⟩ := by
  simp only [markValue,dif_pos hv]

private theorem marked_ext (p q : MarkedLagrangian W)
    (hK : p.1.val = q.1.val) (hf : ∀v,markValue p v = markValue q v) : p = q := by
  rcases p with ⟨K,⟨f,hf0⟩⟩
  rcases q with ⟨L,⟨g,hg0⟩⟩
  have hKL : K = L := Subtype.ext hK
  subst L
  have hfg : f = g := by
    ext v
    have h := hf v.val
    simpa only [markValue,dif_pos v.property] using h
  subst g
  rfl

private def mappedSpace (C : PhysicalNormalizerChannel W)
    (K : IsoSubspace W (Fintype.card W)) : IsoSubspace W (Fintype.card W) :=
  ⟨K.val.map (labelImage C).toLinearMap,by
    constructor
    · exact ((labelImage C).finrank_map_eq K.val).trans K.property.1
    · intro u hu v hv
      obtain ⟨a,ha,rfl⟩ := Submodule.mem_map.mp hu
      obtain ⟨b,hb,rfl⟩ := Submodule.mem_map.mp hv
      exact (wordBinary_pairing (channelWord C) a b).trans (K.property.2 a ha b hb)⟩

private theorem mappedSpace_mem (C : PhysicalNormalizerChannel W)
    (K : IsoSubspace W (Fintype.card W)) (v : BinaryLabel W) :
    v ∈ (mappedSpace C K).val ↔ (labelImage C).symm v ∈ K.val := by
  constructor
  · rintro ⟨x,hx,hxv⟩
    rw [← hxv]
    change (labelImage C).symm (labelImage C x) ∈ K.val
    rw [LinearEquiv.symm_apply_apply]
    exact hx
  · intro hv
    exact Submodule.mem_map.mpr ⟨(labelImage C).symm v,hv,LinearEquiv.apply_symm_apply _ _⟩

def markedAction (C : PhysicalNormalizerChannel W) (p : MarkedLagrangian W) :
    MarkedLagrangian W :=
  ⟨mappedSpace C p.1,⟨p.2.val.comp ((labelImage C).submoduleMap p.1.val).symm.toLinearMap,by
    intro hz
    apply p.2.property
    ext x
    have h := congrArg (fun f : (mappedSpace C p.1).val →ₗ[ZMod 2] ZMod 2 =>
      f ((labelImage C).submoduleMap p.1.val x)) hz
    change p.2.val (((labelImage C).submoduleMap p.1.val).symm
      (((labelImage C).submoduleMap p.1.val) x)) = 0 at h
    simpa only [LinearEquiv.symm_apply_apply] using h⟩⟩

private theorem action_value (C : PhysicalNormalizerChannel W) (p : MarkedLagrangian W)
    (v : BinaryLabel W) :
    markValue (markedAction C p) v = markValue p ((labelImage C).symm v) := by
  by_cases hv : v ∈ (mappedSpace C p.1).val
  · have hx := (mappedSpace_mem C p.1 v).mp hv
    simp only [markValue,dif_pos hv,dif_pos hx,markedAction,LinearMap.comp_apply]
    rfl
  · have hx : (labelImage C).symm v ∉ p.1.val :=
      fun h => hv ((mappedSpace_mem C p.1 v).mpr h)
    simp only [markedAction,markValue,dif_neg hv,dif_neg hx]

private theorem labelImage_mul_symm (A B : PhysicalNormalizerChannel W) (v : BinaryLabel W) :
    (labelImage (channelMul A B)).symm v =
      (labelImage B).symm ((labelImage A).symm v) := by
  apply (labelImage (channelMul A B)).injective
  rw [LinearEquiv.apply_symm_apply,labelImage_mul,
    LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]

theorem markedAction_mul (A B : PhysicalNormalizerChannel W) (p : MarkedLagrangian W) :
    markedAction (channelMul A B) p = markedAction A (markedAction B p) := by
  apply marked_ext
  · ext v
    simp only [markedAction,mappedSpace_mem,labelImage_mul_symm]
  · intro v
    rw [action_value,action_value,action_value,labelImage_mul_symm]

theorem markedAction_injective (A : PhysicalNormalizerChannel W) :
    Function.Injective (markedAction A) := by
  intro p q hpq
  apply marked_ext
  · ext v
    have h : labelImage A v ∈ (markedAction A p).1.val ↔
        labelImage A v ∈ (markedAction A q).1.val := by rw [hpq]
    simpa only [markedAction,mappedSpace_mem,LinearEquiv.symm_apply_apply] using h
  · intro v
    have h := congrArg (fun r : MarkedLagrangian W => markValue r (labelImage A v)) hpq
    simpa only [action_value,LinearEquiv.symm_apply_apply] using h

private theorem mark_preserving_equiv (p q : MarkedLagrangian W) :
    ∃ e : p.1.val ≃ₗ[ZMod 2] q.1.val,∀x,q.2.val (e x) = p.2.val x :=
  OrderingFunctional.nonzero_equiv p.2.val q.2.val p.2.property q.2.property
    (p.1.property.1.trans q.1.property.1.symm)

/-- Both the subspace and its mark are transported by ONE actual physical
Clifford channel, constructed by the accepted isotropic-tuple normalizer. -/
theorem actual_marked_transitive (p q : MarkedLagrangian W) :
    ∃ C : PhysicalNormalizerChannel W,markedAction C p = q := by
  obtain ⟨e,he⟩ := mark_preserving_equiv p q
  let b := Module.finBasisOfFinrankEq (ZMod 2) p.1.val p.1.property.1
  let bp : GramTuple W (Fintype.card W) (isotropicGram (Fintype.card W)) :=
    ⟨fun i => (b i).val,⟨b.linearIndependent.map' p.1.val.subtype p.1.val.ker_subtype,
      fun i j => p.1.property.2 _ (b i).property _ (b j).property⟩⟩
  let bq : GramTuple W (Fintype.card W) (isotropicGram (Fintype.card W)) :=
    ⟨fun i => (e (b i)).val,⟨(b.map e).linearIndependent.map' q.1.val.subtype q.1.val.ker_subtype,
      fun i j => q.1.property.2 _ (e (b i)).property _ (e (b j)).property⟩⟩
  obtain ⟨C,hC⟩ := actual_isotropic_tuple_transitive (Fintype.card W)
    (Fintype.equivFin W).symm.toEmbedding bp bq
  have hbase (i : Fin (Fintype.card W)) : labelImage C (b i).val = (e (b i)).val :=
    congrArg (fun t : GramTuple W (Fintype.card W) (isotropicGram (Fintype.card W)) => t.val i) hC
  have hmap : (labelImage C).toLinearMap.comp p.1.val.subtype =
      q.1.val.subtype.comp e.toLinearMap := b.ext hbase
  have hpoint (x : p.1.val) : labelImage C x.val = (e x).val :=
    LinearMap.congr_fun hmap x
  have hspace : (mappedSpace C p.1).val = q.1.val := by
    ext v
    constructor
    · rintro ⟨x,hx,rfl⟩
      change labelImage C x ∈ q.1.val
      rw [hpoint ⟨x,hx⟩]
      exact (e ⟨x,hx⟩).property
    · intro hv
      let x := e.symm ⟨v,hv⟩
      refine Submodule.mem_map.mpr ⟨x.val,x.property,?_⟩
      change labelImage C x.val = v
      rw [hpoint x]
      exact congrArg Subtype.val (e.apply_symm_apply ⟨v,hv⟩)
  refine ⟨C,marked_ext _ _ hspace ?_⟩
  intro v
  by_cases hv : v ∈ q.1.val
  · have hv' : v ∈ (mappedSpace C p.1).val := by rwa [hspace]
    have hx := (mappedSpace_mem C p.1 v).mp hv'
    rw [action_value, markValue_of_mem p _ hx, markValue_of_mem q _ hv]
    have heq : e ⟨(labelImage C).symm v,hx⟩ = ⟨v,hv⟩ := by
      apply Subtype.ext
      exact (hpoint ⟨(labelImage C).symm v,hx⟩).symm.trans
        ((labelImage C).apply_symm_apply v)
    exact (he ⟨(labelImage C).symm v,hx⟩).symm.trans (congrArg q.2.val heq)
  · have hv' : v ∉ (mappedSpace C p.1).val := by rwa [hspace]
    simp only [markedAction,markValue,dif_neg hv,dif_neg hv']

def markedLaw (p : MarkedLagrangian W) : FiniteLaw (MarkedLagrangian W) :=
  uniformChannelLaw.push (fun C => markedAction C p)

theorem markedLaw_mass_equal (p q r : MarkedLagrangian W) :
    (markedLaw p).mass q = (markedLaw p).mass r := by
  obtain ⟨A,hA⟩ := actual_marked_transitive q r
  have hc (C : PhysicalNormalizerChannel W) :
      markedAction (channelMul A C) p = r ↔ markedAction C p = q := by
    rw [markedAction_mul,← hA]
    exact (markedAction_injective A).eq_iff
  change (∑ C : PhysicalNormalizerChannel W,if markedAction C p=q then _ else 0) =
    ∑ C : PhysicalNormalizerChannel W,if markedAction C p=r then _ else 0
  simp_rw [uniformChannel_mass]
  calc
    _ = ∑ C : PhysicalNormalizerChannel W,if markedAction (channelMul A C) p=r then
        (Fintype.card (PhysicalNormalizerChannel W) : ℝ)⁻¹ else 0 := by simp_rw [hc]
    _ = _ := Equiv.sum_comp (channelLeftEquiv A) (fun C : PhysicalNormalizerChannel W =>
      if markedAction C p=r then (Fintype.card (PhysicalNormalizerChannel W) : ℝ)⁻¹ else 0)

theorem markedLaw_mass (p q : MarkedLagrangian W) :
    (markedLaw p).mass q = (Fintype.card (MarkedLagrangian W) : ℝ)⁻¹ := by
  letI : Nonempty (MarkedLagrangian W) := ⟨p⟩
  have ht := (markedLaw p).total
  have he (r : MarkedLagrangian W) : (markedLaw p).mass r = (markedLaw p).mass q :=
    markedLaw_mass_equal p r q
  simp_rw [he] at ht
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at ht
  have hn : (Fintype.card (MarkedLagrangian W) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [← one_div]
  apply (eq_div_iff hn).mpr
  simpa only [mul_comm] using ht

private def inputZEquiv : (W → ZMod 2) ≃ₗ[ZMod 2] CollisionBridge.allZLabels (W:=W) where
  toFun z := ⟨(0,z),by intro w; rfl⟩
  invFun v := v.val.2
  left_inv z := rfl
  right_inv v := by
    apply Subtype.ext
    exact Prod.ext (funext (fun w => (v.property w).symm)) rfl
  map_add' _ _ := by apply Subtype.ext; apply Prod.ext <;> simp
  map_smul' _ _ := by apply Subtype.ext; apply Prod.ext <;> simp

private def inputFunctional (w : W) : CollisionBridge.allZLabels (W:=W) →ₗ[ZMod 2] ZMod 2 where
  toFun v := v.val.2 w
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem inputFunctional_ne_zero (w : W) : inputFunctional w ≠ 0 := by
  intro h
  have he := congrArg (fun f : CollisionBridge.allZLabels (W:=W) →ₗ[ZMod 2] ZMod 2 =>
    f (inputZEquiv (Pi.single w 1))) h
  simpa [inputFunctional,inputZEquiv] using he

/-- Literal all-input-Z source mark. A physical distinguished diary wire is
supplied, never a marked-space sample or a postselected basis. -/
def sourceMarked (w : W) : MarkedLagrangian W :=
  ⟨⟨CollisionBridge.allZLabels (W:=W),by
    constructor
    · rw [← (inputZEquiv (W:=W)).finrank_eq,Module.finrank_fintype_fun_eq_card]
    · intro u hu v hv
      change (∀ i, u.1 i = 0) at hu
      change (∀ i, v.1 i = 0) at hv
      simp only [labelPairing_apply,dotProduct,hu,hv,zero_mul,mul_zero,
        Finset.sum_const_zero,add_zero]⟩,
    ⟨inputFunctional w,inputFunctional_ne_zero w⟩⟩

def actualMarked (w : W) (C : PhysicalNormalizerChannel W) : MarkedLagrangian W :=
  markedAction C (sourceMarked w)

/-- The source-defined subspace is EXACTLY the physical transported-Z
subspace used by the original entropy and recovery return. -/
theorem actualMarked_space (w : W) (C : PhysicalNormalizerChannel W) :
    (actualMarked w C).1.val = transportedZ C := rfl

theorem actualMarked_functional (w : W) (C : PhysicalNormalizerChannel W)
    (v : (actualMarked w C).1.val) :
    (actualMarked w C).2.val v = ((labelImage C).symm v.val).2 w := rfl

/-- This is a pushforward of ACTUAL uniform physical channels. Its equality
to the uniform marked carrier is earned by actual Clifford transitivity. -/
theorem actualMarked_uniform (w : W) :
    letI : Nonempty (MarkedLagrangian W) := ⟨sourceMarked w⟩
    (uniformChannelLaw (W:=W)).push (actualMarked w) = FiniteLaw.uniform (MarkedLagrangian W) := by
  letI : Nonempty (MarkedLagrangian W) := ⟨sourceMarked w⟩
  apply FiniteLaw.ext
  intro q
  exact markedLaw_mass (sourceMarked w) q

variable {Z : Type*} [Fintype Z] [DecidableEq Z]

/-- The marked functional is the ALREADY EARNED actual original diary
functional, on the SAME C and original input carrier. -/
theorem actualMarked_diary (C : PhysicalNormalizerChannel (EarlyWires Z))
    (v : transportedZ C) :
    (actualMarked (.inl ()) C).2.val v = diaryFunctional C v := rfl

private theorem card_nonzero {A : Type*} [Fintype A] [Zero A] [DecidableEq A] :
    Fintype.card {a : A // a ≠ 0} = Fintype.card A-1 := by
  simpa only [ne_eq,Fintype.card_subtype_eq] using
    (Fintype.card_subtype_compl (fun a : A => a=0))

/-- Every actual N-dimensional space has exactly 2^N−1 nonzero marks. -/
theorem nonzero_functional_card (K : IsoSubspace W (Fintype.card W)) :
    Fintype.card {f : K.val →ₗ[ZMod 2] ZMod 2 // f ≠ 0} = 2^Fintype.card W-1 := by
  rw [card_nonzero,Module.card_eq_pow_finrank (K:=ZMod 2),ZMod.card,
    Module.finrank_linearMap_self,K.property.1]

private def annihilatorMarksEquiv (K : IsoSubspace W (Fintype.card W))
    (J : Submodule (ZMod 2) K.val) :
    {f : K.val →ₗ[ZMod 2] ZMod 2 // f ≠ 0 ∧ ∀x∈J,f x=0} ≃
      {f : J.dualAnnihilator // f ≠ 0} where
  toFun f := ⟨⟨f.val,(J.mem_dualAnnihilator f.val).mpr f.property.2⟩,by
    intro h
    exact f.property.1 (congrArg Subtype.val h)⟩
  invFun f := ⟨f.val.val,⟨by
    intro h
    apply f.property
    exact Subtype.ext h,
    (J.mem_dualAnnihilator f.val.val).mp f.val.property⟩⟩
  left_inv f := rfl
  right_inv f := rfl

/-- Exact finite conditional-mark numerator. J is a subspace of the ACTUAL
K, not a supplied rank event or an independent quantum image. -/
theorem annihilating_nonzero_functional_card (K : IsoSubspace W (Fintype.card W))
    (J : Submodule (ZMod 2) K.val) :
    Fintype.card {f : K.val →ₗ[ZMod 2] ZMod 2 // f ≠ 0 ∧ ∀x∈J,f x=0} =
      2^(Fintype.card W-Module.finrank (ZMod 2) J)-1 := by
  rw [Fintype.card_congr (annihilatorMarksEquiv K J),card_nonzero,
    Module.card_eq_pow_finrank (K:=ZMod 2),ZMod.card]
  have hd := Subspace.finrank_add_finrank_dualAnnihilator_eq J
  rw [K.property.1] at hd
  have he : Module.finrank (ZMod 2) J.dualAnnihilator =
      Fintype.card W-Module.finrank (ZMod 2) J := by omega
  rw [he]

theorem marked_card :
    Fintype.card (MarkedLagrangian W) =
      Fintype.card (IsoSubspace W (Fintype.card W))*(2^Fintype.card W-1) := by
  unfold MarkedLagrangian
  rw [Fintype.card_sigma]
  simp_rw [nonzero_functional_card]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id]

#print axioms markedAction_mul
#print axioms markedAction_injective
#print axioms actual_marked_transitive
#print axioms markedLaw_mass_equal
#print axioms markedLaw_mass
#print axioms actualMarked_space
#print axioms actualMarked_functional
#print axioms actualMarked_uniform
#print axioms actualMarked_diary
#print axioms nonzero_functional_card
#print axioms annihilating_nonzero_functional_card
#print axioms marked_card

end SixBirdsBH.Limits.OrderingMarkedLaw

