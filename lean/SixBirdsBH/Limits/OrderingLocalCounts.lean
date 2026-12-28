import SixBirdsBH.Limits.OrderingIsotropic
import SixBirdsBH.Limits.OptimizedBudget.GramTupleRefinedCard
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Exact isotropic-subspace and Lagrangian counts on the ACTUAL binary-label
space. Ordered isotropic frames are extended by a zero pairing fiber minus
their ENTIRE old span. Their actual span fibers are independent bases, counted
by the installed finite-field theorem. No orbit/fiber/count formula is a
premise. This leaf does not assert the separate local-cut graph count. -/
noncomputable section
open scoped BigOperators Matrix CharTwo
namespace SixBirdsBH.Limits.OrderingLocalCounts
attribute [local instance] Classical.propDecidable
open SixBirdsBH.Evaporation SixBirdsBH.Decoding.PartialCut
open SixBirdsBH.Limits.EarlyClassical SixBirdsBH.Limits.OptimizedBudget
open SixBirdsBH.Limits.OrderingIsotropic
variable {W : Type*} [Fintype W] [DecidableEq W] {d : ℕ}

def basisCount (d : ℕ) : ℕ := ∏i∈Finset.range d,(2^d-2^i)
def isotropicFrameCount (N d : ℕ) : ℕ := ∏i∈Finset.range d,(4^N/2^i-2^i)
def isotropicCount (N d : ℕ) : ℕ := isotropicFrameCount N d/basisCount d
def lagrangianCount (N : ℕ) : ℕ := ∏j∈Finset.range N,(2^(j+1)+1)

theorem basisCount_pos (d : ℕ) : 0<basisCount d := by
  apply Finset.prod_pos
  intro i hi
  exact Nat.sub_pos_of_lt (Nat.pow_lt_pow_right (by decide : 1<(2 : ℕ)) (Finset.mem_range.mp hi))

private theorem span_in_zero_fiber (p : GramTuple W d (isotropicGram d))
    {x : BinaryLabel W} (hx : x∈Submodule.span (ZMod 2) (Set.range p.val)) :
    pairingMap p.val x=0 := by
  have hs : Submodule.span (ZMod 2) (Set.range p.val)≤LinearMap.ker (pairingMap p.val) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    change pairingMap p.val (p.val j)=0
    funext i
    simpa only [pairingMap,LinearMap.pi_apply,isotropicGram,Pi.zero_apply] using p.property.2 i j
  exact hs hx

private def zeroFiberSplit (p : GramTuple W d (isotropicGram d)) :
    {x : BinaryLabel W // pairingMap p.val x=0} ≃
      NextGramRow p.val 0 ⊕ Submodule.span (ZMod 2) (Set.range p.val) where
  toFun x := if h : x.val∈Submodule.span (ZMod 2) (Set.range p.val)
    then Sum.inr ⟨x.val,h⟩ else Sum.inl ⟨x.val,x.property,h⟩
  invFun := Sum.elim (fun x=>⟨x.val,x.property.1⟩) (fun x=>⟨x.val,span_in_zero_fiber p x.property⟩)
  left_inv x := by dsimp only; split_ifs <;> rfl
  right_inv x := by
    cases x with
    | inl x => dsimp only [Sum.elim]; simp only [dif_neg x.property.2]; rfl
    | inr x => dsimp only [Sum.elim]; simp only [dif_pos x.property]

/-- Isotropy puts every old-span vector in the zero fiber, so the full span
is subtracted exactly. This remains valid whenever the frame carrier exists. -/
theorem next_isotropic_row_card (p : GramTuple W d (isotropicGram d)) :
    Fintype.card (NextGramRow p.val 0)=4^Fintype.card W/2^d-2^d := by
  have h := Fintype.card_congr (zeroFiberSplit p)
  rw [Fintype.card_sum,pairing_fiber_card p.val p.property.1,
    independent_span_card p.val p.property.1] at h
  omega

private theorem empty_frame_card : Fintype.card (GramTuple W 0 (isotropicGram 0))=1 := by
  let p : GramTuple W 0 (isotropicGram 0) :=
    ⟨Fin.elim0,linearIndependent_empty_type,fun i=>Fin.elim0 i⟩
  letI : Unique (GramTuple W 0 (isotropicGram 0)) :=
    ⟨⟨p⟩,fun q=>Subtype.ext (funext (fun i=>Fin.elim0 i))⟩
  exact Fintype.card_unique

theorem isotropic_frame_step (d : ℕ) :
    Fintype.card (GramTuple W (d+1) (isotropicGram (d+1)))=
      Fintype.card (GramTuple W d (isotropicGram d))*(4^Fintype.card W/2^d-2^d) := by
  have hc := Fintype.card_congr (gram_tuple_snoc_equiv (W:=W) (isotropicGram (d+1))
    ⟨fun _=>rfl,fun _ _=>rfl⟩)
  have he : Fintype.card (GramTuple W (d+1) (isotropicGram (d+1)))=
      ∑p : GramTuple W d (isotropicGram d),Fintype.card (NextGramRow p.val 0) := by
    simpa only [Fintype.card_sigma,prefixGram,nextGramColumn,isotropicGram] using hc.symm
  rw [he]
  simp_rw [next_isotropic_row_card]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id]

/-- Exact ordered isotropic-frame count, including d=0 and empty carriers. -/
theorem isotropic_frame_card (d : ℕ) :
    Fintype.card (GramTuple W d (isotropicGram d))=isotropicFrameCount (Fintype.card W) d := by
  induction d with
  | zero => simpa only [isotropicFrameCount,Finset.range_zero,Finset.prod_empty] using empty_frame_card (W:=W)
  | succ d ih =>
    rw [isotropic_frame_step,ih]
    simp only [isotropicFrameCount,Finset.prod_range_succ]

private def frameSpan (p : GramTuple W d (isotropicGram d)) : IsoSubspace W d :=
  ⟨Submodule.span (ZMod 2) (Set.range p.val),by
    constructor
    · simpa only [Fintype.card_fin] using finrank_span_eq_card p.property.1
    · intro x hx y hy
      have hz : Submodule.span (ZMod 2) (Set.range p.val)≤LinearMap.ker (labelPairing.flip y) := by
        apply Submodule.span_le.mpr
        rintro _ ⟨i,rfl⟩
        have h := congrFun (span_in_zero_fiber p hy) i
        simpa only [pairingMap,LinearMap.pi_apply,Pi.zero_apply] using h
      exact hz hx⟩

private abbrev SubspaceFrames (K : IsoSubspace W d) :=
  {rows : Fin d→K.val // LinearIndependent (ZMod 2) rows}

private theorem subspace_frames_card (K : IsoSubspace W d) :
    Fintype.card (SubspaceFrames K)=basisCount d := by
  have h := card_linearIndependent (K:=ZMod 2) (V:=K.val) (k:=d) (by rw [K.property.1])
  have h' : Fintype.card (SubspaceFrames K) = ∏ i : Fin d, (2^d-2^i.val) := by
    simpa only [Nat.card_eq_fintype_card,K.property.1,ZMod.card] using h
  exact h'.trans (Fin.prod_univ_eq_prod_range (fun i => 2^d-2^i) d)

private def frameFiberToBasis (K : IsoSubspace W d)
    (p : {p : GramTuple W d (isotropicGram d) // frameSpan p=K}) : SubspaceFrames K :=
  ⟨fun i=>⟨p.val.val i,by
    have he := congrArg Subtype.val p.property
    rw [←he]
    exact Submodule.subset_span (Set.mem_range_self i)⟩,by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have he := congrArg K.val.subtype hc
    have hz : (∑j,c j • p.val.val j)=0 := by simpa only [map_sum,map_smul,map_zero] using he
    exact Fintype.linearIndependent_iff.mp p.val.property.1 c hz i⟩

private theorem frameFiberToBasis_injective (K : IsoSubspace W d) :
    Function.Injective (frameFiberToBasis K) := by
  intro p q h
  apply Subtype.ext
  apply Subtype.ext
  funext i
  exact congrArg (fun b : SubspaceFrames K=>(b.val i).val) h

private theorem span_subspace_basis (K : IsoSubspace W d) (b : SubspaceFrames K) :
    Submodule.span (ZMod 2) (Set.range (fun i=>(b.val i).val))=K.val := by
  have ht : Submodule.span (ZMod 2) (Set.range b.val)=⊤ :=
    b.property.span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_fin,K.property.1])
  calc
    _=(Submodule.span (ZMod 2) (Set.range b.val)).map K.val.subtype := by
      rw [Submodule.map_span]
      congr 1
      exact Set.range_comp K.val.subtype b.val
    _=K.val := by rw [ht,Submodule.map_top,Submodule.range_subtype]

private def basisToFrameFiber (K : IsoSubspace W d) (b : SubspaceFrames K) :
    {p : GramTuple W d (isotropicGram d) // frameSpan p=K} :=
  ⟨⟨fun i=>(b.val i).val,b.property.map' K.val.subtype K.val.ker_subtype,
    fun i j=>K.property.2 _ (b.val i).property _ (b.val j).property⟩,
    Subtype.ext (span_subspace_basis K b)⟩

private theorem basisToFrameFiber_injective (K : IsoSubspace W d) :
    Function.Injective (basisToFrameFiber K) := by
  intro p q h
  apply Subtype.ext
  funext i
  apply Subtype.ext
  exact congrArg (fun b : {p : GramTuple W d (isotropicGram d) // frameSpan p=K}=>b.val.val i) h

private theorem frame_span_fiber_card (K : IsoSubspace W d) :
    Fintype.card {p : GramTuple W d (isotropicGram d) // frameSpan p=K}=basisCount d := by
  apply le_antisymm
  · exact (Fintype.card_le_of_injective (frameFiberToBasis K) (frameFiberToBasis_injective K)).trans_eq
      (subspace_frames_card K)
  · rw [←subspace_frames_card K]
    exact Fintype.card_le_of_injective (basisToFrameFiber K) (basisToFrameFiber_injective K)

/-- Exact basis-change fiber identity; no quotient or GL multiplicity is
inserted as a premise. -/
theorem isotropic_subspace_card_mul_basis (d : ℕ) :
    Fintype.card (IsoSubspace W d)*basisCount d=
      Fintype.card (GramTuple W d (isotropicGram d)) := by
  have h := Fintype.card_congr (Equiv.sigmaFiberEquiv (frameSpan (W:=W) (d:=d)))
  rw [Fintype.card_sigma] at h
  simp_rw [frame_span_fiber_card] at h
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using h

theorem isotropic_subspace_card (d : ℕ) :
    Fintype.card (IsoSubspace W d)=isotropicCount (Fintype.card W) d := by
  unfold isotropicCount
  rw [←isotropic_frame_card,←isotropic_subspace_card_mul_basis]
  exact (Nat.mul_div_cancel _ (basisCount_pos d)).symm

private theorem lagrangian_factor (N i : ℕ) (hi : i<N) :
    4^N/2^i-2^i=(2^N-2^i)*(2^(N-i)+1) := by
  have hle : i≤N := by omega
  have hp : (2 : ℕ)^i*2^(N-i)=2^N := by
    rw [←pow_add]
    congr 1
    omega
  have hsquare : (4 : ℕ)^N=(2^N)^2 := by
    rw [show (4 : ℕ)=2^2 by decide,←pow_mul,←pow_mul]
    congr 1
    omega
  have hq : (4 : ℕ)^N=2^i*(2^N*2^(N-i)) := by
    rw [hsquare,←hp]
    ring
  have hdiv : (4 : ℕ)^N/2^i=2^N*2^(N-i) := by
    rw [hq,Nat.mul_div_cancel_left _ (by positivity : 0<(2 : ℕ)^i)]
  rw [hdiv]
  have hab : (2 : ℕ)^i≤2^N := Nat.pow_le_pow_right (by decide : 1≤(2 : ℕ)) hle
  have hc : 1≤(2 : ℕ)^(N-i) := Nat.one_le_pow _ _ (by decide)
  have hac : (2 : ℕ)^i≤2^N*2^(N-i) := by nlinarith
  have hsub1 := Nat.sub_add_cancel hac
  have hsub2 := Nat.sub_add_cancel hab
  have hmul := congrArg (fun x : ℕ=>x*2^(N-i)) hsub2
  nlinarith

private theorem reversed_lagrangian_product (N : ℕ) :
    (∏i∈Finset.range N,(2^(N-i)+1))=lagrangianCount N := by
  calc
    _=(∏i∈Finset.range N,(2^((N-1-i)+1)+1)) := by
      apply Finset.prod_congr rfl
      intro i hi
      have hi' := Finset.mem_range.mp hi
      have he : N-i=(N-1-i)+1 := by omega
      rw [he]
    _=_ := Finset.prod_range_reflect (fun i=>2^(i+1)+1) N

/-- At maximal isotropic dimension the frame product factors into the
earned basis-change count times the exact Lagrangian product. -/
theorem isotropic_frame_lagrangian_factor (N : ℕ) :
    isotropicFrameCount N N=basisCount N*lagrangianCount N := by
  calc
    _=(∏i∈Finset.range N,(2^N-2^i)*(2^(N-i)+1)) := by
      apply Finset.prod_congr rfl
      intro i hi
      exact lagrangian_factor N i (Finset.mem_range.mp hi)
    _=_ := by rw [Finset.prod_mul_distrib,reversed_lagrangian_product]; rfl

theorem lagrangian_subspace_card :
    Fintype.card (IsoSubspace W (Fintype.card W))=lagrangianCount (Fintype.card W) := by
  have h := (isotropic_subspace_card_mul_basis (W:=W) (Fintype.card W)).trans
    ((isotropic_frame_card (W:=W) (Fintype.card W)).trans
      (isotropic_frame_lagrangian_factor (Fintype.card W)))
  rw [Nat.mul_comm (Fintype.card (IsoSubspace W (Fintype.card W))) (basisCount (Fintype.card W))] at h
  exact Nat.eq_of_mul_eq_mul_left (basisCount_pos (Fintype.card W)) h

theorem isotropicCount_lagrangian (N : ℕ) : isotropicCount N N=lagrangianCount N := by
  rw [isotropicCount,isotropic_frame_lagrangian_factor]
  exact Nat.mul_div_cancel_left _ (basisCount_pos N)

#print axioms basisCount_pos
#print axioms next_isotropic_row_card
#print axioms isotropic_frame_step
#print axioms isotropic_frame_card
#print axioms isotropic_subspace_card_mul_basis
#print axioms isotropic_subspace_card
#print axioms isotropic_frame_lagrangian_factor
#print axioms lagrangian_subspace_card
#print axioms isotropicCount_lagrangian

end SixBirdsBH.Limits.OrderingLocalCounts

