import SixBirdsBH.Decoding.LocalLayers
import SixBirdsBH.Decoding.PlacedGates
import SixBirdsBH.Decoding.ControlledPauli.Tensor

/-! Disjoint physical gates can be serialized in any order.  This is a
denotational bridge for the existing layer syntax, not a depth optimality claim.
The tensor argument leaves the finite wire type arbitrary. -/

noncomputable section
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Decoding
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
open ControlledPauli
variable {W : Type*} [Fintype W] [DecidableEq W]

private def controlProjector (q : Qubit) : CMatrix Qubit Qubit :=
  fun i j => if i=q ∧ j=q then 1 else 0

private def pairFactors (c t : W) (M N : CMatrix Qubit Qubit)
    (w : W) : CMatrix Qubit Qubit :=
  if w=c then M else if w=t then N else 1

private theorem pair_tensor_entry (c t : W) (hct : c≠t)
    (M N : CMatrix Qubit Qubit) (a b : Basis W) :
    FiniteTensor.matrix (pairFactors c t M N) a b =
      M (a c) (b c) * N (a t) (b t) *
        if (fun w : {w : W // w≠c ∧ w≠t} => a w.val)=
          (fun w => b w.val) then 1 else 0 := by
  classical
  let f : W → ℂ := fun w => pairFactors c t M N w (a w) (b w)
  have hc : (∏ w, f w)=f c * ∏ w ∈ (Finset.univ.erase c), f w :=
    (Finset.mul_prod_erase Finset.univ f (Finset.mem_univ c)).symm
  have ht : (∏ w ∈ (Finset.univ.erase c), f w)=
      f t * ∏ w ∈ ((Finset.univ.erase c).erase t), f w :=
    (Finset.mul_prod_erase (Finset.univ.erase c) f (by simp [hct.symm])).symm
  have hr : (∏ w ∈ ((Finset.univ.erase c).erase t), f w)=
      if (fun w : {w : W // w≠c ∧ w≠t} => a w.val)=
        (fun w => b w.val) then 1 else 0 := by
    by_cases hab : (fun w : {w : W // w≠c ∧ w≠t} => a w.val)=
        (fun w => b w.val)
    · rw [if_pos hab]
      apply Finset.prod_eq_one
      intro w hw
      have hwt := (Finset.mem_erase.mp hw).1
      have hwc := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1
      have he : a w=b w := congrFun hab ⟨w,hwc,hwt⟩
      simp [f,pairFactors,hwc,hwt,Matrix.one_apply,he]
    · rw [if_neg hab]
      obtain ⟨w,hw⟩ : ∃ w : {w : W // w≠c ∧ w≠t}, a w.val≠b w.val := by
        by_contra! hn
        exact hab (funext hn)
      apply Finset.prod_eq_zero (show w.val ∈ ((Finset.univ.erase c).erase t) by
        simp [w.property.1,w.property.2])
      simp [f,pairFactors,w.property.1,w.property.2,Matrix.one_apply,hw]
  change (∏ w, f w)=_
  rw [hc,ht,hr]
  simp [f,pairFactors,hct,hct.symm,mul_assoc]

private theorem single_tensor_factor (g : OneGate) (q : W) :
    (PlacedGate.single g q).matrix=
      FiniteTensor.matrix (fun w => if w=q then g.matrix else 1) := by
  change (PlacedGate.single g q).matrix=tensorSingle q g.matrix
  ext a b
  rw [tensorSingle_apply]
  simp [PlacedGate.matrix,embedSingle,relocate,wireBasisEquiv,singleSplit,tensorOnSum,
    sumBasisEquiv,unitBasisEquiv,Matrix.kronecker_apply,Matrix.one_apply]

private theorem cx_local_expansion (ac aTarget bc bt : Qubit) :
    cxMatrix (ac,aTarget) (bc,bt)=
      ∑ q : Qubit, controlProjector q ac bc *
        (if q=0 then (1 : CMatrix Qubit Qubit) else xMatrix) aTarget bt := by
  fin_cases ac <;> fin_cases aTarget <;> fin_cases bc <;> fin_cases bt <;>
    norm_num [cxMatrix,controlProjector,xMatrix,Fin.sum_univ_succ,Matrix.one_apply]

private theorem cx_tensor_factor (p : {p : W×W // p.1≠p.2}) :
    (PlacedGate.cx p).matrix=
      ∑ q : Qubit, FiniteTensor.matrix
        (pairFactors p.val.1 p.val.2 (controlProjector q)
          (if q=0 then 1 else xMatrix)) := by
  ext a b
  change (CliffordGate.cx p.val.1 p.val.2 p.property).matrix a b=_
  rw [cxGate_matrix_apply]
  have happ (A : Qubit → CMatrix (Basis W) (Basis W)) :
      (∑ q : Qubit, A q) a b=∑ q : Qubit, A q a b := by
    simp only [Fin.sum_univ_two]
    all_goals rfl
  rw [happ]
  simp_rw [pair_tensor_entry _ _ p.property]
  rw [← Finset.sum_mul,cx_local_expansion]

private def GatePart : PlacedGate W → Type
  | .single _ _ => Unit
  | .cx _ => Qubit

private instance gatePartFintype (g : PlacedGate W) : Fintype (GatePart g) := by
  cases g <;> dsimp only [GatePart] <;> infer_instance

private def gateFactors : (g : PlacedGate W) → GatePart g → W → CMatrix Qubit Qubit
  | .single op q,_ => fun w => if w=q then op.matrix else 1
  | .cx p,b => pairFactors p.val.1 p.val.2 (controlProjector (show Qubit from b))
      (if (show Qubit from b)=0 then 1 else xMatrix)

private theorem gate_tensor_sum (g : PlacedGate W) :
    g.matrix=∑ a : GatePart g, FiniteTensor.matrix (gateFactors g a) := by
  cases g with
  | single op q =>
      simpa only [GatePart,gateFactors,Fintype.sum_unique] using single_tensor_factor op q
  | cx p => simpa only [GatePart,gateFactors] using cx_tensor_factor p

private theorem factor_idle (g : PlacedGate W) (a : GatePart g) (w : W)
    (hw : ¬g.touches w) : gateFactors g a w=1 := by
  cases g with
  | single op q =>
      have hq : w≠q := hw
      simp only [gateFactors,if_neg hq]
  | cx p =>
      have hc : w≠p.val.1 := fun h => hw (Or.inl h)
      have ht : w≠p.val.2 := fun h => hw (Or.inr h)
      simp only [gateFactors,pairFactors,if_neg hc,if_neg ht]

private theorem disjoint_terms_commute (g h : PlacedGate W)
    (hd : Disjoint {w : W | g.touches w} {w : W | h.touches w})
    (a : GatePart g) (b : GatePart h) :
    FiniteTensor.matrix (gateFactors g a) * FiniteTensor.matrix (gateFactors h b)=
      FiniteTensor.matrix (gateFactors h b) * FiniteTensor.matrix (gateFactors g a) := by
  rw [← FiniteTensor.matrix_mul,← FiniteTensor.matrix_mul]
  congr 1
  funext w
  by_cases hg : g.touches w
  · have hh : ¬h.touches w := fun hh => (Set.disjoint_left.mp hd) hg hh
    rw [factor_idle h b w hh,Matrix.mul_one,Matrix.one_mul]
  · rw [factor_idle g a w hg,Matrix.mul_one,Matrix.one_mul]

/-- The actual embedded matrices commute for disjoint primitive supports.
The single-wire case is generic in OneGate, including T and Tdg. -/
theorem placedGate_commute_of_disjoint (g h : PlacedGate W)
    (hd : Disjoint {w : W | g.touches w} {w : W | h.touches w}) :
    g.matrix*h.matrix=h.matrix*g.matrix := by
  rw [gate_tensor_sum g,gate_tensor_sum h]
  simp only [Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  exact disjoint_terms_commute g h hd a b

private theorem layer_members_commute (s : GateLayer W) (g h : PlacedGate W)
    (hg : g∈s.val) (hh : h∈s.val) : g.matrix*h.matrix=h.matrix*g.matrix := by
  by_cases he : g=h
  · simp only [he]
  · exact placedGate_commute_of_disjoint g h (s.property.2 hg hh he)

private theorem layer_word_perm (s : GateLayer W) {l l' : List (PlacedGate W)}
    (hp : l.Perm l') (hm : ∀ g∈l, g∈s.val) :
    placedWordMatrix l=placedWordMatrix l' := by
  revert hm
  induction hp with
  | nil => intro hm; rfl
  | cons g hp ih =>
      intro hm
      simp only [placedWordMatrix]
      rw [ih (fun h hh => hm h (List.mem_cons_of_mem g hh))]
  | swap g h l =>
      intro hm
      have hg : g∈s.val := hm g (by simp)
      have hh : h∈s.val := hm h (by simp)
      simp only [placedWordMatrix]
      rw [Matrix.mul_assoc,layer_members_commute s g h hg hh,← Matrix.mul_assoc]
  | trans hp hq ihp ihq =>
      intro hm
      exact (ihp hm).trans (ihq (fun g hg => hm g (hp.mem_iff.mpr hg)))

/-- Every permutation of the existing parallel layer word has exactly its
actual matrix. Products use placedWordMatrix's chronological convention. -/
theorem gateLayer_serialization (s : GateLayer W) (l : List (PlacedGate W))
    (hp : l.Perm (gateLayerWord s)) : placedWordMatrix l=gateLayerMatrix s := by
  apply layer_word_perm s hp
  intro g hg
  have hmem : g∈gateLayerWord s := hp.mem_iff.mp hg
  exact (Finset.mem_sort gateLE).mp hmem

/- Source self-review: the single-wire decomposition is generic in its actual
OneGate matrix; CX is derived from its actual coordinate semantics. No
commutation or serialization equality is an input. The empty wire type adds no
gates or layers. The result preserves the existing reverse chronological word
product, and makes no pruning, synthesis, or optimality claim. This author
self-review is not independent review or compiler/kernel evidence. -/

end SixBirdsBH.Decoding
