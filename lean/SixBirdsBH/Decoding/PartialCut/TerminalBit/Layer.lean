import SixBirdsBH.Decoding.PartialCut.SingleBit.Source
import SixBirdsBH.Decoding.ControlledPauli.Tensor

noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder
namespace SixBirdsBH.Decoding.PartialCut.TerminalBit
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Decoding
open SingleBit SixBirdsBH.Decoding.ControlledPauli
variable {W : Type*} [Fintype W] [DecidableEq W]

/-- This entrywise identity includes arbitrary native singleton gates. -/
theorem single_tensor (g : OneGate) (q : W) :
    (PlacedGate.single g q).matrix=tensorSingle q g.matrix := by
  ext a b
  rw [tensorSingle_apply]
  simp [PlacedGate.matrix,embedSingle,relocate,wireBasisEquiv,singleSplit,tensorOnSum,
    sumBasisEquiv,unitBasisEquiv,Matrix.kronecker_apply,Matrix.one_apply]

/-- No parallel-denotation theorem is assumed: induction on a genuinely
nonrepeating wire list pays every local factor of the serialized word. -/
theorem single_word_tensor (g : OneGate) (qs : List W) (hn : qs.Nodup) :
    placedWordMatrix (qs.map (PlacedGate.single g))=
      FiniteTensor.matrix (fun w => if w∈qs then g.matrix else 1) := by
  induction qs with
  | nil => simp [placedWordMatrix,FiniteTensor.matrix_one]
  | cons q qs ih =>
    have hq : q∉qs := (List.nodup_cons.mp hn).1
    rw [List.map_cons,placedWordMatrix,ih (List.nodup_cons.mp hn).2,single_tensor]
    unfold tensorSingle
    rw [← FiniteTensor.matrix_mul]
    congr 1
    funext w
    by_cases hw : w=q
    · subst w; simp [hq]
    · by_cases ht : w∈qs <;> simp [hw,ht]

def singleEmbedding (g : OneGate) : W ↪ PlacedGate W :=
  ⟨PlacedGate.single g,fun _ _ h => (PlacedGate.single.inj h).2⟩
def wireLE (g : OneGate) (q r : W) : Prop := gateLE (PlacedGate.single g q) (PlacedGate.single g r)
instance wireLEDecidable (g : OneGate) : DecidableRel (wireLE (W:=W) g) := fun _ _ => inferInstanceAs (Decidable (_≤_))
instance wireLETrans (g : OneGate) : IsTrans W (wireLE g) := ⟨fun _ _ _ => le_trans⟩
instance wireLEAntisymm (g : OneGate) : Std.Antisymm (wireLE (W:=W) g) :=
  ⟨fun _ _ h k => (PlacedGate.single.inj ((Fintype.equivFin _).injective (le_antisymm h k))).2⟩
instance wireLETotal (g : OneGate) : Std.Total (wireLE (W:=W) g) := ⟨fun _ _ => le_total _ _⟩

def parallelLayer (g : OneGate) (s : Finset W) (hs : s.Nonempty) : GateLayer W := by
  refine ⟨s.map (singleEmbedding g),?_,?_⟩
  · exact hs.map
  · intro a ha b hb hneq
    obtain ⟨q,hq,rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨r,hr,rfl⟩ := Finset.mem_map.mp hb
    have hqr : q≠r := by intro he; subst r; exact hneq rfl
    exact Set.disjoint_left.mpr (by
      intro w hwq hwr
      exact hqr (hwq.symm.trans hwr))

theorem parallelLayer_word (g : OneGate) (s : Finset W) (hs : s.Nonempty) :
    gateLayerWord (parallelLayer g s hs)=(s.sort (wireLE g)).map (PlacedGate.single g) := by
  exact (Finset.map_sort (singleEmbedding g) s (wireLE g) gateLE (fun _ _ _ _ => Iff.rfl)).symm

theorem parallelLayer_matrix (g : OneGate) (s : Finset W) (hs : s.Nonempty) :
    gateLayerMatrix (parallelLayer g s hs)=
      FiniteTensor.matrix (fun w => if w∈s then g.matrix else 1) := by
  unfold gateLayerMatrix
  rw [parallelLayer_word,single_word_tensor g _ (Finset.sort_nodup _ _)]
  simp

def xSet (p : Pauli W) : Finset W := Finset.univ.filter (fun w => p.x w)
def hLayers (p : Pauli W) : List (GateLayer W) :=
  if h : (xSet p).Nonempty then [parallelLayer .h (xSet p) h] else []
def hTensor (p : Pauli W) := FiniteTensor.matrix (fun w => if p.x w then OneGate.h.matrix else 1)

theorem hLayers_matrix (p : Pauli W) : layerWordMatrix (hLayers p)=hTensor p := by
  unfold hLayers
  split
  · simp [layerWordMatrix,parallelLayer_matrix,hTensor,xSet]
  · have he : xSet p=∅ := Finset.not_nonempty_iff_eq_empty.mp ‹¬(xSet p).Nonempty›
    have hx (w : W) : p.x w=false := by
      have hw : w∉xSet p := by rw [he]; simp
      simpa [xSet] using hw
    simp [layerWordMatrix,hTensor,hx,FiniteTensor.matrix_one]

theorem layerWordMatrix_append (u v : List (GateLayer W)) :
    layerWordMatrix (u++v)=layerWordMatrix v*layerWordMatrix u := by
  induction u with
  | nil => simp [layerWordMatrix]
  | cons g u ih => simp [layerWordMatrix,ih,Matrix.mul_assoc]

def terminalLayers (p : Pauli W) := rotationLayers p++hLayers p

theorem terminalLayers_matrix (p : Pauli W) : layerWordMatrix (terminalLayers p)=hTensor p*rotation p := by
  rw [terminalLayers,layerWordMatrix_append,hLayers_matrix]
  rfl

theorem terminalLayers_length (p : Pauli W) : (terminalLayers p).length≤2 := by
  have hs := rotationLayers_length p
  have hh : (hLayers p).length≤1 := by unfold hLayers; split <;> simp
  simp only [terminalLayers,List.length_append]
  omega

end SixBirdsBH.Decoding.PartialCut.TerminalBit
#print axioms SixBirdsBH.Decoding.PartialCut.TerminalBit.single_tensor
#print axioms SixBirdsBH.Decoding.PartialCut.TerminalBit.single_word_tensor
#print axioms SixBirdsBH.Decoding.PartialCut.TerminalBit.parallelLayer_matrix
#print axioms SixBirdsBH.Decoding.PartialCut.TerminalBit.terminalLayers_matrix
