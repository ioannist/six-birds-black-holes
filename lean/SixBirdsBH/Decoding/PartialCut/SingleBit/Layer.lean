import SixBirdsBH.Decoding.PartialCut.ClassicalRelations
import SixBirdsBH.Decoding.TerminalZ

/-! Native serialization of one parallel Sdg layer. This is proved from
actual embedded single-gate matrices, not assumed from disjoint supports. -/
noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder
namespace SixBirdsBH.Decoding.PartialCut.SingleBit
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Decoding

variable {W : Type*} [Fintype W] [DecidableEq W]

def sdgPhase (b : Qubit) : ℂ := if b=0 then 1 else -Complex.I

theorem local_sdg_diagonal : OneGate.sdg.matrix = Matrix.diagonal sdgPhase := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    norm_num [OneGate.matrix,SingleClifford.matrix,sdgPhase,Matrix.diagonal_apply]

theorem basis_split_eq (q : W) (a b : Basis W) :
    a=b ↔ a q=b q ∧ (fun w : {w : W // w≠q} => a w.val)=(fun w => b w.val) := by
  constructor
  · intro h; subst b; exact ⟨rfl,rfl⟩
  · rintro ⟨hq,hr⟩
    funext w
    by_cases hw : w=q
    · simpa only [hw] using hq
    · exact congrFun hr ⟨w,hw⟩

theorem embedded_sdg_diagonal (q : W) :
    (PlacedGate.single .sdg q).matrix = Matrix.diagonal (fun a : Basis W => sdgPhase (a q)) := by
  ext a b
  change (CliffordGate.single .sdg q).matrix a b = _
  rw [singleGate_matrix_apply]
  have hl : SingleClifford.sdg.matrix hadamardCoefficient = OneGate.sdg.matrix := rfl
  rw [hl,local_sdg_diagonal]
  by_cases hq : a q=b q <;>
    by_cases hr : (fun w : {w : W // w≠q} => a w.val)=(fun w => b w.val) <;>
    simp [Matrix.diagonal_apply,(basis_split_eq q a b),hq,hr]

def sdgWeight (g : PlacedGate W) (a : Basis W) : ℂ :=
  match g with
  | .single .sdg q => sdgPhase (a q)
  | _ => 1

theorem sdg_word_diagonal (word : List (PlacedGate W))
    (hword : ∀ g ∈ word, ∃ q : W, g=PlacedGate.single .sdg q) :
    placedWordMatrix word = Matrix.diagonal (fun a => (word.map (fun g => sdgWeight g a)).prod) := by
  induction word with
  | nil => simp [placedWordMatrix]
  | cons g gs ih =>
    obtain ⟨q,rfl⟩ := hword g (by simp)
    have ht : ∀ g ∈ gs, ∃ q : W, g=PlacedGate.single .sdg q := by
      intro g hg; exact hword g (by simp [hg])
    rw [placedWordMatrix,ih ht,embedded_sdg_diagonal,Matrix.diagonal_mul_diagonal]
    congr 1
    funext a
    simp [sdgWeight,mul_comm]

def sdgPlacements (s : Finset W) : Finset (PlacedGate W) := s.image (PlacedGate.single .sdg)

def sdgLayer (s : Finset W) (hs : s.Nonempty) : GateLayer W := by
  refine ⟨sdgPlacements s,?_,?_⟩
  · exact hs.image _
  · intro g hg h hh hneq
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hg
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hh
    have hqr : q≠r := by intro he; subst r; exact hneq rfl
    exact Set.disjoint_left.mpr (by
      intro w hwq hwr
      exact hqr (hwq.symm.trans hwr))

def localSdg (s : Finset W) (w : W) : CMatrix Qubit Qubit :=
  if w∈s then OneGate.sdg.matrix else 1

def tensorSdg (s : Finset W) : CMatrix (Basis W) (Basis W) :=
  FiniteTensor.matrix (localSdg s)

theorem tensorSdg_diagonal (s : Finset W) :
    tensorSdg s = Matrix.diagonal (fun a : Basis W => ∏ q∈s,sdgPhase (a q)) := by
  have hl (w : W) : localSdg s w = Matrix.diagonal (fun b => if w∈s then sdgPhase b else 1) := by
    by_cases hw : w∈s
    · simp [localSdg,hw,local_sdg_diagonal]
    · simp [localSdg,hw]
  have he : localSdg s = fun w => Matrix.diagonal (fun b => if w∈s then sdgPhase b else 1) := funext hl
  rw [tensorSdg,he,FiniteTensor.matrix_diagonal]
  congr 1
  funext a
  simp [Finset.prod_ite]

theorem sdgLayer_actual_tensor (s : Finset W) (hs : s.Nonempty) :
    gateLayerMatrix (sdgLayer s hs) = tensorSdg s := by
  have hw : ∀ g ∈ gateLayerWord (sdgLayer s hs), ∃ q : W, g=PlacedGate.single .sdg q := by
    intro g hg
    have hm : g∈sdgPlacements s := by simpa [gateLayerWord,sdgLayer] using hg
    obtain ⟨q,hq,hg⟩ := Finset.mem_image.mp hm
    exact ⟨q,hg.symm⟩
  unfold gateLayerMatrix
  rw [sdg_word_diagonal _ hw,tensorSdg_diagonal]
  congr 1
  funext a
  have hn : (gateLayerWord (sdgLayer s hs)).Nodup := Finset.sort_nodup _ _
  rw [← List.prod_toFinset (fun g => sdgWeight g a) hn]
  simp only [gateLayerWord,Finset.sort_toFinset]
  change (sdgPlacements s).prod (fun g => sdgWeight g a) = _
  rw [sdgPlacements,Finset.prod_image]
  · rfl
  · intro q hq r hr h
    exact (PlacedGate.single.inj h).2

def ySet (p : Pauli W) : Finset W := Finset.univ.filter (fun w => p.x w && p.z w)

def rotationLayers (p : Pauli W) : List (GateLayer W) :=
  if h : (ySet p).Nonempty then [sdgLayer (ySet p) h] else []

theorem rotationLayers_length (p : Pauli W) : (rotationLayers p).length ≤ 1 := by
  unfold rotationLayers
  split <;> simp

theorem rotationLayers_matrix (p : Pauli W) :
    layerWordMatrix (rotationLayers p) = tensorSdg (ySet p) := by
  unfold rotationLayers
  split
  · simp only [layerWordMatrix,Matrix.one_mul,sdgLayer_actual_tensor]
  · have he : ySet p=∅ := Finset.not_nonempty_iff_eq_empty.mp ‹¬(ySet p).Nonempty›
    simp only [layerWordMatrix,he,tensorSdg]
    have hl : localSdg (∅ : Finset W) = fun _ => (1 : CMatrix Qubit Qubit) := by
      funext w
      simp [localSdg]
    rw [hl,FiniteTensor.matrix_one]

theorem rotationLayers_gate_count (p : Pauli W) :
    multiGateCount (layerInstructions (rotationLayers p)) ≤ Fintype.card W := by
  unfold rotationLayers
  split
  · simp only [layerInstructions,List.map_cons,List.map_nil,multiGateCount,List.map_cons,
      List.map_nil,List.sum_cons,List.sum_nil,MultiInstruction.gateCount,add_zero]
    change (sdgPlacements (ySet p)).card ≤ Fintype.card W
    exact (Finset.card_image_le).trans (Finset.card_le_univ _)
  · simp [layerInstructions,multiGateCount]

end SixBirdsBH.Decoding.PartialCut.SingleBit

#print axioms SixBirdsBH.Decoding.PartialCut.SingleBit.embedded_sdg_diagonal
#print axioms SixBirdsBH.Decoding.PartialCut.SingleBit.sdgLayer_actual_tensor
#print axioms SixBirdsBH.Decoding.PartialCut.SingleBit.rotationLayers_matrix
#print axioms SixBirdsBH.Decoding.PartialCut.SingleBit.rotationLayers_gate_count
