import SixBirdsBH.Access.TomographyPrograms
import SixBirdsBH.Decoding.PartialCut.TerminalBit.Native

noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder
namespace SixBirdsBH.Architecture.NativeTomography
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
open SixBirdsBH.Access SixBirdsBH.Decoding SixBirdsBH.Instruments
open SixBirdsBH.Decoding.PartialCut.TerminalBit
set_option maxHeartbeats 1600000
variable {W : Type*} [Fintype W] [DecidableEq W]

def hWires (s : W → Fin 4) : Finset W := Finset.univ.filter (fun w => s w=1 ∨ s w=2)
def hLayers (s : W → Fin 4) : List (GateLayer W) :=
  if h : (hWires s).Nonempty then [parallelLayer .h (hWires s) h] else []
def phaseLayers (s : W → Fin 4) : List (GateLayer W) := (tomographyGate s).toList

def hMatrix (s : W → Fin 4) : CMatrix (Basis W) (Basis W) :=
  FiniteTensor.matrix (fun w => if s w=1 ∨ s w=2 then OneGate.h.matrix else 1)
def layers (s : W → Fin 4) := phaseLayers s++hLayers s

theorem h_layers_matrix (s : W → Fin 4) : layerWordMatrix (hLayers s)=hMatrix s := by
  unfold hLayers
  split
  · simp [layerWordMatrix,parallelLayer_matrix,hMatrix,hWires]
  · have he : hWires s=∅ := Finset.not_nonempty_iff_eq_empty.mp ‹¬(hWires s).Nonempty›
    have hx (w : W) : ¬(s w=1 ∨ s w=2) := by
      have hw : w∉hWires s := by rw [he]; simp
      simpa [hWires] using hw
    simp [layerWordMatrix,hMatrix,hx,FiniteTensor.matrix_one]

theorem phase_layers_matrix (s : W → Fin 4) : layerWordMatrix (phaseLayers s)=frameMatrix s := by
  have h := tomography_gate_matrix s
  cases he : tomographyGate s with
  | none => simpa [phaseLayers,he,layerWordMatrix] using h
  | some g => simpa [phaseLayers,he,layerWordMatrix] using h

theorem layers_matrix (s : W → Fin 4) : layerWordMatrix (layers s)=hMatrix s*frameMatrix s := by
  rw [layers,layerWordMatrix_append,h_layers_matrix,phase_layers_matrix]

theorem layers_tensor (s : W → Fin 4) : layerWordMatrix (layers s)=
    FiniteTensor.matrix (fun w => (if s w=1 ∨ s w=2 then OneGate.h.matrix else 1)*localFrame (s w)) := by
  rw [layers_matrix,hMatrix,frameMatrix,← FiniteTensor.matrix_mul]

theorem layers_length (s : W → Fin 4) : (layers s).length≤2 := by
  have hp : (phaseLayers s).length≤1 := by
    unfold phaseLayers
    cases tomographyGate s <;> simp
  have hh : (hLayers s).length≤1 := by unfold hLayers; split <;> simp
  simp only [layers,List.length_append]
  omega

theorem phase_gate_count (s : W → Fin 4) : multiGateCount (layerInstructions (phaseLayers s))≤Fintype.card W := by
  unfold phaseLayers tomographyGate
  split
  · simp only [Option.toList_some,layerInstructions,List.map_cons,List.map_nil,multiGateCount,
      List.sum_cons,List.sum_nil,MultiInstruction.gateCount,add_zero,yGateLayer]
    exact (Finset.card_image_le).trans (Finset.card_le_univ _)
  · simp [layerInstructions,multiGateCount]

theorem h_gate_count (s : W → Fin 4) : multiGateCount (layerInstructions (hLayers s))≤Fintype.card W := by
  unfold hLayers
  split
  · simp only [layerInstructions,List.map_cons,List.map_nil,multiGateCount,List.map_cons,
      List.map_nil,List.sum_cons,List.sum_nil,MultiInstruction.gateCount,add_zero]
    change (Finset.map (singleEmbedding .h) (hWires s)).card≤Fintype.card W
    rw [Finset.card_map]
    exact Finset.card_le_univ _
  · simp [layerInstructions,multiGateCount]

theorem layers_no_T (s : W → Fin 4) : multiTCount (layerInstructions (layers s))=0 := by
  have hy (h : ∃ w,s w=2) : (MultiInstruction.gates (yGateLayer s h)).tCount=0 := by
    change ∑ g∈yGates s,g.tCost=0
    apply Finset.sum_eq_zero
    intro g hg
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hg
    rfl
  have hh (h : (hWires s).Nonempty) : (MultiInstruction.gates (parallelLayer .h (hWires s) h)).tCount=0 := by
    change ∑ g∈(hWires s).map (singleEmbedding .h),g.tCost=0
    apply Finset.sum_eq_zero
    intro g hg
    obtain ⟨w,hw,rfl⟩ := Finset.mem_map.mp hg
    rfl
  unfold layers phaseLayers tomographyGate hLayers
  split <;> split <;> simp [layerInstructions,multiTCount,hy,hh]

end SixBirdsBH.Architecture.NativeTomography
#print axioms SixBirdsBH.Architecture.NativeTomography.h_layers_matrix
#print axioms SixBirdsBH.Architecture.NativeTomography.phase_layers_matrix
#print axioms SixBirdsBH.Architecture.NativeTomography.layers_matrix
#print axioms SixBirdsBH.Architecture.NativeTomography.layers_tensor
#print axioms SixBirdsBH.Architecture.NativeTomography.layers_length
#print axioms SixBirdsBH.Architecture.NativeTomography.phase_gate_count
#print axioms SixBirdsBH.Architecture.NativeTomography.h_gate_count
#print axioms SixBirdsBH.Architecture.NativeTomography.layers_no_T
