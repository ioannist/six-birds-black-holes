import SixBirdsBH.Decoding.QuantumCompiler
import SixBirdsBH.Evaporation.GateTransport

/-! P61 scratch: actual named fresh-wire/output charts, including k=0.
DRAFT: no compiler has yet been allocated. No arbitrary basis permutation is
used for a code's output: every chart comes from a named-wire equivalence. -/
noncomputable section
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Decoding.NativeOutput
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Decoding SixBirdsBH.Recovery
universe u
variable {W D : Type u} [Fintype W] [DecidableEq W] [Fintype D] [DecidableEq D]

/-- The empty case removes the actually empty summand; the positive case names
all fresh wires by Fin k. -/
def namedAncillaChartAux : (k : ℕ) → (D ≃ Fin k) → ((W ⊕ D) ≃ AncillaWires W k)
  | 0,e => (Equiv.sumCongr (Equiv.refl W) e).trans (Equiv.sumEmpty W (Fin 0))
  | _+1,e => Equiv.sumCongr (Equiv.refl W) e

def namedAncillaChart : (W ⊕ D) ≃ AncillaWires W (Fintype.card D) :=
  namedAncillaChartAux (Fintype.card D) (Fintype.equivFin D)

def namedOutputs : Finset (AncillaWires W (Fintype.card D)) :=
  Finset.univ.image (fun d : D => namedAncillaChart (.inr d))

def selectedWire (d : D) : Selected (namedOutputs (W:=W) (D:=D)) :=
  ⟨namedAncillaChart (.inr d),by simp [namedOutputs]⟩

theorem selectedWire_bijective : Function.Bijective (selectedWire (W:=W) (D:=D)) := by
  constructor
  · intro d e h
    exact Sum.inr_injective (namedAncillaChart.injective (congrArg Subtype.val h))
  · intro q
    obtain ⟨d,_,hd⟩ := Finset.mem_image.mp q.property
    exact ⟨d,Subtype.ext hd⟩

def selectedAncillaEquiv : Selected (namedOutputs (W:=W) (D:=D)) ≃ D :=
  (Equiv.ofBijective selectedWire selectedWire_bijective).symm

@[simp] theorem selectedAncillaEquiv_symm_val (d : D) :
    ((selectedAncillaEquiv (W:=W)).symm d).val=namedAncillaChart (.inr d) := rfl

def originalWire (w : W) : Unselected (namedOutputs (W:=W) (D:=D)) :=
  ⟨namedAncillaChart (.inl w),by
    intro h
    obtain ⟨d,_,hd⟩ := Finset.mem_image.mp h
    cases namedAncillaChart.injective hd⟩

theorem originalWire_bijective : Function.Bijective (originalWire (W:=W) (D:=D)) := by
  constructor
  · intro v w h
    exact Sum.inl_injective (namedAncillaChart.injective (congrArg Subtype.val h))
  · intro q
    rcases h : namedAncillaChart.symm q.val with w|d
    · refine ⟨w,Subtype.ext ?_⟩
      exact (congrArg namedAncillaChart h).symm.trans (namedAncillaChart.apply_symm_apply q.val)
    · have he : namedAncillaChart (.inr d)=q.val :=
        (congrArg namedAncillaChart h).symm.trans (namedAncillaChart.apply_symm_apply q.val)
      exact (q.property (by simp [namedOutputs,←he])).elim

def originalWireEquiv : Unselected (namedOutputs (W:=W) (D:=D)) ≃ W :=
  (Equiv.ofBijective originalWire originalWire_bijective).symm

@[simp] theorem originalWireEquiv_symm_val (w : W) :
    ((originalWireEquiv (D:=D)).symm w).val=namedAncillaChart (.inl w) := rfl

/-- The intended physical output is the named D register, with all original W
wires in the actual discarded complement. -/
def namedOutputChart : Basis (W ⊕ D) ≃ (Basis D × Basis W) :=
  (sumBasisEquiv W D).trans (Equiv.prodComm _ _)

def nativePlacedWord (word : List (CliffordGate (W ⊕ D))) :
    List (PlacedGate (AncillaWires W (Fintype.card D))) :=
  (word.map (CliffordGate.map namedAncillaChart.toEmbedding)).map ofCliffordGate

def nativeProgram (word : List (CliffordGate (W ⊕ D))) :
    List (MultiInstruction (AncillaWires W (Fintype.card D))) :=
  gateInstructions (nativePlacedWord word)

theorem nativePlacedWord_matrix (word : List (CliffordGate (W ⊕ D))) :
    placedWordMatrix (nativePlacedWord word)=
      relocate (wireBasisEquiv namedAncillaChart) (cliffordCircuitMatrix word) := by
  rw [nativePlacedWord,ofCliffordWord_matrix,cliffordWord_map_equiv]

theorem nativeProgram_depth (word : List (CliffordGate (W ⊕ D))) :
    multiDepth (nativeProgram word)=word.length := by
  simp [nativeProgram,multiDepth,gateInstructions,nativePlacedWord]

def nativeOutputCode (word : List (CliffordGate (W ⊕ D))) :
    QuantumCode W D (Fintype.card D) word.length :=
  ⟨⟨⟨Fintype.card D,by omega⟩,
    ⟨nativeProgram word,(mem_multiBoundedWords _ _).mpr (le_of_eq (nativeProgram_depth word))⟩,
    namedOutputs,fun _=>()⟩,selectedAncillaEquiv⟩

theorem nativeOutputCode_paid_ancillas (word : List (CliffordGate (W ⊕ D))) :
    (nativeOutputCode word).1.1.val=Fintype.card D := rfl

theorem nativeProgram_bill (word : List (CliffordGate (W ⊕ D))) :
    multiGateCount (nativeProgram word)=word.length ∧
    multiGateDepth (nativeProgram word)=word.length ∧
    multiMeasurementRounds (nativeProgram word)=0 ∧
    multiTCount (nativeProgram word)=0 := by
  have ht : ((word.map (CliffordGate.map namedAncillaChart.toEmbedding)).map
      (fun g=>(ofCliffordGate g).tCost)).sum=0 := by
    simp only [ofCliffordGate_no_T,List.map_const',List.sum_replicate,smul_zero]
  simp only [nativeProgram,gateInstructions_gateCount,gateInstructions_gateDepth,
    gateInstructions_measurementRounds,gateInstructions_TCount,nativePlacedWord,
    List.length_map,List.map_map,Function.comp_def]
  simpa only [true_and,List.map_map,Function.comp_def] using ht

#print axioms selectedWire_bijective
#print axioms originalWire_bijective
#print axioms nativePlacedWord_matrix
#print axioms nativeOutputCode_paid_ancillas
#print axioms nativeProgram_bill
end SixBirdsBH.Decoding.NativeOutput
