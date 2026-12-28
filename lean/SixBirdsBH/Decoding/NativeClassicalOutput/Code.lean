import SixBirdsBH.Decoding.NativeClassicalOutput.Physical

/-! P65 DRAFT: actual paid MultiCode with a final full-Z round for nonempty D.
The handler reads only actual fresh D coordinates, never an input/state oracle. -/
set_option maxHeartbeats 2000000
noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder
namespace SixBirdsBH.Decoding.NativeClassicalOutput
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Decoding SixBirdsBH.Recovery
open SixBirdsBH.Instruments SixBirdsBH.Decoding.NativeOutput

section Generic
variable {V B : Type*} [Fintype V] [DecidableEq V] [Fintype B] [DecidableEq B]

theorem singletonLayers_matrix (w : List (PlacedGate V)) :
    layerWordMatrix (w.map singletonLayer)=placedWordMatrix w := by
  induction w with
  | nil => rfl
  | cons g w ih => simp [layerWordMatrix,placedWordMatrix,ih,gateLayerMatrix,singletonLayer_word]

theorem terminal_z_diagonal_law (q : V) (w : List (GateLayer V)) (decode : Basis V → B)
    (ρ : Density (Basis V)) :
    terminalZReadout q w decode ρ=
      (diagonalLaw (ρ.encode (layerWordMatrix w) (layer_word_isometry w))).push decode := by
  apply FiniteLaw.ext
  intro b
  change (∑ h,if decode (terminalZOutcome q w h)=b then
    (multiProgram (terminalZProgram q w)).probability h ρ else 0)=_
  simp_rw [terminal_z_probability]
  exact (terminalZOutcome q w).sum_comp (fun x=>if decode x=b then
    ((ρ.encode (layerWordMatrix w) (layer_word_isometry w)).matrix x x).re else 0)

theorem finiteLaw_subsingleton {I : Type*} [Fintype I] [DecidableEq I] [Subsingleton I]
    (μ ν : FiniteLaw I) : μ=ν := by
  apply FiniteLaw.ext
  intro i
  letI : Unique I := { default := i, uniq := fun j=>Subsingleton.elim j i }
  have hm : μ.mass i=1 := by simpa only [Fintype.sum_unique] using μ.total
  have hn : ν.mass i=1 := by simpa only [Fintype.sum_unique] using ν.total
  exact hm.trans hn.symm
end Generic

universe u
variable {W D : Type u} [Fintype W] [DecidableEq W] [Fintype D] [DecidableEq D]

local instance nonemptyDecidable : Decidable (Nonempty D) := Classical.propDecidable _

def nativeClassicalLayers (word : List (CliffordGate (W ⊕ D))) :=
  (nativePlacedWord word).map singletonLayer

theorem native_layers_prefix (word : List (CliffordGate (W ⊕ D))) :
    layerInstructions (nativeClassicalLayers word)=nativeProgram word := by
  simp [layerInstructions,nativeClassicalLayers,nativeProgram,gateInstructions,List.map_map]

theorem native_layers_matrix (word : List (CliffordGate (W ⊕ D))) :
    layerWordMatrix (nativeClassicalLayers word)=placedWordMatrix (nativePlacedWord word) :=
  singletonLayers_matrix _

def freshWitness (d : D) : AncillaWires W (Fintype.card D) := namedAncillaChart (.inr d)

def nativeClassicalPositiveCode (word : List (CliffordGate (W ⊕ D))) (d0 : D) :
    MultiCode W (D → Bool) (Fintype.card D) (word.length+1) :=
  ⟨⟨Fintype.card D,by omega⟩,
    ⟨terminalZProgram (freshWitness d0) (nativeClassicalLayers word),
      (mem_multiBoundedWords _ _).mpr (by
        rw [(terminal_z_cost _ _).2.2]
        simp [nativeClassicalLayers,nativePlacedWord])⟩,
    ∅,freshBits ∘ terminalZOutcome (freshWitness d0) (nativeClassicalLayers word)⟩

def nativeClassicalEmptyCode (word : List (CliffordGate (W ⊕ D))) (h : ¬Nonempty D) :
    MultiCode W (D → Bool) (Fintype.card D) (word.length+1) :=
  ⟨⟨Fintype.card D,by omega⟩,
    ⟨nativeProgram word,(mem_multiBoundedWords _ _).mpr (by rw [nativeProgram_depth]; omega)⟩,
    ∅,fun _ d=>False.elim (h ⟨d⟩)⟩

/-- ONE fixed source-independent native code. The empty branch has no PauliRound
and a constant empty handler. Both branches execute the SAME paid gate prefix. -/
def nativeClassicalCode (word : List (CliffordGate (W ⊕ D))) :
    MultiCode W (D → Bool) (Fintype.card D) (word.length+1) :=
  if h : Nonempty D then nativeClassicalPositiveCode word (Classical.choice h)
  else nativeClassicalEmptyCode word h

theorem positive_code_last_Z (word : List (CliffordGate (W ⊕ D))) (d0 : D) :
    (nativeClassicalPositiveCode word d0).2.1.val=
      nativeProgram word++[allZInstruction (freshWitness d0)] := by
  exact congrArg (·++[allZInstruction (freshWitness d0)]) (native_layers_prefix word)

theorem positive_code_readout_return (word : List (CliffordGate (W ⊕ D))) (d0 : D)
    (ρ : Density (Basis W)) :
    codeReadout (nativeClassicalPositiveCode word d0) ρ=
      computationalLaw (namedReadoutDensity word ρ) := by
  have hc : codeReadout (nativeClassicalPositiveCode word d0) ρ=
      terminalZReadout (freshWitness d0) (nativeClassicalLayers word) freshBits
        ((ancillaPrepare (W:=W) (Fintype.card D)).apply ρ) :=
    realized_readout_return _ _ _ _ _
  rw [hc,terminal_z_diagonal_law]
  have hm : (((ancillaPrepare (W:=W) (Fintype.card D)).apply ρ).encode
      (layerWordMatrix (nativeClassicalLayers word)) (layer_word_isometry _))=
      nativeWordDensity word ρ := by
    apply density_ext
    simp only [Density.encode,nativeWordDensity,native_layers_matrix]
  rw [hm,fresh_diagonal_law]

theorem empty_code_readout_return (word : List (CliffordGate (W ⊕ D))) (h : ¬Nonempty D)
    (ρ : Density (Basis W)) :
    codeReadout (nativeClassicalEmptyCode word h) ρ=
      computationalLaw (namedReadoutDensity word ρ) := by
  letI : IsEmpty D := ⟨fun d=>h ⟨d⟩⟩
  exact finiteLaw_subsingleton _ _

/-- Full same-code Born-law return, valid on every physical input density.
The full-Z output poststate is NOT identified with the unmeasured state. -/
theorem native_classical_readout_return (word : List (CliffordGate (W ⊕ D))) (ρ : Density (Basis W)) :
    codeReadout (nativeClassicalCode word) ρ=computationalLaw (namedReadoutDensity word ρ) := by
  unfold nativeClassicalCode
  split_ifs with h
  · exact positive_code_readout_return _ _ _
  · exact empty_code_readout_return _ _ _

theorem native_classical_basis_return (word : List (CliffordGate (W ⊕ D)))
    (ρ : Density (Basis W)) (diary : D → Bool)
    (h : namedReadoutDensity word ρ=basisState (flagWord diary)) :
    codeReadout (nativeClassicalCode word) ρ=FiniteLaw.point diary := by
  rw [native_classical_readout_return,h,computationalLaw_basis]

theorem positive_code_bill (word : List (CliffordGate (W ⊕ D))) (d0 : D) :
    (nativeClassicalPositiveCode word d0).1.val=Fintype.card D ∧
    multiGateCount (nativeClassicalPositiveCode word d0).2.1.val=word.length ∧
    multiGateDepth (nativeClassicalPositiveCode word d0).2.1.val=word.length ∧
    multiMeasurementRounds (nativeClassicalPositiveCode word d0).2.1.val=1 ∧
    multiDepth (nativeClassicalPositiveCode word d0).2.1.val=word.length+1 ∧
    multiTCount (nativeClassicalPositiveCode word d0).2.1.val=0 := by
  have hb := nativeProgram_bill word
  have hz := terminal_z_cost (freshWitness (W:=W) d0) (nativeClassicalLayers word)
  have hl : (nativeClassicalLayers word).length=word.length := by
    simp [nativeClassicalLayers,nativePlacedWord]
  have hc : multiGateCount (nativeClassicalPositiveCode word d0).2.1.val=word.length := by
    rw [positive_code_last_Z]
    simpa [multiGateCount,MultiInstruction.gateCount,allZInstruction] using hb.1
  have ht : multiTCount (nativeClassicalPositiveCode word d0).2.1.val=0 := by
    rw [positive_code_last_Z]
    simpa [multiTCount,MultiInstruction.tCount,allZInstruction] using hb.2.2.2
  exact ⟨rfl,hc,hz.1.trans hl,hz.2.1,hz.2.2.trans (congrArg (·+1) hl),ht⟩

theorem empty_code_zero_ancillas (word : List (CliffordGate (W ⊕ D))) (h : ¬Nonempty D) :
    (nativeClassicalEmptyCode word h).1.val=0 := by
  letI : IsEmpty D := ⟨fun d=>h ⟨d⟩⟩
  change Fintype.card D=0
  exact Fintype.card_eq_zero

def codeResourceBill {a d : ℕ} (c : MultiCode W (D → Bool) a d) (g m : ℕ) : Prop :=
  c.1.val=Fintype.card D ∧ multiGateCount c.2.1.val=g ∧ multiGateDepth c.2.1.val=g ∧
    multiMeasurementRounds c.2.1.val=m ∧ multiDepth c.2.1.val=g+m ∧ multiTCount c.2.1.val=0

/-- Exact SAME-code bill, including the honest no-measurement empty-D branch. -/
theorem native_classical_bill (word : List (CliffordGate (W ⊕ D))) :
    (nativeClassicalCode word).1.val=Fintype.card D ∧
    multiGateCount (nativeClassicalCode word).2.1.val=word.length ∧
    multiGateDepth (nativeClassicalCode word).2.1.val=word.length ∧
    multiMeasurementRounds (nativeClassicalCode word).2.1.val=(if Nonempty D then 1 else 0) ∧
    multiDepth (nativeClassicalCode word).2.1.val=word.length+(if Nonempty D then 1 else 0) ∧
    multiTCount (nativeClassicalCode word).2.1.val=0 := by
  change codeResourceBill (nativeClassicalCode word) word.length (if Nonempty D then 1 else 0)
  by_cases h : Nonempty D
  · have hc : nativeClassicalCode word=nativeClassicalPositiveCode word (Classical.choice h) := by
      unfold nativeClassicalCode
      exact dif_pos h
    rw [hc,if_pos h]
    exact positive_code_bill word (Classical.choice h)
  · have hc : nativeClassicalCode word=nativeClassicalEmptyCode word h := by
      unfold nativeClassicalCode
      exact dif_neg h
    rw [hc,if_neg h]
    have hb := nativeProgram_bill word
    have hd := nativeProgram_depth word
    exact ⟨rfl,hb.1,hb.2.1,hb.2.2.1,by simpa only [add_zero] using hd,hb.2.2.2⟩

#print axioms terminal_z_diagonal_law
#print axioms native_layers_prefix
#print axioms positive_code_last_Z
#print axioms positive_code_readout_return
#print axioms empty_code_readout_return
#print axioms native_classical_readout_return
#print axioms native_classical_basis_return
#print axioms empty_code_zero_ancillas
#print axioms native_classical_bill
end SixBirdsBH.Decoding.NativeClassicalOutput
