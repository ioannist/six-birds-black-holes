import SixBirdsBH.Decoding.RuntimeRecord.Terminal

noncomputable section
set_option maxHeartbeats 3000000
open scoped BigOperators Matrix Kronecker ComplexOrder
namespace SixBirdsBH.Decoding.RuntimeRecord
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Decoding
open SixBirdsBH.Instruments SixBirdsBH.Decoding.Status.Readout
open SixBirdsBH.Decoding.NativeOutput SixBirdsBH.Decoding.NativeClassicalOutput
open SixBirdsBH.Decoding.LiteralNative
variable {W R : Type} [Fintype W] [DecidableEq W] [Fintype R] [DecidableEq R] [Nonempty R]

theorem nativeClassicalCode_finOne (word : List (CliffordGate (W ⊕ Fin 1))) :
    nativeClassicalCode word=nativeClassicalPositiveCode word (0 : Fin 1) := by
  unfold nativeClassicalCode
  split_ifs with h
  · have hd : (Classical.choice h : Fin 1)=0 := Subsingleton.elim _ _
    rw [hd]
  · exact False.elim (h ⟨0⟩)

/-- All actual native code histories/ancillas/discard, then exact fresh-only handler. -/
theorem native_record_entry (word : List (CliffordGate (W ⊕ Fin 1)))
    (ρ : Density (R×Basis W)) (r s : R) (b c : Fin 1→Bool) :
    (actualNativeClassicalRecord word ρ).matrix (r,b) (s,c)=
      if b=c then ∑x : Basis (W ⊕ Fin 1),
        if readBits (namedOutputChart x).1=b then
          (namedEvolved word ρ).matrix (r,x) (s,x) else 0 else 0 := by
  let q := freshWitness (W:=W) (0 : Fin 1)
  let layers := nativeClassicalLayers word
  let prep := ((ancillaPrepare (W:=W) (Fintype.card (Fin 1))).withReference R).apply ρ
  let U := layerWordMatrix layers
  let σ := prep.encode ((1 : CMatrix R R) ⊗ₖ U)
    (local_product_isometry 1 U (by simp [IsEncoding]) (layer_word_isometry layers))
  have hσ : σ=(namedEvolved word ρ).reindex
      (Equiv.prodCongr (Equiv.refl R) (wireBasisEquiv (namedAncillaChart (W:=W) (D:=Fin 1)))) := by
    have h := native_gate_reference word ρ
    rw [nativeProgram,gate_program_reference,isometryFamily_reference] at h
    simpa only [σ,U,prep,layers,native_layers_matrix] using h
  have hblock : U*referenceBlock prep r s*Uᴴ=referenceBlock σ r s :=
    (reference_encoded_block U (layer_word_isometry layers) prep r s).symm
  have hsum : (∑x : Basis (AncillaWires W (Fintype.card (Fin 1))),
      if freshBits (W:=W) (D:=Fin 1) x=b then σ.matrix (r,x) (s,x) else 0)=
      ∑x : Basis (W ⊕ Fin 1),if readBits (namedOutputChart x).1=b then
        (namedEvolved word ρ).matrix (r,x) (s,x) else 0 := by
    rw [hσ]
    let e := wireBasisEquiv (namedAncillaChart (W:=W) (D:=Fin 1))
    let f := fun x : Basis (AncillaWires W (Fintype.card (Fin 1)))=>
      if freshBits (W:=W) (D:=Fin 1) x=b then
        ((namedEvolved word ρ).reindex (Equiv.prodCongr (Equiv.refl R) e)).matrix (r,x) (s,x) else 0
    change (∑x,f x)=_
    calc
      _=∑x : Basis (W ⊕ Fin 1),f (e x) := (e.sum_comp f).symm
      _=_ := by
        apply Finset.sum_congr rfl
        intro x _
        simp only [f,e,freshBits_chart,Density.reindex,Matrix.submatrix_apply,
          Equiv.prodCongr_symm,Equiv.prodCongr_apply,Prod.map_apply,Equiv.refl_symm,Equiv.refl_apply,Equiv.symm_apply_apply]
  unfold actualNativeClassicalRecord
  rw [nativeClassicalCode_finOne]
  change (((readoutFamily
    (realizedProgram (Fintype.card (Fin 1)) (terminalZProgram q layers) ∅)
    (fun h=>freshBits (W:=W) (D:=Fin 1) (terminalZOutcome q layers h.1.2))).withReference R).apply ρ).matrix
      (r,b) (s,c)=_
  rw [realized_reference_entry (Fintype.card (Fin 1)) (terminalZProgram q layers) ∅
    (fun h=>freshBits (W:=W) (D:=Fin 1) (terminalZOutcome q layers h)) ρ r s b c]
  simp only [Function.comp_apply,terminal_branch_trace]
  by_cases hbc:b=c
  · simp only [if_pos hbc]
    calc
      _=∑x : Basis (AncillaWires W (Fintype.card (Fin 1))),
          if freshBits (W:=W) (D:=Fin 1) x=b then
            (U*referenceBlock prep r s*Uᴴ) x x else 0 :=
        (terminalZOutcome q layers).sum_comp _
      _=∑x : Basis (AncillaWires W (Fintype.card (Fin 1))),
          if freshBits (W:=W) (D:=Fin 1) x=b then σ.matrix (r,x) (s,x) else 0 := by
        rw [hblock]
        rfl
      _=_ := hsum
  · simp only [if_neg hbc]

/-- SAME native source-independent program = actual full-Z after its gate prefix.
This is a whole reference-cq channel identity, not merely a Born-law assertion. -/
theorem native_record_fullZ (word : List (CliffordGate (W ⊕ Fin 1)))
    (ρ : Density (R×Basis W)) :
    actualNativeClassicalRecord word ρ=
      ((fullZReadoutFamily (.inr (0 : Fin 1))
        (fun x : Basis (W ⊕ Fin 1)=>readBits (namedOutputChart x).1)).withReference R).apply
        (namedEvolved word ρ) := by
  apply density_ext
  ext ⟨r,b⟩ ⟨s,c⟩
  rw [native_record_entry,fullZ_reference_entry]

#print axioms nativeClassicalCode_finOne
#print axioms native_record_entry
#print axioms native_record_fullZ
end SixBirdsBH.Decoding.RuntimeRecord
