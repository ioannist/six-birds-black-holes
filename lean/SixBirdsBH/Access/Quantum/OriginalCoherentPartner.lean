import SixBirdsBH.Access.Partner.OriginalNoSourceAdapter
import SixBirdsBH.Access.Partner.OriginalLudersG0History
import SixBirdsBH.Access.PhaseDiary
import SixBirdsBH.Decoding.CoherentCircuit
import SixBirdsBH.Decoding.QuantumEmptyOutput

/-! Canonical Actual original coherent early-partner decoder. One input-independent inverse-Bell/trace-D channel retains phaseBell_d for BOTH original inputs and has an original gate-only G2/M0/native2 code. Arbitrary-reference channel equality permits untouched Ref/E_F; physical source factorization traces E_F.
Source author /root/named_native_review; elaboration checked/repaired by Root. -/
noncomputable section
set_option maxHeartbeats 4000000
open scoped BigOperators Matrix Kronecker ComplexOrder
namespace SixBirdsBH.P3OriginalCoherentPartner
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
  SixBirdsBH.Instruments SixBirdsBH.Decoding SixBirdsBH.Access
open SixBirdsBH.Exploration.PartnerHistory
open SixBirdsBH.P3OriginalNoSourceAdapter

/-- Existing phase-Bell density; the same d also occurs in the actual source. -/
abbrev phaseBell := SixBirdsBH.Access.phaseBell

/-- The target phase is a READOUT benchmark, not a gate controlled by unknown d. -/
theorem phaseBell_is_Z (d : Bool) :
    phaseBell d=(bellDensity Qubit).encode
      ((1 : CMatrix Qubit Qubit) ⊗ₖ qubitPauli false d)
      (local_product_isometry 1 _ (by simp [IsEncoding]) (qubitPauli_isometry false d)) := by
  apply density_ext
  ext ⟨a,b⟩ ⟨c,e⟩
  cases d <;> fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases e <;>
    norm_num [phase_bell_entry,Density.encode,qubitPauli,zMatrix,Matrix.mul_apply,
      Matrix.conjTranspose_apply,Matrix.kronecker_apply,Matrix.one_apply,
      bell_density_entry,Fintype.sum_prod_type,Fin.sum_univ_succ,Qubit]

theorem phaseBell_false : phaseBell false=bellDensity Qubit := by
  apply density_ext
  ext ⟨a,b⟩ ⟨c,e⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases e <;>
    norm_num [phase_bell_entry,bell_density_entry]

theorem phaseBell_true_offdiagonal : (phaseBell true).matrix (0,0) (1,1)=(-1/2:ℂ) := by
  norm_num [phase_bell_entry]

private theorem inverse_encoding (d : Bool) :
    bellBasisUnitaryᴴ*logicalEncoding d=
      fun z b => if z=(b,0) then diaryPhase d b else 0 := by
  ext z b
  have hi := congrArg (fun M : CMatrix EarlyZOutcome EarlyZOutcome => M z (b,0)) bell_basis_isometry
  simp only [Matrix.mul_apply,Matrix.one_apply] at hi
  change (∑ w : EarlyZOutcome,bellBasisUnitaryᴴ z w*
    (diaryPhase d b*bellBasisUnitary w (b,0)))=_
  calc
    _=diaryPhase d b*(∑ w : EarlyZOutcome,bellBasisUnitaryᴴ z w*bellBasisUnitary w (b,0)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro w _
      ring
    _=_ := by rw [hi]; by_cases h : z=(b,0) <;> simp [h]

/-- Fixed actual decoder acting on the source's proof-coordinate encoding.
Only the discarded-D=0 Kraus branch survives; d controls no decoder choice. -/
theorem decoder_encoding (d : Bool) (j : Qubit) :
    earlyDecoder.op ((),j)*logicalEncoding d=
      if j=0 then qubitPauli false d else 0 := by
  change ((traceFamily (Equiv.refl EarlyZOutcome)).op j*bellBasisUnitaryᴴ)*logicalEncoding d=_
  rw [Matrix.mul_assoc,inverse_encoding]
  ext c b
  cases d <;> fin_cases j <;> fin_cases c <;> fin_cases b <;>
    norm_num [Matrix.mul_apply,traceFamily,diaryPhase,qubitPauli,zMatrix,
      Matrix.one_apply,Matrix.zero_apply,Fintype.sum_prod_type,Fin.sum_univ_succ,Qubit]

private theorem decoded_source_matrix (d : Bool) :
    ((earlyDecoder.withReference BellOutcome).apply (preparedPhysical d)).matrix=
      ((1 : CMatrix BellOutcome BellOutcome) ⊗ₖ qubitPauli false d)*logicalSource*
        ((1 : CMatrix BellOutcome BellOutcome) ⊗ₖ qubitPauli false d)ᴴ := by
  have hk (k : Unit × Qubit) :
      ((1 : CMatrix BellOutcome BellOutcome) ⊗ₖ earlyDecoder.op k)*physicalEncoding d=
        if k.2=0 then (1 : CMatrix BellOutcome BellOutcome) ⊗ₖ qubitPauli false d else 0 := by
    rcases k with ⟨⟨⟩,j⟩
    rw [physicalEncoding,← Matrix.mul_kronecker_mul,Matrix.one_mul,decoder_encoding]
    by_cases h : j=0 <;> simp [h]
  have ht (k : Unit × Qubit) :
      ((1 : CMatrix BellOutcome BellOutcome) ⊗ₖ earlyDecoder.op k)*
        (physicalEncoding d*logicalSource*(physicalEncoding d)ᴴ)*
          ((1 : CMatrix BellOutcome BellOutcome) ⊗ₖ earlyDecoder.op k)ᴴ=
      if k.2=0 then
        ((1 : CMatrix BellOutcome BellOutcome) ⊗ₖ qubitPauli false d)*logicalSource*
          ((1 : CMatrix BellOutcome BellOutcome) ⊗ₖ qubitPauli false d)ᴴ else 0 := by
    calc
      _=(((1 : CMatrix BellOutcome BellOutcome) ⊗ₖ earlyDecoder.op k)*physicalEncoding d)*
        logicalSource*(((1 : CMatrix BellOutcome BellOutcome) ⊗ₖ earlyDecoder.op k)*physicalEncoding d)ᴴ := by
          rw [Matrix.conjTranspose_mul]
          simp only [Matrix.mul_assoc]
      _=_ := by rw [hk]; by_cases h : k.2=0 <;> simp [h]
  change (∑ k : Unit × Qubit,
    ((1 : CMatrix BellOutcome BellOutcome) ⊗ₖ earlyDecoder.op k)*(preparedPhysical d).matrix*
      ((1 : CMatrix BellOutcome BellOutcome) ⊗ₖ earlyDecoder.op k)ᴴ)=_
  rw [original_source_encoding]
  simp_rw [ht]
  simp [Fintype.sum_prod_type]

/-- Actual decoded physical density, averaged formation and BOTH d.
A is I/2; the outgoing B shares the returned phase-Bell state with decoded C. -/
theorem actual_decoded_source (d : Bool) :
    (((earlyDecoder.withReference BellOutcome).apply (preparedPhysical d)).reindex
      (Equiv.prodAssoc Qubit Qubit Qubit))=
        (maximallyMixed Qubit).tensor (phaseBell d) := by
  apply density_ext
  ext ⟨a,⟨b,c⟩⟩ ⟨f,⟨g,h⟩⟩
  change ((earlyDecoder.withReference BellOutcome).apply (preparedPhysical d)).matrix
    ((a,b),c) ((f,g),h)=_
  rw [decoded_source_matrix]
  cases d <;> fin_cases a <;> fin_cases b <;> fin_cases c <;>
    fin_cases f <;> fin_cases g <;> fin_cases h <;>
    norm_num [logicalSource,Density.tensor,phase_bell_entry,maximallyMixed,
      Matrix.diagonal_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
      Matrix.kronecker_apply,Matrix.one_apply,qubitPauli,zMatrix,
      bell_density_entry,Fintype.sum_prod_type,Fin.sum_univ_succ,Qubit]

theorem actual_decoded_false :
    (((earlyDecoder.withReference BellOutcome).apply (preparedPhysical false)).reindex
      (Equiv.prodAssoc Qubit Qubit Qubit))=
        (maximallyMixed Qubit).tensor (bellDensity Qubit) := by
  rw [actual_decoded_source,phaseBell_false]

/-- The actual AB input port is I4/4, not a pure formation-A fixture. -/
theorem actual_AB_marginal (d : Bool) :
    (preparedPhysical d).marginalRight=maximallyMixed BellOutcome := by
  have hm (a b f g c e : Qubit) :
      ((earlyDecoder.withReference BellOutcome).apply (preparedPhysical d)).matrix
        ((a,b),c) ((f,g),e)=
          (maximallyMixed Qubit).matrix a f*(phaseBell d).matrix (b,c) (g,e) := by
    have he := congrArg Density.matrix (actual_decoded_source d)
    have hh := congrFun (congrFun he (a,(b,c))) (f,(g,e))
    exact hh
  rw [← quantum_reference_marginal earlyDecoder (preparedPhysical d)]
  apply density_ext
  ext ⟨a,b⟩ ⟨f,g⟩
  change (∑ c : Qubit,((earlyDecoder.withReference BellOutcome).apply (preparedPhysical d)).matrix
    ((a,b),c) ((f,g),c))=_
  simp_rw [hm]
  cases d <;> fin_cases a <;> fin_cases b <;> fin_cases f <;> fin_cases g <;>
    norm_num [phase_bell_entry,maximallyMixed,Matrix.diagonal_apply,
      Fintype.sum_prod_type,Fin.sum_univ_succ,Qubit]

/-- The declared bare instrument consumes that actual port; full-source
selective CQ marginal transport is supplied by the disjoint-channel adapter. -/
theorem actual_bare_AB_record (d : Bool) :
    P3OriginalLudersG0History.bare.recorded.apply (preparedPhysical d).marginalRight=
      P3OriginalLudersG0History.bare.recorded.apply (maximallyMixed BellOutcome) := by
  rw [actual_AB_marginal]

/-- Chronological CX_CD then H_C, with no measurements or handler stage. -/
def layers : List (GateLayer Bool) :=
  (bellReadoutWord.map ofCliffordGate).map singletonLayer

theorem layer_matrix : relocate twoBasisEquiv (layerWordMatrix layers)=bellBasisUnitaryᴴ := by
  rw [layers,NativeClassicalOutput.singletonLayers_matrix,ofCliffordWord_matrix,bell_readout_word_return]

def code (cap : ℕ) : CoherentCircuit.Code Bool Unit cap 2 :=
  CoherentCircuit.ofLayers ⟨0,by omega⟩ layers
    (by norm_num [layers,bellReadoutWord]) {false} (singletonWireEquiv false)

theorem exact_code_bill (cap : ℕ) :
    (code cap).val.1.1.val=0 ∧
    multiGateDepth (code cap).val.1.2.1.val=2 ∧
    multiMeasurementRounds (code cap).val.1.2.1.val=0 ∧
    multiDepth (code cap).val.1.2.1.val=2 ∧
    (code cap).val.1.2.2.1={false} := by
  have hb := CoherentCircuit.layer_bill layers
  refine ⟨rfl,?_,?_,?_,rfl⟩
  · change multiGateDepth (layerInstructions layers)=2
    simpa [layers,bellReadoutWord] using hb.1
  · change multiMeasurementRounds (layerInstructions layers)=0
    exact hb.2.1
  · change multiDepth (layerInstructions layers)=2
    simpa [layers,bellReadoutWord] using hb.2.2

private def selectedValue : Basis (Selected ({false} : Finset Bool)) ≃ Qubit :=
  (wireBasisEquiv (singletonWireEquiv false)).trans unitBasisEquiv

private def discardedValue : Basis (Unselected ({false} : Finset Bool)) ≃ Qubit where
  toFun f := f ⟨true,by decide⟩
  invFun b _ := b
  left_inv f := by
    funext w
    have hw : w=⟨true,by decide⟩ := by
      apply Subtype.ext
      rcases w with ⟨b,hb⟩
      cases b
      · simp at hb
      · rfl
    rw [hw]
  right_inv _ := rfl

private theorem output_reference_return {R : Type*} [Fintype R] [DecidableEq R]
    (ρ : Density (R × EarlyZOutcome)) :
    (((outputFamily ({false} : Finset Bool)).withReference R).apply
      (ρ.reindex (Equiv.prodCongr (Equiv.refl R) twoBasisEquiv.symm))).reindex
        (Equiv.prodCongr (Equiv.refl R) selectedValue)=
      ((traceFamily (Equiv.refl EarlyZOutcome)).withReference R).apply ρ := by
  rw [output_reference,traceFamily_reference]
  rw [← density_marginal_reindex_prod _
    (Equiv.prodCongr (Equiv.refl R) selectedValue) discardedValue]
  rw [density_reindex_trans,density_reindex_trans]
  have he : ((Equiv.prodCongr (Equiv.refl R) twoBasisEquiv.symm).trans
      ((referenceTraceChart R (outputChart ({false} : Finset Bool))).trans
        (Equiv.prodCongr (Equiv.prodCongr (Equiv.refl R) selectedValue) discardedValue)))=
      referenceTraceChart R (Equiv.refl EarlyZOutcome) := by
    apply Equiv.ext
    rintro ⟨r,⟨c,d⟩⟩
    rfl
  rw [he]

private theorem gate_reference_return {R : Type*} [Fintype R] [DecidableEq R]
    (ρ : Density (R × EarlyZOutcome)) :
    ((((isometryFamily (layerWordMatrix layers) (layer_word_isometry layers)).withReference R).apply
      (ρ.reindex (Equiv.prodCongr (Equiv.refl R) twoBasisEquiv.symm))).reindex
        (Equiv.prodCongr (Equiv.refl R) twoBasisEquiv))=
      ((isometryFamily bellBasisUnitaryᴴ bell_readout_isometry).withReference R).apply ρ := by
  rw [isometryFamily_reference,density_reindex_encode]
  have hr : (ρ.reindex (Equiv.prodCongr (Equiv.refl R) twoBasisEquiv.symm)).reindex
      (Equiv.prodCongr (Equiv.refl R) twoBasisEquiv)=ρ := by
    simpa only [Equiv.prodCongr_symm,Equiv.refl_symm] using
      density_reindex_symm ρ (Equiv.prodCongr (Equiv.refl R) twoBasisEquiv.symm)
  rw [hr,isometryFamily_reference]
  have hm : relocate (Equiv.prodCongr (Equiv.refl R) twoBasisEquiv)
      ((1 : CMatrix R R) ⊗ₖ layerWordMatrix layers)=
        (1 : CMatrix R R) ⊗ₖ bellBasisUnitaryᴴ := by
    ext ⟨r,z⟩ ⟨s,w⟩
    have h := congrFun (congrFun layer_matrix z) w
    change (1 : CMatrix R R) r s*(layerWordMatrix layers) (twoBasisEquiv.symm z) (twoBasisEquiv.symm w)=_
    change (layerWordMatrix layers) (twoBasisEquiv.symm z) (twoBasisEquiv.symm w)=_ at h
    simpa only [Matrix.kronecker_apply] using
      congrArg (fun u : ℂ => (1 : CMatrix R R) r s*u) h
  apply density_ext
  simp only [Density.encode,hm]

/-- Actual code quantum output, selected C renamed by its WIRE chart only. -/
def run {R : Type*} [Fintype R] [DecidableEq R] (cap : ℕ)
    (ρ : Density (R × EarlyZOutcome)) : Density (R × Qubit) :=
  (CoherentCircuit.run (code cap)
    (ρ.reindex (Equiv.prodCongr (Equiv.refl R) twoBasisEquiv.symm))).reindex
      (Equiv.prodCongr (Equiv.refl R) unitBasisEquiv)

/-- ALL correlated references, no product/source assumption and no d oracle.
In particular Ref/E_F can belong to R and are never decoder inputs. -/
theorem code_reference_return {R : Type*} [Fintype R] [DecidableEq R]
    (cap : ℕ) (ρ : Density (R × EarlyZOutcome)) :
    run cap ρ=(earlyDecoder.withReference R).apply ρ := by
  have hg : ((isometryFamily (layerWordMatrix layers) (layer_word_isometry layers)).withReference R).apply
      (ρ.reindex (Equiv.prodCongr (Equiv.refl R) twoBasisEquiv.symm))=
      (((isometryFamily bellBasisUnitaryᴴ bell_readout_isometry).withReference R).apply ρ).reindex
        (Equiv.prodCongr (Equiv.refl R) twoBasisEquiv.symm) := by
    have hh := congrArg (fun σ : Density (R × EarlyZOutcome) =>
      σ.reindex (Equiv.prodCongr (Equiv.refl R) twoBasisEquiv.symm)) (gate_reference_return ρ)
    have hcancel := density_reindex_symm
      (((isometryFamily (layerWordMatrix layers) (layer_word_isometry layers)).withReference R).apply
        (ρ.reindex (Equiv.prodCongr (Equiv.refl R) twoBasisEquiv.symm)))
      (Equiv.prodCongr (Equiv.refl R) twoBasisEquiv)
    simp only [Equiv.prodCongr_symm,Equiv.refl_symm,Equiv.symm_symm] at hcancel
    dsimp only at hh
    rw [hcancel] at hh
    exact hh
  change ((realizedQuantum 0 (layerInstructions layers) {false}
    (ρ.reindex (Equiv.prodCongr (Equiv.refl R) twoBasisEquiv.symm))).reindex
      (Equiv.prodCongr (Equiv.refl R) (wireBasisEquiv (singletonWireEquiv false)))).reindex
        (Equiv.prodCongr (Equiv.refl R) unitBasisEquiv)=_
  rw [realized_quantum_zero_ancilla,CoherentCircuit.layer_reference_return,hg,density_reindex_trans]
  change (((outputFamily ({false} : Finset Bool)).withReference R).apply
    ((((isometryFamily bellBasisUnitaryᴴ bell_readout_isometry).withReference R).apply ρ).reindex
      (Equiv.prodCongr (Equiv.refl R) twoBasisEquiv.symm))).reindex
        (Equiv.prodCongr (Equiv.refl R) selectedValue)=_
  rw [output_reference_return,earlyDecoder,KrausFamily.comp_reference_apply]

theorem code_source_return (cap : ℕ) (d : Bool) :
    (run cap (preparedPhysical d)).reindex (Equiv.prodAssoc Qubit Qubit Qubit)=
      (maximallyMixed Qubit).tensor (phaseBell d) := by
  rw [code_reference_return,actual_decoded_source]

theorem code_false_Bell (cap : ℕ) :
    (run cap (preparedPhysical false)).reindex (Equiv.prodAssoc Qubit Qubit Qubit)=
      (maximallyMixed Qubit).tensor (bellDensity Qubit) := by
  rw [code_source_return,phaseBell_false]

/-- Same physical output, returned to actual original cut2 after tracing E_F. -/
theorem code_original_cut2_return (cap : ℕ) (d : Bool) :
    (run cap (((originalFull d 2).marginalRight).reindex physicalChart)).reindex
      (Equiv.prodAssoc Qubit Qubit Qubit)=
        (maximallyMixed Qubit).tensor (phaseBell d) := by
  rw [original_physical_return d 2 (by decide)]
  exact code_source_return cap d

end SixBirdsBH.P3OriginalCoherentPartner
