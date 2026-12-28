import SixBirdsBH.Decoding.QuantumEmptyOutput

noncomputable section
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Decoding
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Instruments

theorem unit_source_chart :
    unitQuantumSource.reindex (Equiv.prodCongr unitBasisEquiv unitBasisEquiv)=oneTerminalSource := by
  simpa only [unitQuantumSource,Equiv.prodCongr_symm,Equiv.symm_symm] using
    density_reindex_symm oneTerminalSource (Equiv.prodCongr unitBasisEquiv.symm unitBasisEquiv.symm)

theorem unit_placed_gate_matrix (g : OneGate) :
    relocate unitBasisEquiv (PlacedGate.single g ()).matrix=g.matrix := by
  ext a b
  have hrest : (fun _ : {w : Unit // w≠()} => a)=(fun _ => b) := by
    funext w
    exact (w.property (Subsingleton.elim _ _)).elim
  simp [PlacedGate.matrix,embedSingle,relocate,wireBasisEquiv,singleSplit,tensorOnSum,
    sumBasisEquiv,unitBasisEquiv,Matrix.kronecker_apply,Matrix.one_apply,hrest]

theorem unit_gate_reference_chart (g : OneGate) (ρ : Density (Basis Unit × Basis Unit)) :
    (((isometryFamily (PlacedGate.single g ()).matrix (PlacedGate.single g ()).isometry).withReference
      (Basis Unit)).apply ρ).reindex (Equiv.prodCongr unitBasisEquiv unitBasisEquiv)=
      oneRun [g] (ρ.reindex (Equiv.prodCongr unitBasisEquiv unitBasisEquiv)) := by
  rw [isometryFamily_reference,density_reindex_encode,oneRun,oneWordChannel,isometryFamily_reference]
  apply density_ext
  have he : relocate (Equiv.prodCongr unitBasisEquiv unitBasisEquiv)
      ((1 : CMatrix (Basis Unit) _) ⊗ₖ (PlacedGate.single g ()).matrix)=
        (1 : CMatrix Qubit _) ⊗ₖ g.matrix := by
    ext ⟨r,a⟩ ⟨s,b⟩
    have hh := congrArg (fun M : CMatrix Qubit Qubit => M a b) (unit_placed_gate_matrix g)
    change (PlacedGate.single g ()).matrix (unitBasisEquiv.symm a) (unitBasisEquiv.symm b)=_ at hh
    simp [relocate,Matrix.kronecker_apply,Matrix.one_apply,unitBasisEquiv.symm.injective.eq_iff,hh]
  simp only [Density.encode,oneWordMatrix,Matrix.one_mul]
  rw [he]

theorem unit_full_output {R : Type*} [Fintype R] [DecidableEq R]
    (ρ : Density (R × Basis Unit)) :
    (((outputFamily {()}).withReference R).apply ρ).reindex
      (Equiv.prodCongr (Equiv.refl _) (wireBasisEquiv (singletonWireEquiv ())))=ρ := by
  simpa only [singletonQuantumOutput,realized_quantum_empty,zero_ancilla_reference] using
    singleton_no_ancilla_output ρ

def unitGateCode (g : OneGate) : QuantumCode Unit Unit 0 1 :=
  ⟨⟨⟨0,by omega⟩,⟨gateInstructions [.single g ()],(mem_multiBoundedWords _ _).mpr
    (by simp [multiDepth,gateInstructions])⟩,{()},fun _ => ()⟩,singletonWireEquiv ()⟩

theorem unit_gate_code_chart (g : OneGate) (ρ : Density (Basis Unit × Basis Unit)) :
    (quantumCodeRun (unitGateCode g) ρ).reindex (Equiv.prodCongr unitBasisEquiv unitBasisEquiv)=
      oneRun [g] (ρ.reindex (Equiv.prodCongr unitBasisEquiv unitBasisEquiv)) := by
  change ((realizedQuantum 0 (gateInstructions [.single g ()]) {()} ρ).reindex
    (Equiv.prodCongr (Equiv.refl _) (wireBasisEquiv (singletonWireEquiv ())))).reindex
      (Equiv.prodCongr unitBasisEquiv unitBasisEquiv)=_
  rw [realized_quantum_zero_ancilla,unit_full_output,gate_program_reference]
  simp only [placedWordMatrix,Matrix.one_mul]
  exact unit_gate_reference_chart g ρ

theorem unit_hadamard_exact : QuantumExactSuccess unitQuantumSource (unitGateCode .h) := by
  apply density_reindex_injective (Equiv.prodCongr unitBasisEquiv unitBasisEquiv)
  rw [unit_gate_code_chart,unit_source_chart,bellDensity_reindex]
  exact one_hadamard_decoder_success

end SixBirdsBH.Decoding
