import SixBirdsBH.Decoding.QuantumBudget
import SixBirdsBH.Decoding.Fidelity

noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder
namespace SixBirdsBH.Decoding
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Instruments

/-- Canonical unit-wire coordinates of the actual original emitted H source. -/
def unitQuantumSource : Density (Basis Unit × Basis Unit) :=
  oneTerminalSource.reindex (Equiv.prodCongr unitBasisEquiv.symm unitBasisEquiv.symm)

theorem unit_quantum_source_entry (r a s b : Basis Unit) :
    unitQuantumSource.matrix (r,a) (s,b)=(1/2 : ℂ)*OneGate.h.matrix (a ()) (r ())*star (OneGate.h.matrix (b ()) (s ())) := by
  change oneTerminalSource.matrix (r (),a ()) (s (),b ())=_
  rw [oneTerminalSource_encoded,oneEncodedBell_entry]
  simp [oneWordMatrix]

theorem trace_relocate {I J : Type*} [Fintype I] [Fintype J] (e : I ≃ J) (M : CMatrix I I) :
    Matrix.trace (relocate e M)=Matrix.trace M :=
  e.symm.sum_comp (fun i => M i i)

theorem unit_bell_fidelity_chart (ρ : Density (Basis Unit × Basis Unit)) :
    quantumBellFidelity ρ=oneBellFidelity (ρ.reindex (Equiv.prodCongr unitBasisEquiv unitBasisEquiv)) := by
  let e := Equiv.prodCongr unitBasisEquiv unitBasisEquiv
  have hb : relocate e (bellDensity (Basis Unit)).matrix=(bellDensity Qubit).matrix :=
    congrArg Density.matrix (bellDensity_reindex unitBasisEquiv)
  have ht := trace_relocate e ((bellDensity (Basis Unit)).matrix*ρ.matrix)
  rw [relocate_mul,hb] at ht
  exact (congrArg Complex.re ht).symm

theorem unit_source_fidelity_zero : quantumBellFidelity unitQuantumSource=0 := by
  rw [unit_bell_fidelity_chart,unitQuantumSource]
  have he : (oneTerminalSource.reindex (Equiv.prodCongr unitBasisEquiv.symm unitBasisEquiv.symm)).reindex
      (Equiv.prodCongr unitBasisEquiv unitBasisEquiv)=oneTerminalSource := by
    simpa only [Equiv.prodCongr_symm,Equiv.symm_symm] using
      density_reindex_symm oneTerminalSource (Equiv.prodCongr unitBasisEquiv.symm unitBasisEquiv.symm)
  rw [he,oneTerminalSource_encoded,one_hadamard_fidelity_zero]

theorem quantum_reference_marginal {R I O K : Type*} [Fintype R] [DecidableEq R] [Nonempty R]
    [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O] [Fintype K]
    (M : KrausFamily I O K) (ρ : Density (R × I)) :
    ((M.withReference R).apply ρ).marginalRight=ρ.marginalRight := by
  apply density_ext
  ext r s
  change Matrix.trace (referenceBlock ((M.withReference R).apply ρ) r s)=
    Matrix.trace (referenceBlock ρ r s)
  rw [← M.referenceBlock_apply,trace_krausMap _ M.complete]

theorem unit_source_reference : unitQuantumSource.marginalRight=maximallyMixed (Basis Unit) := by
  rw [unitQuantumSource,density_marginal_reindex_prod,oneTerminalSource_encoded,oneEncodedBell,oneRun,
    quantum_reference_marginal,bellDensity_marginal]
  apply density_ext
  ext r s
  simp [Density.reindex,maximallyMixed,unitBasisEquiv.symm.injective.eq_iff,Fintype.card_fun,Qubit] <;> rfl

theorem unit_fresh_output_fidelity :
    quantumBellFidelity ((maximallyMixed (Basis Unit)).tensor (basisState (zeroWord Unit)))=1/4 := by
  rw [unit_bell_fidelity_chart]
  norm_num [oneBellFidelity,Matrix.trace,Matrix.mul_apply,Fintype.sum_prod_type,Fin.sum_univ_succ,
    Density.reindex,Density.tensor,Matrix.kronecker_apply,maximallyMixed,basisState,Density.pure,
    Matrix.vecMulVec,zeroWord,bell_density_entry,unitBasisEquiv,funext_iff,Fintype.card_fun,Qubit]

theorem wire_chart_preserves_zero {W D : Type*} (e : W ≃ D) :
    wireBasisEquiv e (zeroWord W)=zeroWord D := rfl

theorem bit_flip_is_not_wire_chart :
    ¬∃ e : Unit ≃ Unit,wireBasisEquiv e (zeroWord Unit)=(fun _ => (1 : Qubit)) := by
  rintro ⟨e,h⟩
  have he := congrFun h ()
  norm_num [wire_chart_preserves_zero,zeroWord] at he

end SixBirdsBH.Decoding
