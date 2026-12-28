import SixBirdsBH.Architecture.SelectiveTomography.Reference
import SixBirdsBH.Architecture.SelectiveTomography.Bill

noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder
namespace SixBirdsBH.Examples.SelectiveRetention
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Decoding
open SixBirdsBH.Instruments SixBirdsBH.Access SixBirdsBH.Architecture
open SixBirdsBH.Architecture.NativeTomography SixBirdsBH.Architecture.SelectiveTomography
set_option maxHeartbeats 2400000
variable {W R : Type*} [Fintype W] [DecidableEq W] [Fintype R] [DecidableEq R]

theorem zero_layers : layerWordMatrix (layers (fun _ : W => (0 : Fin 4)))=1 := by
  rw [layers_tensor]
  simpa [localFrame] using (FiniteTensor.matrix_one (E:=W) (ι:=fun _ => Qubit))

theorem native_zero_kraus (hw : Nonempty W) (b : Basis W) :
    (multiProgram (nativeWord (fun _ : W => (0 : Fin 4)))).op
      ((nativeOutcome (fun _ : W => (0 : Fin 4))).symm b) ()=(basisState b).matrix := by
  rw [local_native_kraus _ hw,zero_layers,Matrix.mul_one]

/-- Every classical record is actually summed. Only the physical W off-diagonal
is removed; arbitrary external-reference entries remain explicit. -/
theorem native_zero_forget_entry (hw : Nonempty W) (ρ : Density (R × Basis W))
    (r t : R) (p q : Basis W) :
    (((multiProgram (nativeWord (fun _ : W => (0 : Fin 4)))).withReference R).forget.apply ρ).matrix
      (r,p) (t,q)=if p=q then ρ.matrix (r,p) (t,q) else 0 := by
  change (((multiProgram (nativeWord (fun _ : W => (0 : Fin 4)))).forget.withReference R).apply ρ).matrix
    (r,p) (t,q)=_
  rw [KrausFamily.withReference_entry]
  simp only [Instrument.forget,Fintype.sum_prod_type,Fintype.sum_unique]
  simp only [show (default : Unit)=() from rfl]
  rw [← (nativeOutcome (fun _ : W => (0 : Fin 4))).symm.sum_comp
    (fun h => ∑ i,∑ j,(multiProgram (nativeWord (fun _ : W => (0 : Fin 4)))).op h () p i*
      ρ.matrix (r,i) (t,j)*star ((multiProgram (nativeWord (fun _ : W => (0 : Fin 4)))).op h () q j))]
  simp_rw [native_zero_kraus hw]
  by_cases hp : p=q
  · subst q
    simp [basisState,Density.pure,Matrix.vecMulVec,eq_comm]
  · simp [basisState,Density.pure,Matrix.vecMulVec,hp,Ne.symm hp,eq_comm]

#print axioms zero_layers
#print axioms native_zero_kraus
#print axioms native_zero_forget_entry
end SixBirdsBH.Examples.SelectiveRetention
