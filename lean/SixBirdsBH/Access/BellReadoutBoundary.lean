import SixBirdsBH.Access.MonogamyMatrix
import SixBirdsBH.Decoding.PauliMeasurements
import SixBirdsBH.Examples.InstrumentControls

noncomputable section
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Access
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Decoding

/-- The B=+ outcome of the actual local X observation; A and C are idle. -/
def exteriorXZero : CMatrix (Fin 8) (Fin 8) :=
  relocate tripleIndex ((1 : CMatrix Qubit Qubit) ⊗ₖ
    (xPOVM.effect 0 ⊗ₖ (1 : CMatrix Qubit Qubit)))

/-- A constant Bell-overlap law is not permission to treat the Bell test as
an extra compatible outcome of a local-X record. Here their actual effects
already fail to commute. This is not a general joint-POVM impossibility lemma. -/
theorem bell_exterior_x_noncommutation :
    infallProjector*exteriorXZero≠exteriorXZero*infallProjector := by
  intro he
  have h := congrArg (fun M : CMatrix (Fin 8) (Fin 8) =>
    M (tripleIndex (0,0,0)) (tripleIndex (0,1,0))) he
  norm_num [infallProjector,exteriorXZero,tripleIndex,relocate,finProdFinEquiv,
    Fin.divNat,Fin.modNat,Matrix.mul_apply,Matrix.kronecker_apply,Matrix.one_apply,
    bell_density_entry,SixBirdsBH.Examples.xPOVM_entry,Fin.sum_univ_succ,Qubit] at h

end SixBirdsBH.Access
