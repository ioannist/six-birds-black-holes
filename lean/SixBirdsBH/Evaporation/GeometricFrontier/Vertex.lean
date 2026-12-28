import SixBirdsBH.Evaporation.GeometricFrontier.Kernel4

noncomputable section
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Evaporation.GeometricFrontier
open SixBirdsQGGR SixBirdsBH.Evaporation

/-- The graph's rank-three tensor, with one declared original blank input. -/
def localVertex (w : List (CliffordGate Bool)) : CMatrix PairSpace Qubit :=
  fun output input => localPairMatrix w output (input,0)

theorem local_tensor_isometry (w : List (CliffordGate Bool)) : IsEncoding (localPairMatrix w) :=
  relocate_isometry twoBasisEquiv (cliffordCircuitMatrix w) (cliffordCircuit_isClifford w).1

/-- No normalization, postselection or success probability: every local split is isometric. -/
theorem local_vertex_isometry (w : List (CliffordGate Bool)) : IsEncoding (localVertex w) := by
  ext d e
  have h := congrArg (fun M : CMatrix PairSpace PairSpace => M (d,0) (e,0)) (local_tensor_isometry w)
  simpa only [IsEncoding,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.one_apply,
    Prod.mk.injEq,and_true,localVertex] using h

#print axioms local_tensor_isometry
#print axioms local_vertex_isometry
end SixBirdsBH.Evaporation.GeometricFrontier
