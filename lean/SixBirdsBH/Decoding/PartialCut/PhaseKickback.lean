import SixBirdsBH.Decoding.PartialCut.ClassicalRelations
import SixBirdsBH.Decoding.ControlledPauli.Swap

/-! One paid-fresh-control native classical extraction primitive.
The input observable is Z_control tensor P; P itself is preserved. -/
noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder
namespace SixBirdsBH.Decoding.PartialCut
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Decoding
open SixBirdsBH.Decoding.ControlledPauli

variable {I : Type*} [Fintype I] [DecidableEq I]

def kickbackMatrix (P : CMatrix I I) := controlH * controlledMatrix P * controlH

theorem kickback_intertwines (P : CMatrix I I) (hP : P*P=1) :
    kickbackMatrix P * (zMatrix ⊗ₖ P) = controlOp zMatrix * kickbackMatrix P := by
  have h := intertwine_mul (controlH_x (I:=I))
    (intertwine_mul (controlled_absorbs_x P hP) (controlH_z P))
  simpa only [kickbackMatrix,Matrix.mul_assoc] using h

theorem kickback_commutes (P R : CMatrix I I) (hPR : P*R=R*P) :
    kickbackMatrix P * radiationOp R = radiationOp R * kickbackMatrix P := by
  have hH := controlH_radiation R
  have hP := controlled_commutes_radiation P R hPR
  have h := intertwine_mul hH (intertwine_mul hP hH)
  simpa only [kickbackMatrix,Matrix.mul_assoc] using h

variable {W : Type*} [Fintype W] [DecidableEq W]

def phaseKickbackWord (p : Pauli W) : List (CliffordGate (ControlWires W)) :=
  [.single .h controlWire] ++ controlledWord p ++ [.single .h controlWire]

theorem phaseKickbackWord_bound (p : Pauli W) :
    (phaseKickbackWord p).length ≤ 4*Fintype.card W+3 := by
  have hp := controlledWord_bound p
  simp only [phaseKickbackWord,List.length_append,List.length_singleton]
  omega

theorem phaseKickbackWord_matrix (p : Pauli W) :
    relocate controlChart (cliffordCircuitMatrix (phaseKickbackWord p)) = kickbackMatrix p.matrix := by
  simp only [phaseKickbackWord,cliffordCircuit_append,relocate_mul,controlledWord_matrix,
    cliffordCircuitMatrix,Matrix.one_mul,single_control_matrix,kickbackMatrix,controlH,controlOp,
    Matrix.mul_assoc]

theorem phaseKickbackWord_isometry (p : Pauli W) : IsEncoding (kickbackMatrix p.matrix) := by
  rw [← phaseKickbackWord_matrix]
  exact relocate_isometry _ _ (cliffordCircuit_isClifford _).1

theorem phaseKickbackWord_intertwines (p : Pauli W) (hp : p.matrixᴴ=p.matrix) :
    relocate controlChart (cliffordCircuitMatrix (phaseKickbackWord p)) * (zMatrix ⊗ₖ p.matrix) =
      controlOp zMatrix * relocate controlChart (cliffordCircuitMatrix (phaseKickbackWord p)) := by
  rw [phaseKickbackWord_matrix]
  exact kickback_intertwines p.matrix (hermitian_pauli_square p hp)

theorem phaseKickbackWord_conjugates (p : Pauli W) (hp : p.matrixᴴ=p.matrix) :
    kickbackMatrix p.matrix * (zMatrix ⊗ₖ p.matrix) * (kickbackMatrix p.matrix)ᴴ = controlOp zMatrix := by
  have hu : kickbackMatrix p.matrix * (kickbackMatrix p.matrix)ᴴ = 1 :=
    Matrix.mul_eq_one_comm.mp (phaseKickbackWord_isometry p)
  rw [kickback_intertwines _ (hermitian_pauli_square p hp),Matrix.mul_assoc,hu,Matrix.mul_one]

theorem phaseKickbackWord_preserves (p : Pauli W) (R : CMatrix (Basis W) (Basis W))
    (hpR : p.matrix*R=R*p.matrix) :
    kickbackMatrix p.matrix * radiationOp R * (kickbackMatrix p.matrix)ᴴ = radiationOp R := by
  have hu : kickbackMatrix p.matrix * (kickbackMatrix p.matrix)ᴴ = 1 :=
    Matrix.mul_eq_one_comm.mp (phaseKickbackWord_isometry p)
  rw [kickback_commutes _ _ hpR,Matrix.mul_assoc,hu,Matrix.mul_one]

def phaseKickbackProgram (p : Pauli W) : List (MultiInstruction (ControlWires W)) :=
  gateInstructions ((phaseKickbackWord p).map ofCliffordGate)

theorem phaseKickbackProgram_bill (p : Pauli W) :
    multiGateCount (phaseKickbackProgram p) ≤ 4*Fintype.card W+3 ∧
    multiMeasurementRounds (phaseKickbackProgram p) = 0 ∧
    multiTCount (phaseKickbackProgram p) = 0 := by
  have ht : ((phaseKickbackWord p).map (fun g => (ofCliffordGate g).tCost)).sum = 0 := by
    simp only [ofCliffordGate_no_T,List.map_const',List.sum_replicate,smul_zero]
  simp only [phaseKickbackProgram,gateInstructions_gateCount,List.length_map,
    gateInstructions_measurementRounds,gateInstructions_TCount,List.map_map,Function.comp_def]
  exact ⟨phaseKickbackWord_bound p,trivial,ht⟩

theorem zero_control_Z_left : zMatrix*(basisState (0 : Qubit)).matrix = (basisState (0 : Qubit)).matrix := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    norm_num [zMatrix,basisState,Density.pure,Matrix.vecMulVec,Matrix.mul_apply,Fin.sum_univ_succ]

/-- Fresh-control Z=+1 and the actual source eigenvalue yield the same output
control-Z eigenvalue under the literal paid H-CP-H word. -/
theorem phaseKickback_fresh_source (p : Pauli W) (hp : p.matrixᴴ=p.matrix)
    (ρ : Density (Basis W)) (eigenvalue : ℂ) (hρ : p.matrix*ρ.matrix=eigenvalue • ρ.matrix) :
    controlOp zMatrix * (((basisState (0 : Qubit)).tensor ρ).encode
      (kickbackMatrix p.matrix) (phaseKickbackWord_isometry p)).matrix =
      eigenvalue • (((basisState (0 : Qubit)).tensor ρ).encode
        (kickbackMatrix p.matrix) (phaseKickbackWord_isometry p)).matrix := by
  let σ := (basisState (0 : Qubit)).tensor ρ
  let U := kickbackMatrix p.matrix
  have hs : (zMatrix ⊗ₖ p.matrix)*σ.matrix=eigenvalue • σ.matrix := by
    change (zMatrix ⊗ₖ p.matrix)*((basisState (0 : Qubit)).matrix ⊗ₖ ρ.matrix) =
      eigenvalue • ((basisState (0 : Qubit)).matrix ⊗ₖ ρ.matrix)
    rw [← Matrix.mul_kronecker_mul,zero_control_Z_left,hρ,Matrix.kronecker_smul]
  have hi : U*(zMatrix ⊗ₖ p.matrix)=controlOp zMatrix*U :=
    kickback_intertwines _ (hermitian_pauli_square p hp)
  change controlOp zMatrix*(U*σ.matrix*Uᴴ)=eigenvalue • (U*σ.matrix*Uᴴ)
  calc
    _ = (controlOp zMatrix*U)*σ.matrix*Uᴴ := by noncomm_ring
    _ = (U*(zMatrix ⊗ₖ p.matrix))*σ.matrix*Uᴴ := by rw [hi]
    _ = U*((zMatrix ⊗ₖ p.matrix)*σ.matrix)*Uᴴ := by noncomm_ring
    _ = _ := by rw [hs]; simp only [Matrix.mul_smul,Matrix.smul_mul]

end SixBirdsBH.Decoding.PartialCut

#print axioms SixBirdsBH.Decoding.PartialCut.phaseKickbackWord_matrix
#print axioms SixBirdsBH.Decoding.PartialCut.phaseKickbackWord_intertwines
#print axioms SixBirdsBH.Decoding.PartialCut.phaseKickbackWord_conjugates
#print axioms SixBirdsBH.Decoding.PartialCut.phaseKickbackWord_preserves
#print axioms SixBirdsBH.Decoding.PartialCut.phaseKickbackProgram_bill
#print axioms SixBirdsBH.Decoding.PartialCut.phaseKickback_fresh_source
