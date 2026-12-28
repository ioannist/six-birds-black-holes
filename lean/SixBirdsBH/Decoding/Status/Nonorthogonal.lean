import SixBirdsBH.Decoding.Memory.Positive
import SixBirdsBH.Decoding.PauliMeasurements
import SixBirdsBH.Examples.CliffordRecognition

/-! Written, UNCOMPILED P3.STATUS physical obstruction starter.
The actual 16-gate two-wire source and its selected-radiation return are
staged separately in P51_STATUS_SOURCE_CALC. This file does not substitute
arbitrary density labels for a native source/denotation bridge. -/
noncomputable section
open scoped BigOperators Matrix
namespace SixBirdsBH.Decoding.Status.Nonorthogonal
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Decoding

def rows : Bool → Density Qubit
  | false => basisState 0
  | true => hadamardDiary 0

theorem plus_entry (i j : Qubit) : (rows true).matrix i j=(1/2 : ℂ) := by
  change ((basisState 0).encode hUnitary hUnitary_isometry).matrix i j=_
  rw [Examples.basis_encoded_matrix]
  fin_cases i <;> fin_cases j <;>
    simpa [hUnitary,OneGate.matrix,SingleClifford.matrix,mul_comm] using hadamardCoefficient_norm

theorem actual_labels_distinct : rows false≠rows true := by
  intro he
  have hh := congrArg (fun rho : Density Qubit => rho.matrix 0 0) he
  dsimp only at hh
  rw [plus_entry] at hh
  norm_num [rows,basisState,Density.pure,Matrix.vecMulVec] at hh

/-- Mathematical factor on the ORIGINAL exact-density lens, not physical
read access to its description. The source return is a separate duty. -/
theorem descriptive_factor : DescriptiveRecovery rows id := by
  intro a b he
  cases a <;> cases b
  · rfl
  · exact (actual_labels_distinct he).elim
  · exact (actual_labels_distinct he.symm).elim
  · rfl

theorem product_nonzero : (rows false).matrix*(rows true).matrix≠0 := by
  intro hz
  have hh := congrArg (fun m : CMatrix Qubit Qubit => m 0 0) hz
  simp only [Matrix.mul_apply,Matrix.zero_apply] at hh
  simp_rw [plus_entry] at hh
  norm_num [rows,basisState,Density.pure,Matrix.vecMulVec,Fin.sum_univ_succ,Qubit] at hh

/-- ALL complete channels, all finite private Kraus indices, all complete
binary output measurements. No word-depth enumeration occurs in this proof.
Independent fresh ancillas, output traces and free retained-record handlers
are covered once their ACTUAL complete readout-channel bridge is returned. -/
theorem no_exact_complete_readout {O K : Type*} [Fintype O] [DecidableEq O] [Fintype K]
    (D : KrausFamily Qubit O K) (M : FinitePOVM O Bool) :
    ¬(outcomeProbability M true (D.apply (rows false))=0 ∧
      outcomeProbability M true (D.apply (rows true))=1) := by
  rintro ⟨hz,ho⟩
  exact product_nonzero (Memory.actual_continuation_separation D M (rows false) (rows true) hz ho)

#print axioms actual_labels_distinct
#print axioms descriptive_factor
#print axioms product_nonzero
#print axioms no_exact_complete_readout
end SixBirdsBH.Decoding.Status.Nonorthogonal
