import SixBirdsBH.Recovery.InputKernel.Axes

/-! UNCHECKED until focused receipt. Actual canonical access families are
constructed from NoBad, not supplied as a source-recovery premise. -/
noncomputable section
open scoped BigOperators Matrix CharTwo
namespace SixBirdsBH.Recovery.InputKernel
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
open SixBirdsBH.Decoding.PartialCut
variable {D F Z : Type*} [Fintype D] [DecidableEq D]
  [Fintype F] [DecidableEq F] [Fintype Z] [DecidableEq Z]
variable (word : List (CliffordGate (ClassicalWires D F Z)))
  (A : Finset (ClassicalWires D F Z))

def quantumAxis (hQ:NoBadQ word A) (b : Bool) (d : D) : Pauli (Selected A) :=
  axisAccess word A b d (noBadQ_axis_cleanable word A hQ b d)

def classicalAxis (hC:NoBadC word A) (d : D) : Pauli (Selected A) :=
  axisAccess word A true d (noBadC_axis_cleanable word A hC d)

theorem quantumAxis_hermitian (hQ:NoBadQ word A) (b : Bool) (d : D) :
    (quantumAxis word A hQ b d).matrixᴴ=(quantumAxis word A hQ b d).matrix :=
  axisAccess_hermitian word A b d _

theorem quantumAxis_pairing (hQ:NoBadQ word A) (b b' : Bool) (d e : D) :
    labelPairing (quantumAxis word A hQ b d).binary (quantumAxis word A hQ b' e).binary=
      labelPairing (diaryAxis (F:=F) (Z:=Z) b d) (diaryAxis b' e) :=
  axisAccess_pairing word A b b' d e _ _

theorem quantumAxis_same_commute (hQ:NoBadQ word A) (b : Bool) (d e : D) :
    (quantumAxis word A hQ b d).matrix*(quantumAxis word A hQ b e).matrix=
      (quantumAxis word A hQ b e).matrix*(quantumAxis word A hQ b d).matrix := by
  apply pauli_pairing_zero_commute
  rw [quantumAxis_pairing]
  cases b <;> simp [diaryAxis,xLabel,zLabel,dotProduct,labelPairing_apply]

theorem quantumAxis_pair_anticommute (hQ:NoBadQ word A) (d : D) :
    (quantumAxis word A hQ false d).matrix*(quantumAxis word A hQ true d).matrix=
      -((quantumAxis word A hQ true d).matrix*(quantumAxis word A hQ false d).matrix) := by
  apply pauli_pairing_one_anticommute
  rw [quantumAxis_pairing]
  simp [diaryAxis,pairing_z_right,xLabel,Pi.single_apply]

theorem quantumAxis_other_commute (hQ:NoBadQ word A) (d e : D) (hde:d≠e) :
    (quantumAxis word A hQ false d).matrix*(quantumAxis word A hQ true e).matrix=
      (quantumAxis word A hQ true e).matrix*(quantumAxis word A hQ false d).matrix := by
  apply pauli_pairing_zero_commute
  rw [quantumAxis_pairing]
  simp [diaryAxis,pairing_z_right,xLabel,Pi.single_apply,hde,Ne.symm hde]

theorem classicalAxis_hermitian (hC:NoBadC word A) (d : D) :
    (classicalAxis word A hC d).matrixᴴ=(classicalAxis word A hC d).matrix :=
  axisAccess_hermitian word A true d _

theorem classicalAxis_commute (hC:NoBadC word A) (d e : D) :
    (classicalAxis word A hC d).matrix*(classicalAxis word A hC e).matrix=
      (classicalAxis word A hC e).matrix*(classicalAxis word A hC d).matrix := by
  apply pauli_pairing_zero_commute
  rw [classicalAxis,classicalAxis,axisAccess_pairing]
  simp [diaryAxis,zLabel,labelPairing_apply,dotProduct]

#print axioms quantumAxis_hermitian
#print axioms quantumAxis_pairing
#print axioms quantumAxis_same_commute
#print axioms quantumAxis_pair_anticommute
#print axioms quantumAxis_other_commute
#print axioms classicalAxis_hermitian
#print axioms classicalAxis_commute
end SixBirdsBH.Recovery.InputKernel
