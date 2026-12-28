import SixBirdsBH.Decoding.MultiAncilla.Operators
import SixBirdsBH.Decoding.PartialCut.PhaseKickback

/-! Literal all-control classical extraction word. The input observable is
logical-Z TIMES the fresh control Z. It is not the false assertion that
H-CP-H sends the preserved logical-Z alone to the output control. -/
noncomputable section
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Decoding.ClassicalNativeWord
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Decoding
open SixBirdsBH.Decoding.PartialCut SixBirdsBH.Decoding.ControlledPauli
open SixBirdsBH.Decoding.MultiAncilla

variable {W D : Type*} [Fintype W] [DecidableEq W] [Fintype D] [DecidableEq D]

def allClassicalWord (Q : D → Pauli W) (ds : List D) : List (CliffordGate (W ⊕ D)) :=
  ds.flatMap (fun d => liftPairWord d (phaseKickbackWord (Q d)))

def classicalWord (Q : D → Pauli W) : List (CliffordGate (W ⊕ D)) :=
  allClassicalWord Q Finset.univ.toList

theorem allClassicalWord_bound (Q : D → Pauli W) (ds : List D) :
    (allClassicalWord Q ds).length ≤ ds.length * (4 * Fintype.card W + 3) := by
  induction ds with
  | nil => simp [allClassicalWord]
  | cons d ds ih =>
      have hd := phaseKickbackWord_bound (Q d)
      simp only [allClassicalWord, List.flatMap_cons, List.length_append,
        liftPairWord_length, List.length_cons, Nat.add_mul, Nat.one_mul] at ih ⊢
      omega

theorem classicalWord_bound (Q : D → Pauli W) :
    (classicalWord Q).length ≤ Fintype.card D * (4 * Fintype.card W + 3) := by
  simpa [classicalWord] using allClassicalWord_bound Q Finset.univ.toList

theorem localKickback_intertwines (p : Pauli W) (hp : p.matrixᴴ = p.matrix) :
    cliffordCircuitMatrix (phaseKickbackWord p) * (localRadiation p.matrix * localAxis true) =
      localAxis true * cliffordCircuitMatrix (phaseKickbackWord p) := by
  apply relocate_injective (controlChart (W:=W))
  simp only [relocate_mul, phaseKickbackWord_matrix, localRadiation_chart,
    localAxis_chart, axisMatrix, ↓reduceIte, radiationOp, controlOp]
  rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  exact kickback_intertwines _ (hermitian_pauli_square p hp)

theorem localKickback_commute (p : Pauli W) (R : CMatrix (Basis W) (Basis W))
    (h : p.matrix * R = R * p.matrix) :
    cliffordCircuitMatrix (phaseKickbackWord p) * localRadiation R =
      localRadiation R * cliffordCircuitMatrix (phaseKickbackWord p) := by
  apply relocate_injective (controlChart (W:=W))
  simp only [relocate_mul, phaseKickbackWord_matrix, localRadiation_chart]
  exact kickback_commutes _ _ h

def classicalPairUnitary (Q : D → Pauli W) (d : D) :=
  cliffordCircuitMatrix (liftPairWord d (phaseKickbackWord (Q d)))

theorem classicalPair_intertwines (Q : D → Pauli W) (d : D)
    (hQ : (Q d).matrixᴴ = (Q d).matrix) :
    classicalPairUnitary Q d * (globalRadiation (D:=D) (Q d).matrix * globalAxis true d) =
      globalAxis true d * classicalPairUnitary Q d := by
  have h := congrArg (pairOperator (W:=W) d) (localKickback_intertwines (Q d) hQ)
  simp only [pairOperator_mul, pairOperator_radiation, pairOperator_axis] at h
  simpa only [classicalPairUnitary, liftPairWord_matrix] using h

theorem classicalPair_commute_radiation (Q : D → Pauli W) (d : D)
    (R : CMatrix (Basis W) (Basis W)) (h : (Q d).matrix * R = R * (Q d).matrix) :
    classicalPairUnitary Q d * globalRadiation (D:=D) R =
      globalRadiation (D:=D) R * classicalPairUnitary Q d := by
  have hh := congrArg (pairOperator (W:=W) d) (localKickback_commute (Q d) R h)
  simp only [pairOperator_mul, pairOperator_radiation] at hh
  simpa only [classicalPairUnitary, liftPairWord_matrix] using hh

theorem classicalPair_commute_other_axis (Q : D → Pauli W)
    (b : Bool) (d e : D) (hde : d ≠ e) :
    classicalPairUnitary Q d * globalAxis b e = globalAxis b e * classicalPairUnitary Q d := by
  rw [globalAxis_complement b d e (Ne.symm hde), classicalPairUnitary, liftPairWord_matrix]
  exact pairOperator_complement_commute _ _ _

theorem allClassicalWord_matrix (Q : D → Pauli W) (ds : List D) :
    cliffordCircuitMatrix (allClassicalWord Q ds) = chronological (classicalPairUnitary Q) ds := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
      simp only [allClassicalWord, List.flatMap_cons, cliffordCircuit_append,
        classicalPairUnitary, chronological] at ih ⊢
      rw [ih]

/-- Actual ONE shared native word extracts all mutually commuting logical-Z
eigenvalues onto distinct paid fresh controls. The input control factors must
be discharged by their genuine zero preparation in the source application. -/
theorem classicalWord_intertwines (Q : D → Pauli W)
    (hQ : ∀ d, (Q d).matrixᴴ = (Q d).matrix)
    (hcomm : ∀ d e, (Q d).matrix * (Q e).matrix = (Q e).matrix * (Q d).matrix)
    (d : D) :
    cliffordCircuitMatrix (classicalWord Q) *
        (globalRadiation (D:=D) (Q d).matrix * globalAxis true d) =
      globalAxis true d * cliffordCircuitMatrix (classicalWord Q) := by
  rw [classicalWord, allClassicalWord_matrix]
  apply chronological_extract (classicalPairUnitary Q)
    (fun e => globalRadiation (D:=D) (Q e).matrix * globalAxis true e) (globalAxis true)
  · intro e
    exact classicalPair_intertwines Q e (hQ e)
  · intro e f hef
    have hr := classicalPair_commute_radiation Q e (Q f).matrix (hcomm e f)
    have hz := classicalPair_commute_other_axis Q true e f hef
    rw [← Matrix.mul_assoc, hr, Matrix.mul_assoc, hz, ← Matrix.mul_assoc]
  · intro e f hef
    exact classicalPair_commute_other_axis Q true e f hef
  · exact Finset.nodup_toList _
  · simp

theorem classicalWord_conjugates (Q : D → Pauli W)
    (hQ : ∀ d, (Q d).matrixᴴ = (Q d).matrix)
    (hcomm : ∀ d e, (Q d).matrix * (Q e).matrix = (Q e).matrix * (Q d).matrix)
    (d : D) :
    let U := cliffordCircuitMatrix (classicalWord Q)
    U * (globalRadiation (D:=D) (Q d).matrix * globalAxis true d) * Uᴴ = globalAxis true d := by
  dsimp only
  have hU := mul_eq_one_comm.mp (cliffordCircuit_isClifford (classicalWord Q)).1
  rw [classicalWord_intertwines Q hQ hcomm, Matrix.mul_assoc, hU, Matrix.mul_one]

end SixBirdsBH.Decoding.ClassicalNativeWord

#print axioms SixBirdsBH.Decoding.ClassicalNativeWord.classicalWord_bound
#print axioms SixBirdsBH.Decoding.ClassicalNativeWord.classicalPair_intertwines
#print axioms SixBirdsBH.Decoding.ClassicalNativeWord.classicalPair_commute_radiation
#print axioms SixBirdsBH.Decoding.ClassicalNativeWord.classicalPair_commute_other_axis
#print axioms SixBirdsBH.Decoding.ClassicalNativeWord.classicalWord_intertwines
#print axioms SixBirdsBH.Decoding.ClassicalNativeWord.classicalWord_conjugates
