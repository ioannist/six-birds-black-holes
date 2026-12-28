import SixBirdsBH.Decoding.MultiAncilla.Operators

/-! One actual native word extracts every member of a canonical signed frame.
The following matrix hypotheses will be supplied by the checked ORIGINAL
source frame, rather than assumed as a native decoding-success field. -/
noncomputable section
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Decoding.MultiAncilla
open SixBirdsQGGR SixBirdsBH.Evaporation
open SixBirdsBH.Decoding.ControlledPauli

variable {W D : Type*} [Fintype W] [DecidableEq W] [Fintype D] [DecidableEq D]

theorem decoderWord_matrix (P Q : D → Pauli W) :
    cliffordCircuitMatrix (decoderWord P Q) =
      chronological (pairUnitary P Q) Finset.univ.toList := by
  unfold decoderWord
  rw [allPairWord_matrix]
  apply congrArg (fun U => chronological U (Finset.univ : Finset D).toList)
  funext d
  exact (liftPairWord_matrix d (encodedSwapWord (P d) (Q d))).symm

theorem decoderWord_X_intertwines (P Q : D → Pauli W)
    (hP : ∀ d, (P d).matrixᴴ = (P d).matrix)
    (hanti : ∀ d, (P d).matrix * (Q d).matrix = -((Q d).matrix * (P d).matrix))
    (hPP : ∀ d e, (P d).matrix * (P e).matrix = (P e).matrix * (P d).matrix)
    (hPQ : ∀ d e, d ≠ e → (P d).matrix * (Q e).matrix = (Q e).matrix * (P d).matrix)
    (d : D) :
    cliffordCircuitMatrix (decoderWord P Q) * globalRadiation (D:=D) (P d).matrix =
      globalAxis false d * cliffordCircuitMatrix (decoderWord P Q) := by
  rw [decoderWord_matrix]
  apply chronological_extract (pairUnitary P Q)
    (fun d => globalRadiation (D:=D) (P d).matrix) (globalAxis false)
  · intro e
    exact pairUnitary_P P Q e (hP e) (hanti e)
  · intro e f hef
    apply pairUnitary_commute_radiation
    · exact hPP e f
    · exact (hPQ f e (Ne.symm hef)).symm
  · intro e f hef
    exact pairUnitary_commute_other_axis P Q false e f hef
  · exact Finset.nodup_toList _
  · simp

theorem decoderWord_Z_intertwines (P Q : D → Pauli W)
    (hQ : ∀ d, (Q d).matrixᴴ = (Q d).matrix)
    (hanti : ∀ d, (P d).matrix * (Q d).matrix = -((Q d).matrix * (P d).matrix))
    (hQQ : ∀ d e, (Q d).matrix * (Q e).matrix = (Q e).matrix * (Q d).matrix)
    (hPQ : ∀ d e, d ≠ e → (P d).matrix * (Q e).matrix = (Q e).matrix * (P d).matrix)
    (d : D) :
    cliffordCircuitMatrix (decoderWord P Q) * globalRadiation (D:=D) (Q d).matrix =
      globalAxis true d * cliffordCircuitMatrix (decoderWord P Q) := by
  rw [decoderWord_matrix]
  apply chronological_extract (pairUnitary P Q)
    (fun d => globalRadiation (D:=D) (Q d).matrix) (globalAxis true)
  · intro e
    exact pairUnitary_Q P Q e (hQ e) (hanti e)
  · intro e f hef
    apply pairUnitary_commute_radiation
    · exact hPQ e f hef
    · exact hQQ e f
  · intro e f hef
    exact pairUnitary_commute_other_axis P Q true e f hef
  · exact Finset.nodup_toList _
  · simp

/-- Exact actual native-word conjugations on ALL logical outputs, retaining
their signs. The word, paid controls, and outputs are one common construction. -/
theorem decoderWord_conjugates_frame (P Q : D → Pauli W)
    (hP : ∀ d, (P d).matrixᴴ = (P d).matrix)
    (hQ : ∀ d, (Q d).matrixᴴ = (Q d).matrix)
    (hanti : ∀ d, (P d).matrix * (Q d).matrix = -((Q d).matrix * (P d).matrix))
    (hPP : ∀ d e, (P d).matrix * (P e).matrix = (P e).matrix * (P d).matrix)
    (hQQ : ∀ d e, (Q d).matrix * (Q e).matrix = (Q e).matrix * (Q d).matrix)
    (hPQ : ∀ d e, d ≠ e → (P d).matrix * (Q e).matrix = (Q e).matrix * (P d).matrix) :
    ∀ d, let U := cliffordCircuitMatrix (decoderWord P Q)
      U * globalRadiation (D:=D) (P d).matrix * Uᴴ = globalAxis false d ∧
      U * globalRadiation (D:=D) (Q d).matrix * Uᴴ = globalAxis true d := by
  intro d
  dsimp only
  have hU : cliffordCircuitMatrix (decoderWord P Q) *
      (cliffordCircuitMatrix (decoderWord P Q))ᴴ = 1 :=
    mul_eq_one_comm.mp (cliffordCircuit_isClifford _).1
  constructor
  · rw [decoderWord_X_intertwines P Q hP hanti hPP hPQ,
      Matrix.mul_assoc, hU, Matrix.mul_one]
  · rw [decoderWord_Z_intertwines P Q hQ hanti hQQ hPQ,
      Matrix.mul_assoc, hU, Matrix.mul_one]

end SixBirdsBH.Decoding.MultiAncilla

#print axioms SixBirdsBH.Decoding.MultiAncilla.decoderWord_X_intertwines
#print axioms SixBirdsBH.Decoding.MultiAncilla.decoderWord_Z_intertwines
#print axioms SixBirdsBH.Decoding.MultiAncilla.decoderWord_conjugates_frame
