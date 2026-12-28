import SixBirdsBH.Evaporation.GateTransport

/-! Literal single-control words embedded in one shared radiation-plus-k-control
register. Spectators are identities; the maps rename WIRES, not basis states.
This file does not supply a decoder as a semantic hypothesis. -/
noncomputable section
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Decoding.MultiAncilla
open SixBirdsQGGR SixBirdsBH.Evaporation

variable {W D : Type*} [Fintype W] [DecidableEq W] [Fintype D] [DecidableEq D]

abbrev OtherControls (d : D) := {e : D // e ≠ d}

def splitControl (d : D) : D ≃ Unit ⊕ OtherControls d where
  toFun e := if h : e = d then .inl () else .inr ⟨e, h⟩
  invFun := Sum.elim (fun _ => d) Subtype.val
  left_inv e := by by_cases h : e = d <;> simp [h]
  right_inv e := by
    cases e with
    | inl e => cases e; simp
    | inr e => simp [e.property]

def pairChart (d : D) : (W ⊕ D) ≃ ((W ⊕ Unit) ⊕ OtherControls d) :=
  (Equiv.sumCongr (Equiv.refl W) (splitControl d)).trans
    (Equiv.sumAssoc W Unit (OtherControls d)).symm

/-- Every original pair word keeps its literal order and length. -/
def liftPairWord (d : D) (word : List (CliffordGate (W ⊕ Unit))) :
    List (CliffordGate (W ⊕ D)) :=
  (word.map (CliffordGate.map
    (Function.Embedding.inl : (W ⊕ Unit) ↪ ((W ⊕ Unit) ⊕ OtherControls d)))).map
      (CliffordGate.map (pairChart (W:=W) d).symm.toEmbedding)

def pairOperator (d : D) (M : CMatrix (Basis (W ⊕ Unit)) (Basis (W ⊕ Unit))) :
    CMatrix (Basis (W ⊕ D)) (Basis (W ⊕ D)) :=
  relocate (wireBasisEquiv (pairChart (W:=W) d).symm)
    (tensorOnSum M (1 : CMatrix (Basis (OtherControls d)) (Basis (OtherControls d))))

theorem liftPairWord_length (d : D) (word : List (CliffordGate (W ⊕ Unit))) :
    (liftPairWord d word).length = word.length := by
  simp [liftPairWord]

/-- Derived native matrix semantics with every other paid control untouched. -/
theorem liftPairWord_matrix (d : D) (word : List (CliffordGate (W ⊕ Unit))) :
    cliffordCircuitMatrix (liftPairWord d word) = pairOperator d (cliffordCircuitMatrix word) := by
  rw [liftPairWord, cliffordWord_map_equiv, cliffordWord_map_inl]
  rfl

theorem pairOperator_one (d : D) :
    pairOperator (W:=W) d (1 : CMatrix (Basis (W ⊕ Unit)) _) = 1 := by
  simp [pairOperator, tensorOnSum, Matrix.one_kronecker_one, relocate_one]

theorem pairOperator_mul (d : D)
    (M N : CMatrix (Basis (W ⊕ Unit)) (Basis (W ⊕ Unit))) :
    pairOperator d (M * N) = pairOperator d M * pairOperator d N := by
  unfold pairOperator
  rw [← relocate_mul, ← tensorOnSum_mul, Matrix.one_mul]

theorem pairOperator_adjoint (d : D)
    (M : CMatrix (Basis (W ⊕ Unit)) (Basis (W ⊕ Unit))) :
    pairOperator d Mᴴ = (pairOperator d M)ᴴ := by
  simp only [pairOperator, tensorOnSum, ← relocate_adjoint,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]

theorem pairOperator_isometry (d : D)
    (M : CMatrix (Basis (W ⊕ Unit)) (Basis (W ⊕ Unit))) (hM : IsEncoding M) :
    IsEncoding (pairOperator d M) := by
  change (pairOperator d M)ᴴ * pairOperator d M = 1
  rw [← pairOperator_adjoint, ← pairOperator_mul, hM, pairOperator_one]

end SixBirdsBH.Decoding.MultiAncilla

#print axioms SixBirdsBH.Decoding.MultiAncilla.liftPairWord_matrix
#print axioms SixBirdsBH.Decoding.MultiAncilla.liftPairWord_length
#print axioms SixBirdsBH.Decoding.MultiAncilla.pairOperator_mul
#print axioms SixBirdsBH.Decoding.MultiAncilla.pairOperator_isometry
