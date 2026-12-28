import SixBirdsBH.Evaporation.GateTransport
import SixBirdsBH.Evaporation.ScheduleCompiler

noncomputable section
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Evaporation.GeometricFrontier
open SixBirdsQGGR SixBirdsBH.Evaporation

variable {W : Type*} [Fintype W] [DecidableEq W]

abbrev PairOutside (a b : W) := {w : W // w ≠ a ∧ w ≠ b}

def pairWires (a b : W) (hab : a ≠ b) : Bool ⊕ PairOutside a b ≃ W where
  toFun := Sum.elim (fun q => if q then b else a) Subtype.val
  invFun w := if ha : w = a then .inl false else if hb : w = b then .inl true else .inr ⟨w,ha,hb⟩
  left_inv w := by
    rcases w with q | ⟨w,ha,hb⟩
    · cases q <;> simp [hab,Ne.symm hab]
    · simp [ha,hb]
  right_inv w := by
    by_cases ha : w=a
    · simp [ha]
    · by_cases hb : w=b <;> simp [ha,hb,Ne.symm hab]

def pairEmbedding (a b : W) (hab : a ≠ b) : Bool ↪ W :=
  (Function.Embedding.inl : Bool ↪ Bool ⊕ PairOutside a b).trans (pairWires a b hab).toEmbedding

def pairWord (a b : W) (hab : a ≠ b) (word : List (CliffordGate Bool)) : List (CliffordGate W) :=
  word.map (CliffordGate.map (pairEmbedding a b hab))

private theorem pair_gate_factor (a b : W) (hab : a ≠ b) (g : CliffordGate Bool) :
    g.map (pairEmbedding a b hab) =
      (g.map (Function.Embedding.inl : Bool ↪ Bool ⊕ PairOutside a b)).map
        (pairWires a b hab).toEmbedding := by
  cases g <;> rfl

theorem pair_word_factor (a b : W) (hab : a ≠ b) (word : List (CliffordGate Bool)) :
    pairWord a b hab word =
      (word.map (CliffordGate.map (Function.Embedding.inl : Bool ↪ Bool ⊕ PairOutside a b))).map
        (CliffordGate.map (pairWires a b hab).toEmbedding) := by
  unfold pairWord
  rw [List.map_map]
  apply List.map_congr_left
  intro g _
  exact pair_gate_factor a b hab g

def pairBasisChart (a b : W) (hab : a ≠ b) : Basis W ≃ (Basis Bool × Basis (PairOutside a b)) :=
  (wireBasisEquiv (pairWires a b hab)).symm.trans (sumBasisEquiv _ _)

theorem pair_word_operator (a b : W) (hab : a ≠ b) (word : List (CliffordGate Bool)) :
    relocate (pairBasisChart a b hab) (cliffordCircuitMatrix (pairWord a b hab word)) =
      cliffordCircuitMatrix word ⊗ₖ (1 : CMatrix (Basis (PairOutside a b)) _) := by
  rw [pair_word_factor,cliffordWord_map_equiv,cliffordWord_map_inl]
  unfold pairBasisChart
  rw [← relocate_trans,relocate_symm]
  exact relocate_inverse _ _

def pairBits (a b : W) (x : Basis W) : Basis Bool := fun q => if q then x b else x a

theorem pairBasisChart_apply (a b : W) (hab : a ≠ b) (x : Basis W) :
    pairBasisChart a b hab x = (pairBits a b x,fun q => x q.val) := by
  apply Prod.ext
  · funext q
    cases q <;> rfl
  · rfl

theorem mapped_pair_word_entry (a b : W) (hab : a ≠ b)
    (word : List (CliffordGate Bool)) (x y : Basis W) :
    cliffordCircuitMatrix (pairWord a b hab word) x y =
      cliffordCircuitMatrix word (pairBits a b x) (pairBits a b y) *
        (if (fun q : PairOutside a b => x q.val) = (fun q => y q.val) then 1 else 0) := by
  have h := congrArg (fun M => M (pairBasisChart a b hab x) (pairBasisChart a b hab y))
    (pair_word_operator a b hab word)
  simp only [relocate,Matrix.submatrix_apply,Equiv.symm_apply_apply] at h
  simpa only [pairBasisChart_apply,Matrix.kronecker_apply,Matrix.one_apply] using h

#print axioms pair_word_factor
#print axioms pair_word_operator
#print axioms pairBasisChart_apply
#print axioms mapped_pair_word_entry
end SixBirdsBH.Evaporation.GeometricFrontier
