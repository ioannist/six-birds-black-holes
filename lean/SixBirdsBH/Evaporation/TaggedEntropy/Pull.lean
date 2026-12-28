import SixBirdsBH.Evaporation.GeometricFrontier.Comparison5
import SixBirdsBH.Evaporation.OriginalCircuitReturn.Entropy

noncomputable section
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Evaporation.TaggedEntropy
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Prediction
open SixBirdsBH.Evaporation.GeometricFrontier
set_option maxHeartbeats 2400000
variable {P E : Type*} {n : ℕ} [Fintype P] [DecidableEq P]
  [Fintype E] [DecidableEq E]

def radiationNumeric (e : P ≃ Fin n) (t : ℕ) :
    Radiation e t ≃ Radiation (Equiv.refl (Fin n)) t where
  toFun q := ⟨e q.val,q.property⟩
  invFun q := ⟨e.symm q.val,by simpa using q.property⟩
  left_inv q := by apply Subtype.ext;exact e.symm_apply_apply q.val
  right_inv q := by apply Subtype.ext;exact e.apply_symm_apply q.val

def fullNumeric (e : P ≃ Fin n) :=
  Equiv.prodCongr (wireBasisEquiv e) (Equiv.refl (Basis E))

def cutNumeric (e : P ≃ Fin n) (t : ℕ) :=
  Equiv.prodCongr (wireBasisEquiv (radiationNumeric e t))
    (Equiv.prodCongr (wireBasisEquiv (holeNumeric e t)) (Equiv.refl (Basis E)))

/-- Both actual cut charts keep every external block, not only diagonals. -/
theorem cut_numeric_diagram (e : P ≃ Fin n) (t : ℕ) :
    (fullNumeric (E:=E) e).trans (LegalSchedule.chart (Equiv.refl (Fin n)) t) =
      (LegalSchedule.chart e t).trans (cutNumeric (E:=E) e t) := by
  apply Equiv.ext
  intro x
  apply Prod.ext
  · funext q
    rfl
  · apply Prod.ext
    · funext q
      rfl
    · rfl

/-- Arbitrary correlated source and every Nat cut, before any partial trace. -/
theorem pull_cut (e : P ≃ Fin n) (S : LegalSchedule (Equiv.refl (Fin n)))
    (ρ : Density (Basis P × Basis E)) (t : ℕ) :
    ((pullNumericSchedule e S).atCut ρ t).reindex (cutNumeric e t) =
      S.atCut (ρ.reindex (fullNumeric e)) t := by
  unfold LegalSchedule.atCut
  rw [density_reindex_trans,←cut_numeric_diagram,←density_reindex_trans]
  unfold fullNumeric
  rw [pull_state]

theorem pull_radiation (e : P ≃ Fin n) (S : LegalSchedule (Equiv.refl (Fin n)))
    (ρ : Density (Basis P × Basis E)) (t : ℕ) :
    (((pullNumericSchedule e S).atCut ρ t).marginalRight).reindex
      (wireBasisEquiv (radiationNumeric e t)) =
      (S.atCut (ρ.reindex (fullNumeric e)) t).marginalRight := by
  have h := congrArg (fun d => d.marginalRight) (pull_cut e S ρ t)
  simpa only [cutNumeric,density_marginal_reindex_prod] using h

theorem pull_entropy (e : P ≃ Fin n) (S : LegalSchedule (Equiv.refl (Fin n)))
    (ρ : Density (Basis P × Basis E)) (t : ℕ) :
    (pullNumericSchedule e S).entropy ρ t = S.entropy (ρ.reindex (fullNumeric e)) t := by
  unfold LegalSchedule.entropy
  rw [←pull_radiation e S ρ (min t n),renyiTwoBits_reindex]

def numericComparison (family : ComparisonFamily)
    (w0 wL wR wT : List (CliffordGate Bool)) := match family with
  | .geometric => networkSchedule5 w0 wL wR wT
  | .gate => gateSchedule5 w0 wL wR wT
  | .brick => brickSchedule5 w0 wL wR wT

theorem comparison_is_pull (family : ComparisonFamily)
    (w0 wL wR wT : List (CliffordGate Bool)) :
    comparisonSchedule5 family w0 wL wR wT =
      pullNumericSchedule originalOrder5 (numericComparison family w0 wL wR wT) := by
  cases family <;> rfl

/-- Actual named comparison host and numeric legal schedule have equal entropy;
the input is transported by the whole original role chart. No entropy premise. -/
theorem comparison_numeric_entropy (family : ComparisonFamily)
    (w0 wL wR wT : List (CliffordGate Bool))
    (ρ : Density (Basis OriginalP5 × Basis E)) (t : ℕ) :
    (comparisonSchedule5 family w0 wL wR wT).entropy ρ t =
      (numericComparison family w0 wL wR wT).entropy
        (ρ.reindex (originalNumericChart5 E)) t := by
  rw [comparison_is_pull]
  exact pull_entropy _ _ _ _

#print axioms cut_numeric_diagram
#print axioms pull_cut
#print axioms pull_radiation
#print axioms pull_entropy
#print axioms comparison_is_pull
#print axioms comparison_numeric_entropy
end SixBirdsBH.Evaporation.TaggedEntropy
