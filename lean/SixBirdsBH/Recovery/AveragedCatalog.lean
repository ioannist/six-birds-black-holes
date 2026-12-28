import SixBirdsBH.Evaporation.ClassicalCommonPreparation
import SixBirdsBH.Recovery.FlatCatalog
import SixBirdsBH.Recovery.MixedClasses

noncomputable section
open scoped BigOperators Matrix
namespace SixBirdsBH.Recovery
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Prediction
variable {W R B : Type*} [Fintype W] [DecidableEq W] [Fintype R] [DecidableEq R]
  [Fintype B] [DecidableEq B]

theorem evolvedAtCut_encode_prepend (cut : W ≃ R ⊕ B)
    (prep word : List (CliffordGate W)) (ρ : Density (Basis W)) :
    evolvedAtCut cut word (ρ.encode (cliffordCircuitMatrix prep) (cliffordCircuit_isClifford _).1)=
      evolvedAtCut cut (prep++word) ρ := by
  apply density_ext
  simp only [evolvedAtCut,Density.encode,cliffordCircuit_append,Matrix.conjTranspose_mul,Matrix.mul_assoc]

variable {P E T : Type*} [Fintype P] [DecidableEq P]
  [Fintype E] [DecidableEq E] [Fintype T] [DecidableEq T]

/-- Access depends on the actual physical marginal, independently of which
inaccessible purification/environment presents that marginal. -/
theorem selectedDensity_marginal_eq (A : Finset P) (ρ : Density (Basis P × Basis E))
    (σ : Density (Basis P × Basis T)) (h : ρ.marginalRight=σ.marginalRight) :
    selectedDensity A ρ=selectedDensity A σ := by
  apply density_ext
  ext a b
  simp only [selectedDensity,Density.marginalRight,Density.reindex,partialTraceRight,
    Matrix.submatrix_apply,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro u _
  exact congrArg (fun τ : Density (Basis P) => τ.matrix
    (fun p => if hp : p∈A then a ⟨p,hp⟩ else u ⟨p,hp⟩)
    (fun p => if hp : p∈A then b ⟨p,hp⟩ else u ⟨p,hp⟩)) h

variable {D F Z : Type*} [Fintype D] [DecidableEq D]
  [Fintype F] [DecidableEq F] [Fintype Z] [DecidableEq Z]
  {n : ℕ} {order : ClassicalWires D F Z ≃ Fin n}

theorem classical_purified_access_return (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (d : D → Bool) :
    selectedDensity (accessSet (order:=order) c J)
      (S.state (classicalFormationPurified (F:=F) (Z:=Z) d) c.val)=
        averagedClassicalAccessDensity S c J d := by
  apply selectedDensity_marginal_eq
  rw [S.state_tensor,density_tensor_marginal]
  exact classicalFormationPurified_evolved_marginal d (S.cumulative c.val) (S.cumulative_isClifford c.val).1

/-- A single word, independent of diary input, returns the original uniform
formation average. E_F is an inaccessible coordinate of the actual cut. -/
theorem classical_averaged_common_word (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (d : D → Bool) :
    (evolvedAtCut (selectedCut (E:=F) (accessSet (order:=order) c J))
      ((classicalFormationWord (D:=D) (F:=F) (Z:=Z))++S.extendedWord F c.val)
      (basisState (flagWord (classicalPurifiedFlags (F:=F) (Z:=Z) d)))).marginalRight=
        averagedClassicalAccessDensity S c J d := by
  rw [← evolvedAtCut_encode_prepend,classical_purified_common_word,schedule_selected_cut]
  exact classical_purified_access_return S c J d

/-- Averaged classes are equal or orthogonal because they are marginals of
one genuine common Clifford preparation, not arbitrary mixtures of the
conditioned equal-or-orthogonal catalog. -/
theorem classical_averaged_equal_or_orthogonal (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (d e : D → Bool) :
    averagedClassicalAccessDensity S c J d=averagedClassicalAccessDensity S c J e ∨
      (averagedClassicalAccessDensity S c J d).matrix*
        (averagedClassicalAccessDensity S c J e).matrix=0 := by
  have h := evolved_basis_equal_or_orthogonal
    (selectedCut (E:=F) (accessSet (order:=order) c J))
    ((classicalFormationWord (D:=D) (F:=F) (Z:=Z))++S.extendedWord F c.val)
    (classicalPurifiedFlags (F:=F) (Z:=Z) d) (classicalPurifiedFlags (F:=F) (Z:=Z) e)
  rwa [classical_averaged_common_word,classical_averaged_common_word] at h

end SixBirdsBH.Recovery
