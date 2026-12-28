import SixBirdsBH.Recovery.EqualOrOrthogonal
import SixBirdsBH.Recovery.AccessCarrier

noncomputable section
open scoped Matrix
namespace SixBirdsBH.Recovery
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Prediction
variable {W R B : Type*} [Fintype W] [DecidableEq W] [Fintype R] [DecidableEq R]
  [Fintype B] [DecidableEq B]

theorem evolved_basis_pauli_translate (cut : W ≃ (R ⊕ B)) (word : List (CliffordGate W))
    (flags : W → Bool) :
    ∃ p : Pauli R,(evolvedAtCut cut word (basisState (flagWord flags))).marginalRight=
      ((evolvedAtCut cut word (basisState (zeroWord W))).marginalRight).encode p.matrix p.isometry := by
  let ρ := (basisState (zeroWord W)).reindex (cutBasisEquiv cut)
  let U := cliffordCutMatrix cut word
  have hU := cliffordCut_isClifford cut word
  obtain ⟨q,hq⟩ := hU.2 ((flipPauli flags).atCut cut)
  have hz : ρ.encode U hU.1=evolvedAtCut cut word (basisState (zeroWord W)) := by
    unfold evolvedAtCut
    rw [density_reindex_encode]
    rfl
  refine ⟨q.radiation,?_⟩
  rw [← flipPauli_prepares_basis flags,evolvedAtCut_frame]
  apply density_ext
  rw [evolvedCatalog_marginal _ _ _ _ q hq,hz]
  rfl

/-- The original finite computational-basis catalog has equal or orthogonal
cut states on every actual typed Clifford word and every named cut. -/
theorem evolved_basis_equal_or_orthogonal (cut : W ≃ (R ⊕ B)) (word : List (CliffordGate W))
    (flags flags' : W → Bool) :
    (evolvedAtCut cut word (basisState (flagWord flags))).marginalRight=
        (evolvedAtCut cut word (basisState (flagWord flags'))).marginalRight ∨
      (evolvedAtCut cut word (basisState (flagWord flags))).marginalRight.matrix*
        (evolvedAtCut cut word (basisState (flagWord flags'))).marginalRight.matrix=0 := by
  obtain ⟨p,hp⟩ := evolved_basis_pauli_translate cut word flags
  obtain ⟨q,hq⟩ := evolved_basis_pauli_translate cut word flags'
  rw [hp,hq,← stabilizerRadiation_at_cut cut word]
  exact stabilizer_translates_equal_or_orthogonal _ p q

variable {D F Z : Type*} {n : ℕ} [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]
  [Fintype Z] [DecidableEq Z] {order : ClassicalWires D F Z ≃ Fin n}

def classicalWireFlags (d : D → Bool) (f : F → Bool) : (ClassicalWires D F Z ⊕ Fin 0) → Bool :=
  Sum.elim (classicalFlags d f) (fun _ => false)

theorem classical_initial_wire_basis (d : D → Bool) (f : F → Bool) :
    (classicalScheduleInitial (Z:=Z) d f).reindex (sumBasisEquiv (ClassicalWires D F Z) (Fin 0)).symm=
      basisState (flagWord (classicalWireFlags d f)) := by
  unfold classicalScheduleInitial classicalConditioned
  rw [basisState_tensor,basisState_reindex]
  apply congrArg basisState
  funext w
  rcases w with w | e
  · rfl
  · exact Fin.elim0 e

theorem classical_access_equal_or_orthogonal (S : LegalSchedule order) (c : EvaporationClock n)
    (I : Finset (ClassicalWires D F Z)) (d d' : D → Bool) (f f' : F → Bool) :
    classicalAccessDensity S c I d f=classicalAccessDensity S c I d' f' ∨
      (classicalAccessDensity S c I d f).matrix*(classicalAccessDensity S c I d' f').matrix=0 := by
  have h := evolved_basis_equal_or_orthogonal
    (selectedCut (E:=Fin 0) (accessSet (order:=order) c I)) (S.extendedWord (Fin 0) c.val)
    (classicalWireFlags (Z:=Z) d f) (classicalWireFlags (Z:=Z) d' f')
  rw [← classical_initial_wire_basis,← classical_initial_wire_basis,
    schedule_selected_cut,schedule_selected_cut] at h
  exact h

end SixBirdsBH.Recovery
