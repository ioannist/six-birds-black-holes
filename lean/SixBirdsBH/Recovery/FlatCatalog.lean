import SixBirdsBH.Recovery.CatalogSeparation

noncomputable section
open scoped BigOperators Matrix
namespace SixBirdsBH.Recovery
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Prediction
variable {R B : Type*} [Fintype R] [DecidableEq R] [Fintype B] [DecidableEq B]

local instance instFlatSupportFintype (word : List (CliffordGate (R ⊕ B))) : Fintype (coefficientSupport word) := Fintype.ofFinite _

theorem stabilizer_translates_flat (word : List (CliffordGate (R ⊕ B))) :
    ∃ α : ℝ,0<α ∧ ∀ p : Pauli R,
      ((stabilizerRadiation word).encode p.matrix p.isometry).matrix*
        ((stabilizerRadiation word).encode p.matrix p.isometry).matrix=
          α • ((stabilizerRadiation word).encode p.matrix p.isometry).matrix := by
  let α : ℝ := Fintype.card (coefficientSupport word)/Fintype.card (Basis R)
  have hα : 0<α := by
    exact div_pos (by exact_mod_cast Fintype.card_pos) (by exact_mod_cast Fintype.card_pos)
  refine ⟨α,hα,?_⟩
  intro p
  have hb : (stabilizerRadiation word).matrix*(stabilizerRadiation word).matrix=
      α • (stabilizerRadiation word).matrix := by
    have h := stabilizerRadiation_square word
    have he (a b : Basis R) := congrArg (fun M : CMatrix (Basis R) _ => M a b) h
    ext a b
    simpa only [Matrix.smul_apply,Complex.real_smul,α,Complex.ofReal_div,
      Complex.ofReal_natCast,smul_eq_mul] using he a b
  have hu : p.matrixᴴ*p.matrix=1 := p.isometry
  change (p.matrix*(stabilizerRadiation word).matrix*p.matrixᴴ)*
    (p.matrix*(stabilizerRadiation word).matrix*p.matrixᴴ)= _
  calc
    _ = p.matrix*((stabilizerRadiation word).matrix*(stabilizerRadiation word).matrix)*p.matrixᴴ := by
      calc
        _ = p.matrix*(stabilizerRadiation word).matrix*(p.matrixᴴ*p.matrix)*
          (stabilizerRadiation word).matrix*p.matrixᴴ := by noncomm_ring
        _ = _ := by rw [hu]; noncomm_ring
    _ = _ := by rw [hb,Matrix.mul_smul,Matrix.smul_mul]; rfl

variable {W : Type*} [Fintype W] [DecidableEq W]

theorem evolved_basis_common_flat (cut : W ≃ (R ⊕ B)) (word : List (CliffordGate W)) :
    ∃ α : ℝ,0<α ∧ ∀ flags : W → Bool,
      (evolvedAtCut cut word (basisState (flagWord flags))).marginalRight.matrix*
        (evolvedAtCut cut word (basisState (flagWord flags))).marginalRight.matrix=
          α • (evolvedAtCut cut word (basisState (flagWord flags))).marginalRight.matrix := by
  obtain ⟨α,hα,hflat⟩ := stabilizer_translates_flat (word.map (CliffordGate.map cut.toEmbedding))
  refine ⟨α,hα,?_⟩
  intro flags
  obtain ⟨p,hp⟩ := evolved_basis_pauli_translate cut word flags
  rw [hp,← stabilizerRadiation_at_cut cut word]
  exact hflat p

variable {D F Z : Type*} {n : ℕ} [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]
  [Fintype Z] [DecidableEq Z] {order : ClassicalWires D F Z ≃ Fin n}

theorem classical_access_common_flat (S : LegalSchedule order) (c : EvaporationClock n)
    (I : Finset (ClassicalWires D F Z)) :
    ∃ α : ℝ,0<α ∧ ∀ (d : D → Bool) (f : F → Bool),
      (classicalAccessDensity S c I d f).matrix*(classicalAccessDensity S c I d f).matrix=
        α • (classicalAccessDensity S c I d f).matrix := by
  obtain ⟨α,hα,hflat⟩ := evolved_basis_common_flat
    (selectedCut (E:=Fin 0) (accessSet (order:=order) c I)) (S.extendedWord (Fin 0) c.val)
  refine ⟨α,hα,?_⟩
  intro d f
  have h := hflat (classicalWireFlags (Z:=Z) d f)
  rw [← classical_initial_wire_basis,schedule_selected_cut] at h
  exact h

end SixBirdsBH.Recovery
