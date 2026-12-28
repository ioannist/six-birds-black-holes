import SixBirdsBH.Recovery.FormationEncoding

/-! Actual prepare/evolve/discard co-growth square, with a terminal radiation
code return. Forward commutativity and logical recovery are separate claims. -/
noncomputable section
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Access.IslandGrowth
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Prediction SixBirdsBH.Recovery
variable {D F Z : Type*} [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]
  [Fintype Z] [DecidableEq Z] {n : ℕ} {order : ClassicalWires D F Z ≃ Fin n}

/-- The physical rewrite edge is fixed before comparing square routes. -/
def radiationEvolution (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) :=
  (isometryFamily (S.cumulative c.val) (S.cumulative_isClifford c.val).1).comp
    (traceFamily (physicalSelectionChart (accessSet (order:=order) c J)))

/-- Exactness at identity observation: all complex matrix entries are retained. -/
theorem actual_square_all_matrices (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (f : F → Bool)
    (P : CMatrix (Basis D) _) :
    krausMap (conditionedAccessChannel S c J f).op P =
      krausMap (radiationEvolution S c J).op
        (krausMap (diaryPreparationChannel (D:=D) (Z:=Z) f).op P) := by
  simp only [conditionedAccessChannel,conditionedPhysicalChannel,radiationEvolution,
    KrausFamily.comp_map]

theorem actual_square_all_densities (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (f : F → Bool) (ρ : Density (Basis D)) :
    (conditionedAccessChannel S c J f).apply ρ =
      (radiationEvolution S c J).apply ((diaryPreparationChannel (D:=D) (Z:=Z) f).apply ρ) := by
  apply density_ext
  exact actual_square_all_matrices S c J f ρ.matrix

def codeIsometry (S : LegalSchedule order) (c : EvaporationClock n) (f : F → Bool) :=
  S.cumulative c.val * (diaryPreparationChannel (D:=D) (Z:=Z) f).op ()

theorem codeIsometry_isEncoding (S : LegalSchedule order) (c : EvaporationClock n)
    (f : F → Bool) : IsEncoding (codeIsometry S c f) := by
  have hp : IsEncoding ((diaryPreparationChannel (D:=D) (Z:=Z) f).op ()) := by
    simpa only [Fintype.sum_unique] using (diaryPreparationChannel (D:=D) (Z:=Z) f).complete
  have hU := (S.cumulative_isClifford c.val).1
  change (codeIsometry S c f)ᴴ * codeIsometry S c f = 1
  simp only [codeIsometry,Matrix.conjTranspose_mul,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (S.cumulative c.val)ᴴ,hU,Matrix.one_mul]
  exact hp

/-- The terminal decoder is earned from actual terminal decoupling, and is
uniform over the unknown physical formation word. No recovery premise occurs. -/
theorem terminal_uniform_decoder_all_matrices (S : LegalSchedule order) :
    ∃ k : ℕ,∃ M : KrausFamily
      (Basis (Selected (accessSet (order:=order) (terminalClock n) ∅))) (Basis D) (Fin k),
      ∀ (f : F → Bool) (P : CMatrix (Basis D) _),
        krausMap M.op (krausMap (conditionedAccessChannel S (terminalClock n) ∅ f).op P)=P := by
  have hd : CoherentSuccess S (terminalClock n) ∅ :=
    (coherent_schedule_decoupled_iff_recovery S (terminalClock n) ∅).mpr
      (coherent_terminal_recovers S)
  obtain ⟨k,M,hM⟩ := (coherent_schedule_uniform_iff S (terminalClock n) ∅).mp hd
  refine ⟨k,M,?_⟩
  intro f P
  rw [← conditionedAccessChannel_response]
  exact M.recovery_left_inverse _ (hM f) P

end SixBirdsBH.Access.IslandGrowth
