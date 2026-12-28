import SixBirdsBH.Access.Island.Code
import SixBirdsBH.Examples.PrimaryConverseControls

/-! Controls for the actual prepare/evolve/discard square. Forward
commutativity is compatible with failed initial radiation-only recovery.
The terminal corruption is a complete output bit-flip channel, with an
actual nonzero original-target matrix entry, rather than a target relabeling.
No new implementation optimality or physical island-selection claim. -/
noncomputable section
set_option maxHeartbeats 1000000
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Access.IslandGrowth
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Prediction
open SixBirdsBH.Recovery SixBirdsBH.Decoding
variable {D F Z : Type*} [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]
  [Fintype Z] [DecidableEq Z] {n : ℕ} {order : ClassicalWires D F Z ≃ Fin n}

/-- Earned from the actual minimum at the initial cut, with no recovery
failure supplied as a hypothesis. -/
theorem initial_radiation_not_coherent (S : LegalSchedule order)
    (hD : 0 < Fintype.card D) : ¬CoherentSuccess S (0 : EvaporationClock n) ∅ := by
  intro hs
  have hz := (coherentBudget_zero_iff S (0 : EvaporationClock n)).mpr hs
  rw [coherentBudget_initial] at hz
  omega

theorem initial_radiation_no_uniform_decoder (S : LegalSchedule order)
    (hD : 0 < Fintype.card D) :
    ¬UniformCoherentRecovery S (0 : EvaporationClock n) ∅ := by
  intro hs
  exact initial_radiation_not_coherent S hD
    ((coherent_schedule_uniform_iff S (0 : EvaporationClock n) ∅).mpr hs)

theorem initial_radiation_no_channel (S : LegalSchedule order)
    (hD : 0 < Fintype.card D) :
    ¬CoherentRecovery (referenceAccess (coherentScheduleState S (0 : EvaporationClock n) ∅)) := by
  intro hs
  exact initial_radiation_not_coherent S hD
    ((coherent_schedule_decoupled_iff_recovery S (0 : EvaporationClock n) ∅).mpr hs)

/-- The two routes agree on every complex logical matrix even where no
single decoder recovers the unknown diary on initial radiation alone. -/
theorem exact_initial_square_without_recovery (S : LegalSchedule order)
    (hD : 0 < Fintype.card D) (f : F → Bool) (P : CMatrix (Basis D) _) :
    krausMap (conditionedAccessChannel S (0 : EvaporationClock n) ∅ f).op P =
      krausMap (radiationEvolution S (0 : EvaporationClock n) ∅).op
        (krausMap (diaryPreparationChannel (D:=D) (Z:=Z) f).op P) ∧
    ¬UniformCoherentRecovery S (0 : EvaporationClock n) ∅ :=
  ⟨actual_square_all_matrices S 0 ∅ f P,initial_radiation_no_uniform_decoder S hD⟩

theorem one_diary_initial_control :
    ¬UniformCoherentRecovery Examples.oneDiarySchedule 0 ∅ :=
  initial_radiation_no_uniform_decoder _ (by simp)

theorem nonempty_formation_initial_control :
    ¬UniformCoherentRecovery Examples.coherentFormationSchedule 0 ∅ :=
  initial_radiation_no_uniform_decoder _ (by simp)

theorem two_diary_initial_control :
    ¬UniformCoherentRecovery Examples.twoDiaryConverseSchedule 0 ∅ :=
  initial_radiation_no_uniform_decoder _ (by simp)

/-- A total basis permutation, implemented by a complete one-operator channel. -/
def logicalOutputX : Basis Unit ≃ Basis Unit :=
  unitBasisEquiv.trans ((Equiv.swap (0 : Qubit) 1).trans unitBasisEquiv.symm)

def outputX : KrausFamily (Basis Unit) (Basis Unit) Unit := reindexFamily logicalOutputX

def logicalZero : Basis Unit := fun _ => 0
def logicalOne : Basis Unit := fun _ => 1

theorem reindex_basis_return {I O : Type*} [Fintype I] [DecidableEq I]
    [Fintype O] [DecidableEq O] (e : I ≃ O) (b : I) :
    (reindexFamily e).apply (basisState b)=basisState (e b) := by
  apply density_ext
  ext i j
  have hbi : (b=e.symm i) ↔ (i=e b) := by
    constructor
    · intro hb
      rw [hb,e.apply_symm_apply]
    · intro hi
      rw [hi,e.symm_apply_apply]
  by_cases hi : i=e b <;> by_cases hj : j=e b <;>
    simp [KrausFamily.apply,krausMap,reindexFamily,traceFamily,attachUnit,basisState,
    Density.pure,Matrix.vecMulVec,Matrix.mul_apply,Matrix.conjTranspose_apply,
    ite_mul,mul_ite,apply_ite,Equiv.apply_eq_iff_eq_symm_apply,Prod.mk.injEq,hbi,hi,hj]

theorem output_X_zero_return : outputX.apply (basisState logicalZero)=basisState logicalOne := by
  rw [outputX,reindex_basis_return]
  congr 1

variable {orderOne : ClassicalWires Unit F Z ≃ Fin n}

local instance controlsCompiledHistoryFintype (S : LegalSchedule orderOne) :
    Fintype (MultiHistory (terminalQuantumCode S).1.2.1.val) :=
  SixBirdsBH.Instruments.programHistoryFintype _

def corruptedTerminalDecoder (S : LegalSchedule orderOne) :=
  (compiledTerminalDecoder S).comp outputX

/-- Every formation value is treated by the same actual corrupted decoder. -/
theorem corrupted_terminal_zero_return (S : LegalSchedule orderOne) (f : F → Bool) :
    (corruptedTerminalDecoder S).apply
      ((conditionedAccessChannel S (terminalClock n) ∅ f).apply (basisState logicalZero)) =
      basisState logicalOne := by
  rw [corruptedTerminalDecoder,KrausFamily.comp_apply,compiled_terminal_all_densities]
  exact output_X_zero_return

/-- The original target is retained. Its logical-zero diagonal deficit is one. -/
theorem corrupted_terminal_target_defect (S : LegalSchedule orderOne) (f : F → Bool) :
    (((basisState logicalZero).matrix logicalZero logicalZero) -
      ((corruptedTerminalDecoder S).apply
        ((conditionedAccessChannel S (terminalClock n) ∅ f).apply
          (basisState logicalZero))).matrix logicalZero logicalZero).re = 1 := by
  rw [corrupted_terminal_zero_return]
  have h : logicalZero ≠ logicalOne := by
    intro hh
    have := congrFun hh ()
    norm_num [logicalZero,logicalOne] at this
  simp [basisState,Density.pure,Matrix.vecMulVec,h,Ne.symm h]

theorem corrupted_terminal_not_original_target (S : LegalSchedule orderOne) (f : F → Bool) :
    (corruptedTerminalDecoder S).apply
      ((conditionedAccessChannel S (terminalClock n) ∅ f).apply (basisState logicalZero)) ≠
      basisState logicalZero := by
  intro he
  have hd := corrupted_terminal_target_defect S f
  rw [he,sub_self] at hd
  norm_num at hd

end SixBirdsBH.Access.IslandGrowth
