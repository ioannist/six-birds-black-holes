import SixBirdsBH.Access.Island.Core
import SixBirdsBH.Decoding.QuantumCompiler

/-! The actual compiled terminal inverse, not just an existential decoder,
returns all logical matrix entries on the native radiation code family. -/
noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 1000000
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Access.IslandGrowth
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Prediction
open SixBirdsBH.Recovery SixBirdsBH.Decoding
variable {D F Z : Type*} [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]
  [Fintype Z] [DecidableEq Z] {n : ℕ} {order : ClassicalWires D F Z ≃ Fin n}

local instance compiledHistoryFintype (S : LegalSchedule order) :
    Fintype (MultiHistory (terminalQuantumCode S).1.2.1.val) :=
  SixBirdsBH.Instruments.programHistoryFintype _

theorem actual_full_code_matrix (S : LegalSchedule order) (c : EvaporationClock n)
    (f : F → Bool) (P : CMatrix (Basis D) _) :
    krausMap (conditionedPhysicalChannel S c.val f).op P =
      codeIsometry S c f * P * (codeIsometry S c f)ᴴ := by
  simp only [conditionedPhysicalChannel,krausMap,KrausFamily.comp,isometryFamily,
    Fintype.sum_prod_type,Fintype.sum_unique,codeIsometry]

def compiledTerminalDecoder (S : LegalSchedule order) :=
  (reindexFamily (wireBasisEquiv (terminalAccessEquiv order))).comp
    (quantumCodeFamily (terminalQuantumCode S))

theorem compiled_terminal_choi (S : LegalSchedule order) (f : F → Bool) :
    ((compiledTerminalDecoder S).withReference (Basis D)).apply
      (conditionedReferenceAccess S (terminalClock n) ∅ f)=bellDensity (Basis D) := by
  let E := reindexFamily (wireBasisEquiv (terminalAccessEquiv order))
  let M := quantumCodeFamily (terminalQuantumCode S)
  let ρ := conditionedReferenceAccess S (terminalClock n) ∅ f
  have he : (E.withReference (Basis D)).apply ρ=terminalConditionedQuantum S f :=
    (reindexFamily_reference (wireBasisEquiv (terminalAccessEquiv order)) ρ).trans
      (conditioned_terminal_input_return S f)
  exact (E.comp_reference_apply M ρ).trans
    ((congrArg (M.withReference (Basis D)).apply he).trans
      ((quantumCodeFamily_run (terminalQuantumCode S) (terminalConditionedQuantum S f)).trans
        (terminal_quantum_code_uniform S f)))

theorem compiled_terminal_all_matrices (S : LegalSchedule order) (f : F → Bool)
    (P : CMatrix (Basis D) _) :
    krausMap (compiledTerminalDecoder S).op
      (krausMap (conditionedAccessChannel S (terminalClock n) ∅ f).op P)=P := by
  exact (congrArg (krausMap (compiledTerminalDecoder S).op)
    (conditionedAccessChannel_response S (terminalClock n) ∅ f P).symm).trans
      ((compiledTerminalDecoder S).recovery_left_inverse _ (compiled_terminal_choi S f) P)

theorem compiled_terminal_all_densities (S : LegalSchedule order) (f : F → Bool)
    (ρ : Density (Basis D)) :
    (compiledTerminalDecoder S).apply ((conditionedAccessChannel S (terminalClock n) ∅ f).apply ρ)=ρ := by
  apply density_ext
  exact compiled_terminal_all_matrices S f ρ.matrix

theorem terminal_all_wires (p : ClassicalWires D F Z) :
    p∈accessSet (order:=order) (terminalClock n) ∅ := by
  simpa [accessSet,radiationSet,terminalClock] using (order p).isLt

/-- On the literal terminal radiation carrier, the selected encoding is the
same actual physical isometric code, including every off-diagonal entry. -/
theorem terminal_radiation_code (S : LegalSchedule order) (f : F → Bool)
    (P : CMatrix (Basis D) _) :
    (krausMap (conditionedAccessChannel S (terminalClock n) ∅ f).op P).submatrix
      (wireBasisEquiv (terminalAccessEquiv order)).symm
      (wireBasisEquiv (terminalAccessEquiv order)).symm =
      codeIsometry S (terminalClock n) f * P * (codeIsometry S (terminalClock n) f)ᴴ := by
  letI : IsEmpty (Unselected (accessSet (order:=order) (terminalClock n) ∅)) :=
    ⟨fun p => p.property (terminal_all_wires p.val)⟩
  rw [←actual_full_code_matrix]
  unfold conditionedAccessChannel
  rw [KrausFamily.comp_map,traceFamily_map]
  ext p q
  simp only [Matrix.submatrix_apply,partialTraceRight]
  have he (v : Basis (ClassicalWires D F Z))
      (t : Basis (Unselected (accessSet (order:=order) (terminalClock n) ∅))) :
      (physicalSelectionChart (accessSet (order:=order) (terminalClock n) ∅)).symm
        ((wireBasisEquiv (terminalAccessEquiv order)).symm v,t)=v := by
    funext w
    exact dif_pos (terminal_all_wires w)
  simp_rw [he]
  simp [Fintype.card_fun]

theorem compiled_decoder_resources (S : LegalSchedule order) :
    multiGateCount (terminalQuantumProgram S)=(S.compiled n).length ∧
    multiMeasurementRounds (terminalQuantumProgram S)=0 ∧
    multiTCount (terminalQuantumProgram S)=0 :=
  (terminal_quantum_resources S).2.2

end SixBirdsBH.Access.IslandGrowth
