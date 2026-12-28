import SixBirdsBH.Prediction.QuantumPrefixSplit.Source

/-! Exact chronological original schedule flattening; no desired state,
entropy, or purity property is a hypothesis. UNCOMPILED draft.
-/
noncomputable section
namespace SixBirdsBH.Prediction.QuantumPrefixSplit
open SixBirdsQGGR SixBirdsBH.Evaporation

def futureEmbedding : Fin 2 ↪ Fin 3 where
  toFun q := ⟨q.val+1,by omega⟩
  inj' x y h := by apply Fin.ext; have hv := congrArg Fin.val h; dsimp at hv; omega

private theorem mapZero_erase (g : CliffordGate (Fin 3)) :
    (g.map (stageZero (0 : Fin 3) rfl)).map
      (⟨Subtype.val,Subtype.val_injective⟩ : Hole prefixOrder 0 ↪ Fin 3) = g := by
  cases g <;> rfl

private theorem mapOne_erase (g : CliffordGate (Fin 2)) :
    (g.map (stageOne (1 : Fin 3) rfl)).map
      (⟨Subtype.val,Subtype.val_injective⟩ : Hole prefixOrder 1 ↪ Fin 3) =
      g.map futureEmbedding := by
  cases g <;> rfl

theorem compiled_first (preWord : List (CliffordGate (Fin 3)))
    (future : List (CliffordGate (Fin 2))) :
    (prefixSchedule preWord future).compiled 1 = preWord := by
  simp [LegalSchedule.compiled,LegalSchedule.compiledStep,prefixSchedule,
    List.map_map,Function.comp_def,mapZero_erase]

theorem compiled_second (preWord : List (CliffordGate (Fin 3)))
    (future : List (CliffordGate (Fin 2))) :
    (prefixSchedule preWord future).compiled 2 =
      preWord ++ future.map (CliffordGate.map futureEmbedding) := by
  simp [LegalSchedule.compiled,LegalSchedule.compiledStep,prefixSchedule,
    List.map_map,Function.comp_def,mapZero_erase,mapOne_erase]

theorem cumulative_first (preWord : List (CliffordGate (Fin 3)))
    (future : List (CliffordGate (Fin 2))) :
    (prefixSchedule preWord future).cumulative 1 = cliffordCircuitMatrix preWord := by
  rw [← LegalSchedule.compiled_matrix,compiled_first]

theorem cumulative_second (preWord : List (CliffordGate (Fin 3)))
    (future : List (CliffordGate (Fin 2))) :
    (prefixSchedule preWord future).cumulative 2 =
      cliffordCircuitMatrix (future.map (CliffordGate.map futureEmbedding)) *
        cliffordCircuitMatrix preWord := by
  rw [← LegalSchedule.compiled_matrix,compiled_second,cliffordCircuit_append]

/-- The actual current FULL source state is independent of the later future
word. No assumption of an entropy-only transition property is made. -/
theorem current_state_independent (preWord : List (CliffordGate (Fin 3)))
    (future : List (CliffordGate (Fin 2))) :
    (prefixSchedule preWord future).state prefixInput 1 =
      (prefixSchedule preWord []).state prefixInput 1 := by
  apply density_ext
  simp only [LegalSchedule.state,Density.encode,cumulative_first]

#print axioms compiled_first
#print axioms compiled_second
#print axioms cumulative_first
#print axioms cumulative_second
#print axioms current_state_independent
end SixBirdsBH.Prediction.QuantumPrefixSplit
