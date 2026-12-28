import SixBirdsBH.Prediction.QuantumPrefixSplit.Original
import SixBirdsBH.Prediction.QuantumPrefixSplit.Schedule

/-! UNCOMPILED draft: the actual future word acts on physical1,2 and fixes
physical0/Ref3 at operator level. Source, chronology and cut return stay explicit.
-/
noncomputable section
set_option maxHeartbeats 2000000
open scoped Matrix Kronecker
namespace SixBirdsBH.Prediction.QuantumPrefixSplit
open SixBirdsQGGR SixBirdsBH.Evaporation
open SixBirdsBH.Evaporation.CanonicalPreparation

def pairBasis : Basis (Fin 2) ≃ (Qubit × Qubit) where
  toFun a := (a 0,a 1)
  invFun a := ![a.1,a.2]
  left_inv a := by funext q; fin_cases q <;> rfl
  right_inv a := by rcases a with ⟨a,b⟩; rfl

def futureNumeric : Fin 2 ↪ Fin 4 where
  toFun q := ⟨q.val+1,by omega⟩
  inj' x y h := by apply Fin.ext; have hv := congrArg Fin.val h; dsimp at hv; omega

private def holeWires : (Fin 2 ⊕ Fin 2) ≃ Fin 4 where
  toFun
    | .inl q => if q=0 then 0 else 3
    | .inr q => ⟨q.val+1,by omega⟩
  invFun q := if q=0 then .inl 0 else if q=1 then .inr 0 else if q=2 then .inr 1 else .inl 1
  left_inv q := by rcases q with q | q <;> fin_cases q <;> decide
  right_inv q := by fin_cases q <;> decide

private theorem future_map (future : List (CliffordGate (Fin 2))) :
    future.map (CliffordGate.map futureNumeric) =
      (future.map (CliffordGate.map (Function.Embedding.inr : Fin 2 ↪ Fin 2 ⊕ Fin 2))).map
        (CliffordGate.map holeWires.toEmbedding) := by
  rw [List.map_map]
  apply congrArg (fun f => future.map f)
  funext g
  cases g <;> rfl

private theorem holeActionChart_diagram :
    holeActionChart = (wireBasisEquiv holeWires).symm.trans
      ((sumBasisEquiv _ _).trans (Equiv.prodCongr pairBasis pairBasis)) := by
  apply Equiv.ext
  intro a
  rfl

/-- The numeric future operator fixes true emitted0 and true inaccessibleRef3,
for arbitrary input correlations. The basis chart never swaps those roles. -/
theorem future_operator_chart (future : List (CliffordGate (Fin 2))) :
    relocate holeActionChart (cliffordCircuitMatrix (future.map (CliffordGate.map futureNumeric))) =
      (1 : CMatrix (Qubit × Qubit) _) ⊗ₖ
        relocate pairBasis (cliffordCircuitMatrix future) := by
  rw [future_map,cliffordWord_map_equiv,cliffordWord_map_inr,holeActionChart_diagram]
  rw [← relocate_trans,relocate_symm,← relocate_trans]
  rw [show relocate (sumBasisEquiv (Fin 2) (Fin 2))
      (tensorOnSum (1 : CMatrix (Basis (Fin 2)) _) (cliffordCircuitMatrix future)) =
      (1 : CMatrix (Basis (Fin 2)) _) ⊗ₖ cliffordCircuitMatrix future by
        exact relocate_inverse _ _]
  ext ⟨a,b⟩ ⟨c,d⟩
  simp [relocate,Matrix.kronecker_apply,Matrix.one_apply]

/-- Actual numeric state chart of the ORIGINAL quantumInput. -/
def numericStateChart : (Basis (Fin 3) × Basis (Fin 1)) ≃ Basis (Fin 4) :=
  (sumBasisEquiv (Fin 3) (Fin 1)).symm.trans
    (wireBasisEquiv (physicalEnvironmentChart 3 1 4 rfl))

theorem original_numeric_state (preWord : List (CliffordGate (Fin 3)))
    (future : List (CliffordGate (Fin 2))) (t : ℕ) :
    ((prefixSchedule preWord future).state prefixInput t).reindex numericStateChart =
      (originalQuantum 3 1 0 (by decide) 0).encode
        (cliffordCircuitMatrix (legalPrefix (prefixSchedule preWord future) t (by decide)))
        (cliffordCircuit_isClifford _).1 := by
  exact (legalPrefix_state (e:=1) (prefixSchedule preWord future) t rfl
    (originalQuantum 3 1 0 (by decide) 0)).symm

/-- The literal CX01 prefix, original source and physical/Ref roles all return
at the FULL source-state level, uniformly over the later future word. -/
theorem ghz_current_full (future : List (CliffordGate (Fin 2))) :
    ((prefixSchedule ghzPrefix future).state prefixInput 1).reindex
      (numericStateChart.trans holeActionChart) = ghzSource := by
  rw [← density_reindex_trans,original_numeric_state]
  have hw : legalPrefix (prefixSchedule ghzPrefix future) 1 (by decide) =
      ghzPrefix.map (CliffordGate.map (physicalEmbedding 3 4 (by decide))) := by
    unfold legalPrefix
    rw [compiled_first]
  rw [hw]
  exact original_ghz_prefix_state

theorem legal_second_word (preWord : List (CliffordGate (Fin 3)))
    (future : List (CliffordGate (Fin 2))) :
    legalPrefix (prefixSchedule preWord future) 2 (by decide) =
      preWord.map (CliffordGate.map (physicalEmbedding 3 4 (by decide))) ++
        future.map (CliffordGate.map futureNumeric) := by
  unfold legalPrefix
  rw [compiled_second,List.map_append,List.map_map]
  apply congrArg (fun rest => preWord.map (CliffordGate.map (physicalEmbedding 3 4 (by decide))) ++ rest)
  apply congrArg (fun f => future.map f)
  funext g
  cases g <;> rfl

/-- FULL original legal source after the actual future word, including Ref.
No desired marginal equation or entropy value is among the hypotheses. -/
theorem ghz_next_full (future : List (CliffordGate (Fin 2))) :
    ((prefixSchedule ghzPrefix future).state prefixInput 2).reindex
      (numericStateChart.trans holeActionChart) =
      ghzAfter (relocate pairBasis (cliffordCircuitMatrix future))
        (relocate_isometry _ _ (cliffordCircuit_isClifford _).1) := by
  rw [← density_reindex_trans,original_numeric_state]
  have hp := congrArg Density.matrix original_ghz_prefix_state
  apply density_ext
  change relocate holeActionChart
      (cliffordCircuitMatrix (legalPrefix (prefixSchedule ghzPrefix future) 2 (by decide)) *
        (originalQuantum 3 1 0 (by decide) 0).matrix *
        (cliffordCircuitMatrix (legalPrefix (prefixSchedule ghzPrefix future) 2 (by decide)))ᴴ) = _
  rw [legal_second_word,cliffordCircuit_append]
  change relocate holeActionChart
      ((cliffordCircuitMatrix (future.map (CliffordGate.map futureNumeric)) *
        cliffordCircuitMatrix (ghzPrefix.map (CliffordGate.map (physicalEmbedding 3 4 (by decide))))) *
          (originalQuantum 3 1 0 (by decide) 0).matrix *
          (cliffordCircuitMatrix (future.map (CliffordGate.map futureNumeric)) *
            cliffordCircuitMatrix (ghzPrefix.map (CliffordGate.map (physicalEmbedding 3 4 (by decide)))))ᴴ) =
      ((1 : CMatrix (Qubit × Qubit) _) ⊗ₖ relocate pairBasis (cliffordCircuitMatrix future)) *
        ghzSource.matrix *
          ((1 : CMatrix (Qubit × Qubit) _) ⊗ₖ relocate pairBasis (cliffordCircuitMatrix future))ᴴ
  let preU := cliffordCircuitMatrix (ghzPrefix.map (CliffordGate.map (physicalEmbedding 3 4 (by decide))))
  let postU := cliffordCircuitMatrix (future.map (CliffordGate.map futureNumeric))
  let σ := originalQuantum 3 1 0 (by decide) 0
  change relocate holeActionChart ((postU*preU)*σ.matrix*(postU*preU)ᴴ) = _
  have hpre : relocate holeActionChart (preU*σ.matrix*preUᴴ) = ghzSource.matrix := hp
  calc
    _ = relocate holeActionChart (postU*(preU*σ.matrix*preUᴴ)*postUᴴ) := by
      simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]
    _ = relocate holeActionChart postU *
        relocate holeActionChart (preU*σ.matrix*preUᴴ) *
        (relocate holeActionChart postU)ᴴ := by
      rw [relocate_mul,relocate_mul,relocate_adjoint]
    _ = relocate holeActionChart postU * ghzSource.matrix *
        (relocate holeActionChart postU)ᴴ := by rw [hpre]
    _ = _ := by rw [show relocate holeActionChart postU =
        (1 : CMatrix (Qubit × Qubit) _) ⊗ₖ relocate pairBasis (cliffordCircuitMatrix future) from
          future_operator_chart future]

#print axioms future_operator_chart
#print axioms original_numeric_state
#print axioms ghz_current_full
#print axioms legal_second_word
#print axioms ghz_next_full
end SixBirdsBH.Prediction.QuantumPrefixSplit
