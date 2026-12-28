import SixBirdsBH.Decoding.RuntimeInput.Source

noncomputable section
set_option maxHeartbeats 2400000
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Decoding.RuntimeInput
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Decoding SixBirdsBH.Prediction
open SixBirdsBH.Decoding.PartialCut SixBirdsBH.Decoding.MultiAncilla
open SixBirdsBH.Decoding.LiteralNative SixBirdsBH.Decoding.LiteralChart
open SixBirdsBH.Evaporation.GeometricFrontier

section Rename
variable {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
/-- The actual paid Fin1 word and Unit-control word commute with physical relabeling. -/
theorem oneLift_relabel (e : W ≃ V) (word : List (CliffordGate (W ⊕ Unit))) :
    (liftPairWord (0 : Fin 1) word).map
      (CliffordGate.map (Equiv.sumCongr e (Equiv.refl (Fin 1))).toEmbedding)=
    liftPairWord (0 : Fin 1)
      (word.map (CliffordGate.map (Equiv.sumCongr e (Equiv.refl Unit)).toEmbedding)) := by
  rw [oneLift_literal,oneLift_literal,List.map_map,List.map_map]
  congr 1
  funext g
  cases g with
  | single g q => cases q <;> rfl
  | cx q r h => cases q <;> cases r <;> rfl
end Rename

def original5Local (c : EvaporationClock 5) (J : Finset OriginalP5) :=
  originalLocalChart originalOrder5 (accessSet (order:=originalOrder5) c J)

def original5Axis (S : LegalSchedule originalOrder5) (c : EvaporationClock 5)
    (J : Finset OriginalP5) (b : Bool) (s : BinaryLabel OriginalP5) :=
  (suppliedAccess (S.compiled c.val) (accessSet (order:=originalOrder5) c J) b 0 s).relabel
    (original5Local c J)

def original5List (c : EvaporationClock 5) (J : Finset OriginalP5) :=
  originalAscending originalOrder5 (accessSet (order:=originalOrder5) c J)

theorem supplied_classical_same_word (S : LegalSchedule originalOrder5)
    (c : EvaporationClock 5) (J : Finset OriginalP5) (sZ : BinaryLabel OriginalP5) :
    (suppliedClassicalWord S c J sZ (original5List c J)).map
      (CliffordGate.map (Equiv.sumCongr (original5Local c J) (Equiv.refl (Fin 1))).toEmbedding)=
    kickbackOnOne (original5Axis S c J true sZ)
      (List.finRange (mappedSet originalOrder5 (accessSet (order:=originalOrder5) c J)).card) := by
  unfold suppliedClassicalWord kickbackOnOne
  rw [oneLift_relabel]
  exact congrArg (liftPairWord (0 : Fin 1)) (originalKickback_numeric originalOrder5 _ _)

theorem supplied_quantum_same_word (S : LegalSchedule originalOrder5)
    (c : EvaporationClock 5) (J : Finset OriginalP5) (sX sZ : BinaryLabel OriginalP5) :
    (suppliedQuantumWord S c J sX sZ (original5List c J)).map
      (CliffordGate.map (Equiv.sumCongr (original5Local c J) (Equiv.refl (Fin 1))).toEmbedding)=
    swapOnOne (original5Axis S c J false sX) (original5Axis S c J true sZ)
      (List.finRange (mappedSet originalOrder5 (accessSet (order:=originalOrder5) c J)).card) := by
  unfold suppliedQuantumWord swapOnOne
  rw [oneLift_relabel]
  exact congrArg (liftPairWord (0 : Fin 1)) (originalSwap_numeric originalOrder5 _ _ _)

/-- Actual native operators under the exact local sorted chart, on every column. -/
theorem supplied_classical_same_matrix (S : LegalSchedule originalOrder5)
    (c : EvaporationClock 5) (J : Finset OriginalP5) (sZ : BinaryLabel OriginalP5) :
    cliffordCircuitMatrix (kickbackOnOne (original5Axis S c J true sZ)
      (List.finRange (mappedSet originalOrder5 (accessSet (order:=originalOrder5) c J)).card))=
    relocate (wireBasisEquiv (Equiv.sumCongr (original5Local c J) (Equiv.refl (Fin 1))))
      (cliffordCircuitMatrix (suppliedClassicalWord S c J sZ (original5List c J))) := by
  rw [←supplied_classical_same_word,cliffordWord_map_equiv]

theorem supplied_quantum_same_matrix (S : LegalSchedule originalOrder5)
    (c : EvaporationClock 5) (J : Finset OriginalP5) (sX sZ : BinaryLabel OriginalP5) :
    cliffordCircuitMatrix (swapOnOne (original5Axis S c J false sX) (original5Axis S c J true sZ)
      (List.finRange (mappedSet originalOrder5 (accessSet (order:=originalOrder5) c J)).card))=
    relocate (wireBasisEquiv (Equiv.sumCongr (original5Local c J) (Equiv.refl (Fin 1))))
      (cliffordCircuitMatrix (suppliedQuantumWord S c J sX sZ (original5List c J))) := by
  rw [←supplied_quantum_same_word,cliffordWord_map_equiv]

/-- SAME supplied classical word before/after full original-source runtime transport. -/
theorem supplied_classical_source_runtime (S : LegalSchedule originalOrder5)
    (c : EvaporationClock 5) (J : Finset OriginalP5) (sZ : BinaryLabel OriginalP5)
    (diary : OriginalD5→Bool) (formation : OriginalF5→Bool) :
    (fullDecoded (accessSet (order:=originalOrder5) c J)
      (orderedKickback (suppliedAccess (S.compiled c.val)
        (accessSet (order:=originalOrder5) c J) true 0 sZ) (original5List c J))
      (S.state (classicalScheduleInitial (Z:=OriginalZ5) diary formation) c.val)).reindex
        (wireBasisEquiv (fullInputOrder (E:=Fin 0) originalOrder5))=
    (freshSource ((S.state (classicalScheduleInitial (Z:=OriginalZ5) diary formation) c.val).reindex
      (originalNumericChart5 (Fin 0)))).encode
      (cliffordCircuitMatrix (runtimeWord (E:=Fin 0)
        (mappedSet originalOrder5 (accessSet (order:=originalOrder5) c J))
        (orderedKickback
          ((suppliedAccess (S.compiled c.val) (accessSet (order:=originalOrder5) c J) true 0 sZ).relabel
            (selectedRelabel originalOrder5 (accessSet (order:=originalOrder5) c J)))
          (ascendingSelected (mappedSet originalOrder5 (accessSet (order:=originalOrder5) c J))))))
      (cliffordCircuit_isClifford _).1 := by
  have h := original5_source_runtime S c J
    (orderedKickback (suppliedAccess (S.compiled c.val) (accessSet (order:=originalOrder5) c J)
      true 0 sZ) (original5List c J)) (classicalScheduleInitial (Z:=OriginalZ5) diary formation)
  simpa only [orderedKickback_map,original5List,originalAscending_numeric] using h

/-- SAME supplied coherent word, with actual Ref and E_F jointly retained. -/
theorem supplied_quantum_source_runtime (S : LegalSchedule originalOrder5)
    (c : EvaporationClock 5) (J : Finset OriginalP5) (sX sZ : BinaryLabel OriginalP5) :
    (fullDecoded (accessSet (order:=originalOrder5) c J)
      (orderedSwap (suppliedAccess (S.compiled c.val)
        (accessSet (order:=originalOrder5) c J) false 0 sX)
        (suppliedAccess (S.compiled c.val) (accessSet (order:=originalOrder5) c J) true 0 sZ)
        (original5List c J))
      (S.state (coherentInitial (D:=OriginalD5) (F:=OriginalF5) (Z:=OriginalZ5)) c.val)).reindex
        (wireBasisEquiv (fullInputOrder (E:=OriginalD5 ⊕ OriginalF5) originalOrder5))=
    (freshSource ((S.state (coherentInitial (D:=OriginalD5) (F:=OriginalF5) (Z:=OriginalZ5)) c.val).reindex
      (originalNumericChart5 (OriginalD5 ⊕ OriginalF5)))).encode
      (cliffordCircuitMatrix (runtimeWord (E:=OriginalD5 ⊕ OriginalF5)
        (mappedSet originalOrder5 (accessSet (order:=originalOrder5) c J))
        (orderedSwap
          ((suppliedAccess (S.compiled c.val) (accessSet (order:=originalOrder5) c J) false 0 sX).relabel
            (selectedRelabel originalOrder5 (accessSet (order:=originalOrder5) c J)))
          ((suppliedAccess (S.compiled c.val) (accessSet (order:=originalOrder5) c J) true 0 sZ).relabel
            (selectedRelabel originalOrder5 (accessSet (order:=originalOrder5) c J)))
          (ascendingSelected (mappedSet originalOrder5 (accessSet (order:=originalOrder5) c J))))))
      (cliffordCircuit_isClifford _).1 := by
  have h := original5_source_runtime S c J
    (orderedSwap (suppliedAccess (S.compiled c.val) (accessSet (order:=originalOrder5) c J)
      false 0 sX) (suppliedAccess (S.compiled c.val) (accessSet (order:=originalOrder5) c J)
      true 0 sZ) (original5List c J))
    (coherentInitial (D:=OriginalD5) (F:=OriginalF5) (Z:=OriginalZ5))
  simpa only [orderedSwap_map,original5List,originalAscending_numeric] using h

#print axioms oneLift_relabel
#print axioms supplied_classical_same_word
#print axioms supplied_quantum_same_word
#print axioms supplied_classical_same_matrix
#print axioms supplied_quantum_same_matrix
#print axioms supplied_classical_source_runtime
#print axioms supplied_quantum_source_runtime
end SixBirdsBH.Decoding.RuntimeInput
