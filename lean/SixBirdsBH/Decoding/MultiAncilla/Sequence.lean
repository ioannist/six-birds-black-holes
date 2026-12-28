import SixBirdsBH.Decoding.MultiAncilla.Lift
import SixBirdsBH.Decoding.ControlledPauli.Swap

/-! Actual all-control native word and the chronological intertwining law.
The later application must DERIVE its single-control hypotheses from the
checked signed frame/controlled-word theorems; no decoder conclusion is
installed in a record. -/
noncomputable section
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Decoding.MultiAncilla
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Decoding
open SixBirdsBH.Decoding.ControlledPauli

variable {W D : Type*} [Fintype W] [DecidableEq W] [Fintype D] [DecidableEq D]

def allPairWord (P Q : D → Pauli W) (ds : List D) : List (CliffordGate (W ⊕ D)) :=
  ds.flatMap (fun d => liftPairWord d (encodedSwapWord (P d) (Q d)))

theorem allPairWord_bound (P Q : D → Pauli W) (ds : List D) :
    (allPairWord P Q ds).length ≤ ds.length * (12 * Fintype.card W + 5) := by
  induction ds with
  | nil => simp [allPairWord]
  | cons d ds ih =>
      have hd := encodedSwapWord_bound (P d) (Q d)
      simp only [allPairWord, List.flatMap_cons, List.length_append,
        liftPairWord_length, List.length_cons, Nat.add_mul, Nat.one_mul] at ih ⊢
      omega

def decoderWord (P Q : D → Pauli W) : List (CliffordGate (W ⊕ D)) :=
  allPairWord P Q Finset.univ.toList

theorem decoderWord_bound (P Q : D → Pauli W) :
    (decoderWord P Q).length ≤ Fintype.card D * (12 * Fintype.card W + 5) := by
  simpa [decoderWord] using allPairWord_bound P Q Finset.univ.toList

def decoderProgram (P Q : D → Pauli W) : List (MultiInstruction (W ⊕ D)) :=
  gateInstructions ((decoderWord P Q).map ofCliffordGate)

theorem decoderProgram_bill (P Q : D → Pauli W) :
    multiGateCount (decoderProgram P Q) ≤ Fintype.card D * (12 * Fintype.card W + 5) ∧
    multiDepth (decoderProgram P Q) = (decoderWord P Q).length ∧
    multiMeasurementRounds (decoderProgram P Q) = 0 ∧
    multiTCount (decoderProgram P Q) = 0 := by
  have ht : ((decoderWord P Q).map (fun g => (ofCliffordGate g).tCost)).sum = 0 := by
    simp only [ofCliffordGate_no_T, List.map_const', List.sum_replicate, smul_zero]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [decoderProgram, gateInstructions_gateCount] using decoderWord_bound P Q
  · simp [decoderProgram, multiDepth, gateInstructions]
  · simp [decoderProgram, gateInstructions_measurementRounds]
  · simpa only [decoderProgram, gateInstructions_TCount, List.map_map,
      Function.comp_def] using ht

section Chronological
variable {I : Type*} [Fintype I] [DecidableEq I]

def chronological (U : D → CMatrix I I) : List D → CMatrix I I
  | [] => 1
  | d :: ds => chronological U ds * U d

theorem chronological_commutes (U : D → CMatrix I I) (A : CMatrix I I)
    (ds : List D) (h : ∀ d ∈ ds, U d * A = A * U d) :
    chronological U ds * A = A * chronological U ds := by
  induction ds with
  | nil => simp [chronological]
  | cons d ds ih =>
      have hd := h d (by simp)
      have hs := ih (fun e he => h e (by simp [he]))
      simp only [chronological]
      rw [Matrix.mul_assoc, hd, ← Matrix.mul_assoc, hs, Matrix.mul_assoc]

/-- A target is swapped exactly once; every preceding swap fixes its input
logical operator and every subsequent swap fixes its extracted output wire. -/
theorem chronological_extract (U P A : D → CMatrix I I)
    (hswap : ∀ d, U d * P d = A d * U d)
    (hinput : ∀ d e, d ≠ e → U d * P e = P e * U d)
    (houtput : ∀ d e, d ≠ e → U d * A e = A e * U d)
    (ds : List D) (hn : ds.Nodup) (d : D) (hd : d ∈ ds) :
    chronological U ds * P d = A d * chronological U ds := by
  induction ds with
  | nil => simp at hd
  | cons e es ih =>
      rcases List.nodup_cons.mp hn with ⟨hen, hes⟩
      simp only [List.mem_cons] at hd
      simp only [chronological]
      rcases hd with rfl | hd
      · have ho := chronological_commutes U (A d) es
          (fun e he => houtput e d (fun h => hen (h ▸ he)))
        rw [Matrix.mul_assoc, hswap, ← Matrix.mul_assoc, ho, Matrix.mul_assoc]
      · by_cases hed : e = d
        · exact (hen (hed.symm ▸ hd)).elim
        · rw [Matrix.mul_assoc, hinput e d hed, ← Matrix.mul_assoc,
            ih hes hd, Matrix.mul_assoc]

end Chronological

theorem allPairWord_matrix (P Q : D → Pauli W) (ds : List D) :
    cliffordCircuitMatrix (allPairWord P Q ds) =
      chronological (fun d => pairOperator d (cliffordCircuitMatrix (encodedSwapWord (P d) (Q d)))) ds := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
      simp only [allPairWord, List.flatMap_cons, cliffordCircuit_append,
        liftPairWord_matrix, chronological] at ih ⊢
      rw [ih]

end SixBirdsBH.Decoding.MultiAncilla

#print axioms SixBirdsBH.Decoding.MultiAncilla.decoderWord_bound
#print axioms SixBirdsBH.Decoding.MultiAncilla.decoderProgram_bill
#print axioms SixBirdsBH.Decoding.MultiAncilla.chronological_extract
#print axioms SixBirdsBH.Decoding.MultiAncilla.allPairWord_matrix
