import SixBirdsBH.Evaporation.OriginalCircuitReturn.Entropy
import SixBirdsBH.Access.PhaseSource
import SixBirdsBH.Evaporation.Packed.Conjugation
import SixBirdsBH.Closure.Translation.EntropyLaw

/-! The literal six-qubit perfect-tensor encoder in the ORIGINAL n4,m=k1
source and LegalSchedule. No entropy array is an input record: conditional
entropies below reduce the original production words by the proved packed
rank theorem. The eight full SIGNED Pauli conjugations are also earned by
kernel computation and the owned packed-to-matrix interpretation theorem.

This is a new finite code, not the existing Y-graph/rainbow geometry. No
continuum or physical-clock interpretation is installed. Compiler checking
is intentionally owned by the primary agent; this file adds no axioms. -/
noncomputable section
open scoped BigOperators Matrix Kronecker

namespace SixBirdsBH.Replica.PerfectTensor.OriginalSource
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Access
open SixBirdsBH.Prediction SixBirdsBH.Information
open SixBirdsBH.Evaporation.CanonicalPreparation
open SixBirdsBH.Evaporation.OriginalCircuitReturn
open SixBirdsBH.Closure.Translation

attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 12000000
set_option maxRecDepth 50000

def order : Fin 4 ≃ Fin 4 := Equiv.refl _

/-- Execution order, first listed gate first; exactly the frozen JSON word. -/
def word : List (CliffordGate (Fin 4)) :=
  [.single .x 3, .cx 3 2 (by decide), .single .h 3, .single .s 3,
   .single .h 2, .single .s 2, .single .x 1, .cx 1 3 (by decide),
   .single .h 3, .cx 1 2 (by decide), .single .h 2, .cx 3 1 (by decide),
   .cx 2 1 (by decide), .single .h 2, .single .h 1, .single .x 0,
   .single .z 0, .cx 0 3 (by decide), .single .s 3, .cx 0 1 (by decide),
   .single .h 1, .single .s 0, .cx 2 0 (by decide), .cx 1 0 (by decide),
   .single .h 2, .single .s 2, .single .h 0, .single .s 0]

def schedule : LegalSchedule order := firstSchedule order word

theorem word_length : word.length=28 := by decide

/-- Raw signed XZ rows, ordered X0,Z0,X1,Z1,X2,Z2,X3,Z3. -/
def inputAxis (j : Fin 8) : PackedConjugation.PackedPauli :=
  ![⟨1,0,0⟩,⟨0,1,0⟩,⟨2,0,0⟩,⟨0,2,0⟩,
    ⟨4,0,0⟩,⟨0,4,0⟩,⟨8,0,0⟩,⟨0,8,0⟩] j

/-- These phases are in i^p X^x Z^z convention, including BOTH Y signs.
The strings are -XIYY,-YZYI,IXZZ,XIXZ,IYXZ,XZZX,IIYY,YXXY. -/
def outputAxis (j : Fin 8) : PackedConjugation.PackedPauli :=
  ![⟨13,12,0⟩,⟨5,7,0⟩,⟨2,12,0⟩,⟨5,8,0⟩,
    ⟨6,10,1⟩,⟨9,6,0⟩,⟨12,12,2⟩,⟨15,9,2⟩] j

/-- All finite arithmetic is ordinary kernel reduction, not native_decide. -/
theorem signed_frame (j : Fin 8) :
    PackedConjugation.after word (inputAxis j)=outputAxis j := by
  fin_cases j <;> decide

/-- Complete signed MATRIX conjugation, not merely symplectic labels. -/
theorem signed_frame_matrix (j : Fin 8) :
    cliffordCircuitMatrix word * (PackedConjugation.decode 4 (inputAxis j)).matrix *
        (cliffordCircuitMatrix word)ᴴ =
      (PackedConjugation.decode 4 (outputAxis j)).matrix := by
  rw [PackedConjugation.after_matrix,signed_frame]

theorem word_isClifford : IsWireClifford (cliffordCircuitMatrix word) :=
  cliffordCircuit_isClifford word

theorem compiled_literal (t : ℕ) :
    schedule.compiled t=if t=0 then [] else word := by
  by_cases ht : t=0
  · simp [ht,LegalSchedule.compiled]
  · rw [if_neg ht]
    exact first_schedule_compiled_positive order word (by decide) t (by omega)

theorem cumulative_literal (t : ℕ) :
    schedule.cumulative t=if t=0 then 1 else cliffordCircuitMatrix word := by
  rw [← LegalSchedule.compiled_matrix,compiled_literal]
  split_ifs <;> rfl

theorem actual_masks (c : EvaporationClock 4) :
    radiationMask order c.val=![0,1,3,7,15] c := by
  fin_cases c <;> decide

/-- Arbitrary correlated external input; the source is not assumed Bell.
Every Ref/E_F wire is outside the physical word and is retained here. -/
theorem full_source_prefix (e : ℕ) (sigma : Density (Basis (Fin (4+e)))) (t : ℕ) :
    sigma.encode
        (cliffordCircuitMatrix (legalPrefix schedule t (by omega : 4≤4+e)))
        (cliffordCircuit_isClifford _).1 =
      (schedule.state (productSource (n:=4) (e:=e) (N:=4+e) rfl sigma) t).reindex
        ((sumBasisEquiv (Fin 4) (Fin e)).symm.trans
          (wireBasisEquiv (physicalEnvironmentChart 4 e (4+e) rfl))) := by
  exact legalPrefix_state schedule t rfl sigma

/-- Original D0,F1,blank2,blank3 and inaccessible Ref4 are literal slots. -/
theorem original_coordinates :
    (physicalChart 4 1 1 (by decide) (.inl (0 : Fin 1))).val=0 ∧
    (physicalChart 4 1 1 (by decide) (.inr (.inl (0 : Fin 1)))).val=1 ∧
    (physicalChart 4 1 1 (by decide) (.inr (.inr (0 : Fin 2)))).val=2 ∧
    (physicalChart 4 1 1 (by decide) (.inr (.inr (1 : Fin 2)))).val=3 ∧
    (quantumChart 4 1 1 (by decide) (.inl (.inr (0 : Fin 1)))).val=4 := by
  decide

abbrev ClassicalLabel := Fin 2 × Fin 2

def classicalInput (x : ClassicalLabel) :=
  OriginalCircuitReturn.classicalInput 4 1 1 (by decide) x.1.val x.2.val

def quantumInput (f : Fin 2) :=
  OriginalCircuitReturn.quantumInput 4 1 1 (by decide) f.val

theorem classical_production_valid (x : ClassicalLabel) :
    ProductionValid 4 1 1 x.1.val x.2.val false false := by
  have hd := x.1.isLt
  have hf := x.2.isLt
  norm_num [ProductionValid]

theorem quantum_production_valid (f : Fin 2) :
    ProductionValid 4 1 1 0 f.val true false := by
  have hf := f.isLt
  norm_num [ProductionValid]

/-- Exact ORIGINAL prepared-source rank: the output array is a theorem. -/
theorem classical_rank (x : ClassicalLabel) (c : EvaporationClock 4) :
    packedReadout (radiationMask order c.val)
      (numericClassical 4 1 1 (by decide)
        (fun q => x.1.val.testBit q.val) (fun q => x.2.val.testBit q.val) ++
        legalPrefix schedule c.val (le_refl 4)) = ![0,1,2,1,0] c := by
  rcases x with ⟨d,f⟩
  fin_cases d <;> fin_cases f <;> fin_cases c <;> decide

/-- Ref4 remains in the original complement when taking this rank. -/
theorem quantum_rank (f : Fin 2) (c : EvaporationClock 4) :
    packedReadout (radiationMask order c.val)
      (numericQuantum 4 1 1 (by decide) (fun q => f.val.testBit q.val) ++
        legalPrefix schedule c.val (by decide : 4≤5)) = ![0,1,2,2,1] c := by
  fin_cases f <;> fin_cases c <;> decide

theorem classical_entropy (x : ClassicalLabel) (c : EvaporationClock 4) :
    schedule.entropy (classicalInput x) c.val=(![0,1,2,1,0] c : ℕ) := by
  unfold classicalInput
  rw [original_classical_entropy (classical_production_valid x)]
  exact_mod_cast classical_rank x c

theorem quantum_entropy (f : Fin 2) (c : EvaporationClock 4) :
    schedule.entropy (quantumInput f) c.val=(![0,1,2,2,1] c : ℕ) := by
  unfold quantumInput
  rw [original_quantum_entropy (quantum_production_valid f)]
  exact_mod_cast quantum_rank f c

theorem classical_tropical (x : ClassicalLabel) (c : EvaporationClock 4) :
    schedule.entropy (classicalInput x) c.val=(min c.val (4-c.val) : ℕ) := by
  rw [classical_entropy]
  fin_cases c <;> norm_num

theorem quantum_tropical (f : Fin 2) (c : EvaporationClock 4) :
    schedule.entropy (quantumInput f) c.val=(min c.val (4-c.val+1) : ℕ) := by
  rw [quantum_entropy]
  fin_cases c <;> norm_num

def classicalCoordinate (c : EvaporationClock 4) : EntropyGrid 4 :=
  ⟨min c.val (4-c.val),by omega⟩
def quantumCoordinate (c : EvaporationClock 4) : EntropyGrid 4 :=
  ⟨min c.val (4-c.val+1),by have := c.isLt; omega⟩

theorem classical_index (x : ClassicalLabel) (c : EvaporationClock 4) :
    entropyIndex 4 (schedule.entropy (classicalInput x) c.val)=classicalCoordinate c := by
  apply Fin.ext
  rw [classical_tropical]
  exact entropyIndex_nat 4 _ (min_le_of_right_le (Nat.sub_le _ _))

theorem quantum_index (f : Fin 2) (c : EvaporationClock 4) :
    entropyIndex 4 (schedule.entropy (quantumInput f) c.val)=quantumCoordinate c := by
  apply Fin.ext
  rw [quantum_tropical]
  exact entropyIndex_nat 4 _ ((Nat.min_le_left _ _).trans (Nat.le_of_lt_succ c.isLt))

/-- Derived actual statistical observations on clock AND retained catalogue. -/
theorem classical_observation (x : EvaporationClock 4 × ClassicalLabel) :
    EntropyLaw.observation schedule classicalInput x=(x.1,classicalCoordinate x.1) := by
  apply Prod.ext
  · rfl
  · exact classical_index x.2 x.1

theorem quantum_observation (x : EvaporationClock 4 × Fin 2) :
    EntropyLaw.observation schedule quantumInput x=(x.1,quantumCoordinate x.1) := by
  apply Prod.ext
  · rfl
  · exact quantum_index x.2 x.1

theorem classical_next (x : EvaporationClock 4 × ClassicalLabel) :
    EntropyLaw.observation schedule classicalInput (scheduleMicroNext x)=
      islandNext 0 (EntropyLaw.observation schedule classicalInput x) := by
  rw [classical_observation,classical_observation]
  rcases x with ⟨c,⟨d,f⟩⟩
  fin_cases c <;> fin_cases d <;> fin_cases f <;> decide

theorem quantum_next (x : EvaporationClock 4 × Fin 2) :
    EntropyLaw.observation schedule quantumInput (scheduleMicroNext x)=
      islandNext 1 (EntropyLaw.observation schedule quantumInput x) := by
  rw [quantum_observation,quantum_observation]
  rcases x with ⟨c,f⟩
  fin_cases c <;> fin_cases f <;> decide

/-- Every joint prior, including clock/catalog correlations, is covered.
The original supported rows are computed posterior laws, not source fields. -/
theorem classical_law_zero (mu : FiniteLaw (EvaporationClock 4 × ClassicalLabel)) :
    EntropyLaw.lawError schedule classicalInput mu (islandKernel 0)=0 :=
  (EntropyLaw.island_zero_iff _ _ mu 0).mpr (fun x _=>classical_next x)

theorem quantum_law_zero (mu : FiniteLaw (EvaporationClock 4 × Fin 2)) :
    EntropyLaw.lawError schedule quantumInput mu (islandKernel 1)=0 :=
  (EntropyLaw.island_zero_iff _ _ mu 1).mpr (fun x _=>quantum_next x)

theorem classical_supported_row
    (mu : FiniteLaw (EvaporationClock 4 × ClassicalLabel)) (y : GridState 4)
    (hy : 0<(mu.push (EntropyLaw.observation schedule classicalInput)).mass y) :
    EntropyLaw.trueRows schedule classicalInput mu y=islandKernel 0 y :=
  (EntropyLaw.law_zero_iff _ _ mu _).mp (classical_law_zero mu) y hy

theorem quantum_supported_row (mu : FiniteLaw (EvaporationClock 4 × Fin 2))
    (y : GridState 4)
    (hy : 0<(mu.push (EntropyLaw.observation schedule quantumInput)).mass y) :
    EntropyLaw.trueRows schedule quantumInput mu y=islandKernel 1 y :=
  (EntropyLaw.law_zero_iff _ _ mu _).mp (quantum_law_zero mu) y hy

theorem classical_hiddenness_zero
    (mu : FiniteLaw (EvaporationClock 4 × ClassicalLabel)) :
    EntropyLaw.hiddenness schedule classicalInput mu=0 := by
  apply (EntropyLaw.hiddenness_zero_iff _ _ mu).mpr
  intro x z _ _ he
  rw [classical_next,classical_next,he]

theorem quantum_hiddenness_zero (mu : FiniteLaw (EvaporationClock 4 × Fin 2)) :
    EntropyLaw.hiddenness schedule quantumInput mu=0 := by
  apply (EntropyLaw.hiddenness_zero_iff _ _ mu).mpr
  intro x z _ _ he
  rw [quantum_next,quantum_next,he]

#print axioms signed_frame
#print axioms signed_frame_matrix
#print axioms full_source_prefix
#print axioms classical_entropy
#print axioms quantum_entropy
#print axioms classical_supported_row
#print axioms quantum_supported_row
#print axioms classical_hiddenness_zero
#print axioms quantum_hiddenness_zero

end SixBirdsBH.Replica.PerfectTensor.OriginalSource
