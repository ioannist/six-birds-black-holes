import SixBirdsBH.Evaporation.GeometricFrontier.Original5
import SixBirdsBH.Evaporation.GeometricFrontier.Families5

noncomputable section
open scoped BigOperators Matrix Kronecker
set_option maxHeartbeats 2000000
namespace SixBirdsBH.Evaporation.GeometricFrontier
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Prediction

/-- A literal gate/brickwork prefix kernel, independent of a schedule compiler. -/
def wordKernel5 (w : List (CliffordGate (Fin 5))) : CMatrix (Basis (Fin 5)) PairSpace :=
  cliffordCircuitMatrix w * zeroBlankInclusion5

theorem gate_kernel_compiled5 (w0 w1 w2 w3 : List (CliffordGate Bool)) (t : ℕ) :
    wordKernel5 (gatePrefix5 w0 w1 w2 w3 t) =
      cliffordCircuitMatrix ((gateSchedule5 w0 w1 w2 w3).compiled t) * zeroBlankInclusion5 := by
  rw [gate_compiled5]
  rfl

theorem brick_kernel_compiled5 (w0 w1 w2 w3 : List (CliffordGate Bool)) (t : ℕ) :
    wordKernel5 (brickPrefix5 w0 w1 w2 w3 t) =
      cliffordCircuitMatrix ((brickSchedule5 w0 w1 w2 w3).compiled t) * zeroBlankInclusion5 := by
  rw [brick_compiled5]
  rfl

variable {E : Type*} [Fintype E] [DecidableEq E]

def wordDensity5 (w : List (CliffordGate (Fin 5))) (σ : Density (PairSpace × Basis E)) :=
  (zeroBlankInput5 σ).encode (cliffordCircuitMatrix w ⊗ₖ (1 : CMatrix (Basis E) (Basis E)))
    (local_product_isometry _ 1 (cliffordCircuit_isClifford w).1 (by simp [IsEncoding]))

/-- A generic operator-to-density law; final families discharge h by their proved prefix equations. -/
theorem word_density_state5 (S : LegalSchedule (Equiv.refl (Fin 5))) (t : ℕ)
    (w : List (CliffordGate (Fin 5))) (h : cliffordCircuitMatrix w = S.cumulative t)
    (σ : Density (PairSpace × Basis E)) :
    wordDensity5 w σ = S.state (zeroBlankInput5 σ) t := by
  apply density_ext
  simp only [wordDensity5,LegalSchedule.state,Density.encode,h]

def gateDensity5 (w0 w1 w2 w3 : List (CliffordGate Bool)) (t : ℕ) (σ : Density (PairSpace × Basis E)) :=
  wordDensity5 (gatePrefix5 w0 w1 w2 w3 t) σ

def brickDensity5 (w0 w1 w2 w3 : List (CliffordGate Bool)) (t : ℕ) (σ : Density (PairSpace × Basis E)) :=
  wordDensity5 (brickPrefix5 w0 w1 w2 w3 t) σ

theorem gate_density_original_state5 (w0 w1 w2 w3 : List (CliffordGate Bool)) (t : ℕ)
    (σ : Density (PairSpace × Basis E)) :
    gateDensity5 w0 w1 w2 w3 t σ = (gateSchedule5 w0 w1 w2 w3).state (zeroBlankInput5 σ) t :=
  word_density_state5 _ _ _ (gate_operator5 _ _ _ _ _) σ

theorem brick_density_original_state5 (w0 w1 w2 w3 : List (CliffordGate Bool)) (t : ℕ)
    (σ : Density (PairSpace × Basis E)) :
    brickDensity5 w0 w1 w2 w3 t σ = (brickSchedule5 w0 w1 w2 w3).state (zeroBlankInput5 σ) t :=
  word_density_state5 _ _ _ (brick_operator5 _ _ _ _ _) σ

def originalGateSchedule5 (w0 w1 w2 w3 : List (CliffordGate Bool)) : LegalSchedule originalOrder5 :=
  pullNumericSchedule originalOrder5 (gateSchedule5 w0 w1 w2 w3)

def originalBrickSchedule5 (w0 w1 w2 w3 : List (CliffordGate Bool)) : LegalSchedule originalOrder5 :=
  pullNumericSchedule originalOrder5 (brickSchedule5 w0 w1 w2 w3)

theorem gate_original_classical5 (w0 w1 w2 w3 : List (CliffordGate Bool)) (t : ℕ)
    (d : OriginalD5 → Bool) (f : OriginalF5 → Bool) :
    gateDensity5 w0 w1 w2 w3 t (classicalDFInput5 d f) =
      ((originalGateSchedule5 w0 w1 w2 w3).state (classicalScheduleInitial (Z:=OriginalZ5) d f) t).reindex
        (originalNumericChart5 (Fin 0)) := by
  rw [gate_density_original_state5,classical_input_original5]
  exact (pull_state originalOrder5 (gateSchedule5 w0 w1 w2 w3) _ t).symm

theorem gate_original_quantum5 (w0 w1 w2 w3 : List (CliffordGate Bool)) (t : ℕ)
    (f : OriginalF5 → Bool) :
    gateDensity5 w0 w1 w2 w3 t (quantumDFInput5 f) =
      ((originalGateSchedule5 w0 w1 w2 w3).state (quantumScheduleInitial (D:=OriginalD5) (Z:=OriginalZ5) f) t).reindex
        (originalNumericChart5 OriginalD5) := by
  rw [gate_density_original_state5,quantum_input_original5]
  exact (pull_state originalOrder5 (gateSchedule5 w0 w1 w2 w3) _ t).symm

theorem gate_original_classical_purified5 (w0 w1 w2 w3 : List (CliffordGate Bool)) (t : ℕ)
    (d : OriginalD5 → Bool) :
    gateDensity5 w0 w1 w2 w3 t (classicalPurifiedDFInput5 d) =
      ((originalGateSchedule5 w0 w1 w2 w3).state (classicalFormationPurified (F:=OriginalF5) (Z:=OriginalZ5) d) t).reindex
        (originalNumericChart5 OriginalF5) := by
  rw [gate_density_original_state5,classical_purified_input_original5]
  exact (pull_state originalOrder5 (gateSchedule5 w0 w1 w2 w3) _ t).symm

theorem gate_original_coherent5 (w0 w1 w2 w3 : List (CliffordGate Bool)) (t : ℕ)
     :
    gateDensity5 w0 w1 w2 w3 t coherentDFInput5 =
      ((originalGateSchedule5 w0 w1 w2 w3).state (coherentInitial (D:=OriginalD5) (F:=OriginalF5) (Z:=OriginalZ5)) t).reindex
        (originalNumericChart5 (OriginalD5 ⊕ OriginalF5)) := by
  rw [gate_density_original_state5,coherent_input_original5]
  exact (pull_state originalOrder5 (gateSchedule5 w0 w1 w2 w3) _ t).symm

theorem brick_original_classical5 (w0 w1 w2 w3 : List (CliffordGate Bool)) (t : ℕ)
    (d : OriginalD5 → Bool) (f : OriginalF5 → Bool) :
    brickDensity5 w0 w1 w2 w3 t (classicalDFInput5 d f) =
      ((originalBrickSchedule5 w0 w1 w2 w3).state (classicalScheduleInitial (Z:=OriginalZ5) d f) t).reindex
        (originalNumericChart5 (Fin 0)) := by
  rw [brick_density_original_state5,classical_input_original5]
  exact (pull_state originalOrder5 (brickSchedule5 w0 w1 w2 w3) _ t).symm

theorem brick_original_quantum5 (w0 w1 w2 w3 : List (CliffordGate Bool)) (t : ℕ)
    (f : OriginalF5 → Bool) :
    brickDensity5 w0 w1 w2 w3 t (quantumDFInput5 f) =
      ((originalBrickSchedule5 w0 w1 w2 w3).state (quantumScheduleInitial (D:=OriginalD5) (Z:=OriginalZ5) f) t).reindex
        (originalNumericChart5 OriginalD5) := by
  rw [brick_density_original_state5,quantum_input_original5]
  exact (pull_state originalOrder5 (brickSchedule5 w0 w1 w2 w3) _ t).symm

theorem brick_original_classical_purified5 (w0 w1 w2 w3 : List (CliffordGate Bool)) (t : ℕ)
    (d : OriginalD5 → Bool) :
    brickDensity5 w0 w1 w2 w3 t (classicalPurifiedDFInput5 d) =
      ((originalBrickSchedule5 w0 w1 w2 w3).state (classicalFormationPurified (F:=OriginalF5) (Z:=OriginalZ5) d) t).reindex
        (originalNumericChart5 OriginalF5) := by
  rw [brick_density_original_state5,classical_purified_input_original5]
  exact (pull_state originalOrder5 (brickSchedule5 w0 w1 w2 w3) _ t).symm

theorem brick_original_coherent5 (w0 w1 w2 w3 : List (CliffordGate Bool)) (t : ℕ)
     :
    brickDensity5 w0 w1 w2 w3 t coherentDFInput5 =
      ((originalBrickSchedule5 w0 w1 w2 w3).state (coherentInitial (D:=OriginalD5) (F:=OriginalF5) (Z:=OriginalZ5)) t).reindex
        (originalNumericChart5 (OriginalD5 ⊕ OriginalF5)) := by
  rw [brick_density_original_state5,coherent_input_original5]
  exact (pull_state originalOrder5 (brickSchedule5 w0 w1 w2 w3) _ t).symm

theorem word_kernel5_isometry (w : List (CliffordGate (Fin 5))) : IsEncoding (wordKernel5 w) := by
  unfold IsEncoding wordKernel5
  rw [Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (cliffordCircuitMatrix w)ᴴ,
    (cliffordCircuit_isClifford w).1,Matrix.one_mul]
  exact zeroBlankInclusion5_isometry

/-- The literal model's full kernel acts on every input operator, including correlated E. -/
theorem word_density5_kernel (w : List (CliffordGate (Fin 5)))
    (σ : Density (PairSpace × Basis E)) :
    wordDensity5 w σ = σ.encode (wordKernel5 w ⊗ₖ (1 : CMatrix (Basis E) (Basis E)))
      (local_product_isometry _ 1 (word_kernel5_isometry w) (by simp [IsEncoding])) := by
  apply density_ext
  simp only [wordDensity5,zeroBlankInput5,wordKernel5,Density.encode]
  have hm : (cliffordCircuitMatrix w * zeroBlankInclusion5) ⊗ₖ (1 : CMatrix (Basis E) (Basis E)) =
      (cliffordCircuitMatrix w ⊗ₖ (1 : CMatrix (Basis E) (Basis E))) *
        (zeroBlankInclusion5 ⊗ₖ (1 : CMatrix (Basis E) (Basis E))) := by
    rw [← Matrix.mul_kronecker_mul,Matrix.one_mul]
  rw [hm,Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

#print axioms gate_kernel_compiled5
#print axioms brick_kernel_compiled5
#print axioms gate_density_original_state5
#print axioms brick_density_original_state5
#print axioms gate_original_classical5
#print axioms gate_original_quantum5
#print axioms gate_original_classical_purified5
#print axioms gate_original_coherent5
#print axioms brick_original_classical5
#print axioms brick_original_quantum5
#print axioms brick_original_classical_purified5
#print axioms brick_original_coherent5
#print axioms word_kernel5_isometry
#print axioms word_density5_kernel
end SixBirdsBH.Evaporation.GeometricFrontier
