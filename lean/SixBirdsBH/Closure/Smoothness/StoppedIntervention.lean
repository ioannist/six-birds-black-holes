import SixBirdsBH.Closure.Smoothness.StoppedSelector
import SixBirdsBH.Closure.Smoothness.NormalProgrammeSight

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.StoppedSource
open scoped Matrix Kronecker Matrix.Norms.L2Operator InnerProductSpace
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Replica.Scrambling
open SixBirdsBH.Access SixBirdsBH.Recovery
open Filter
open scoped Topology
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1300000
variable {F R J : Type} [Fintype F] [DecidableEq F] [Fintype R] [DecidableEq R]
    [Fintype J] [DecidableEq J] {n m : ℕ} {d η τ t r : ℝ}

open SixBirdsBH.Instruments
open CompleteSuffix NormalRecordPrices ReadoutReplacements
  CompletedFlaggedBell GroupedBellRecords FilteredPortSource MatchedPortReadouts
  InstalledReadouts NormalProgramme
open SixBirdsBH.Closure.Approximate.SelectedEarlyEstimate
variable {C I O K : Type} [Fintype C] [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    [Fintype K] {N : ℕ}
open CoherentSelectorWord ControlledWordBounds

theorem together {A B : CMatrix I I} {X Y : CMatrix J J}
    (h : Close A B d) (k : Close X Y η) :
    Close (A ⊗ₖ X) (B ⊗ₖ Y) (d+η) := by
  refine ⟨Matrix.mem_unitaryGroup_iff'.mpr (local_product_isometry _ _
    (Matrix.mem_unitaryGroup_iff'.mp h.actual) (Matrix.mem_unitaryGroup_iff'.mp k.actual)),
    Matrix.mem_unitaryGroup_iff'.mpr (local_product_isometry _ _
    (Matrix.mem_unitaryGroup_iff'.mp h.ideal) (Matrix.mem_unitaryGroup_iff'.mp k.ideal)),?_⟩
  have he : A ⊗ₖ X - B ⊗ₖ Y = (A-B) ⊗ₖ X + B ⊗ₖ (X-Y) := by
    ext i j
    simp [Matrix.kroneckerMap_apply,mul_sub,sub_mul]
  rw [he]
  refine (norm_add_le _ _).trans (add_le_add ((matrix_kronecker_opNorm_le _ _).trans ?_)
    ((matrix_kronecker_opNorm_le _ _).trans ?_))
  · exact (mul_le_of_le_one_right (norm_nonneg _)
      (matrix_unitary_norm_le_one ⟨X,k.actual⟩)).trans h.dist
  · exact (mul_le_of_le_one_left (norm_nonneg _)
      (matrix_unitary_norm_le_one ⟨B,h.ideal⟩)).trans k.dist

abbrev Spin (N : ℕ) := Qubit × Fin (N+1)
def block (N : ℕ) (g : ℕ → CMatrix Qubit Qubit) : CMatrix (Spin N) (Spin N) :=
  Matrix.blockDiagonal fun n => g n.val

def pair (n m : ℕ) (g : ℕ → CMatrix Qubit Qubit) := block n g ⊗ₖ block m g

/-- The suffix can perform arbitrary subsequent operations including
both conditional exchanges, corrections and both failed branches.
No product assumption on the actual input or hidden state. -/
theorem branches (n m : ℕ) (ρ : Density (R × (Spin n × Spin m)))
    (M : Instrument (R × (Spin n × Spin m)) O C K) :
    halfDistance (deliver M (JointWordErrors.act ρ (pair n m control)))
      (deliver M (JointWordErrors.act ρ (pair n m flags))) ≤ Real.pi/1000 :=
  (reference M ρ (together (filtered n) (filtered m))).trans (by linarith)

structure Trial (O : Type) [Fintype O] [DecidableEq O] (n : ℕ) where
  env : Type
  privateLabels : Type
  fe : Fintype env
  fk : Fintype privateLabels
  de : DecidableEq env
  state : @Density (env × (Spin n × Spin n)) (by letI := fe; infer_instance)
  rest : @Instrument (env × (Spin n × Spin n)) O Unit privateLabels
    (by letI := fe; infer_instance) (by letI := de; infer_instance) _ _ fk

def Trial.after (t : Trial O n) (g : ℕ → CMatrix Qubit Qubit) :=
  letI := t.fe
  letI := t.fk
  letI := t.de
  deliver t.rest (JointWordErrors.act t.state (pair n n g))

theorem trial_price (t : Trial O n) :
    halfDistance (t.after control) (t.after flags) ≤ Real.pi/1000 :=
  letI := t.fe
  letI := t.fk
  letI := t.de
  branches n n t.state t.rest

#print axioms together
#print axioms block
#print axioms pair
#print axioms branches
#print axioms Trial
#print axioms Trial.after
#print axioms trial_price
end SixBirdsBH.Closure.Smoothness.StoppedSource
