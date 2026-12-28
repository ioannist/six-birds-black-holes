import SixBirdsBH.Replica.Gravitational.JointRowAverage

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.Joint
open Matrix Filter MeasureTheory MeasureTheory.Measure SixBirdsBH.Replica.Scrambling
open scoped BigOperators Matrix Topology ComplexConjugate Matrix.Norms.L2Operator
set_option maxHeartbeats 650000


local instance {I : Type*} : MeasurableSpace (Matrix I I ℂ) := borel _
local instance {I : Type*} : BorelSpace (Matrix I I ℂ) := ⟨rfl⟩
local instance {I : Type*} [Fintype I] [DecidableEq I] :
    CompactSpace (Matrix.unitaryGroup I ℂ) := matrixUnitary_compact
local instance {I : Type*} [Fintype I] [DecidableEq I] :
    IsProbabilityMeasure (frameHaar (I := I)) := isProbabilityMeasure_frameHaar
local instance {I : Type*} [Fintype I] [DecidableEq I] :
    IsHaarMeasure (frameHaar (I := I)) := by unfold frameHaar; infer_instance

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

variable {C : Type*} [Fintype C]
variable {E A R : C → Type*} [∀ u, Fintype (E u)] [∀ u, DecidableEq (E u)]
  [∀ u, Fintype (A u)] [∀ u, DecidableEq (A u)]
  [∀ u, Fintype (R u)] [∀ u, DecidableEq (R u)]
variable {u v w : C}

variable (j : A v) (Q : Matrix (Full A R v) (Full A R u) ℂ)
  (P : Matrix (Full A R v) (Full A R w) ℂ)

def block (Q : Matrix (Full A R v) (Full A R u) ℂ) (V : Frames (Full A R)) :=
  (V v).val * Q * (V u).valᴴ

def vec (V : Frames (Full A R)) (i : R u) := block Q V (.inl j) (.inr i)
def entry (i : R u) (V : Frames (Full A R)) := Complex.normSq (vec j Q V i)
def total (V : Frames (Full A R)) := power (vec j Q V)

omit [Fintype C] in
theorem spin_row (V : Frames (Full A R)) (W : Frames R) (k : Full A R u) :
    block Q (act V W) (.inl j) k =
     (block Q V * (spin (A u) (W u)).valᴴ) (.inl j) k := by
  change (((spin (A v) (W v) * V v).val * Q) *
    ((spin (A u) (W u)).val * (V u).val)ᴴ) (.inl j) k = _
  rw [conjTranspose_mul,block]
  simp only [Matrix.mul_assoc]
  simp only [Matrix.mul_apply,fixes]

omit [Fintype C] in
theorem spin_entry (i : R u) (V : Frames (Full A R)) (W : Frames R) :
    entry j Q i (act V W) = beam (vec j Q V) i (W u) := by
  unfold entry vec
  rw [spin_row,rotates];rfl

omit [Fintype C] in
theorem entry_cont (i : R u) : Continuous (entry j Q i) := by
  unfold entry vec block
  fun_prop

omit [Fintype C] in
theorem total_cont : Continuous (total j Q) := by
  unfold total power
  exact continuous_finset_sum _ (fun i _ => entry_cont j Q i)

theorem beam_cont (x : I → ℂ) (i : I) : Continuous (beam x i) := by
  unfold beam
  exact Complex.continuous_normSq.comp (continuous_finset_sum _ (fun k _ => continuous_const.mul (continuous_subtype_val.matrix_elem k i)))

#print axioms spin_row
#print axioms spin_entry
#print axioms entry_cont
#print axioms total_cont
#print axioms beam_cont
end SixBirdsBH.Replica.Gravitational.Joint
