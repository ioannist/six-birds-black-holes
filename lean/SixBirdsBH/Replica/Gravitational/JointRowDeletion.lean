import SixBirdsBH.Replica.Gravitational.JointRowIntensity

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

variable (j : A v) (Q : ∀ u, Matrix (Full A R v) (Full A R u) ℂ)
variable {M D : ℝ}

abbrev meanPair (f : C → Frames (Full A R) → ℝ) (u w : C) :=
  ∫ V, f u V * f w V ∂joint (Full A R)
abbrev Z (u : C) := whole j (Q u)
abbrev S (u : C) := total j (Q u)
def missing (u w : C) := meanPair (Z j Q) u w - meanPair (S j Q) u w

omit [Fintype C] in
theorem ordered_total (u : C) (V : Frames (Full A R)) : S j Q u V ≤ Z j Q u V := by
  rw [Z,split]
  exact le_add_of_nonneg_left (loss_nn j Q V u)

theorem missing_nn (u w : C) : 0 ≤ missing j Q u w := by
  refine sub_nonneg.mpr (integral_mono ?_ ?_ ?_)
  · exact ((total_cont j (Q u)).mul (total_cont j (Q w))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  · exact ((whole_cont j (Q u)).mul (whole_cont j (Q w))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  · exact fun V => mul_le_mul (ordered_total j Q u V) (ordered_total j Q w V)
      (total_nn j Q V w) (whole_nn j Q V u)

theorem pair_sum {f : C → Frames (Full A R) → ℝ} (hc : ∀ u, Continuous (f u)) :
    (∑ u, ∑ w, meanPair f u w) = ∫ V, (∑ u, f u V)^2 ∂joint (Full A R) := by
  simp only [sq,Finset.sum_mul,Finset.mul_sum]
  have hi {g : Frames (Full A R) → ℝ} (hg : Continuous g) : Integrable g (joint (Full A R)) :=
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [Finset.sum_comm,integral_finset_sum Finset.univ (f := fun u V => ∑ w, f w V * f u V) (fun u _ => hi (continuous_finset_sum _ (fun w _ => (hc w).mul (hc u))))]
  exact Finset.sum_congr rfl fun u _ =>
    (integral_finset_sum _ (fun w _ => hi ((hc w).mul (hc u)))).symm

#print axioms ordered_total
#print axioms missing_nn
#print axioms pair_sum
end SixBirdsBH.Replica.Gravitational.Joint
