import SixBirdsBH.Replica.Gravitational.JointRowStabilizer
import Mathlib.Probability.Independence.Integration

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

abbrev Frames (E : C → Type*) [∀ u, Fintype (E u)] [∀ u, DecidableEq (E u)] :=
  ∀ u, U (E u)
abbrev joint (E : C → Type*) [∀ u, Fintype (E u)] [∀ u, DecidableEq (E u)] :=
  Measure.pi (fun u => frameHaar (I := E u))

theorem projected {M : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]
    {f : U (E u) → M} (hf : Continuous f) :
    (∫ V, f (V u) ∂joint E) = ∫ W, f W ∂frameHaar := by
  have he := measurePreserving_eval (fun u => frameHaar (I := E u)) u
  exact (integral_map he.measurable.aemeasurable hf.aestronglyMeasurable).symm.trans
    (by rw [he.map_eq])

theorem disjoint (hne : u ≠ w)
    {f : U (E u) → ℝ} {g : U (E w) → ℝ} (hf : Continuous f) (hg : Continuous g) :
    (∫ V, f (V u) * g (V w) ∂joint E) =
      (∫ W, f W ∂frameHaar) * (∫ W, g W ∂frameHaar) := by
  have hi := ProbabilityTheory.iIndepFun_pi (μ := fun i => frameHaar (I := E i))
    (X := fun i => id) (fun _ => measurable_id.aemeasurable)
  have he := (hi.indepFun hne).integral_fun_comp_mul_comp
    (measurable_pi_apply u).aemeasurable (measurable_pi_apply w).aemeasurable
    hf.aestronglyMeasurable hg.aestronglyMeasurable
  exact he.trans (congrArg₂ (· * ·) (projected hf) (projected hg))

theorem shift (W : Frames E) :
    MeasurePreserving (fun V : Frames E => fun u => W u * V u) (joint E) (joint E) :=
  measurePreserving_pi _ _ (f := fun u V => W u * V)
    (fun u => measurePreserving_mul_left frameHaar (W u))

#print axioms projected
#print axioms disjoint
#print axioms shift
end SixBirdsBH.Replica.Gravitational.Joint
