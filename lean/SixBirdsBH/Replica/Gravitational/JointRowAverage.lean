import SixBirdsBH.Replica.Gravitational.JointRowProduct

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

abbrev Full (A R : C → Type*) (u : C) := A u ⊕ R u
abbrev enlarge (A : C → Type*) [∀ u, Fintype (A u)] [∀ u, DecidableEq (A u)]
    (W : Frames R) : Frames (Full A R) := fun i => spin (A i) (W i)
abbrev act (V : Frames (Full A R)) (W : Frames R) : Frames (Full A R) :=
  fun i => enlarge A W i * V i

theorem spin_cont : Continuous (spin J (I := I)) := by
  refine Continuous.subtype_mk ?_ _
  apply continuous_matrix
  rintro (i|i) (j|j) <;> simp only [fromBlocks_apply₁₁,fromBlocks_apply₁₂,
    fromBlocks_apply₂₁,fromBlocks_apply₂₂] <;> fun_prop

theorem act_cont : Continuous (Function.uncurry (act (A := A) (R := R))) := by
  apply continuous_pi
  intro i
  exact (spin_cont.comp ((continuous_apply i).comp continuous_snd)).mul
    ((continuous_apply i).comp continuous_fst)

theorem average {f : Frames (Full A R) → ℝ} (hf : Continuous f) :
    (∫ V, f V ∂joint (Full A R)) =
      ∫ V, ∫ W, f (act V W) ∂joint R ∂joint (Full A R) := by
  have hc : Continuous (Function.uncurry fun V W => f (act V W)) := hf.comp act_cont
  rw [integral_integral_swap_of_hasCompactSupport hc (HasCompactSupport.of_compactSpace _)]
  have he (W : Frames R) : (∫ V, f (act V W) ∂joint (Full A R)) =
      ∫ V, f V ∂joint (Full A R) := by
    have hh := shift (enlarge A W)
    exact (integral_map hh.measurable.aemeasurable hf.aestronglyMeasurable).symm.trans
      (by rw [hh.map_eq])
  simp only [he,integral_const,probReal_univ,one_smul]

#print axioms spin_cont
#print axioms act_cont
#print axioms average
end SixBirdsBH.Replica.Gravitational.Joint
