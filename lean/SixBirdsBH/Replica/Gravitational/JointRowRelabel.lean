import SixBirdsBH.Replica.Gravitational.JointRowWeights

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

def labelU (f : J ≃ I) : U I →* U J where
  toFun V := ⟨V.val.submatrix f f, by
    rw [Matrix.mem_unitaryGroup_iff,Matrix.star_eq_conjTranspose,conjTranspose_submatrix,
      submatrix_mul_equiv,show V.val * V.valᴴ = 1 from V.property.2]
    ext a b
    simp [Matrix.one_apply]⟩
  map_one' := by
    apply Subtype.ext
    change (1 : Matrix I I ℂ).submatrix f f = 1
    ext a b
    simp [Matrix.one_apply]
  map_mul' V W := Subtype.ext (submatrix_mul_equiv V.val W.val f f f).symm

theorem label_left (f : J ≃ I) (V : U I) : labelU f.symm (labelU f V) = V := by
  apply Subtype.ext
  change (V.val.submatrix f f).submatrix f.symm f.symm = _
  ext i k
  simp

theorem cont_label (f : J ≃ I) : Continuous (labelU f) := by
  apply Continuous.subtype_mk
  exact continuous_matrix fun i k => continuous_subtype_val.matrix_elem (f i) (f k)

theorem label_preserves (f : J ≃ I) :
    MeasurePreserving (labelU f) frameHaar frameHaar := by
  have he : Function.Surjective (labelU f) :=
    fun W => ⟨labelU f.symm W, label_left f.symm W⟩
  have hc := cont_label f
  let μ := frameHaar.map (labelU f)
  haveI : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map hc.measurable.aemeasurable
  haveI : IsHaarMeasure μ :=
    isHaarMeasure_map_of_isFiniteMeasure frameHaar (labelU f) hc he
  exact ⟨hc.measurable,isHaarMeasure_eq_of_isProbabilityMeasure μ _⟩

#print axioms labelU
#print axioms label_left
#print axioms cont_label
#print axioms label_preserves
end SixBirdsBH.Replica.Gravitational.Joint
