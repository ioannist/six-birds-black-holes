import SixBirdsBH.Decoding.Memory.Positive

/-! Pairwise orthogonal normalized positive MEMORY states force a bound on
the actual Hilbert carrier dimension, not its matrix-space dimension and not
the rank of any individual density. One actual nonzero support column is
chosen per density; complex Euclidean orthogonality earns linear independence. -/
noncomputable section
open scoped BigOperators Matrix InnerProductSpace ComplexOrder
namespace SixBirdsBH.Decoding.Memory
open SixBirdsQGGR
variable {H : Type*} [Fintype H] [DecidableEq H]

theorem density_nonzero_column (ρ : Density H) :
    ∃j : H,(fun i => ρ.matrix i j)≠0 := by
  by_contra hn
  push_neg at hn
  have hz : ρ.matrix=0 := by
    ext i j
    exact congrFun (hn j) i
  have hh := ρ.trace_one
  rw [hz] at hh
  simp at hh

def supportColumn (ρ : Density H) : H := Classical.choose (density_nonzero_column ρ)
def supportVector (ρ : Density H) : EuclideanSpace ℂ H :=
  (EuclideanSpace.equiv H ℂ).symm (fun i => ρ.matrix i (supportColumn ρ))

theorem support_vector_nonzero (ρ : Density H) : supportVector ρ≠0 := by
  intro hz
  have hh := congrArg (fun v : EuclideanSpace ℂ H => fun i => v i) hz
  change (fun i => ρ.matrix i (supportColumn ρ))=0 at hh
  exact Classical.choose_spec (density_nonzero_column ρ) hh

/-- These are actual nonzero range vectors of the original densities. -/
theorem support_column_is_in_range (ρ : Density H) :
    (fun i => ρ.matrix i (supportColumn ρ))∈ρ.matrix.mulVecLin.range := by
  refine ⟨Pi.single (supportColumn ρ) 1,?_⟩
  exact Matrix.mulVec_single_one ρ.matrix (supportColumn ρ)

theorem support_vectors_orthogonal (ρ σ : Density H) (h : ρ.matrix*σ.matrix=0) :
    inner (𝕜 := ℂ) (supportVector ρ) (supportVector σ)=0 := by
  have hh : (ρ.matrixᴴ*σ.matrix) (supportColumn ρ) (supportColumn σ)=0 := by
    rw [ρ.positive.isHermitian.eq,h]
    rfl
  change (∑i,σ.matrix i (supportColumn σ)*star (ρ.matrix i (supportColumn ρ)))=0
  simpa only [Matrix.mul_apply,Matrix.conjTranspose_apply,mul_comm] using hh

/-- Any finite family, with no full-rank or pure-state premise. Trace one
supplies nonzero support even for mixed states. -/
theorem orthogonal_density_cardinality {L : Type*} [Fintype L]
    (μ : L → Density H) (ho : ∀x y,x≠y → (μ x).matrix*(μ y).matrix=0) :
    Fintype.card L≤Fintype.card H := by
  have hi : LinearIndependent ℂ (fun x => supportVector (μ x)) :=
    linearIndependent_of_ne_zero_of_inner_eq_zero
      (fun x => support_vector_nonzero (μ x))
      (fun x y hxy => support_vectors_orthogonal (μ x) (μ y) (ho x y hxy))
  simpa using hi.fintype_card_le_finrank

#print axioms density_nonzero_column
#print axioms support_vector_nonzero
#print axioms support_column_is_in_range
#print axioms support_vectors_orthogonal
#print axioms orthogonal_density_cardinality
end SixBirdsBH.Decoding.Memory
