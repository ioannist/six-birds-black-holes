import SixBirdsBH.Closure.Smoothness.RetimedRotatingBlock

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.NarrowStation
set_option maxHeartbeats 1050000
open scoped Matrix Kronecker Topology
open Filter
namespace Source
variable {A : Type*} [Ring A] [Algebra ℂ A]
variable {P F G Z : A}

open SixBirdsQGGR SixBirdsBH.Evaporation WholeRadiationChart
open TaggedRadiationContact OccupiedContact
open scoped Matrix.Norms.Operator
set_option synthInstance.maxSize 1500
variable {R I J : Type} [Fintype R] [DecidableEq R] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J]

variable (n : ℕ) (f : Qubit)
theorem ready_column (v : Pair n) :
    (WholeRadiationChart.signal n).V v 1 =
      if v = support n 2 then 1 else 0 := by
  change (basisEncoding (support n) * logical) v 1 = _
  rw [Matrix.mul_apply,Finset.sum_eq_single (2:Fin 3)]
  · simp [logical,basisEncoding]
  · intro j _ hj
    simp [logical,hj]
  · simp

theorem at_ready (O : Square (Pair n)) :
    ((WholeRadiationChart.signal n).Vᴴ * O * (WholeRadiationChart.signal n).V) 1 1 =
    O (support n 2) (support n 2) := by
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,ready_column]
  simp [mul_ite,ite_mul,apply_ite]

theorem spare_rail (O : Square (Pair n)) :
    (memory n).Vᴴ * rail n O * (memory n).V =
      O (support n 2) (support n 2) • (1 : Square Qubit) := by
  unfold memory
  rw [basisEncoding_compression]
  ext i j
  simp [fixed,rail,Matrix.kroneckerMap_apply,Matrix.one_apply,mul_ite]

theorem between_tags (O : Square (Pair n)) :
    (source n f).Vᴴ * rail n O * (memory n).V = 0 ∧
    (memory n).Vᴴ * rail n O * (source n f).V = 0 := by
  have hh (O : Square (Pair n)) :
      (basisEncoding (raw n f))ᴴ * rail n O * basisEncoding (fixed n) = 0 := by
    ext x y
    rw [mul_basisEncoding]
    simp [Matrix.mul_apply,Matrix.conjTranspose_apply,basisEncoding,raw,fixed,rail,
      Matrix.kroneckerMap_apply,Matrix.one_apply,apply_ite,ite_mul]
    apply Finset.sum_eq_zero
    intro b _
    by_cases h : b = (x,f,false) <;> simp [h]
  have hw (O : Square (Pair n)) :
      (source n f).Vᴴ * rail n O * (memory n).V = 0 := by
    simp only [source,memory,Matrix.conjTranspose_mul,Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (basisEncoding (raw n f))ᴴ,hh,Matrix.mul_zero]
  refine ⟨hw _,?_⟩
  have he := congrArg Matrix.conjTranspose (hw Oᴴ)
  simpa only [rail,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,Matrix.conjTranspose_zero,
    Matrix.mul_assoc] using he

def transfer (θ : ℝ) : Frame Qubit (Stock n) := moving (memory n) (source n f) θ

/-- On the ready (3,3) stock the scalar is the same as on the
    final two-dimensional code. Hence it holds on the moving frame. -/
theorem at_transfer (θ : ℝ) (O : Square (Pair n)) (k : ℂ)
    (h : (WholeRadiationChart.signal n).Vᴴ * O * (WholeRadiationChart.signal n).V =
      k • (1 : Square Qubit)) :
    (transfer n f θ).Vᴴ * rail n O * (transfer n f θ).V = k • (1 : Square Qubit) := by
  have he : O (support n 2) (support n 2) = k := by
    rw [← at_ready n O,h]
    simp
  exact rotated_equal _ _ (backwards _ _ (disjoint n f)) θ _
    (between_tags n f O).2 (between_tags n f O).1 k (by rw [spare_rail,he])
    ((fresh n f O).trans h)
end Source

#print axioms Source.ready_column
#print axioms Source.at_ready
#print axioms Source.spare_rail
#print axioms Source.between_tags
#print axioms Source.at_transfer
end SixBirdsBH.Closure.Smoothness.NarrowStation
