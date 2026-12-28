import SixBirdsBH.Closure.Smoothness.TrainLogDet

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.CompactReader
open Filter Set Real Matrix
open scoped Topology BigOperators
set_option maxHeartbeats 1200000

open Module
open scoped InnerProductSpace RealInnerProductSpace
variable {ι : Type*} [Fintype ι]
  {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {v : ι → E} {C : ℝ}

def Frame (v : ι → E) (C : ℝ) :=
  ∀ x : E, (∑ i, (inner ℝ (v i) x)^2) ≤ C*‖x‖^2

namespace Frame

theorem finite [FiniteDimensional ℝ F] (h : Frame v C)
    (T : E →ₗ[ℝ] F) {κ : Type*} [Fintype κ] (b : OrthonormalBasis κ ℝ E) :
    (∑ i, ‖T (v i)‖^2) ≤ C*(∑ j, ‖T (b j)‖^2) := by
  let e := stdOrthonormalBasis ℝ F
  have he (w : F) : ‖w‖^2 = ∑ k, (inner ℝ w (e k))^2 := (e.sum_sq_inner_left w).symm
  simp_rw [he,← LinearMap.adjoint_inner_right]
  rw [Finset.sum_comm,Finset.sum_comm (s:=Finset.univ (α:=κ)),Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [b.sum_sq_inner_right]
  exact h _

theorem lift (h : Frame v C) (T : E →ₗ[ℝ] F)
    {κ : Type*} [Fintype κ] (b : OrthonormalBasis κ ℝ E) :
    (∑ i, ‖T (v i)‖^2) ≤ C*(∑ j, ‖T (b j)‖^2) := by
  haveI := FiniteDimensional.of_surjective T.rangeRestrict (by
    rintro ⟨y,x,rfl⟩
    exact ⟨x,rfl⟩)
  exact h.finite T.rangeRestrict b

theorem project (h : Frame v C) (S : Submodule ℝ E) :
    Frame (fun i => S.orthogonalProjection (v i)) C := by
  intro x
  simp_rw [Submodule.inner_orthogonalProjection_eq_of_mem_right]
  exact h x.val

theorem part (h : Frame v C) (T : E →ₗ[ℝ] F) (S : Submodule ℝ E) :
    (∑ i, ‖T (S.starProjection (v i))‖^2) ≤
    C*(∑ j, ‖T ((stdOrthonormalBasis ℝ S j : S) : E)‖^2) :=
  (h.project S).lift (T.comp S.subtype) (stdOrthonormalBasis ℝ S)

end Frame

#print axioms Frame.finite
#print axioms Frame.lift
#print axioms Frame.project
#print axioms Frame.part
end SixBirdsBH.Closure.Smoothness.CompactReader
