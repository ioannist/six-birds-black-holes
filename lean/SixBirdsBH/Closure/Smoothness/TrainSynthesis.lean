import SixBirdsBH.Closure.Smoothness.TrainFrame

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

def Gram (v : ι → E) := ∀ i, ∑ j, |inner ℝ (v i) (v j)| ≤ 2

theorem pair_cost (x y z : ℝ) :
    2 * (x * (y * z)) ≤ x^2*|z| + y^2*|z| := by
  rcases le_total 0 z with h|h
  · rw [abs_of_nonneg h]
    nlinarith [mul_nonneg (sq_nonneg (x-y)) h]
  · rw [abs_of_nonpos h]
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (x+y)) h]

theorem Gram.estimate (h : Gram v) (a : ι → ℝ) :
    ‖∑ i, a i • v i‖^2 ≤ 2*∑ i, (a i)^2 := by
  let L (i j : ι) := a i^2*|inner ℝ (v i) (v j)|
  have hL : ∑ i, ∑ j, L i j ≤ 2*∑ i, (a i)^2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    unfold L
    rw [← Finset.mul_sum,mul_comm (2:ℝ)]
    exact mul_le_mul_of_nonneg_left (h i) (sq_nonneg _)
  have he (i j : ι) : 2*(a i*(a j*inner ℝ (v i) (v j))) ≤ L i j + L j i := by
    unfold L
    rw [real_inner_comm (v j) (v i)]
    exact pair_cost _ _ _
  have hh := Finset.sum_le_sum (s:=Finset.univ)
    (fun i _ => Finset.sum_le_sum (s:=Finset.univ) (fun j _ => he i j))
  simp_rw [← Finset.mul_sum,Finset.sum_add_distrib] at hh
  rw [Finset.sum_comm (f:=fun i j => L j i)] at hh
  rw [← real_inner_self_eq_norm_sq]
  simp_rw [sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right]
  simp_rw [Finset.mul_sum] at hh ⊢
  simp_rw [← Finset.mul_sum] at hh ⊢
  linarith

theorem Gram.frame (h : Gram v) : Frame v 2 := by
  intro x
  let a := fun i => inner ℝ (v i) x
  have ht := sq_nonneg ‖(∑ i, a i • v i) - (2:ℝ) • x‖
  rw [norm_sub_sq_real,real_inner_smul_right,sum_inner,norm_smul,Real.norm_of_nonneg
    (by norm_num : (0:ℝ) ≤ 2)] at ht
  have he : (∑ i, inner ℝ (a i • v i) x) = ∑ i, (a i)^2 := by
    simp [real_inner_smul_left,a,sq]
  rw [he] at ht
  change (∑ i, (a i)^2) ≤ 2*‖x‖^2
  linarith [h.estimate a]

#print axioms pair_cost
#print axioms Gram.estimate
#print axioms Gram.frame
end SixBirdsBH.Closure.Smoothness.CompactReader
