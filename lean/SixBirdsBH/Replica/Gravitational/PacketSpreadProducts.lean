import SixBirdsBH.Replica.Gravitational.PacketSpreadChart

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.PacketSpread
open Matrix MeasureTheory Set Filter
open scoped ENNReal Topology Matrix BigOperators
set_option maxHeartbeats 1300000

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
namespace Chart
variable (A : Chart ι) (σ τ : Equiv.Perm ι)

def pair (x : ι → ℝ) := ∏ k, A.p (σ k) (x k)*A.p (τ k) (x k)

theorem pair_cont : Continuous (A.pair σ τ) := by
  apply continuous_finset_prod
  intro i _
  exact ((A.hp _).comp (continuous_apply i)).mul ((A.hp _).comp (continuous_apply i))

theorem pair_split (F : ι → ℝ → ℝ) :
    (∫ x, A.pair σ τ x * (∏ k, F k (x k)) ∂A.b.joint ι) =
      ∏ k, ∫ z, A.p (σ k) z*A.p (τ k) z*F k z ∂A.b.μ := by
  simp only [pair,← Finset.prod_mul_distrib]
  exact integral_fintype_prod_eq_prod (μ := fun _ => A.b.μ)
    (fun k z => A.p (σ k) z*A.p (τ k) z*F k z)

def step (i k : ι) (z : ℝ) := if k = i then A.dev (σ k) z else 1

theorem single (i : ι) (x : ι → ℝ) : ∏ k, A.step σ i k (x k) = A.dev (σ i) (x i) := by
  simp [step]

theorem enc (x : ι → ℝ) :
    A.statistic x - A.center = ∑ i, A.dev (σ i) (x i) := by
  unfold dev statistic center
  rw [Finset.sum_sub_distrib,Equiv.sum_comp σ A.m]

theorem centered_one (i : ι) :
    (∫ x, A.pair σ τ x * A.dev (σ i) (x i) ∂A.b.joint ι) = 0 := by
  simp_rw [← A.single σ i]
  rw [A.pair_split]
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  simp only [step,if_true]
  exact A.mark _ _

theorem cross {i j : ι} (h : i ≠ j) :
    (∫ x, A.pair σ τ x * (A.dev (σ i) (x i)*A.dev (σ j) (x j)) ∂A.b.joint ι) = 0 := by
  simp_rw [← A.single σ i,← A.single σ j,← Finset.prod_mul_distrib]
  rw [A.pair_split σ τ (fun k z => A.step σ i k z * A.step σ j k z)]
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  simp only [step,if_true,if_neg h,mul_one]
  exact A.mark _ _

theorem other (h : σ ≠ τ) (i : ι) : ∃ k, k ≠ i ∧ σ k ≠ τ k := by
  by_contra! hsame
  apply h
  ext j
  by_cases hj : j = i
  · subst j
    by_cases he : τ.symm (σ i) = i
    · exact (τ.symm_apply_eq.1 he)
    · have h' := hsame _ he
      rw [Equiv.apply_symm_apply] at h'
      exact (he (σ.injective h')).elim
  · exact hsame _ hj

theorem diagonal_pair (i : ι) :
    (∫ x, A.pair σ τ x * (A.dev (σ i) (x i)*A.dev (σ i) (x i)) ∂A.b.joint ι) =
      if σ = τ then A.price (σ i) else 0 := by
  simp_rw [← A.single σ i, ← Finset.prod_mul_distrib]
  rw [A.pair_split σ τ (fun k z => A.step σ i k z * A.step σ i k z)]
  split
  · rename_i h
    subst τ
    rw [Finset.prod_eq_single i]
    · simp [step,price,sq]
    · intro k _ h
      simp only [step,if_neg h,mul_one,A.one,if_true]
    · simp
  · rename_i h
    obtain ⟨k,hk,hne⟩ := other σ τ h i
    refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
    simp only [step,if_neg hk,mul_one,A.one,if_neg hne]

end Chart

#print axioms Chart.pair_cont
#print axioms Chart.pair_split
#print axioms Chart.single
#print axioms Chart.enc
#print axioms Chart.centered_one
#print axioms Chart.cross
#print axioms Chart.other
#print axioms Chart.diagonal_pair
end SixBirdsBH.Replica.Gravitational.PacketSpread
