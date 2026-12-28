import SixBirdsBH.Limits.EarlyClassical.Incidence
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! UNCHECKED until focused receipt. Finite second-moment inequalities with
actual weights; source event applicability is NOT assumed by these lemmas. -/
noncomputable section
open scoped BigOperators
namespace SixBirdsBH.Limits.EarlyClassical
attribute [local instance] Classical.propDecidable
variable {T I : Type*} [Fintype T] [Fintype I] [DecidableEq I]

/-- Weighted Cauchy-Schwarz, using r²=f*g directly. No limiting law,
independence, nonempty target-pair law or Gaussian approximation is used. -/
theorem weighted_second_moment (μ : FiniteLaw T) (X : T→ℝ) (hX:∀x,0≤X x) :
    (∑x,μ.mass x*X x)^2≤eventMass μ (fun x=>0<X x)*(∑x,μ.mass x*(X x)^2) := by
  classical
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul Finset.univ
    (r:=fun x=>μ.mass x*X x) (f:=fun x=>if 0<X x then μ.mass x else 0)
    (g:=fun x=>μ.mass x*(X x)^2)
  · intro x _; split_ifs <;> first | exact μ.nonneg x | exact le_rfl
  · intro x _; exact mul_nonneg (μ.nonneg x) (sq_nonneg _)
  · intro x _
    by_cases hx:0<X x
    · simp only [if_pos hx]; ring
    · have hz : X x=0 := le_antisymm (le_of_not_gt hx) (hX x)
      simp [hz]

theorem weighted_second_moment_lower (μ : FiniteLaw T) (X : T→ℝ) (hX:∀x,0≤X x)
    (hp:0<∑x,μ.mass x*(X x)^2) :
    (∑x,μ.mass x*X x)^2/(∑x,μ.mass x*(X x)^2)≤eventMass μ (fun x=>0<X x) :=
  (div_le_iff₀ hp).mpr (weighted_second_moment μ X hX)

def eventCount (E : T→I→Prop) (x : T) : ℝ := ∑i,if E x i then 1 else 0

theorem eventCount_nonneg (E : T→I→Prop) (x : T) : 0≤eventCount E x := by
  unfold eventCount
  exact Finset.sum_nonneg (fun i _=>by split_ifs <;> norm_num)

theorem eventCount_mean (μ : FiniteLaw T) (E : T→I→Prop) (p : ℝ)
    (h:∀i,eventMass μ (fun x=>E x i)=p) :
    (∑x,μ.mass x*eventCount E x)=(Fintype.card I : ℝ)*p := by
  unfold eventCount
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have he (i : I) : (∑x,μ.mass x*(if E x i then (1 : ℝ) else 0))=p := by
    simpa only [eventMass,mul_ite,mul_one,mul_zero] using h i
  simp_rw [he]
  simp

theorem eventCount_second (μ : FiniteLaw T) (E : T→I→Prop) (p q : ℝ)
    (h1:∀i,eventMass μ (fun x=>E x i)=p)
    (h2:∀i j,i≠j→eventMass μ (fun x=>E x i ∧ E x j)=q) :
    (∑x,μ.mass x*(eventCount E x)^2)=
      (Fintype.card I : ℝ)*p+(Fintype.card I : ℝ)*((Fintype.card I : ℝ)-1)*q := by
  classical
  have hprod (x : T) (i j : I) :
      (if E x i then (1 : ℝ) else 0)*(if E x j then 1 else 0)=
        if E x i ∧ E x j then 1 else 0 := by
    by_cases hi:E x i <;> by_cases hj:E x j <;> simp [hi,hj]
  have hp (i j : I) : (∑x,μ.mass x*(if E x i ∧ E x j then (1 : ℝ) else 0))=
      if i=j then p else q := by
    have he : (∑x,μ.mass x*(if E x i ∧ E x j then (1 : ℝ) else 0))=
        eventMass μ (fun x=>E x i ∧ E x j) := by
      unfold eventMass
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx:E x i ∧ E x j <;> simp [hx]
    rw [he]
    by_cases h:i=j
    · subst j; simpa only [and_self,if_pos rfl] using h1 i
    · simpa only [if_neg h] using h2 i j h
  calc
    _=(∑i : I,∑j : I,∑x : T,μ.mass x*(if E x i ∧ E x j then (1 : ℝ) else 0)) := by
      unfold eventCount
      simp_rw [pow_two,Finset.sum_mul,Finset.mul_sum,hprod]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm
    _=(∑i : I,∑j : I,if i=j then p else q) := by simp_rw [hp]
    _=_ := by
      have he (i : I) : (∑j : I,if i=j then p else q)=p+((Fintype.card I : ℝ)-1)*q := by
        have hh (j : I) : (if i=j then p else q)=(if i=j then p-q else 0)+q := by
          by_cases h:i=j <;> simp [h] <;> ring
        simp_rw [hh]
        simp only [Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,if_true,
          Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
        ring
      simp_rw [he]
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      ring

#print axioms weighted_second_moment
#print axioms weighted_second_moment_lower
#print axioms eventCount_mean
#print axioms eventCount_second
end SixBirdsBH.Limits.EarlyClassical
