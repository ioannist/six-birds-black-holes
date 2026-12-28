import SixBirdsBH.Replica.Gravitational.JointRowConditional

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.Joint
open Matrix Filter MeasureTheory MeasureTheory.Measure SixBirdsBH.Replica.Scrambling
open scoped BigOperators Matrix Topology ComplexConjugate Matrix.Norms.L2Operator
set_option maxHeartbeats 650000


open Real
variable {c D J₀ J L d M B Ω : ℝ}

/-- Dyadic refinement head at the actual fixed c>0. -/
def head (c D J₀ : ℝ) :=
  J₀ * (2 : ℝ)^⌈c * (⌈12 * log D/log (log D)⌉₊ : ℝ)/log 2⌉₊

theorem log_lower (hc : 0 < c) (hd : 1 < D) (h₀ : 1 ≤ J₀) :
    c * (12 * log D / log (log D)) ≤ log (head c D J₀) := by
  have ht : 0 < log 2 := log_pos (by norm_num)
  have he := (div_le_iff₀ ht).mp (Nat.le_ceil
    (c * (⌈12 * log D/log (log D)⌉₊ : ℝ)/log 2))
  rw [head, log_mul (by linarith : J₀ ≠ 0) (by positivity),log_pow]
  exact (mul_le_mul_of_nonneg_left (Nat.le_ceil _) hc.le).trans
    (he.trans (le_add_of_nonneg_left (log_nonneg h₀)))

theorem grows {T : Type*} {l : Filter T} {A : T → ℝ}
    (h : Tendsto A l atTop) (hc : 0 < c) :
    ∀ᶠ i in l, 1 < A i ∧ 1 ≤ log (log (A i)) ∧
      (log (log (A i)))^2 ≤ c * log (A i) ∧
      12 * log (log (A i)) ≤ log (A i) := by
  have hl := tendsto_log_atTop.comp (tendsto_log_atTop.comp h)
  have hx := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp hl
  have hm : 0 < min c (1/12) := by positivity
  filter_upwards [h.eventually (eventually_gt_atTop 1),
    hl.eventually (eventually_ge_atTop 1),hx.eventually (gt_mem_nhds hm)] with i hi hy ht
  change 1 ≤ log (log (A i)) at hy
  change log (log (A i)) ^ 2 * exp (-log (log (A i))) < _ at ht
  rw [exp_neg,exp_log (log_pos hi),←div_eq_mul_inv] at ht
  obtain ⟨hl,hr⟩ := lt_min_iff.mp ht
  exact ⟨hi,hy,((div_lt_iff₀ (log_pos hi)).mp hl).le,by
    nlinarith [(div_lt_iff₀ (log_pos hi)).mp hr]⟩

theorem log_head (hc : 0 < c) (hd : 1 < D) (h₀ : 1 ≤ J₀)
    (hy : 1 ≤ log (log D)) (hh : log (log D)^2 ≤ c*log D) :
    6 * log (log D) ≤ log (head c D J₀) := by
  refine le_trans ?_ (log_lower hc hd h₀)
  rw [←mul_div_assoc]
  apply (le_div_iff₀ (by linarith : 0 < log (log D))).mpr
  nlinarith

#print axioms head
#print axioms log_lower
#print axioms grows
#print axioms log_head
end SixBirdsBH.Replica.Gravitational.Joint
