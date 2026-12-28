import SixBirdsBH.Replica.Gravitational.BohrKernelAndMomentReturn

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.RecordKernel
open Matrix Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix BigOperators Matrix.Norms.L2Operator
set_option maxHeartbeats 320000
open scoped ComplexOrder MatrixOrder
variable {W I : Type*} [MeasurableSpace W] [Fintype I] [DecidableEq I]
variable {n : ℕ}

def pureAt (i : I) (j : I) : ℝ := if i = j then 1 else 0

theorem pure_prob (i : I) : (∀ j, 0 ≤ pureAt i j) ∧ (∑ j, pureAt i j = 1) := by
  constructor
  · intro j
    unfold pureAt
    split <;> norm_num
  · simp [pureAt]

theorem survivors (E : I → ℝ) (O : Matrix I I ℂ) (g Ω δ : ℝ) (bad : Finset I)
    (π : I → ℝ) (n : ℕ) (j : I) :
    (∑ k, π k * bohrBeforeFirstVisit E O g Ω δ bad (pureAt k) n j) =
      bohrBeforeFirstVisit E O g Ω δ bad π n j := by
  induction n generalizing j with
  | zero =>
    by_cases h : j ∈ bad <;> simp [h,bohrBeforeFirstVisit,pureAt]
  | succ n ih =>
    by_cases h : j ∈ bad
    · simp [bohrBeforeFirstVisit,h]
    simp only [bohrBeforeFirstVisit,if_neg h,Finset.mul_sum,← mul_assoc]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_mul,ih]

theorem visits (E : I → ℝ) (O : Matrix I I ℂ) (g Ω δ : ℝ) (bad : Finset I)
    (π : I → ℝ) (n : ℕ) :
    (∑ k, π k * bohrFirstVisitWeight E O g Ω δ bad (pureAt k) n) =
      bohrFirstVisitWeight E O g Ω δ bad π n := by
  simp only [bohrFirstVisitWeight,mul_add,Finset.sum_add_distrib,Finset.mul_sum]
  congr 1
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => by simp [pureAt]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => by
      simp only [← mul_assoc,← Finset.sum_mul,survivors]

/-- Initial energy is read on the same initial level as the amplitude.
This remains informative for the empty and all-vacuum records. -/
def jointBorn (E : I → ℝ) (O : Matrix I I ℂ) (g Ω δ : ℝ) (π : I → ℝ)
    (f : ℝ → (Fin n → Option ℝ) → ℝ) :=
  ∑ i, π i * bohrQuantumRecordExpectation E O g Ω δ (pureAt i) n (f (E i))

def jointPath (E : I → ℝ) (O : Matrix I I ℂ) (g Ω δ : ℝ) (π : I → ℝ)
    (f : ℝ → (Fin n → Option ℝ) → ℝ) :=
  ∑ i, π i * bohrPathRecordExpectation E O g Ω δ (pureAt i) n (f (E i))

theorem joint_price (E : I → ℝ) (O : Matrix I I ℂ) {g Ω δ F : ℝ}
    (hΩ : 0 < Ω) (hδ : 0 ≤ δ) (hF : 0 ≤ F) (bad : Finset I)
    (hs : ∀ i ∉ bad, ∀ j, E j = E i → j = i)
    (π : I → ℝ) (hp : ∀ i, 0 ≤ π i) (hsum : ∑ i, π i = 1)
    (f : ℝ → (Fin n → Option ℝ) → ℝ) (hf : ∀ e r, |f e r| ≤ F) :
    |jointBorn E O g Ω δ π f - jointPath E O g Ω δ π f| ≤
      2 * F * min 1 (bohrFirstVisitWeight E O g Ω δ bad π n) := by
  let v (k : I) := bohrFirstVisitWeight E O g Ω δ bad (pureAt k) n
  unfold jointBorn jointPath
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ k, π k * (2 * F * min 1 (v k)) := by
      refine Finset.sum_le_sum fun k _ => ?_
      rw [← mul_sub, abs_mul, abs_of_nonneg (hp k)]
      exact mul_le_mul_of_nonneg_left (bohr_quantum_vs_classical_record_bound E O
        hΩ hδ hF bad hs _ (pure_prob k).1 (pure_prob k).2 n _ (hf _)) (hp k)
    _ = 2 * F * ∑ k, π k * min 1 (v k) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine le_min ?_ ?_
      · refine (Finset.sum_le_sum (g := π) fun k _ => ?_).trans_eq hsum
        exact mul_le_of_le_one_right (hp k) (min_le_left _ _)
      · refine (Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
          (min_le_right (1:ℝ) (v k)) (hp k)).trans_eq ?_
        exact visits _ _ _ _ _ _ _ _

#print axioms survivors
#print axioms visits
#print axioms joint_price
end SixBirdsBH.Replica.Gravitational.RecordKernel
