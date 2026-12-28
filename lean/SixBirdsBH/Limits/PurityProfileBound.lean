import SixBirdsBH.Foundation.FiniteLaw

/-! Draft until an actual focused kernel receipt exists. This is only the
independent finite probability step; it does not assume or prove a source
purity moment or the original entropy profile applicability. -/
noncomputable section
open scoped BigOperators
namespace SixBirdsBH.Limits.PurityProfileBound
open SixBirdsBH
variable {A T : Type*} [Fintype A] [Fintype T]

def eventMass (law : FiniteLaw A) (event : A → Prop) : ℝ := by
  classical
  exact ∑ a, if event a then law.mass a else 0

/-- A finite union Markov bound proved from the ACTUAL probability weights.
No independence across clocks is needed. Nonnegative excesses and their
means are explicit general-law hypotheses; source applicability is separate. -/
theorem finite_union_markov (law : FiniteLaw A) (X : A → T → ℝ)
    (bound : T → ℝ) (hX : ∀ a t, 0 ≤ X a t)
    (hmean : ∀ t, ∑ a, law.mass a * X a t ≤ bound t)
    (threshold : ℝ) (hthreshold : 0 < threshold) :
    eventMass law (fun a => ∃ t, threshold ≤ X a t) ≤
      (∑ t, bound t) / threshold := by
  classical
  have point (a : A) :
      threshold * (if ∃ t, threshold ≤ X a t then law.mass a else 0) ≤
        law.mass a * ∑ t, X a t := by
    by_cases he : ∃ t, threshold ≤ X a t
    · obtain ⟨t, ht⟩ := he
      have hsingle : X a t ≤ ∑ u, X a u :=
        Finset.single_le_sum (fun u _ => hX a u) (Finset.mem_univ t)
      have hex : ∃ u : T, threshold ≤ X a u := ⟨t, ht⟩
      rw [if_pos hex]
      simpa only [mul_comm] using
        mul_le_mul_of_nonneg_left (ht.trans hsingle) (law.nonneg a)
    · simp only [if_neg he, mul_zero]
      exact mul_nonneg (law.nonneg a) (Finset.sum_nonneg (fun t _ => hX a t))
  have weighted : threshold * eventMass law (fun a => ∃ t, threshold ≤ X a t) ≤
      ∑ t, bound t := by
    calc
      _ = ∑ a, threshold * (if ∃ t, threshold ≤ X a t then law.mass a else 0) := by
        simp only [eventMass, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a _
        by_cases he : ∃ t, threshold ≤ X a t <;> simp [he]
      _ ≤ ∑ a, law.mass a * ∑ t, X a t := Finset.sum_le_sum (fun a _ => point a)
      _ = ∑ t, ∑ a, law.mass a * X a t := by
        simp_rw [Finset.mul_sum]
        exact Finset.sum_comm
      _ ≤ ∑ t, bound t := Finset.sum_le_sum (fun t _ => hmean t)
  exact (le_div_iff₀ hthreshold).mpr (by simpa only [mul_comm] using weighted)

#print axioms finite_union_markov
end SixBirdsBH.Limits.PurityProfileBound
