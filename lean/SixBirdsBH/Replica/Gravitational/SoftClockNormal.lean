import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Constructions.Pi

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.SoftClock
open Matrix Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix BigOperators
set_option maxHeartbeats 1500000

open ProbabilityTheory

def iid (I : Type*) [Fintype I] : Measure (I → ℝ) :=
  Measure.pi (fun _ => gaussianReal 0 1)

variable {I : Type*} [Fintype I]

instance iid_prob : IsProbabilityMeasure (iid I) := by unfold iid; infer_instance

def variance (c : I → ℝ) : ℝ≥0 := ∑ i, (⟨c i^2,sq_nonneg _⟩ : ℝ≥0)

theorem variance_eq (c : I → ℝ) : (variance c : ℝ) = ∑ i, c i^2 := by
  simp [variance]

/-- Every linear combination of the common vector of standard normals.
Zero variances and singular maps are included. -/
theorem normal_sum (c : I → ℝ) :
    (iid I).map (fun z => ∑ i, c i * z i) = gaussianReal 0 (variance c) := by
  classical
  let X (i : I) (z : I → ℝ) := c i * z i
  have hm (i) : Measurable (X i) := (measurable_pi_apply i).const_mul _
  have hi : iIndepFun X (iid I) :=
    iIndepFun_pi (μ := fun _ : I => gaussianReal 0 1)
      (X := fun i x => c i * x) (fun i => (measurable_id'.const_mul _).aemeasurable)
  have he (i) : (iid I).map (X i) = gaussianReal 0 ⟨c i ^ 2,sq_nonneg _⟩ := by
    have hg := (measurePreserving_eval (fun _ : I => gaussianReal 0 1) i).map_eq
    change (iid I).map (Function.eval i) = gaussianReal 0 1 at hg
    change (iid I).map ((c i * ·) ∘ Function.eval i) = _
    have hi' : Measurable (Function.eval i : (I → ℝ) → ℝ) := measurable_pi_apply i
    rw [← Measure.map_map (measurable_id'.const_mul (c i)) hi',
      hg, gaussianReal_map_const_mul,mul_zero,mul_one]
  have hs (s : Finset I) : (iid I).map (∑ i ∈ s, X i) =
      gaussianReal 0 (∑ i ∈ s, (⟨c i^2,sq_nonneg _⟩ : ℝ≥0)) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, gaussianReal_zero_var]
      change (iid I).map (fun _ => (0:ℝ)) = _
      rw [Measure.map_const,measure_univ,one_smul]
    | @insert i s hn ih =>
      rw [Finset.sum_insert hn,Finset.sum_insert hn]
      have h := (hi.indepFun_finset_sum_of_notMem hm hn).symm
      simpa only [zero_add] using gaussianReal_add_gaussianReal_of_indepFun h (he i) ih
  rw [show (fun z => ∑ i, c i * z i) = (∑ i, X i) from by
    funext z; simp only [Finset.sum_apply,X]]
  exact hs Finset.univ

#print axioms iid_prob
#print axioms variance_eq
#print axioms normal_sum
end SixBirdsBH.Replica.Gravitational.SoftClock
