import SixBirdsBH.Replica.Gravitational.RecordKernelVisits
import SixBirdsBH.Replica.Gravitational.RecordKernelBound
import SixBirdsBH.Replica.Gravitational.RecordKernelPath

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.RecordKernel
open Matrix Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix BigOperators Matrix.Norms.L2Operator
set_option maxHeartbeats 320000
open scoped ComplexOrder MatrixOrder
variable {W I : Type*} [MeasurableSpace W] [Fintype I] [DecidableEq I]
variable {n : ℕ}

local instance : MeasurableSpace (Matrix I I ℂ) := borel _
local instance : BorelSpace (Matrix I I ℂ) := ⟨rfl⟩


variable {E : W → I → ℝ} {O : W → Matrix I I ℂ} {π : W → I → ℝ} {g Ω δ F : ℝ}

def JointBorel (f : ℝ → (Fin n → Option ℝ) → ℝ) : Prop :=
  ∀ p : Fin n → Bool, Measurable (fun x : ℝ × (Fin n → ℝ) => f x.1 (mask p x.2))

theorem test_at {f : ℝ → (Fin n → Option ℝ) → ℝ} (hf : JointBorel f)
    (hE : Measurable E) (i : I) : Sections (fun w => f (E w i)) := by
  intro p x hx
  exact (hf p).comp (((measurable_pi_apply i).comp hE).prodMk hx)

theorem measured (hE : Measurable E) (hO : Measurable O) (g δ : ℝ) (hΩ : 0 < Ω)
    (hπ : Measurable π) {f : ℝ → (Fin n → Option ℝ) → ℝ} (hf : JointBorel f) :
    Measurable (fun w => jointBorn (E w) (O w) g Ω δ (π w) f) ∧
    Measurable (fun w => jointPath (E w) (O w) g Ω δ (π w) f) := by
  constructor
  · exact Finset.measurable_sum _ fun i _ =>
      ((measurable_pi_apply i).comp hπ).mul
        (born hE hO g Ω δ (measurable_const (a := pureAt i)) (test_at hf hE i))
  · exact Finset.measurable_sum _ fun i _ =>
      ((measurable_pi_apply i).comp hπ).mul
        (path hE hO g δ hΩ (measurable_const (a := pureAt i)) (test_at hf hE i))

theorem joint_bounds (E : I → ℝ) (O : Matrix I I ℂ)
    (hΩ : 0 < Ω) (hδ : 0 ≤ δ) (hF : 0 ≤ F) (π : I → ℝ)
    (hπ : ∀ i, 0 ≤ π i) (hs : ∑ i, π i = 1) {f : ℝ → (Fin n → Option ℝ) → ℝ}
    (hf : ∀ e r, |f e r| ≤ F) :
    |jointBorn E O g Ω δ π f| ≤ F ∧
    |jointBorn E O g Ω δ π f - jointPath E O g Ω δ π f| ≤ 2 * F := by
  constructor
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have he : (∑ i, π i * F) = F := by rw [← Finset.sum_mul,hs,one_mul]
    refine le_trans ?_ he.le
    refine Finset.sum_le_sum fun i _ => ?_
    rw [abs_mul,abs_of_nonneg (hπ i)]
    exact mul_le_mul_of_nonneg_left (prior_bound E O hΩ hδ hF (pure_prob i).1
      (pure_prob i).2.le (hf _)) (hπ i)
  · refine (joint_price E O hΩ hδ hF Finset.univ (by simp) π hπ hs f hf).trans ?_
    exact mul_le_of_le_one_right (by positivity) (min_le_left _ _)

#print axioms test_at
#print axioms measured
#print axioms joint_bounds
end SixBirdsBH.Replica.Gravitational.RecordKernel
