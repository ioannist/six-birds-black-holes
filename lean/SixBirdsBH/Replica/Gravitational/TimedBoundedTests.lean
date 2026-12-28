import SixBirdsBH.Replica.Gravitational.TimedIndependentGap

noncomputable section
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology
namespace SixBirdsBH.Replica.Gravitational.TimedDrops
set_option maxHeartbeats 1300000

/-- Bounded measurable weights used when integrating against a trial.
Bounds need hold only on the original product law. -/
def Test (μ : Measure World) (X : World → ℝ) :=
  Measurable X ∧ ∃ c : ℝ, ∀ᵐ w ∂μ, |X w| ≤ c

namespace Test
variable {μ : Measure World} {X Y : World → ℝ}

theorem integrable [IsFiniteMeasure μ] (hx : Test μ X) : Integrable X μ := by
  obtain ⟨c,hc⟩ := hx.2
  exact Integrable.of_bound hx.1.aestronglyMeasurable c (by simpa only [Real.norm_eq_abs] using hc)

theorem const (μ : Measure World) (c : ℝ) : Test μ (fun _ => c) :=
  ⟨measurable_const, |c|, Eventually.of_forall fun _ => le_rfl⟩

theorem sub (x : Test μ X) (y : Test μ Y) : Test μ (fun w => X w-Y w) := by
  obtain ⟨c,hc⟩ := x.2
  obtain ⟨b,hb⟩ := y.2
  refine ⟨x.1.sub y.1,c+b,?_⟩
  filter_upwards [hc,hb] with w a b
  exact (abs_sub _ _).trans (add_le_add a b)

theorem add (x : Test μ X) (y : Test μ Y) : Test μ (fun w => X w+Y w) := by
  obtain ⟨c,hc⟩ := x.2
  obtain ⟨b,hb⟩ := y.2
  refine ⟨x.1.add y.1,c+b,?_⟩
  filter_upwards [hc,hb] with w a b
  exact (abs_add_le _ _).trans (add_le_add a b)

theorem mul (x : Test μ X) (y : Test μ Y) : Test μ (fun w => X w*Y w) := by
  obtain ⟨c,hc⟩ := x.2
  obtain ⟨b,hb⟩ := y.2
  refine ⟨x.1.mul y.1,c*b,?_⟩
  filter_upwards [hc,hb] with w a b
  rw [abs_mul]
  exact mul_le_mul a b (abs_nonneg _) ((abs_nonneg _).trans a)

theorem sq (x : Test μ X) : Test μ (fun w => X w^2) := by
  simpa only [pow_two] using x.mul x

theorem cmul (x : Test μ X) (a : ℝ) : Test μ (fun w => a * X w) :=
  (const μ a).mul x

theorem unit (hx : Measurable X) (h : ∀ᵐ w ∂μ, X w ∈ Icc 0 1) : Test μ X :=
  ⟨hx,1,h.mono fun _ hw => (abs_of_nonneg hw.1).trans_le hw.2⟩

theorem indicator {S : Set World} (μ : Measure World) (hS : MeasurableSet S) :
    Test μ (S.indicator (fun _ => 1)) := by
  refine unit (measurable_const.indicator hS) (Eventually.of_forall fun w => ?_)
  by_cases h : w ∈ S <;> simp [h]

end Test

def J (i : ℕ) (t : ℝ) (w : World) := arrived (left i t w) (w.2 i)
def W (i : ℕ) (t : ℝ) (w : World) := elapsed (left i t w) (w.2 i)

theorem J_meas (i : ℕ) (t : ℝ) : Measurable[marked i] (J i t) :=
  @arrived_meas World (marked i) _ _ ((left_meas i t).mono (more i) le_rfl)
    ((measurable_pi_apply i).comp (all_gaps i))

theorem W_meas (i : ℕ) (t : ℝ) : Measurable[marked i] (W i t) :=
  ((left_meas i t).mono (more i) le_rfl).min
    (((measurable_pi_apply i).comp (all_gaps i)).max measurable_const)

theorem bounds (i : ℕ) (t : ℝ) (w : World) :
    J i t w ∈ Icc 0 1 ∧ W i t w ∈ Icc 0 (max t 0) := by
  have hh := limits (show 0 ≤ left i t w from le_max_right _ _) (w.2 i)
  exact ⟨hh.1,hh.2.1,hh.2.2.trans (left_le _ _ _)⟩

theorem J_test (μ : Measure World) (i : ℕ) (t : ℝ) : Test μ (J i t) :=
  Test.unit ((J_meas i t).mono (marked_le i) le_rfl) (Eventually.of_forall fun w => (bounds i t w).1)

theorem W_test (μ : Measure World) (i : ℕ) (t : ℝ) : Test μ (W i t) := by
  refine ⟨(W_meas i t).mono (marked_le i) le_rfl,max t 0,Eventually.of_forall fun w => ?_⟩
  have h := (bounds i t w).2
  exact (abs_of_nonneg h.1).trans_le h.2

#print axioms Test.integrable
#print axioms Test.const
#print axioms Test.sub
#print axioms Test.add
#print axioms Test.mul
#print axioms Test.sq
#print axioms Test.cmul
#print axioms Test.unit
#print axioms Test.indicator
#print axioms J_meas
#print axioms W_meas
#print axioms bounds
#print axioms J_test
#print axioms W_test
end SixBirdsBH.Replica.Gravitational.TimedDrops
