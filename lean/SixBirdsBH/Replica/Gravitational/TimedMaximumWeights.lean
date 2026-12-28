import SixBirdsBH.Replica.Gravitational.TimedBoundedTests

noncomputable section
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology
namespace SixBirdsBH.Replica.Gravitational.TimedDrops
set_option maxHeartbeats 1300000

/-- Tangent weight at the left endpoint of a time interval. -/
def hedge (B x : ℝ) := if 0 ≤ x then 2*B else -(2*B)
def value (B x : ℝ) := 2 * B * |x| - B^2

theorem single (B x y : ℝ) (hb : 0 ≤ B) :
    value B x + hedge B x * y - hedge B x * x ≤ value (max |y| B) y := by
  have he : value B x + hedge B x * y - hedge B x * x ≤ value B y := by
    unfold hedge value
    split
    · rename_i h
      rw [abs_of_nonneg h]
      linarith [mul_le_mul_of_nonneg_left (le_abs_self y) hb]
    · rename_i h
      rw [abs_of_neg (not_le.mp h)]
      linarith [mul_le_mul_of_nonneg_left (neg_le_abs y) hb]
  apply he.trans
  rcases le_total |y| B with h|h
  · rw [max_eq_right h]
  · rw [max_eq_left h]
    unfold value
    nlinarith [sq_nonneg (|y|-B)]

theorem finish (B x : ℝ) : B^2 + 2*value B x ≤ 4*x^2 := by
  unfold value
  nlinarith [sq_nonneg (B-2 * |x|),sq_abs x]

variable {μ : Measure World} {X : ℝ → World → ℝ}
  {F : Filtration ℝ (inferInstance : MeasurableSpace World)}
  (hM : Martingale X F μ) (hX : ∀ t, Test μ (X t))

def peak (X : ℝ → World → ℝ) (S : Finset ℝ) (t : ℝ) (w : World) :=
  (insert t S).sup' (Finset.insert_nonempty _ _) (fun r => |X r w|)

theorem peak_next (X : ℝ → World → ℝ) (S : Finset ℝ) (s t : ℝ) (w : World) :
    peak X (insert s S) t w = max |X t w| (peak X S s w) :=
  Finset.sup'_insert (Finset.insert_nonempty _ _) _

theorem peak_nonneg (X : ℝ → World → ℝ) (S : Finset ℝ) (t : ℝ) (w : World) :
    0 ≤ peak X S t w :=
  (abs_nonneg _).trans (Finset.le_sup' (fun r => |X r w|) (Finset.mem_insert_self t S))

theorem mag {m : MeasurableSpace World} {Y : World → ℝ} (hy : Measurable[m] Y) :
    Measurable[m] (fun w => |Y w|) := by simpa only [Real.norm_eq_abs] using hy.norm

include hM in
theorem peak_seen (S : Finset ℝ) (t : ℝ) (h : ∀ i ∈ S, i ≤ t) :
    Measurable[F t] (peak X S t) := by
  induction S using Finset.induction_on generalizing t with
  | empty => simpa [peak] using mag (hM.stronglyMeasurable t).measurable
  | @insert s S _ ih =>
    have hu : ∀ i ∈ S, i ≤ t := fun i hi => h i (Finset.mem_insert_of_mem hi)
    have he : peak X (insert s S) t = fun w => max |X s w| (peak X S t w) := by
      funext w
      unfold peak
      refine (Finset.sup'_congr _ (Finset.insert_comm t s S) (fun _ _ => rfl)).trans ?_
      exact Finset.sup'_insert (Finset.insert_nonempty _ _) _
    rw [he]
    exact (mag ((hM.stronglyMeasurable s).mono (F.mono (h s (Finset.mem_insert_self s S)))).measurable).max
      (ih t hu)

include hX in
theorem peak_test (S : Finset ℝ) (t : ℝ) : Test μ (peak X S t) := by
  induction S using Finset.induction_on generalizing t with
  | empty =>
    obtain ⟨b,hb⟩ := (hX t).2
    simpa [peak,Test] using
      (show Test μ (fun w => |X t w|) from ⟨(mag (hX t).1),b,by simpa using hb⟩)
  | @insert s S _ ih =>
    obtain ⟨b,hb⟩ := (hX t).2
    obtain ⟨c,hc⟩ := (ih s).2
    have he : peak X (insert s S) t = fun w => max |X t w| (peak X S s w) :=
      funext (peak_next X S s t)
    rw [he]
    refine ⟨(mag (hX t).1).max (ih s).1,max b c,?_⟩
    filter_upwards [hb,hc] with w a d
    rw [abs_of_nonneg ((abs_nonneg _).trans (le_max_left _ _))]
    exact max_le_max a ((le_abs_self _).trans d)

variable [IsProbabilityMeasure μ]
include hM hX in
theorem trade {s t : ℝ} (hst : s ≤ t) {G : World → ℝ} (hg : Measurable[F s] G)
    (ht : Test μ G) :
    (∫ w, G w*X t w ∂μ) = ∫ w, G w*X s w ∂μ := by
  have h := condExp_mul_of_stronglyMeasurable_left hg.stronglyMeasurable
    (ht.mul (hX t)).integrable (hX t).integrable
  calc
    _ = ∫ w, μ[G * X t | F s] w ∂μ := (integral_condExp (F.le s)).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [h,hM.condExp_ae_eq hst] with w hw he
      simp only [hw,Pi.mul_apply,he]

#print axioms single
#print axioms finish
#print axioms peak_next
#print axioms peak_nonneg
#print axioms mag
#print axioms peak_seen
#print axioms peak_test
#print axioms trade
end SixBirdsBH.Replica.Gravitational.TimedDrops
