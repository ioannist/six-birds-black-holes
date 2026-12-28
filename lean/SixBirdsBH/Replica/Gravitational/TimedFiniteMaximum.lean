import SixBirdsBH.Replica.Gravitational.TimedMaximumWeights

noncomputable section
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology
namespace SixBirdsBH.Replica.Gravitational.TimedDrops
set_option maxHeartbeats 1300000

variable {μ : Measure World} {X : ℝ → World → ℝ}
  {F : Filtration ℝ (inferInstance : MeasurableSpace World)}
  (hM : Martingale X F μ) (hX : ∀ t, Test μ (X t))

theorem Test.magnitude {Z : World → ℝ} (h : Test μ Z) : Test μ (fun w => |Z w|) :=
  ⟨mag h.1,by simpa using h.2⟩

theorem Test.value_of {B Z : World → ℝ} (hb : Test μ B) (hz : Test μ Z) :
    Test μ (fun w => value (B w) (Z w)) :=
  ((hb.cmul 2).mul hz.magnitude).sub hb.sq

theorem hedge_meas {m : MeasurableSpace World} {B Z : World → ℝ}
    (hb : Measurable[m] B) (hz : Measurable[m] Z) :
    Measurable[m] (fun w => hedge (B w) (Z w)) :=
  Measurable.ite (measurableSet_le measurable_const hz)
    (measurable_const.mul hb) ((measurable_const.mul hb).neg)

theorem Test.hedge_of {B Z : World → ℝ} (hb : Test μ B) (hz : Test μ Z) :
    Test μ (fun w => hedge (B w) (Z w)) := by
  obtain ⟨c,hc⟩ := hb.2
  refine ⟨hedge_meas hb.1 hz.1,2*c,?_⟩
  filter_upwards [hc] with w hw
  unfold hedge
  split <;> simp only [abs_neg,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)] <;> linarith

variable [IsProbabilityMeasure μ]
include hM hX in
theorem value_nonneg (S : Finset ℝ) (t : ℝ) (ht : ∀ i ∈ S, i ≤ t) :
    0 ≤ ∫ w, value (peak X S t w) (X t w) ∂μ := by
  induction S using Finset.induction_on_max generalizing t with
  | h0 =>
    apply integral_nonneg
    intro w
    simp [peak,value]
    nlinarith [sq_abs (X t w)]
  | step s S hs ih =>
    have h : ∀ i ∈ S, i ≤ s := fun i hi => (hs i hi).le
    have hst := ht s (Finset.mem_insert_self _ _)
    let G (w : World) := hedge (peak X S s w) (X s w)
    have hg : Measurable[F s] G :=
      hedge_meas (peak_seen hM S s h) (hM.stronglyMeasurable s).measurable
    have hb := peak_test hX S s
    have hG : Test μ G := hb.hedge_of (hX s)
    have ha := hb.value_of (hX s)
    have hp := hG.mul (hX t)
    have hq := hG.mul (hX s)
    calc
      0 ≤ ∫ w, value (peak X S s w) (X s w) + G w*X t w - G w*X s w ∂μ := by
        rw [integral_sub (ha.add hp).integrable hq.integrable,
          integral_add ha.integrable hp.integrable,trade hM hX hst hg hG,add_sub_cancel_right]
        exact ih s h
      _ ≤ _ := by
        apply integral_mono ((ha.add hp).sub hq).integrable
          ((peak_test hX _ t).value_of (hX t)).integrable
        intro w
        change value _ _ + G w*X t w - G w*X s w ≤ value (peak _ _ _ _) _
        rw [peak_next]
        exact single _ _ _ (peak_nonneg _ _ _ _)

include hM hX in
theorem doob (S : Finset ℝ) (t : ℝ) (ht : ∀ i ∈ S, i ≤ t) :
    (∫ w, (peak X S t w)^2 ∂μ) ≤ 4 * ∫ w, (X t w)^2 ∂μ := by
  have hb := peak_test hX S t
  have hv := (hb.value_of (hX t)).cmul 2
  have hh : (∫ w, (peak X S t w)^2 + 2*value (peak X S t w) (X t w) ∂μ) ≤
      ∫ w, 4*(X t w)^2 ∂μ :=
    integral_mono (hb.sq.add hv).integrable ((hX t).sq.cmul 4).integrable
      (fun _ => finish _ _)
  rw [integral_add hb.sq.integrable hv.integrable,integral_const_mul,
    integral_const_mul] at hh
  linarith [value_nonneg hM hX S t ht]

#print axioms Test.magnitude
#print axioms Test.value_of
#print axioms hedge_meas
#print axioms Test.hedge_of
#print axioms value_nonneg
#print axioms doob
end SixBirdsBH.Replica.Gravitational.TimedDrops
