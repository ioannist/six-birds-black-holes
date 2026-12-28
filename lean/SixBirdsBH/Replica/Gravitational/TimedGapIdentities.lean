import SixBirdsBH.Replica.Gravitational.HawkingTrialClock
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Exact cancellations at an arbitrary horizon within an exponential trial. -/
noncomputable section
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology
namespace SixBirdsBH.Replica.Gravitational.TimedDrops
set_option maxHeartbeats 1300000


def arrived (r z : ℝ) : ℝ := if 0 < z ∧ z ≤ r then 1 else 0
def elapsed (r z : ℝ) : ℝ := min r (max z 0)
def bias (l r z : ℝ) := arrived r z - l * elapsed r z
def mixed (l r z : ℝ) := 2 * elapsed r z * arrived r z - l * (elapsed r z)^2

variable {l r : ℝ}

@[fun_prop] theorem arrived_meas {X : Type*} [MeasurableSpace X] {t z : X → ℝ}
    (ht : Measurable t) (hz : Measurable z) : Measurable (fun x => arrived (t x) (z x)) :=
  Measurable.ite ((measurableSet_lt measurable_const hz).inter (measurableSet_le hz ht))
    measurable_const measurable_const

theorem limits (hr : 0 ≤ r) (z : ℝ) :
    arrived r z ∈ Icc 0 1 ∧ elapsed r z ∈ Icc 0 r := by
  refine ⟨?_,le_min hr (le_max_right _ _),min_le_left _ _⟩
  unfold arrived
  split <;> simp

theorem exponential {f F D : ℝ → ℝ} (hl : 0 < l) (hr : 0 ≤ r)
    (hi : Integrable f (expMeasure l))
    (h0 : ∀ z ≤ 0, f z = 0)
    (h1 : ∀ z ∈ Ioc 0 r, f z = D z - l*F z)
    (h2 : ∀ z > r, f z = -l*F r)
    (hF : F 0 = 0) (hd : ∀ x, HasDerivAt F (D x) x) (hc : Continuous D) :
    ∫ z, f z ∂expMeasure l = 0 := by
  have hh : (Ioi 0).indicator f = f := by
    funext z
    by_cases h : 0 < z
    · exact indicator_of_mem h _
    · rw [indicator_of_notMem (show z ∉ Ioi 0 from h),h0 z (le_of_not_gt h)]
  have he : Ioi (0:ℝ) = Ioc 0 r ∪ Ioi r := by
    ext z
    simp only [mem_Ioi,mem_Ioc,mem_union]
    grind
  have hs : Disjoint (Ioc (0:ℝ) r) (Ioi r) := disjoint_left.2 fun _ a b => (not_lt.mpr a.2 b)
  conv_lhs => rw [← hh,integral_indicator measurableSet_Ioi,he,
    setIntegral_union hs measurableSet_Ioi hi.integrableOn hi.integrableOn]
  have htail : (∫ z in Ioi r, f z ∂expMeasure l) = Real.exp (-(l*r)) * (-l*F r) := by
    rw [setIntegral_congr_fun measurableSet_Ioi (g := fun _ => -l*F r)
       (fun z hz => h2 z hz),setIntegral_const,Measure.real,emission_trial_exponential_tail hl hr,
       ENNReal.toReal_ofReal (Real.exp_pos _).le,smul_eq_mul]
  let d (x : ℝ) := l * Real.exp (-(l*x)) * (D x - l*F x)
  have heq : (∫ z in Ioc 0 r, f z ∂expMeasure l) = ∫ z in (0:ℝ)..r, d z := by
    rw [intervalIntegral.integral_of_le hr]
    change (∫ z in Ioc 0 r, f z ∂volume.withDensity (exponentialPDF l)) = _
    rw [setIntegral_withDensity_eq_setIntegral_toReal_smul
      (show Measurable (exponentialPDF l) from (measurable_exponentialPDFReal l).ennreal_ofReal)
      (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)) f measurableSet_Ioc]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro z hz
    change (exponentialPDF l z).toReal • f z = d z
    rw [exponentialPDF_of_nonneg hz.1.le, ENNReal.toReal_ofReal (by positivity),
      smul_eq_mul,h1 z hz]
  have hd' : ∀ x ∈ uIcc (0:ℝ) r, HasDerivAt
      (fun z => l * Real.exp (-(l*z)) * F z) (d x) x := by
    intro x _
    have ht := (((hasDerivAt_id' x).const_mul l).neg.exp.const_mul l).mul (hd x)
    convert ht using 1
    simp only [d,Pi.neg_apply]
    ring
  have hfc : Continuous F := continuous_iff_continuousAt.2 fun x => (hd x).continuousAt
  have hdc : Continuous d := by unfold d; fun_prop
  rw [htail,heq,intervalIntegral.integral_eq_sub_of_hasDerivAt hd' (hdc.intervalIntegrable _ _),hF]
  ring

theorem bias_cancel (hl : 0 < l) (hr : 0 ≤ r) :
    ∫ z, bias l r z ∂expMeasure l = 0 := by
  letI := isProbabilityMeasure_expMeasure hl
  refine exponential (F := id) (D := fun _ => 1) hl hr ?_ ?_ ?_ ?_ rfl
    (fun x => hasDerivAt_id x) continuous_const
  · have hm : Measurable (bias l r) := by unfold bias elapsed; fun_prop
    apply Integrable.of_bound hm.aestronglyMeasurable (1+l*r)
    filter_upwards with z
    obtain ⟨⟨a,b⟩,⟨c,d⟩⟩ := limits hr z
    rw [Real.norm_eq_abs,abs_le,bias]
    constructor <;> nlinarith
  · intro z hz
    simp [bias,elapsed,arrived,max_eq_right hz,not_lt.mpr hz,min_eq_right hr]
  · intro z hz
    simp [bias,elapsed,arrived,hz.1,hz.2,max_eq_left hz.1.le]
  · intro z hz
    simp [bias,elapsed,arrived,not_le.mpr hz,max_eq_left (hr.trans hz.le),min_eq_left hz.le]

theorem mixed_cancel (hl : 0 < l) (hr : 0 ≤ r) :
    ∫ z, mixed l r z ∂expMeasure l = 0 := by
  letI := isProbabilityMeasure_expMeasure hl
  refine exponential (F := fun x => x^2) (D := fun x => 2*x) hl hr ?_ ?_ ?_ ?_
    (by norm_num) (fun x => by simpa using (hasDerivAt_id' x).pow 2) (by fun_prop)
  · have hm : Measurable (mixed l r) := by unfold mixed elapsed; fun_prop
    apply Integrable.of_bound hm.aestronglyMeasurable (2*r+l*r^2)
    filter_upwards with z
    obtain ⟨⟨a,b⟩,⟨c,d⟩⟩ := limits hr z
    rw [Real.norm_eq_abs,abs_le,mixed]
    have he := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ c d 2) hl.le
    constructor <;> nlinarith [mul_nonneg hl.le (sq_nonneg (elapsed r z))]
  · intro z hz
    simp [mixed,elapsed,max_eq_right hz,min_eq_right hr]
  · intro z hz
    simp [mixed,elapsed,arrived,hz.1,hz.2,max_eq_left hz.1.le]
  · intro z hz
    simp [mixed,elapsed,arrived,not_le.mpr hz,max_eq_left (hr.trans hz.le),min_eq_left hz.le]

#print axioms arrived_meas
#print axioms limits
#print axioms exponential
#print axioms bias_cancel
#print axioms mixed_cancel
end SixBirdsBH.Replica.Gravitational.TimedDrops
