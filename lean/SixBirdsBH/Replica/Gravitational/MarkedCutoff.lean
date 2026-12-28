import SixBirdsBH.Replica.Gravitational.MarkedSource

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.MarkedLimit
open Matrix Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix BigOperators Matrix.Norms.L2Operator
set_option maxHeartbeats 480000
open SoftClock TwinRecord HardRecord BohrSpectralQuantiles BohrBeyEquilibrium BohrThermalEmissionContinuumReturn BohrBeyRigidity
variable {l a C β lo hi Φ M K L q g Ω T F S : ℝ} {D : ℕ}
variable {W : Type*} [MeasurableSpace W]

open SourceLimit
variable {n : ℕ → ℕ} {δ ε η r : ℝ} {k m : ℕ}
variable {H : Type*} [MetricSpace H] [CompactSpace H]
open HasOuterApproxClosed
variable {U : Set (Cell l)}
def cut (hc : IsClosed U) (n : ℕ) : SingleTest l :=
  ⟨fun x => (hc.apprSeq n x : ℝ), continuous_subtype_val.comp (hc.apprSeq n).continuous⟩

theorem cut_mem (hc : IsClosed U) (n : ℕ) (x : Cell l) : cut hc n x ∈ Icc (0:ℝ) 1 :=
  ⟨(hc.apprSeq n x).2,by exact_mod_cast apprSeq_apply_le_one hc n x⟩

theorem cut_one (hc : IsClosed U) (n : ℕ) {x : Cell l} (hx : x ∈ U) :
    cut hc n x = 1 := by
  simp [cut,apprSeq_apply_eq_one hc n hx]

theorem cut_zero (hc : IsClosed U) {x : Cell l} (hx : x ∉ U) :
    Tendsto (fun n => cut hc n x) atTop (𝓝 0) := by
  have he := tendsto_pi_nhds.mp (tendsto_apprSeq hc) x
  simp only [Set.indicator_of_notMem hx] at he
  exact (continuous_subtype_val.tendsto 0).comp he

def outside (U : Set (Cell l)) := (interior U)ᶜ
theorem outside_closed (U : Set (Cell l)) : IsClosed (outside U) := isOpen_interior.isClosed_compl

def majorant (hc : IsClosed U) (f : SingleTest l) (n : ℕ) : SingleTest l :=
  cut hc n * f + ‖f‖ • (cut hc n + cut (outside_closed U) n - 1)

theorem majorizes (hc : IsClosed U) (f : SingleTest l) (n : ℕ) (x : Cell l) :
    U.indicator f x ≤ majorant hc f n x := by
  simp only [majorant,ContinuousMap.add_apply,ContinuousMap.mul_apply,ContinuousMap.sub_apply,
    ContinuousMap.smul_apply,ContinuousMap.one_apply,smul_eq_mul]
  by_cases hx : x ∈ U
  · rw [indicator_of_mem hx,cut_one hc n hx,one_mul,add_sub_cancel_left]
    exact le_add_of_nonneg_right (mul_nonneg (norm_nonneg _) (cut_mem _ _ _).1)
  have he : x ∈ outside U := fun h => hx (interior_subset h)
  rw [indicator_of_notMem hx,cut_one _ n he,add_sub_cancel_right,mul_comm ‖f‖,← mul_add]
  exact mul_nonneg (cut_mem _ _ _).1 (by linarith [(abs_le.mp
    (show |f x| ≤ ‖f‖ from f.norm_coe_le_norm x)).1])

theorem approx_integral (h : 0 < l) (hc : IsClosed U)
    (hn : bohrRawQProbabilityMeasure l (frontier U) = 0) (f : SingleTest l) :
    Tendsto (fun n => ∫ x, majorant hc f n x ∂bohrRawQProbabilityMeasure l)
      atTop (𝓝 (∫ x, U.indicator f x ∂bohrRawQProbabilityMeasure l)) := by
  haveI := bohr_raw_q_probability_measure_isProb h
  apply tendsto_integral_of_dominated_convergence (fun _ => 2 * ‖f‖)
    (fun n => (majorant hc f n).continuous.aestronglyMeasurable) (integrable_const _)
  · intro n
    refine ae_of_all _ fun x => ?_
    have ha := cut_mem hc n x
    have hb := cut_mem (outside_closed U) n x
    have hd : |cut hc n x + cut (outside_closed U) n x - 1| ≤ 1 :=
      abs_le.mpr ⟨by linarith [ha.1,hb.1],by linarith [ha.2,hb.2]⟩
    rw [Real.norm_eq_abs]
    simp only [majorant,ContinuousMap.add_apply,ContinuousMap.mul_apply,ContinuousMap.sub_apply,
      ContinuousMap.smul_apply,ContinuousMap.one_apply,smul_eq_mul]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg ha.1,abs_of_nonneg (norm_nonneg _),two_mul]
    exact add_le_add ((mul_le_of_le_one_left (abs_nonneg _) ha.2).trans (f.norm_coe_le_norm x))
      (mul_le_of_le_one_right (norm_nonneg _) hd)
  filter_upwards [show ∀ᵐ x ∂bohrRawQProbabilityMeasure l, x ∉ frontier U from ae_iff.mpr
    (by simpa using hn)] with x hx
  simp only [majorant,ContinuousMap.add_apply,ContinuousMap.mul_apply,ContinuousMap.sub_apply,
    ContinuousMap.smul_apply,ContinuousMap.one_apply,smul_eq_mul]
  by_cases he : x ∈ U
  · have ho : x ∉ outside U := fun ht => hx ⟨subset_closure he,ht⟩
    simp only [indicator_of_mem he,cut_one hc _ he,one_mul,add_sub_cancel_left]
    simpa only [mul_zero,add_zero] using ((cut_zero (outside_closed U) ho).const_mul ‖f‖).const_add (f x)
  · have ho : x ∈ outside U := fun ht => he (interior_subset ht)
    simp only [indicator_of_notMem he,cut_one (outside_closed U) _ ho,add_sub_cancel_right]
    simpa only [zero_mul,mul_zero,add_zero] using
      ((cut_zero hc he).mul_const (f x)).add ((cut_zero hc he).const_mul ‖f‖)

#print axioms cut_zero
#print axioms majorizes
#print axioms approx_integral
end SixBirdsBH.Replica.Gravitational.MarkedLimit
