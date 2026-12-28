import SixBirdsBH.Replica.Gravitational.SoftClockImages

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.SoftClock
open Matrix Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix BigOperators
set_option maxHeartbeats 1500000

open Real

def imageTerm (b : ℝ) (n : ℕ) (d : ℝ) :=
  inv4 (b+d+n*b) + inv4 (b+(b-d)+n*b)

def images (b d : ℝ) := ∑' n, (Ioo 0 b).indicator (imageTerm b n) d

theorem image_nonneg (b d : ℝ) (n : ℕ) :
    0 ≤ (Ioo 0 b).indicator (imageTerm b n) d := by
  apply indicator_nonneg
  intro t _
  unfold imageTerm inv4
  positivity

theorem image_prices {b₀ b : ℝ} (hb₀ : 0 < b₀) (hb : b₀ ≤ b) (d : ℝ) :
    Summable (fun n => (Ioo 0 b).indicator (imageTerm b n) d) ∧
    |images b d| ≤ imageCost b₀ * exp (-2*b) := by
  let c := 2 * unitCost b₀ * exp (-2*b)
  have hc : 0 ≤ c := by unfold c unitCost; positivity
  obtain ⟨hl,hu⟩ := ratio_ok hb₀
  have hh (n : ℕ) : (Ioo 0 b).indicator (imageTerm b n) d ≤ c*ratio b₀ ^ n := by
    by_cases h : d ∈ Ioo 0 b
    · rw [indicator_of_mem h,imageTerm]
      unfold c
      linarith [image_side hb₀ hb h.1.le n,image_side hb₀ hb (sub_nonneg.mpr h.2.le) n]
    · rw [indicator_of_notMem h]
      positivity

  have hs := (summable_geometric_of_lt_one hl.le hu).mul_left c
  have he := hs.of_nonneg_of_le (image_nonneg b d) hh
  refine ⟨he,?_⟩
  rw [images,abs_of_nonneg (tsum_nonneg (image_nonneg b d))]
  refine (he.tsum_le_tsum hh hs).trans_eq ?_
  rw [tsum_mul_left,tsum_geometric_of_lt_one hl.le hu]
  unfold c imageCost
  ring

theorem images_meas {b : ℝ} (hb : 0 < b) : Measurable (images b) := by
  let f (n : ℕ) := (Ioo 0 b).indicator (imageTerm b n)
  have hm (n : ℕ) : Measurable (f n) := by
    refine Measurable.indicator ?_ measurableSet_Ioo
    unfold imageTerm inv4
    fun_prop (disch := measurability)
  refine measurable_of_tendsto_metrizable
    (f := fun m : ℕ => fun d : ℝ => ∑ n ∈ Finset.range m, f n d)
    (fun m => Finset.measurable_sum _ fun n _ => hm n)
    (tendsto_pi_nhds.mpr fun d => ?_)
  exact (image_prices hb le_rfl d).1.hasSum.tendsto_sum_nat

#print axioms image_nonneg
#print axioms image_prices
#print axioms images_meas
end SixBirdsBH.Replica.Gravitational.SoftClock
