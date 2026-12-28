import SixBirdsBH.Replica.Gravitational.ThermalUVStep

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.ThermalUV
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology BigOperators
set_option maxHeartbeats 560000
variable {l a C β lo hi Φ M K L q g Ω T F S : ℝ} {D : ℕ}
variable {u v t r x y z δ ε b : ℝ} {n m k : ℕ}


open SoftClock hiding unitCost window prior weight
open TwinRecord HardRecord BohrSpectralQuantiles BohrBeyEquilibrium
open BohrThermalEmissionContinuumReturn BohrBeyRigidity SourceLimit MarkedLimit
variable {J : Band}

variable {ι : Type*} {p : Filter ι} [p.NeBot] [p.IsCountablyGenerated]
variable {ls : ι → ℝ}

variable {H : Type*} [MetricSpace H] {ts : ι → ℝ} {Vs : ι → Plane} {V : Plane}
variable (g : ℝ) (hΦ : 0 < Φ) (hΩ : 0 < Ω)
  (hl : ∀ i, 0 < ls i) (hs : Tendsto ls p (𝓝[>] (0:ℝ)))

theorem dominated (hu : 0 ≤ u) {W : ι → ℝ → ℝ} {Z : ℝ → ℝ} (hc : ∀ i, Continuous (W i))
    (hb : ∀ᶠ i in p, ∀ v ∈ Ioo 0 u, |W i v| ≤ M)
    (hz : ∀ v ∈ Ioo 0 u, Tendsto (fun i => W i v) p (𝓝 (Z v))) :
    Tendsto (fun i => ∫ v in (0:ℝ)..u, W i v) p (𝓝 (∫ v in (0:ℝ)..u, Z v)) := by
  simp_rw [intervalIntegral.integral_of_le hu,integral_Ioc_eq_integral_Ioo]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => M)
    (.of_forall fun i => (hc i).aestronglyMeasurable) ?_ (integrable_const _) ?_
  · filter_upwards [hb] with i hi
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
    exact (Real.norm_eq_abs _).trans_le (hi v hv)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
  exact hz v hv

theorem row_le (A : Rates) (hu : 0 ≤ u) (hf : ∀ v ∈ Icc 0 u, |V (t,v)| ≤ F) :
    |A.row u V t| ≤ F * A.hazard u := by
  unfold Rates.row Rates.hazard
  rw [← intervalIntegral.integral_const_mul]
  refine (intervalIntegral.abs_integral_le_integral_abs hu).trans
    (intervalIntegral.integral_mono_on hu (A.row_int u t V).abs
      ((show Continuous (fun v => F * A.jump (u,v)) by fun_prop).intervalIntegrable _ _)
      (fun v hv => ?_))
  rw [abs_mul,abs_of_nonneg (A.down u v hv.1 hv.2),mul_comm]
  exact mul_le_mul_of_nonneg_right (hf v hv) (A.down u v hv.1 hv.2)

#print axioms dominated
#print axioms row_le
end SixBirdsBH.Replica.Gravitational.ThermalUV
