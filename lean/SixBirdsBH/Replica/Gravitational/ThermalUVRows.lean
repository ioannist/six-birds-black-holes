import SixBirdsBH.Replica.Gravitational.ThermalUVIntegrate
import SixBirdsBH.Replica.Gravitational.ThermalUVContinuum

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

include hΦ hs in
theorem row_limit (hu : 0 ≤ u) (hf : ∀ i v, v ∈ Ioo 0 u → |Vs i (ts i,v)| ≤ F)
    (hz : ∀ v ∈ Ioo 0 u, Tendsto (fun i => Vs i (ts i,v)) p (𝓝 (V (t,v)))) :
    Tendsto (fun i => (cut (hl i) g Φ hΩ).row u (Vs i) (ts i)) p
      (𝓝 ((continuum g Φ hΩ).row u V t)) := by
  obtain ⟨B,hB⟩ := isCompact_Icc.bddAbove_image
    (f:=fun v => |(continuum g Φ hΩ).jump (u,v)|) (K:=Icc 0 u)
    (show Continuous (fun v => |(continuum g Φ hΩ).jump (u,v)|) by fun_prop).continuousOn
  refine dominated (M:=(B+1)*F) hu (fun i => ?_) ?_ ?_
  · fun_prop
  · filter_upwards [uniform_rates g hΦ hΩ hl hs hu 1 one_pos] with i hi v hv
    have H := hi u (right_mem_Icc.mpr hu) v hv
    have hh := hB (mem_image_of_mem _ (Ioo_subset_Icc_self hv))
    have hj : |(cut (hl i) g Φ hΩ).jump (u,v)| ≤ B+1 := by
      have hh' : |(continuum g Φ hΩ).jump (u,v)| ≤ B := hh
      rw [abs_le] at H hh' ⊢
      constructor <;> linarith
    rw [abs_mul]
    exact mul_le_mul hj (hf i v hv) (abs_nonneg _) ((abs_nonneg _).trans hj)
  · intro v hv
    refine Tendsto.mul ?_ (hz v hv)
    refine Metric.tendsto_nhds.mpr fun ε he => ?_
    filter_upwards [uniform_rates g hΦ hΩ hl hs hu (ε/2) (half_pos he)] with i hi
    rw [Real.dist_eq]
    exact (hi u (right_mem_Icc.mpr hu) v hv).trans_lt (half_lt_self he)

include hΦ hs in
theorem hazard_limit (hu : 0 ≤ u) :
    Tendsto (fun i => (cut (hl i) g Φ hΩ).hazard u) p
      (𝓝 ((continuum g Φ hΩ).hazard u)) := by
  simpa only [Rates.row,Rates.hazard,ContinuousMap.one_apply,mul_one] using
    row_limit g hΦ hΩ hl hs (F:=1) (Vs:=fun _ => 1) (V:=1) (ts:=fun _ => 0) (t:=0)
      hu (by intros; simp) (fun _ _ => tendsto_const_nhds)

#print axioms row_limit
#print axioms hazard_limit
end SixBirdsBH.Replica.Gravitational.ThermalUV
