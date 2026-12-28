import SixBirdsBH.Replica.Gravitational.ThermalUVClock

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
theorem step_limit (hu : 0 ≤ u) (hts : ∀ i, 0 ≤ ts i) (ht : Tendsto ts p (𝓝 t))
    (hf : ∀ i, ∀ s ∈ Icc 0 (ts i), ∀ v ∈ Icc 0 u, |Vs i (s,v)| ≤ F)
    (hz : ∀ r ∈ Ioo (0:ℝ) 1, ∀ v ∈ Ioo 0 u,
      Tendsto (fun i => Vs i (ts i*r,v)) p (𝓝 (V (t*r,v)))) :
    Tendsto (fun i => (cut (hl i) g Φ hΩ).step (ts i) u (Vs i)) p
      (𝓝 ((continuum g Φ hΩ).step t u V)) := by
  simp_rw [scale]
  refine ht.mul (dominated (M:=F*((continuum g Φ hΩ).hazard u+1)) zero_le_one ?_ ?_ ?_)
  · intro i
    exact ((cut (hl i) g Φ hΩ).integrand (ts i) u (Vs i)).comp
      (continuous_const.mul continuous_id)
  · have hb := (hazard_limit g hΦ hΩ hl hs hu).eventually_lt_const
      (lt_add_one _)
    filter_upwards [hb] with i hi r hr
    have hF := (abs_nonneg _).trans (hf i _ (left_mem_Icc.mpr (hts i)) _ (left_mem_Icc.mpr hu))
    exact (bounded _ hu (hts i) hr (hf i)).trans (mul_le_mul_of_nonneg_left hi.le hF)
  · intro r hr
    exact (stay_limit g hΦ hΩ hl hs hu (ht.sub (ht.mul_const r))).mul
      (row_limit g hΦ hΩ hl hs hu (fun i v hv =>
        hf i _ (slot (hts i) hr) v (Ioo_subset_Icc_self hv)) (hz r hr))

#print axioms step_limit
end SixBirdsBH.Replica.Gravitational.ThermalUV
