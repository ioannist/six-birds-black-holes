import SixBirdsBH.Replica.Gravitational.ThermalUVRows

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

def sample (A : Rates) (t u : ℝ) (V : Plane) (r : ℝ) :=
  A.stay (t-t*r) u * A.row u V (t*r)

theorem scale (A : Rates) (t u : ℝ) (V : Plane) :
    A.step t u V = t * ∫ r in (0:ℝ)..1, sample A t u V r := by
  simpa only [smul_eq_mul,mul_zero,mul_one] using
    (intervalIntegral.smul_integral_comp_mul_left
      (a:=0) (b:=1) (fun x => A.stay (t-x) u * A.row u V x) t).symm

theorem slot (ht : 0 ≤ t) (hr : r ∈ Ioo (0:ℝ) 1) : t*r ∈ Icc 0 t :=
  ⟨mul_nonneg ht hr.1.le,mul_le_of_le_one_right ht hr.2.le⟩

theorem bounded (A : Rates) (hu : 0 ≤ u) (ht : 0 ≤ t) (hr : r ∈ Ioo (0:ℝ) 1)
    (hf : ∀ s ∈ Icc 0 t, ∀ v ∈ Icc 0 u, |V (s,v)| ≤ F) :
    |sample A t u V r| ≤ F * A.hazard u := by
  rw [sample,abs_mul,abs_of_pos (A.stay_pos _ _)]
  exact (mul_le_of_le_one_left (abs_nonneg _)
      (A.stay_le (sub_nonneg.mpr (slot ht hr).2) hu)).trans (row_le A hu (hf _ (slot ht hr)))

include hΦ hs in
theorem stay_limit (hu : 0 ≤ u) (ht : Tendsto ts p (𝓝 t)) :
    Tendsto (fun i => (cut (hl i) g Φ hΩ).stay (ts i) u) p
      (𝓝 ((continuum g Φ hΩ).stay t u)) :=
  (Real.continuous_exp.tendsto _).comp (ht.neg.mul (hazard_limit g hΦ hΩ hl hs hu))

#print axioms scale
#print axioms slot
#print axioms bounded
#print axioms stay_limit
end SixBirdsBH.Replica.Gravitational.ThermalUV
