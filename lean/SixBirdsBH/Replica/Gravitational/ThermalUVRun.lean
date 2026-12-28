import SixBirdsBH.Replica.Gravitational.ThermalUVVarying
import SixBirdsBH.Replica.Gravitational.ThermalUVBounds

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

include hs in
theorem mark_limit (u : ℝ) :
    Tendsto (fun i => (cut (hl i) g Φ hΩ).en u) p (𝓝 ((continuum g Φ hΩ).en u)) :=
  (canonical_q_edge_energy_tendsto Φ u).comp hs

include hΦ hs in
theorem run_limit {Ts : ι → ℝ} (hT : Tendsto Ts p (𝓝 T)) (W : Writer H)
    {f : C(H,ℝ)} (hf : ∀ x, |f x| ≤ M) (k : ℕ) (hu : 0 ≤ u)
    (hts : ∀ i, 0 ≤ ts i) (ht : Tendsto ts p (𝓝 t)) {zs : ι → H} {z : H}
    (hz : Tendsto zs p (𝓝 z)) :
    Tendsto (fun i => (cut (hl i) g Φ hΩ).run (Ts i) W f k ((ts i,zs i),u)) p
      (𝓝 ((continuum g Φ hΩ).run T W f k ((t,z),u))) := by
  induction k generalizing u ts t zs z with
  | zero =>
    simp only [Rates.run,ContinuousMap.coe_mk]
    exact (stay_limit g hΦ hΩ hl hs hu ht).mul ((f.continuous.tendsto z).comp hz)
  | succ k ih =>
    simp only [Rates.run,Rates.advance,ContinuousMap.coe_mk]
    refine step_limit g hΦ hΩ hl hs (F:=M) hu hts ht ?_ ?_
    · intro i s ha v hb
      exact (cut (hl i) g Φ hΩ).run_le (Ts i) W hf k ha.1 hb.1 _
    · intro r hr v hv
      have hh := ht.mul_const r
      have hen := (mark_limit (Φ:=Φ) g hΩ hl hs u).sub (mark_limit (Φ:=Φ) g hΩ hl hs v)
      exact ih hv.1.le (fun i => (slot (hts i) hr).1) hh
        (((W k).continuous.tendsto _).comp ((hT.sub hh).prodMk_nhds (hen.prodMk_nhds hz)))

#print axioms mark_limit
#print axioms run_limit
end SixBirdsBH.Replica.Gravitational.ThermalUV
