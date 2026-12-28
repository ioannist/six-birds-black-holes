import SixBirdsBH.Replica.Gravitational.ThermalUVAll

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

/-- Joint convergence when the observation time tends to any t in a
compact window implies uniform convergence on that window. -/
theorem compact {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {z : X → ℝ} {w : ι → X → ℝ}
    (h : ∀ t, Tendsto (fun q : ι × X => w q.1 q.2) (p ×ˢ 𝓝 t) (𝓝 (z t))) :
    TendstoUniformly w z p := by
  refine tendstoLocallyUniformly_iff_tendstoUniformly_of_compactSpace.mp
    (Metric.tendstoLocallyUniformly_iff.mpr fun ε he t => ?_)
  have hc : ∀ s, Tendsto (fun i => w i s) p (𝓝 (z s)) :=
    fun s => (h s).comp (tendsto_id.prodMk tendsto_const_nhds)
  obtain ⟨U,hU,V,hV,hUV⟩ := Filter.mem_prod_iff.mp
    (Metric.tendsto_nhds.mp (h t) (ε/2) (half_pos he))
  refine ⟨V,hV,?_⟩
  filter_upwards [hU] with i hi s hs
  have hh (j) (hj : j ∈ U) : dist (w j s) (z t) < ε/2 :=
    hUV (show (j,s) ∈ U ×ˢ V from ⟨hj,hs⟩)
  have hl : dist (z s) (z t) ≤ ε/2 :=
    le_of_tendsto ((hc s).dist tendsto_const_nhds) (by filter_upwards [hU] with j hj; exact (hh j hj).le)
  exact (dist_triangle_right _ _ (z t)).trans_lt (by linarith [hh i hi])

theorem uniform {S : ι → Icc (0:ℝ) L → Setup} (f : Payoffs)
    (hΩ : 0 < Ω) (hF : 0 ≤ F) (hf : ∀ k x, |f k x| ≤ F)
    (hpath : ∀ t : Icc (0:ℝ) L,
      Family (fun q : ι × Icc (0:ℝ) L => S q.1 q.2) (p ×ˢ 𝓝 t) Φ β g Ω t J)
    {B : ι → Icc (0:ℝ) L → ℝ}
    (ht : ∀ i t, Tendsto ((S i t).prediction ((S i t).books Setup.total)) atTop (𝓝 1))
    (hB : ∀ i t, Tendsto ((S i t).prediction ((S i t).books f)) atTop (𝓝 (B i t))) :
    TendstoUniformly B (fun t => answer (continuum g Φ hΩ) f Φ β J t) p :=
  compact fun t => (hpath t).complete f hF hf (fun q => ht q.1 q.2) (fun q => hB q.1 q.2)

#print axioms compact
#print axioms uniform
end SixBirdsBH.Replica.Gravitational.ThermalUV
