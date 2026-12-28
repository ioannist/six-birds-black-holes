import SixBirdsBH.Replica.Gravitational.ThermalUVWindow
import SixBirdsBH.Replica.Gravitational.ThermalUVRegulated

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.ThermalUV
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology BigOperators
set_option maxHeartbeats 560000
variable {l a C β lo hi Φ M K L q g Ω T F S : ℝ} {D : ℕ}
variable {u v t r x y z δ ε b : ℝ} {n m k : ℕ}


open SoftClock hiding unitCost window
open TwinRecord HardRecord BohrSpectralQuantiles BohrBeyEquilibrium
open BohrThermalEmissionContinuumReturn BohrBeyRigidity SourceLimit MarkedLimit
variable {J : Band}

theorem eventually_inside (u : ℝ) :
    ∀ᶠ l in 𝓝[>] (0:ℝ), u < Real.pi/l := by
  have he := (show Tendsto (fun t : ℝ => t) (𝓝[>] (0:ℝ)) (𝓝 0) from
    nhdsWithin_le_nhds).mul_const u
  rw [zero_mul] at he
  filter_upwards [self_mem_nhdsWithin,he.eventually_lt_const Real.pi_pos] with l hl h
  exact (lt_div_iff₀' hl).mpr h

theorem band_ae (hΦ : 0 < Φ) (J : Band) :
    ∀ᵐ u ∂volume.restrict (Ioi (0:ℝ)), ∀ᶠ l in 𝓝[>] (0:ℝ),
      u ∈ inside l Φ J ↔ energy Φ u ∈ window J := by
  rcases J with _|⟨b,c⟩
  · exact .of_forall fun u => (eventually_inside u).mono fun l hl =>
      ⟨fun _ => trivial,fun _ => ⟨hl,trivial⟩⟩
  filter_upwards [atom_avoid hΦ b,atom_avoid hΦ c] with u hb hc
  have h : Tendsto (fun l => canonicalQEdgeEnergy l Φ u)
      (𝓝[>] (0:ℝ)) (𝓝 (energy Φ u)) := canonical_q_edge_energy_tendsto Φ u
  have h1 : ∀ᶠ l in 𝓝[>] (0:ℝ), b ≤ canonicalQEdgeEnergy l Φ u ↔ b ≤ energy Φ u := by
    rcases hb.lt_or_gt with he|he
    · exact (h.eventually_lt_const he).mono fun _ hm => iff_of_false hm.not_ge he.not_ge
    · exact (h.eventually_const_lt he).mono fun _ hm => iff_of_true hm.le he.le
  have h2 : ∀ᶠ l in 𝓝[>] (0:ℝ), canonicalQEdgeEnergy l Φ u ≤ c ↔ energy Φ u ≤ c := by
    rcases hc.lt_or_gt with he|he
    · exact (h.eventually_lt_const he).mono fun _ hm => iff_of_true hm.le he.le
    · exact (h.eventually_const_lt he).mono fun _ hm => iff_of_false hm.not_ge he.not_ge
  filter_upwards [eventually_inside u,h1,h2] with l hl h₁ h₂
  exact (and_iff_right hl).trans (and_congr h₁ h₂)

def density (Φ β : ℝ) (J : Band) := (energy Φ ⁻¹' window J).indicator
    (fun u => canonicalEdgeDensity u * Real.exp (-(β*energy Φ u)))

theorem thermal_lim (hΦ : 0 < Φ) (β : ℝ) (J : Band) :
    ∀ᵐ u ∂volume.restrict (Ioi (0:ℝ)), Tendsto (fun l => thermal l Φ β J u)
      (𝓝[>] (0:ℝ)) (𝓝 (density Φ β J u)) := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi,band_ae hΦ J] with u hu he
  by_cases hw : energy Φ u ∈ window J
  · rw [density,indicator_of_mem (show u ∈ energy Φ ⁻¹' window J from hw)]
    have ht := (canonical_q_edge_density_tendsto u hu).mul
      (Real.continuous_exp.continuousAt.tendsto.comp
        ((canonical_q_edge_energy_tendsto Φ u).const_mul β).neg)
    exact ht.congr' (he.mono fun _ hr => (indicator_of_mem (hr.mpr hw) _).symm)
  rw [density,indicator_of_notMem (show u ∉ energy Φ ⁻¹' window J from hw)]
  exact tendsto_const_nhds.congr' (he.mono fun _ hr => (indicator_of_notMem (hr.not.mpr hw) _).symm)

#print axioms eventually_inside
#print axioms band_ae
#print axioms density
#print axioms thermal_lim
end SixBirdsBH.Replica.Gravitational.ThermalUV
