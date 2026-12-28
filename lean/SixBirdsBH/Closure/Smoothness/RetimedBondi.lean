import SixBirdsBH.Closure.Smoothness.RetimedFarMass
import SixBirdsBH.Closure.Smoothness.UnifiedFourDMatchedHistory

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.NarrowStation
set_option maxHeartbeats 1100000
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
variable (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (skew : ∀ x y, B x y = -B y x)
variable {x y v w t z : E} {r : ℝ} {S : Submodule ℝ E}

open SixBirdsBH.Singularity.Retirement Filter Set Real
open scoped Topology
namespace Shield

open Readout MeasureTheory

/-- The measured density is integrable from the tube. The radius
of exact saturation may depend on the compact band of dates. -/
theorem at_infinity {p : Frozen} {b a : ℝ} (tube : Tube p b) (w : Clock)
    (ha : 0 < a) (hk : a < p.k) (hw : w.Fits) :
    let m := bondi p b a w
    ∃ U > 0, ∃ L : ℝ → ℝ,
      (∀ u ≥ w.u₀, HasDerivAt m (-L u) u ∧ 0 < L u ∧
        IntegrableOn L (Ioi u) ∧ (∫ v in Ioi u, L v) = m u) ∧
      (∀ u ≥ U, Tendsto (enclosed p b a w u) atTop (𝓝 (m u))) ∧
      (∃ C > 0, ∀ u ∈ Ici U, m u ≤ C*u^(-w.σ)) ∧
      Tendsto (fun u => m u/(w.star*total p b a*w.q u)) atTop (𝓝 1) ∧
      Tendsto (fun u => L u/(-w.dq u)) atTop (𝓝 (w.star*total p b a)) ∧
      Tendsto m atTop (𝓝 0) := by
  intro m
  obtain ⟨L,hL,_,hA,hB⟩ := Readout.strict_loss tube ha hk hw
  obtain ⟨hpos,δ,hd,hδ⟩ := asymptotic tube w ha hk hw
  obtain ⟨c,C,U,hc,hC,hU,hU',hh⟩ := envelope w
  have he := UnifiedFourD.retimed_asymptotic_bondi_mass_discharge
    b p.density tube.integrable U w.σ w.star (total p b a) c C
    hU w.power (final_level hw) hpos hc hC w.q δ w.lam m L hh hd
    (fun u _ => hδ u) (fun u hu => (hL u (hU'.trans hu)).1)
    (fun u hu => (hL u (hU'.trans hu)).2)
  refine ⟨U,hU,L,fun u hu => ⟨(hL u hu).1,(hL u hu).2,hA u hu⟩,?_,
    he.1.2.2,he.1.1,hB,he.2.2.1⟩
  intro u hu
  exact (he.2.1 u hu).congr' ((far tube w ha (le_rfl : u ≤ u)).mono
    fun _ h => (h u ⟨le_rfl,le_rfl⟩).symm)

end Shield

#print axioms Shield.at_infinity
end SixBirdsBH.Closure.Smoothness.NarrowStation
