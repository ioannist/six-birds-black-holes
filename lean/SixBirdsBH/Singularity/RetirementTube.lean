import SixBirdsBH.Singularity.RetirementSeedIdentity
import SixBirdsBH.Singularity.BondiRetirementFlux
import Mathlib.Analysis.Calculus.FDeriv.Measurable

noncomputable section
namespace SixBirdsBH.Singularity.Retirement
open scoped Topology
open Filter Set MeasureTheory
set_option maxHeartbeats 1100000

/-- A common physical tube. No asymptotic or function bounds need
to be supplied by the user of the eventual selection below. -/
structure Tube (p : Frozen) (b : ℝ) : Prop where
  large : 1 ≤ b
  weak : 16*p.μ ≤ b
  value : ∀ r ≥ b, p.mass r ∈ Ioo (0:ℝ) (2*p.μ)
  measured : ∀ r ≥ b, p.mass r = r/2*(1-p.compact r)
  jet : ∀ r ≥ b, HasDerivAt p.mass (p.density r) r
  rate : ∀ r ≥ b, 0 < p.density r ∧ p.density r ≤ 2*p.d*p.k*r^(-1-p.k)

namespace Frozen
variable (p : Frozen) {r : ℝ}
theorem tubes : ∀ᶠ b in atTop, Tube p b := by
  have hh := p.mass_jet.value.eventually (Ioo_mem_nhds p.μ_pos
    (show p.μ < 2*p.μ by linarith [p.μ_pos]))
  have h := hh.and (p.mass_jet.smooth.and (p.tail.and p.branch))
  obtain ⟨B,hB⟩ := eventually_atTop.mp h
  filter_upwards [eventually_ge_atTop B,eventually_ge_atTop 1,
    eventually_ge_atTop (16*p.μ)] with b hb ht hv
  refine ⟨ht,hv,fun r h => (hB r (hb.trans h)).1,?_,
    fun r h => (hB r (hb.trans h)).2.1.hasDerivAt,fun r h => (hB r (hb.trans h)).2.2.1⟩
  intro r hr
  exact p.measured (zero_lt_one.trans_le (ht.trans hr)) (hB r (hb.trans hr)).2.2.2

theorem measurable : Measurable p.density := measurable_deriv p.mass

end Frozen

namespace Tube
variable {p : Frozen} {b : ℝ} (t : Tube p b)
include t
theorem pos : 0 < b := zero_lt_one.trans_le t.large
theorem stocked : 0 < p.mass b := (t.value b le_rfl).1
theorem tail (r : ℝ) (hr : r ∈ Ioi b) :
    0 ≤ p.density r ∧ p.density r ≤ 2*p.d*p.k*r^(-1-p.k) :=
  ⟨(t.rate _ hr.le).1.le,(t.rate _ hr.le).2⟩
end Tube

#print axioms Frozen.tubes
#print axioms Frozen.measurable
#print axioms Tube.pos
#print axioms Tube.stocked
#print axioms Tube.tail
end SixBirdsBH.Singularity.Retirement
