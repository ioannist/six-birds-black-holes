import SixBirdsBH.Replica.Gravitational.ThermalMarkWeights

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.ThermalMark
open SixBirdsBH.Access.ThermalCoolingHeralded SixBirdsQGGR SixBirdsBH.Replica.Scrambling Filter MeasureTheory Real
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology InnerProductSpace Kronecker ENNReal NNReal
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1300000
open scoped ComplexConjugate
variable {μ t T δ ε : ℝ} {D n : ℕ}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

namespace Series
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
variable (s : Series H F)

def cross (μ T : ℝ) (l : Readout (s.meter μ)) := (inner ℂ ((s.air μ).U T (s.cell μ).b.e)
  (l.A ((s.air μ).U T ((s.pol μ).W (s.cell μ).b.e)))).re

/-- Uniform test formulation of the complete distance. The reference,
effect, input slices, and all tail probabilities are quantified AFTER
the date range and tolerance have been fixed. The same supported
measure-and-prepare channel is used for every test. -/
def Return (v : ℝ → ℝ) := ∀ ε : ℝ, 0 < ε → ∀ᶠ μ in atTop,
  0 < v μ * (1-s.kernel μ) ∧
  ∀ T ∈ Set.Icc 0 (window μ), ∀ u ∈ Set.Icc 0 (1-v μ),
  ∀ (l : Readout (s.meter μ)) (p : Parts),
    |p.original (v μ) (s.kernel μ) (s.cross μ T l) -
      p.supported (v μ) (s.kernel μ) u| ≤ ε

theorem channel (v : ℝ → ℝ) (hv : Tendsto v atTop (𝓝 1))
    (hok : ∀ᶠ μ in atTop, v μ ∈ Set.Icc (0:ℝ) 1) (h : (Cell.path s.cell).Ready)
    (hb : ∀ᶠ μ in atTop, (s.body μ).Birth)
    (hq : ∀ᶠ μ in atTop, |(s.air μ).q| ≤ 1) : s.Return v := by
  intro ε he
  have hw : Tendsto (fun μ => v μ * (1 - s.kernel μ)) atTop (𝓝 1) := by
    simpa using hv.mul (tendsto_const_nhds (x := (1:ℝ)) |>.sub (s.kernel_paid h.flat))
  have hd : Tendsto (fun μ => 1-v μ*(1-s.kernel μ)+2*s.cost μ) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ)) |>.sub hw).add ((s.cost_paid h).const_mul 2)
  filter_upwards [hok,hw.eventually (lt_mem_nhds zero_lt_one),hd.eventually (gt_mem_nhds he),
    s.all_fields hb hq] with μ hx hu hh hp
  refine ⟨hu,fun T ht u ht' l p => ?_⟩
  have hz : |s.cross μ T l| ≤ s.cost μ := (Complex.abs_re_le_norm _).trans (hp T ht l)
  exact (p.error hx (s.kernel_unit μ) ht'.1 ht'.2 hu hz).trans (le_of_lt hh)
end Series

#print axioms Series.cross
#print axioms Series.Return
#print axioms Series.channel
end SixBirdsBH.Replica.Gravitational.ThermalMark
