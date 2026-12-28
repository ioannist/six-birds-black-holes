import SixBirdsBH.Closure.Smoothness.FermiBump
import SixBirdsBH.Closure.Smoothness.FermiStripFirstExit

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.UnifiedFourD.Fermi
open scoped Topology
open Filter Set MeasureTheory
set_option maxHeartbeats 1100000

/-- The legacy mass function is numerical M in Planck units. -/
def physical (a c ℓ : ℝ) := ℓ * tiedPhysicalMass a c

theorem units {a c ℓ : ℝ} (hl : 0 < ℓ) :
    physical a c ℓ / ℓ = tiedPhysicalMass a c := by unfold physical; field_simp

theorem inverse_scale {c : ℝ} (hc : 0 < c) :
    Tendsto (fun a => (tiedPhysicalMass a c)⁻¹) (𝓝[>] (0:ℝ)) (𝓝[>] 0) := by
  have hp : 0 < Real.sqrt (8 * Real.pi / c) := by positivity
  have hm : Tendsto (fun a => tiedPhysicalMass a c) (𝓝[>] (0:ℝ)) atTop :=
    (tendsto_rpow_neg_nhdsGT_zero (show (-4/3:ℝ) < 0 by norm_num)).const_mul_atTop hp
  exact tendsto_inv_atTop_nhdsGT_zero.comp hm

def amplitude (R L : ℝ) := (1-R)/(6*L)

theorem hessian (p : Profile) (δ R L : ℝ) (hl : 0 < L) :
    p.f δ 0 = 0 ∧ deriv (p.f δ) 0 = 0 ∧
    amplitude R L * deriv (p.slope δ) 0 * L = (1-R)/6 := by
  obtain ⟨h₁,h₂,h₃⟩ := p.axis δ
  refine ⟨h₁,h₂.deriv,?_⟩
  rw [h₃.deriv,amplitude]
  field_simp

/-- Scalar and parallel 0101 components after the actual conformal
Hessian. The proper length unit is retained in both evaluations. -/
theorem event {a c ℓ d : ℝ} (ha : 0 < a) (hc : 0 < c) (hl : 0 < ℓ)
    (p : Profile) (δ R E L : ℝ) (hL : 0 < L)
    (hR : |R| ≤ d) (hE : |E| ≤ d) (hd : d < 1/7) :
    let H := amplitude R L * deriv (p.slope δ) 0 * L
    let normalized := (R + 6*H) * tiedPhysicalMass a c ^ 2
    normalized = (physical a c ℓ/ℓ)^2 ∧
    ℓ^2 * (normalized / (physical a c ℓ)^2) = 1 ∧
    0 < 1/6-7*d/6 ∧ 1/6-7*d/6 ≤ -(E-H) := by
  intro H normalized
  have he : H = (1-R)/6 := (hessian p δ R L hL).2.2
  have hn : normalized = tiedPhysicalMass a c ^ 2 := by
    unfold normalized; rw [he]; ring
  have hp := tiedPhysicalMass_pos ha hc
  rw [hn,units hl]
  refine ⟨rfl,?_,by linarith,?_⟩
  · unfold physical; field_simp
  · linarith only [he,(abs_le.mp hR).2,(abs_le.mp hE).2]

#print axioms units
#print axioms inverse_scale
#print axioms hessian
#print axioms event
end SixBirdsBH.Closure.Smoothness.UnifiedFourD.Fermi
