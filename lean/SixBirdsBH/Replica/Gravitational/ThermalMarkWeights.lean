import SixBirdsBH.Replica.Gravitational.ThermalMarkSeries

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.ThermalMark
open SixBirdsBH.Access.ThermalCoolingHeralded SixBirdsQGGR SixBirdsBH.Replica.Scrambling Filter MeasureTheory Real
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology InnerProductSpace Kronecker ENNReal NNReal
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1300000
open scoped ComplexConjugate
variable {μ t T δ ε : ℝ} {D n : ℕ}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Probabilities of an effect on an arbitrary reference and the complete
field. The entries are normalized components of the *one* preparation.
Zero-weight components can be assigned any state. -/
structure Parts where
  good : Set.Icc (0:ℝ) 1
  kernel : Set.Icc (0:ℝ) 1
  rest : Set.Icc (0:ℝ) 1
  outside : Set.Icc (0:ℝ) 1

namespace Parts
variable (p : Parts)

def original (v k z : ℝ) :=
  v*((1-k)*p.good.val + k*p.kernel.val + 2*z) + (1-v)*p.rest.val

def supported (v k u : ℝ) :=
  (v*(1-k)*p.good.val + u*p.outside.val) / (v*(1-k)+u)

theorem split_bound {v k u : ℝ} (hv : v ∈ Set.Icc (0:ℝ) 1)
    (hk : k ∈ Set.Icc (0:ℝ) 1) (hu : 0 ≤ u) (ht : u ≤ 1-v) (hp : 0 < v*(1-k)) :
    v*(1-k)*p.good.val ≤ p.supported v k u ∧
    p.supported v k u ≤ v*(1-k)*p.good.val + (1-v*(1-k)) := by
  have h : v*(1-k)+u ≤ 1 := by nlinarith [mul_nonneg hv.1 hk.1]
  have hq : 0 < v*(1-k)+u := by linarith
  have hl (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
      v*(1-k)*a ≤ (v*(1-k)*a + u*b)/(v*(1-k)+u) := by
    rw [le_div_iff₀ hq]
    exact (mul_le_of_le_one_right (mul_nonneg hp.le ha) h).trans
      (le_add_of_nonneg_right (mul_nonneg hu hb))
  refine ⟨hl _ _ p.good.2.1 p.outside.2.1,?_⟩
  have he : 1 - p.supported v k u =
      (v*(1-k)*(1-p.good.val) + u*(1-p.outside.val))/(v*(1-k)+u) := by
    unfold supported
    field_simp
    ring
  have h₁ := hl _ _ (sub_nonneg.mpr p.good.2.2) (sub_nonneg.mpr p.outside.2.2)
  rw [← he] at h₁
  linarith

theorem error {v k u z : ℝ} (hv : v ∈ Set.Icc (0:ℝ) 1)
    (hk : k ∈ Set.Icc (0:ℝ) 1) (hu : 0 ≤ u) (ht : u ≤ 1-v) (hp : 0 < v*(1-k))
    (hz : |z| ≤ δ) : |p.original v k z - p.supported v k u| ≤
      1-v*(1-k)+2*δ := by
  have hk0 := mul_nonneg hv.1 hk.1
  have hr := sub_nonneg.mpr hv.2
  obtain ⟨h0,h1⟩ := p.split_bound hv hk hu ht hp
  have ha := (mul_le_of_le_one_left (abs_nonneg z) hv.2).trans hz
  rw [← abs_of_nonneg hv.1,← abs_mul] at ha
  obtain ⟨hl,hh⟩ := abs_le.mp ha
  unfold original
  rw [abs_le]
  constructor
  · linarith [mul_nonneg hk0 p.kernel.2.1, mul_nonneg hr p.rest.2.1]
  · linarith [mul_le_of_le_one_right hk0 p.kernel.2.2,mul_le_of_le_one_right hr p.rest.2.2]
end Parts

#print axioms Parts.original
#print axioms Parts.supported
#print axioms Parts.split_bound
#print axioms Parts.error
end SixBirdsBH.Replica.Gravitational.ThermalMark
