import SixBirdsBH.Replica.Gravitational.ThermalWindowFamily

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.ThermalWindow
open SixBirdsBH.Access.ThermalCoolingHeralded SixBirdsQGGR SixBirdsBH.Replica.Scrambling Filter MeasureTheory Real
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology InnerProductSpace Kronecker ENNReal NNReal
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1300000
variable {x y s t ν ω T : ℝ}

namespace Family
variable (d : Family)

def high (s : ℝ) := s^2/(4*d.phi)
def low (ν s : ℝ) := √(s^2-4*d.phi*ν)
def mid := 4*π*d.μ
def window := Set.Icc d.mid (d.mid+√d.μ)

theorem mid_ge : 12*d.μ ≤ d.mid := by
  unfold mid
  nlinarith [mul_le_mul_of_nonneg_right Real.pi_gt_three.le d.pos.le]

theorem in_window (hs : s ∈ d.window) : 12 ≤ s ∧ s ≤ (4*π+1)*d.μ := by
  obtain ⟨hl,hu⟩ := hs
  have he : √d.μ ≤ d.μ := by
    apply le_of_sq_le_sq _ d.pos.le
    rw [sq_sqrt d.pos.le]
    exact le_self_pow₀ d.large (by decide)
  refine ⟨by linarith [d.mid_ge,d.large],?_⟩
  unfold mid at hu
  linarith

theorem strip (hs : s ∈ d.window) (hv : ν ∈ Set.Icc (1/2:ℝ) (7/2)) :
    0 < s^2-4*d.phi*ν ∧ d.low ν s ^2 = s^2-4*d.phi*ν ∧
    1 ≤ d.low ν s ∧ d.low ν s ≤ s ∧ 2*π*d.low ν s ≥ 2*π*s-6*d.β := by
  have hm := d.pos
  have hb := d.beta
  have hp := d.phi_pos
  have hs' := hs.1
  have h0 := (d.in_window hs).1
  have h1 : 12*d.μ ≤ s := d.mid_ge.trans hs'
  have hn := hv.1
  have hx : 4*d.phi*ν ≤ 14*d.μ^2 := by
    have hh := mul_le_mul_of_nonneg_left hv.2 hp.le
    have he : d.phi ≤ d.μ^2 := by unfold phi; nlinarith [d.size]
    nlinarith
  have h2 : (s/2)^2 < s^2 - 4*d.phi*ν := by
    nlinarith [pow_le_pow_left₀ (by positivity) h1 2]
  have h3 := lt_of_le_of_lt (sq_nonneg _) h2
  have ht : d.low ν s ^ 2 = s^2-4*d.phi*ν := sq_sqrt h3.le
  have ht0 : 0 ≤ d.low ν s := sqrt_nonneg _
  have ht1 : s/2 ≤ d.low ν s := le_of_sq_le_sq (h2.le.trans_eq ht.symm) ht0
  have ht2 : d.low ν s ≤ s := le_of_sq_le_sq (by nlinarith) (by linarith)
  refine ⟨h3,ht,by linarith,ht2,?_⟩
  have hx' : (s-d.low ν s)*(6*π*d.μ) ≤ 14*d.β*d.μ := by
    have hi : 6*π*d.μ ≤ s+d.low ν s := by unfold mid at hs';linarith
    refine (mul_le_mul_of_nonneg_left hi (sub_nonneg.mpr ht2)).trans ?_
    have he := mul_le_mul_of_nonneg_left hv.2 hp.le
    unfold phi at he ht
    nlinarith
  apply le_of_mul_le_mul_right _ hm
  nlinarith [mul_pos hb hm]

end Family

#print axioms Family.high
#print axioms Family.low
#print axioms Family.mid
#print axioms Family.window
#print axioms Family.mid_ge
#print axioms Family.in_window
#print axioms Family.strip
end SixBirdsBH.Replica.Gravitational.ThermalWindow
