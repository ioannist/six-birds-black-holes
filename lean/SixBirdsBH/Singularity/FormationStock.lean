import SixBirdsBH.Singularity.FormationUniform
import SixBirdsBH.Singularity.FormationBlend
import SixBirdsBH.Singularity.FormationChoice

noncomputable section
namespace SixBirdsBH.Singularity.Formation
open scoped NNReal Topology
open Filter Set
set_option maxHeartbeats 1300000

namespace Plant
/-- Uniform radial controls before selecting the core parameter.
No trajectory or post-debit expansion is supplied. -/
structure Stock (p : Plant) where
  d₁ : ℝ
  d₂ : ℝ
  width : 1 < d₁ ∧ d₁ < d₂ ∧ d₂ < 4
  low : 0 < p.l
  lapse : ∀ t ∈ p.calendar, ∀ r ∈ p.tube, p.B (t,r) ∈ Icc p.l p.b
  high : 1 ≤ (p.b:ℝ)
  past : 4 < p.L
  profile : ∀ y, 0 ≤ y → 0 ≤ p.P y ∧ p.P y ≤ y ∧ p.P y ≤ p.total
  exactBand : ∀ y ∈ Icc d₁ d₂, p.P y = y
  constant : ∀ y ≥ p.L, p.P y = p.total
  settled : 4*p.total < p.L
  cut : ∀ r ∈ p.tube, p.cut r ∈ Icc 0 1
  beyond : ∀ r ≥ 1, p.cut r = 1
  cubic : ∀ r ∈ p.tube, p.diffuse r ≤ r^3/4
  tiny : p.stock ≤ 1/400
  solvent : ∀ r ∈ p.tube, (p.a*p.total/2)*p.cut r ≤ p.diffuse r
  share : p.a*p.total/2 ≤ p.stock

namespace Stock
variable {p : Plant} {c K t r d : ℝ} (s : Stock p)
include s

theorem window_in (hr : r ∈ window) : r ∈ p.tube := by
  refine ⟨by linarith [hr.1],?_⟩
  rw [p.clocks.2.2.2]
  linarith [hr.2,s.high]

theorem paid (ha : 0 < p.a) (hd : d ∈ Icc (0:ℝ) 1) (hr : r ∈ p.tube) :
    0 ≤ p.removed d ∧ p.removed d ≤ p.stock ∧
    0 ≤ p.diffuse r - p.removed d*p.cut r := by
  have hp := (s.profile 0 le_rfl).1.trans (s.profile 0 le_rfl).2.2
  have h₀ := sub_nonneg.mpr hd.2
  have he : p.removed d ≤ p.a*p.total/2 := by
    unfold removed
    linarith only [mul_nonneg hd.1 (mul_nonneg ha.le hp)]
  exact ⟨by unfold removed; positivity,he.trans s.share,
    sub_nonneg.mpr ((mul_le_mul_of_nonneg_right he (s.cut _ hr).1).trans (s.solvent _ hr))⟩

theorem charges (b : Blend p) (f : Family p) (g : Front p)
    (ha : 0 < p.a) (hd : d ∈ Icc (0:ℝ) 1) (ht : t ∈ p.calendar) (hr : r ∈ p.tube) :
    p.mix t r ∈ Icc 0 1 ∧ 0 ≤ p.regular d t r ∧ p.regular d t r ≤ r^3 ∧
    p.regular d t r ≤ p.stock + p.Q r := by
  obtain ⟨hm,hk,hl⟩ := s.paid ha hd hr
  obtain ⟨hQ,hq,_,h₃⟩ := b.limits hr.1
  obtain ⟨⟨hx,hy⟩,⟨hi,hj⟩⟩ := f.held _ ht
  have hz := sub_nonneg.mpr hy
  obtain ⟨hs,hu⟩ := s.cut _ hr
  have h₀ := sub_nonneg.mpr hk
  have hw := add_nonneg hi (mul_nonneg hz h₀)
  have hc := mul_nonneg hm hs
  have hdif : p.diffuse r - p.removed d*p.cut r ≤ p.diffuse r := sub_le_self _ hc
  have h1 := mul_le_of_le_one_left hl hy
  have h2 := mul_le_of_le_one_left h₀ (sub_le_self _ hx)
  have h3 := mul_le_mul_of_nonneg_right (show p.incoming t +
    (1-p.retained t)*(p.stock - p.removed d) ≤ 2 by linarith [g.bulk]) hQ
  refine ⟨⟨by unfold mix; positivity,?_⟩,add_nonneg (mul_nonneg hx hl) (mul_nonneg hw hQ),?_,?_⟩
  · unfold mix
    linarith [mul_le_of_le_one_right hx hu,mul_le_of_le_one_right hz hq]
  · unfold regular
    linarith only [h1,h3,hdif,h₃,s.cubic _ hr,pow_nonneg hr.1 3]
  · have u₁ := mul_le_mul_of_nonneg_left (hdif.trans (g.limit r hr).1) hx
    have u₂ := mul_le_of_le_one_right (mul_nonneg hz h₀) hq
    have u₃ := mul_le_mul_of_nonneg_left (sub_le_self p.stock hm) hz
    unfold regular
    linarith only [u₁,u₂,u₃,mul_le_of_le_one_left hQ hj]

end Stock
end Plant

#print axioms Plant.Stock.window_in
#print axioms Plant.Stock.paid
#print axioms Plant.Stock.charges
end SixBirdsBH.Singularity.Formation
