import SixBirdsBH.Singularity.FormationProfile

noncomputable section
namespace SixBirdsBH.Singularity.Formation
open scoped NNReal Topology
open Filter Set
set_option maxHeartbeats 1300000

namespace Plant
def trials (p : Plant) (c K : ℝ) := Icc (c*p.a) (K*p.a) ∪ {1}
def window := Icc (99/50:ℝ) (101/50)

structure Setting (p : Plant) (c K : ℝ) where
  d₁ : ℝ
  d₂ : ℝ
  r₀ : ℝ
  D : ℝ
  ap : 0 < p.a
  cp : 0 < c
  order : c < K
  small : K*p.a ≤ 1/2
  err : D*p.a^2 ≤ c*p.a/2
  low : 0 < p.l
  lapse : ∀ t ∈ p.calendar, ∀ r ∈ p.tube, p.B (t,r) ∈ Icc p.l p.b
  width : 1 < d₁ ∧ d₁ < d₂ ∧ d₂ < 4
  slow : (p.b:ℝ)*c*6 < d₂-d₁
  close : d₂*p.a < 1
  past : 4 < p.L
  radius : p.L*p.a ≤ Real.sqrt p.a
  split : Real.sqrt p.a ≤ r₀
  profile : ∀ y, 0 ≤ y → 0 ≤ p.P y ∧ p.P y ≤ y ∧ p.P y ≤ p.total
  exactBand : ∀ y ∈ Icc d₁ d₂, p.P y = y
  constant : ∀ y ≥ p.L, p.P y = p.total
  settled : 4*p.total < p.L
  mixBound : ∀ t ∈ p.calendar, ∀ r ∈ p.tube, p.mix t r ∈ Icc 0 1
  other : ∀ d ∈ p.trials c K, ∀ t ∈ p.calendar, ∀ r ∈ p.tube, 0 ≤ p.regular d t r
  inner : ∀ d ∈ p.trials c K, ∀ t ∈ p.calendar, ∀ r ∈ p.tube,
    r ≤ p.L*p.a → 2*p.regular d t r ≤ D*p.a^2*r
  mid : ∀ d ∈ p.trials c K, ∀ t ∈ p.calendar, ∀ r ∈ p.tube,
    p.L*p.a ≤ r → r ≤ r₀ → 2*p.regular d t r ≤ r/4
  remote : ∀ d ∈ p.trials c K, ∀ t ∈ p.calendar, ∀ r ∈ p.tube,
    r₀ ≤ r → 2*p.regular d t r ≤ 49*r/50
  thin : p.a*p.total ≤ r₀/100

namespace Setting
variable {p : Plant} {c K t r d : ℝ} (s : Setting p c K)
include s

theorem ordered : c*p.a < K*p.a := mul_lt_mul_of_pos_right s.order s.ap
theorem pos : 0 < K := s.cp.trans s.order
theorem total : 0 ≤ p.total := (s.profile 0 le_rfl).1.trans (s.profile 0 le_rfl).2.2
theorem interval (hd : d ∈ p.trials c K) : c*p.a ≤ d ∧ d ≤ 1 := by
  rcases hd with hd|hd
  · exact ⟨hd.1,hd.2.trans (s.small.trans (by norm_num))⟩
  · have eq : d = 1 := hd
    subst d
    exact ⟨s.ordered.le.trans (s.small.trans (by norm_num)),le_rfl⟩

theorem core_bound (hd : d ∈ p.trials c K) (hr : 0 ≤ r) :
    0 ≤ p.core d r ∧ 2*p.core d r ≤ (1-d)*r ∧ 2*p.core d r ≤ p.a*p.total := by
  have ha := s.ap
  have hi := s.interval hd
  have hh : 0 < d := (mul_pos s.cp ha).trans_le hi.1
  have h1 := sub_nonneg.mpr hi.2
  obtain ⟨hx,hy,hz⟩ := s.profile (r/p.a) (div_nonneg hr ha.le)
  unfold core
  refine ⟨by positivity,?_,?_⟩
  · have hu := mul_le_mul_of_nonneg_left hy (show 0 ≤ (1-d)*p.a by positivity)
    rw [show (1-d)*p.a*(r/p.a)=(1-d)*r by field_simp] at hu
    linarith
  · have hu := mul_le_mul_of_nonneg_left hz ha.le
    linarith only [hu,mul_nonneg hh.le (mul_nonneg ha.le hx)]

theorem outer_len : p.L*p.a ≤ s.r₀ := s.radius.trans s.split

end Setting
end Plant

#print axioms Plant.Setting.ordered
#print axioms Plant.Setting.pos
#print axioms Plant.Setting.total
#print axioms Plant.Setting.interval
#print axioms Plant.Setting.core_bound
#print axioms Plant.Setting.outer_len
end SixBirdsBH.Singularity.Formation
