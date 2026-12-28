import SixBirdsBH.Singularity.MatchedSourceWeylMotion

noncomputable section
namespace SixBirdsBH.Singularity.MatchedSource
open scoped Matrix BigOperators Topology
open MatchedHistory MatchedHistoryCoframeAndStock Filter Set
set_option maxHeartbeats 1300000

namespace Weyl
namespace Motion
variable (p : Motion)
structure Primitive (p : Motion) (N : ℝ) : Prop where
  large : 1 ≤ N
  c : |p.c p.v| ≤ N
  d : |p.d p.v| ≤ N
  a : |p.a p.v| ≤ N
  b : |p.b p.v| ≤ N
  m : |p.m (p.x p.v)| ≤ N
  A : |p.A| ≤ N
  D : |p.D| ≤ N
  H : |p.H| ≤ N
  ν : |p.ν| ≤ N
  weak : ∃ t ∈ Icc 0 N, p.E (p.x p.v) = Real.exp (t*p.y p.v)
variable {N : ℝ}

theorem radii : p.u ∈ Ioc 0 1 ∧ p.y p.v ∈ Ioc 0 1 ∧
    p.Ω ∈ Ioc 0 1 ∧ p.J⁻¹ ∈ Ioc 0 1 := by
  have hx := p.seed
  have hr := p.pos
  have hj : 0 < p.J := zero_lt_one.trans_le p.lower
  refine ⟨⟨inv_pos.mpr hr,inv_le_one_of_one_le₀ p.positive⟩,
    ⟨p.y₀,inv_le_one_of_one_le₀ (p.positive.trans p.order)⟩,
    ⟨mul_pos hr p.y₀,?_⟩,inv_pos.mpr hj,inv_le_one_of_one_le₀ p.lower⟩
  rw [Ω,y,← div_eq_mul_inv]
  exact (div_le_one hx).mpr p.order

theorem excess (h : p.Primitive N) :
    p.E (p.x p.v) ∈ Icc 1 (Real.exp N) ∧ p.G ∈ Icc 0 (N*Real.exp N) := by
  obtain ⟨t,⟨ht,hl⟩,he⟩ := h.weak
  have hy := p.y₀
  have hb : t*p.y p.v ≤ N := (mul_le_of_le_one_right ht p.radii.2.1.2).trans hl
  have e := Real.exp_le_exp.mpr hb
  have hn := Real.one_le_exp (mul_nonneg ht hy.le)
  unfold G
  rw [he]
  refine ⟨⟨hn,e⟩,mul_nonneg (sub_nonneg.mpr hn) p.pos.le,?_⟩
  have hw : Real.exp (t*p.y p.v)-1 ≤ t*p.y p.v*Real.exp (t*p.y p.v) := by
    have hu := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(t*p.y p.v)))
      (Real.exp_pos (t*p.y p.v)).le
    rw [← Real.exp_add,neg_add_cancel,Real.exp_zero] at hu
    linarith
  calc
    _ ≤ t*p.y p.v*Real.exp (t*p.y p.v)*p.ρ := mul_le_mul_of_nonneg_right hw p.pos.le
    _ = t*p.Ω*Real.exp (t*p.y p.v) := by rw [Ω]; ring
    _ ≤ _ := mul_le_mul ((mul_le_of_le_one_right ht p.radii.2.2.1.2).trans hl) e
      (Real.exp_pos _).le (ht.trans hl)

def size (N : ℝ) := N*Real.exp N

theorem bounds (h : p.Primitive N) : ∀ i, |p.box i| ≤ size N := by
  have hp := zero_lt_one.trans_le h.large
  have hn : N ≤ size N := le_mul_of_one_le_right hp.le (Real.one_le_exp hp.le)
  have he : Real.exp N ≤ size N := le_mul_of_one_le_left (Real.exp_pos _).le h.large
  have h₀ := h.large.trans hn
  obtain ⟨hu,hy,ho,hj⟩ := p.radii
  obtain ⟨⟨hl,hh⟩,⟨hg,hg'⟩⟩ := p.excess h
  intro i
  fin_cases i <;> first
      | exact h.c.trans hn
      | exact h.d.trans hn
      | exact h.a.trans hn
      | exact h.b.trans hn
      | exact h.m.trans hn
      | exact h.A.trans hn
      | exact h.D.trans hn
      | exact h.H.trans hn
      | exact h.ν.trans hn
      | exact (abs_of_pos hu.1).trans_le (hu.2.trans h₀)
      | exact (abs_of_pos hy.1).trans_le (hy.2.trans h₀)
      | exact (abs_of_pos ho.1).trans_le (ho.2.trans h₀)
      | exact (abs_of_pos hj.1).trans_le (hj.2.trans h₀)
      | exact (abs_of_pos (zero_lt_one.trans_le hl)).trans_le (hh.trans he)
      | exact (abs_of_nonneg hg).trans_le hg'
end Motion
end Weyl

#print axioms Weyl.Motion.radii
#print axioms Weyl.Motion.excess
#print axioms Weyl.Motion.bounds
end SixBirdsBH.Singularity.MatchedSource
