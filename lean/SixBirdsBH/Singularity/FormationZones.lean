import SixBirdsBH.Singularity.FormationSetting

noncomputable section
namespace SixBirdsBH.Singularity.Formation
open scoped NNReal Topology
open Filter Set
set_option maxHeartbeats 1300000

namespace Plant
namespace Setting
variable {p : Plant} {c K t r d : ℝ} (s : Setting p c K)
include s
theorem inner_C (hd : d ∈ p.trials c K) (ht : t ∈ p.calendar) (hr : r ∈ p.tube)
    (hi : r ≤ p.L*p.a) : d/2 ≤ p.C d (t,r) := by
  have ha := s.ap
  obtain ⟨hl,hu⟩ := s.interval hd
  rcases hr.1.eq_or_lt with h|h
  · rw [← h]
    simp only [C,div_zero,sub_zero]
    linarith
  have e := (s.core_bound hd h.le).2.1
  have he : 2*p.M d t r ≤ (1-d/2)*r := by
    unfold M
    linarith only [e,s.inner d hd t ht r hr hi,mul_le_mul_of_nonneg_right
      (s.err.trans (div_le_div_of_nonneg_right hl (by norm_num))) h.le]
  exact le_sub_comm.mp ((div_le_iff₀ h).mpr he)

theorem middle_C (hd : d ∈ p.trials c K) (ht : t ∈ p.calendar) (hr : r ∈ p.tube)
    (hi : p.L*p.a ≤ r) (ho : r ≤ s.r₀) : 1/2 ≤ p.C d (t,r) := by
  have ha := s.ap
  have hl : 0 < p.L := by linarith [s.past]
  have hp := (mul_pos hl ha).trans_le hi
  have he : 2*p.M d t r ≤ (1-1/2)*r := by
    unfold M
    linarith only [mul_lt_mul_of_pos_right s.settled ha,hi,(s.core_bound hd hp.le).2.2,s.mid d hd t ht r hr hi ho]
  exact le_sub_comm.mp ((div_le_iff₀ hp).mpr he)

theorem positive_C (hd : d ∈ p.trials c K) (ht : t ∈ p.calendar) (hr : r ∈ p.tube) :
    0 < p.C d (t,r) ∧ p.C d (t,r) ≤ 1 := by
  have ha := s.ap
  constructor
  · rcases le_total r (p.L*p.a) with hi|hi
    · have hp := (mul_pos s.cp ha).trans_le (s.interval hd).1
      exact (half_pos hp).trans_le (s.inner_C hd ht hr hi)
    rcases le_total r s.r₀ with ho|ho
    · exact lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) (s.middle_C hd ht hr hi ho)
    have h := (Real.sqrt_pos.mpr ha).trans_le (s.split.trans ho)
    apply sub_pos.mpr
    apply (div_lt_iff₀ h).mpr
    change 2*p.M d t r < 1*r
    unfold M
    linarith only [(s.core_bound hd h.le).2.2,s.thin,s.remote d hd t ht r hr ho,ho,h]
  · have hm := add_nonneg (s.core_bound hd hr.1).1 (s.other d hd t ht r hr)
    exact sub_le_self _ (div_nonneg (mul_nonneg (by norm_num) hm) hr.1)

theorem range_G (hd : d ∈ p.trials c K) (ht : t ∈ p.calendar) (hr : r ∈ p.tube) :
    0 < p.G d t r ∧ p.G d t r ≤ p.b/2 := by
  obtain ⟨hl,hh⟩ := s.lapse t ht r hr
  obtain ⟨hx,hy⟩ := s.positive_C hd ht hr
  have hb := s.low.trans_le hl
  exact ⟨half_pos (mul_pos hb hx),div_le_div_of_nonneg_right
    ((mul_le_of_le_one_right hb.le hy).trans hh) (by norm_num)⟩

end Setting
end Plant

#print axioms Plant.Setting.inner_C
#print axioms Plant.Setting.middle_C
#print axioms Plant.Setting.positive_C
#print axioms Plant.Setting.range_G
end SixBirdsBH.Singularity.Formation
