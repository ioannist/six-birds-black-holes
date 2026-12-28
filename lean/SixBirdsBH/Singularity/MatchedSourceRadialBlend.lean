import SixBirdsBH.Singularity.MatchedSourceRadialLog
import SixBirdsBH.Singularity.MatchedSourceRadialRemainder

noncomputable section
namespace SixBirdsBH.Singularity.MatchedSource
open scoped Matrix BigOperators Topology
open MatchedHistory MatchedHistoryCoframeAndStock Filter Set
set_option maxHeartbeats 1300000

namespace Weyl
namespace Radial
namespace Slice
variable (p : Slice)

def blend (χ a k : ℝ) := (1-χ)*base a k p.r + χ*p.slope a k

theorem form (χ a k : ℝ) :
    p.blend χ a k = base a k p.r + χ*(6*p.C/p.r^3+p.rem a k) := by
  unfold blend rem
  ring

theorem envelope {χ a k N : ℝ} (hχ : χ ∈ Icc (0:ℝ) 1) (ha : 0 < a)
    (hk : k ∈ Ioo (0:ℝ) 1) (hc : p.C ≤ N) (hd : p.D ≤ N) :
    p.blend χ a k ∈ Icc (0:ℝ) (base (a+18*N) k p.r) := by
  have hr := p.pos
  have hn := p.c.trans hc
  have he : 0 < p.r^k := Real.rpow_pos_of_pos hr _
  have hx : p.r^k ≤ p.r := by
    simpa using Real.rpow_le_rpow_of_exponent_le p.large hk.2.le
  have h₁ : p.r^2*p.r^k ≤ p.r^3 := by
    linarith only [mul_le_mul_of_nonneg_left hx (sq_nonneg p.r)]
  have h₂ : p.r^2*p.r^k ≤ p.r^4 := h₁.trans (pow_le_pow_right₀ p.large (by decide))
  have cp := div_nonneg p.c (pow_nonneg hr.le 3)
  have dp := div_nonneg p.d (pow_nonneg hr.le 4)
  have hu : p.C/p.r^3 ≤ base N k p.r :=
    (div_le_div_of_nonneg_right hc (by positivity)).trans
      (div_le_div_of_nonneg_left hn (by positivity) h₁)
  have hv : p.D/p.r^4 ≤ base N k p.r :=
    (div_le_div_of_nonneg_right hd (by positivity)).trans
      (div_le_div_of_nonneg_left hn (by positivity) h₂)
  obtain ⟨i,_,j,_,k'⟩ := p.factors hk hc hd
  have hp : 0 ≤ base a k p.r := by unfold base; positivity
  have hl : 0 ≤ p.slope a k := by
    rw [p.separate]
    exact add_nonneg (add_nonneg (mul_nonneg hp i.1) (mul_nonneg cp j.1))
      (mul_nonneg dp k'.1)
  have hh : p.slope a k ≤ base (a+18*N) k p.r := by
    rw [p.separate,show base (a+18*N) k p.r = base a k p.r+18*base N k p.r
      by unfold base;ring]
    linarith only [mul_le_of_le_one_right hp i.2,mul_le_mul hu j.2 j.1 (cp.trans hu),
      mul_le_mul hv k'.2 k'.1 (dp.trans hv)]
  have hj : base a k p.r ≤ base (a+18*N) k p.r :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hf := sub_nonneg.mpr hχ.2
  exact ⟨add_nonneg (mul_nonneg hf hp) (mul_nonneg hχ.1 hl),
    (add_le_add (mul_le_mul_of_nonneg_left hj hf)
      (mul_le_mul_of_nonneg_left hh hχ.1)).trans (by ring_nf;exact le_rfl)⟩

end Slice

end Radial
end Weyl

#print axioms Weyl.Radial.Slice.form
#print axioms Weyl.Radial.Slice.envelope
end SixBirdsBH.Singularity.MatchedSource
