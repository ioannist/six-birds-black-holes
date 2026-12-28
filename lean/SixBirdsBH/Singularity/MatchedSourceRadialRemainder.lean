import SixBirdsBH.Singularity.MatchedSourceRadialFactors

noncomputable section
namespace SixBirdsBH.Singularity.MatchedSource
open scoped Matrix BigOperators Topology
open MatchedHistory MatchedHistoryCoframeAndStock Filter Set
set_option maxHeartbeats 1300000

namespace Weyl
namespace Radial
def fee (a N : ℝ) := 9*a*N+52*N^2+12*N
namespace Slice
variable (p : Slice)
def rem (a k : ℝ) := p.slope a k - base a k p.r - 6*p.C/p.r^3

theorem error {a k N : ℝ} (ha : 0 < a) (hk : k ∈ Ioo (0:ℝ) 1) (hc : p.C ≤ N)
    (hd : p.D ≤ N) : |p.rem a k| ≤ fee a N/p.r^4 := by
  obtain ⟨hI,hi,hJ,hj,hK⟩ := p.factors hk hc hd
  have hr := p.pos
  have hn := p.c.trans hc
  have hb : 0 < base a k p.r := by unfold base; positivity
  have hn' : 1 ≤ p.r^k := Real.one_le_rpow p.large hk.1.le
  have h₀ : base a k p.r ≤ a/p.r^2 :=
    div_le_div_of_nonneg_left ha.le (by positivity)
      (le_mul_of_one_le_right (sq_nonneg _) hn')
  have h₁ : p.C/p.r^3 ≤ N/p.r^2 :=
    (div_le_div_of_nonneg_right hc (by positivity)).trans (div_le_div_of_nonneg_left hn
      (by positivity) (pow_le_pow_right₀ p.large (by decide)))
  have h₂ : p.D/p.r^4 ≤ N/p.r^4 := div_le_div_of_nonneg_right hd (by positivity)
  have he := mul_le_mul h₀ hi (sub_nonneg.mpr hI.2) (by positivity)
  have hf := mul_le_mul h₁ hj (sub_nonneg.mpr hJ.2) (by positivity)
  have hg := mul_le_mul h₂ hK.2 hK.1 (by positivity)
  have hl := mul_nonneg (div_nonneg p.d (by positivity : 0 ≤ p.r^4)) hK.1
  have hh := mul_nonneg (div_nonneg p.c (by positivity : 0 ≤ p.r^3)) (sub_nonneg.mpr hJ.2)
  have hp := mul_nonneg hb.le (sub_nonneg.mpr hI.2)
  have eq : a/p.r^2*(9*N/p.r^2)+N/p.r^2*(52*N/p.r^2)+N/p.r^4*12 =
      fee a N/p.r^4 := by unfold fee; ring
  rw [rem,p.separate,← eq,abs_le]
  simp only [div_eq_mul_inv] at he hf hg hl hh hp ⊢
  constructor <;> linarith only [he,hf,hg,hl,hh,hp]

end Slice

end Radial
end Weyl

#print axioms Weyl.Radial.Slice.error
end SixBirdsBH.Singularity.MatchedSource
