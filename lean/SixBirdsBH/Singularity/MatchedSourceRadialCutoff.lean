import SixBirdsBH.Singularity.MatchedSourceRadialBill

noncomputable section
namespace SixBirdsBH.Singularity.MatchedSource
open scoped Matrix BigOperators Topology
open MatchedHistory MatchedHistoryCoframeAndStock Filter Set
set_option maxHeartbeats 1300000

namespace Weyl
namespace Radial
def switch (b Λ x : ℝ) :=
  Real.smoothTransition (Real.log (max 1 x/b)/Real.log Λ)

theorem switch_cont {b : ℝ} (hb : 1 ≤ b) (Λ : ℝ) : Continuous (switch b Λ) := by
  have hp := zero_lt_one.trans_le hb
  have hc : Continuous (fun x : ℝ => max 1 x/b) :=
    (continuous_const.max continuous_id').div_const _
  have hx (x : ℝ) : max 1 x/b ≠ 0 :=
    (div_pos (zero_lt_one.trans_le (le_max_left _ _)) hp).ne'
  exact Real.smoothTransition.continuous.comp ((hc.log hx).div_const _)

theorem switch_limits (b Λ x : ℝ) : switch b Λ x ∈ Icc (0:ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩

theorem switch_zero {b Λ x : ℝ} (hb : 1 ≤ b) (hl : 1 < Λ) (hx : x ≤ b) :
    switch b Λ x = 0 := by
  have h := zero_lt_one.trans_le hb
  exact Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg
      (Real.log_nonpos (div_nonneg (le_max_of_le_left zero_le_one) h.le)
        ((div_le_one h).mpr (max_le hb hx))) (Real.log_pos hl).le)

theorem switch_one {b Λ x : ℝ} (hb : 1 ≤ b) (hl : 1 < Λ) (hx : Λ*b ≤ x) :
    switch b Λ x = 1 := by
  have hp := zero_lt_one.trans_le hb
  have he : Λ ≤ max 1 x/b := (le_div_iff₀ hp).mpr (hx.trans (le_max_right _ _))
  exact Real.smoothTransition.one_of_one_le ((one_le_div (Real.log_pos hl)).mpr
    (Real.log_le_log (zero_lt_one.trans hl) he))

open Calendar
namespace Splice
variable {p : Calendar} {v : ℝ} (s : Splice p v)
theorem normalized_lapse {a k : ℝ} (ha : 0 < a) (hk : k ∈ Ioo (0:ℝ) 1) :
    Tendsto (B (s.f a k)) atTop (𝓝 1) := by
  let N := max |p.c v| |p.d v|
  have hn : 0 ≤ N := (abs_nonneg _).trans (le_max_left _ _)
  have he := s.cap ha hk (le_max_left |p.c v| |p.d v|) (le_max_right |p.c v| |p.d v|)
  have hh := limit hk.1 (show 0 < a+18*N by positivity) (s.cf a k)
    (fun x => (he x).1) (fun x hx => by simpa only [max_eq_right hx] using (he x).2)
  simpa only [Real.exp_zero] using hh.rexp

end Splice

end Radial
end Weyl

#print axioms Weyl.Radial.switch_cont
#print axioms Weyl.Radial.switch_limits
#print axioms Weyl.Radial.switch_zero
#print axioms Weyl.Radial.switch_one
#print axioms Weyl.Radial.Splice.normalized_lapse
end SixBirdsBH.Singularity.MatchedSource
