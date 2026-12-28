import SixBirdsBH.Closure.Smoothness.JumpBlock

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.GuardedJump
open Filter Set Real
open scoped Topology BigOperators
set_option maxHeartbeats 1300000
variable {x y t z p e u : ℝ}

open CompactReader

theorem point (hx : 0 ≤ x) (u : ℝ) :
    x*u + x-x^2*exp u ≤ negMulLog x := by
  rcases hx.eq_or_lt with h|h
  · simp [← h]
  apply (support_plane hx (sq_nonneg x) (fun _ => pow_pos h 2) u).trans_eq
  rw [kl,log_div h.ne' (by positivity),log_pow,negMulLog]
  push_cast
  ring

namespace Block
variable (b : Block)

theorem plane (u : ℝ) : b.wt*u+b.wt-b.pur*exp u ≤ b.vn+negMulLog b.wt := by
  have ha := hasSum_le (fun i => point (b.tail i) u)
    (((b.mass.mul_right u).add b.mass).sub (b.square.mul_right (exp u))) b.ent
  have hc := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => point (b.pos i) u)
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.sum_mul] at hc
  unfold vn
  rw [sub_add_cancel]
  unfold wt pur
  linarith

theorem real_purity (hb : 0 < b.wt) : 0 < b.pur := by
  by_contra! h
  have he := b.plane ((b.vn+negMulLog b.wt)/b.wt)
  rw [mul_div_cancel₀ _ hb.ne'] at he
  linarith [mul_nonpos_of_nonpos_of_nonneg h (exp_pos ((b.vn+negMulLog b.wt)/b.wt)).le]

theorem smaller : b.re ≤ b.vn := by
  rcases b.bounds.1.eq_or_lt with h|h
  · have hb := Finset.sum_nonneg (s:=Finset.univ)
      (fun i _ => negMulLog_nonneg (b.pos i) ((b.subx i).trans b.bounds.2))
    unfold re second vn
    simp [← h]
    linarith [b.Tpos]
  have hp := b.real_purity h
  have he := b.plane (log (b.wt/b.pur))
  rw [exp_log (by positivity),mul_div_cancel₀ _ hp.ne',log_div h.ne' hp.ne',negMulLog] at he
  unfold re second negMulLog
  linarith

theorem clipped : 0 ≤ clip (b.wt,b.pur) ∧ clip (b.wt,b.pur) ≤ b.re := by
  rcases b.bounds.1.eq_or_lt with h|h
  · simp [re,second,clip,stem,← h]
  have hp := b.real_purity h
  let w := safe (b.wt,b.pur)
  have he : w = max (b.wt/4) (sqrt b.pur) := by
    simp [w,safe,abs_of_nonneg hp.le,abs_of_nonneg h.le]
  have h₀ : 0 < sqrt b.pur := Real.sqrt_pos_of_pos hp
  have hl : sqrt b.pur ≤ w := he ▸ le_max_right _ _
  have hu : w ≤ b.wt := by
    rw [he]
    exact max_le (by linarith) ((Real.sqrt_le_iff).mpr ⟨h.le,b.purity.2⟩)
  have h₁ := mul_le_mul_of_nonneg_left (log_le_log h₀ hl) h.le
  rw [Real.log_sqrt hp.le] at h₁
  have h₂ := mul_le_mul_of_nonneg_left (log_le_log (h₀.trans_le hl) hu) h.le
  change 0 ≤ -2*negMulLog b.wt-2*(b.wt*log w) ∧
    -2*negMulLog b.wt-2*(b.wt*log w) ≤ -2*negMulLog b.wt -b.wt*log b.pur
  unfold negMulLog
  constructor <;> linarith

end Block

#print axioms point
#print axioms Block.plane
#print axioms Block.real_purity
#print axioms Block.smaller
#print axioms Block.clipped
end SixBirdsBH.Closure.Smoothness.GuardedJump
