import SixBirdsBH.Closure.Smoothness.TrainAbelian

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.CompactReader
open Filter Set Real Matrix
open scoped Topology BigOperators
set_option maxHeartbeats 1200000

namespace Law
variable (p : Law)

/-- An enumeration of the spectrum of the trace-class density,
padded by zeroes when finite. -/
def densityEntropy (S : EReal) :=
  S = ⊤ ∨ ∃ s : ℝ, S = s ∧ HasSum (fun n => -p.p n*log (p.p n)) s

theorem log_law (n : ℕ) : kl (p.p n) ((p.p n)^2) = -p.p n*log (p.p n) := by
  rcases (p.pos n).eq_or_lt with he|hp
  · simp [← he,kl]
  rw [kl,log_div hp.ne' (by positivity),log_pow]
  push_cast
  ring

theorem renyi {S : EReal} {P : ℝ} (hd : p.densityEntropy S)
    (hp : HasSum (fun n => p.p n ^ 2) P) (hpos : 0 < P) :
    (↑(-log P) : EReal) ≤ S := by
  rcases hd with rfl|⟨s,rfl,hs⟩
  · exact le_top
  apply EReal.coe_le_coe
  have h := hasSum_le (fun n => (support_plane (p.pos n) (sq_nonneg (p.p n))
    (fun hn => pow_pos hn 2) (-log P)).trans_eq (p.log_law n))
    (((p.one.mul_right (-log P)).add p.one).sub (hp.mul_right (exp (-log P)))) hs
  rwa [exp_neg,exp_log hpos,mul_inv_cancel₀ hpos.ne',one_mul,add_sub_cancel_right] at h

theorem gaussian {S : EReal} {L P : ℝ} (hd : p.densityEntropy S)
    (hp : HasSum (fun n => p.p n ^ 2) P) (hpos : 0 < P)
    (ho : P^2 * exp L = 1) :
    -log P = L/2 ∧ (↑(-log P) : EReal) ≤ S := by
  have he := congrArg log ho
  rw [log_mul (by positivity) (exp_pos _).ne',log_pow,log_exp,log_one] at he
  push_cast at he
  exact ⟨by linarith,p.renyi hd hp hpos⟩

end Law

#print axioms Law.log_law
#print axioms Law.renyi
#print axioms Law.gaussian
end SixBirdsBH.Closure.Smoothness.CompactReader
