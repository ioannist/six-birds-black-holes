import SixBirdsBH.Closure.Smoothness.JumpPrice

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.GuardedJump
open Filter Set Real
open scoped Topology BigOperators
set_option maxHeartbeats 1300000
variable {x y t z p e u : ℝ}

/-- The extension at zero is the actual probability-weighted
convention. The remaining proof handles positive branch mass. -/
theorem normal (x p : ℝ) (hp : p ≠ 0) :
    p*negMulLog (x/p) = negMulLog x+x*log p := by
  rw [div_eq_mul_inv,negMulLog_mul]
  simp only [negMulLog,log_inv]
  field_simp <;> ring

namespace Block
variable (b : Block)

def V := (∑ i, negMulLog (b.x i/b.wt)) + ∑' i, negMulLog (b.r i/b.wt)
def P := (∑ i, (b.x i/b.wt)^2) + ∑' i, (b.r i/b.wt)^2

theorem weighted_vn : b.vn = b.wt*b.V := by
  by_cases hw : b.wt = 0
  · have hh (i : Fin 4) : b.x i = 0 := le_antisymm ((b.subx i).trans_eq hw) (b.pos i)
    have ht : b.t = 0 := le_antisymm (b.subt.trans_eq hw) b.tpos
    simp [vn,hw,hh,(Block.empty ht).2]
  have h : b.wt * (∑' i, negMulLog (b.r i/b.wt)) = b.T+b.t*log b.wt := by
    rw [← tsum_mul_left]
    simp only [fun x => normal x b.wt hw]
    exact (b.ent.add (b.mass.mul_right (log b.wt))).tsum_eq
  rw [V,mul_add,h,Finset.mul_sum]
  simp only [fun x => normal x b.wt hw,Finset.sum_add_distrib,← Finset.sum_mul]
  unfold vn negMulLog
  unfold wt
  ring

theorem weighted_re : b.re = b.wt*(-log b.P) := by
  have he : b.P = b.pur/b.wt^2 := by
    simp only [P,div_pow,← Finset.sum_div,tsum_div_const,b.square.tsum_eq,pur,add_div]
  rw [he]
  rcases b.bounds.1.eq_or_lt with h|h
  · simp [← h,re,second]
  rw [log_div (b.real_purity h).ne' (by positivity),log_pow]
  unfold re second negMulLog
  push_cast
  ring

end Block

#print axioms normal
#print axioms Block.weighted_vn
#print axioms Block.weighted_re
end SixBirdsBH.Closure.Smoothness.GuardedJump
