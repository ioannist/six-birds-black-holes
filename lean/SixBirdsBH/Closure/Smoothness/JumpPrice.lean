import SixBirdsBH.Closure.Smoothness.JumpRenyi
import SixBirdsBH.Closure.Smoothness.JumpGibbs

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.GuardedJump
open Filter Set Real
open scoped Topology BigOperators
set_option maxHeartbeats 1300000
variable {x y t z p e u : ℝ}

variable {b c : Block} {D a k E : ℝ}

/-- c is the finite comparator, padded with zeroes. y denotes the
ordered spectrum of the actual just-loaded material comparator.
Only the residual against y is used with the energy. -/
structure Prices (b c : Block) (D a k E : ℝ) : Prop where
  clean : c.t = 0
  stage : (∑ i, |b.x i-c.x i|)+b.t ≤ D
  phase : ∃ y : Fin 4 → ℝ, (∑ i, |b.x i-y i|)+b.t ≤ a
  energy : 0 ≤ E
  maximum : b.T-negMulLog b.t ≤ b.t*k*boson (E/(k*b.t))

theorem Block.empty (h : c.t = 0) : c.s = 0 ∧ c.T = 0 := by
  have hr : ∀ i, c.r i = 0 := fun i =>
    le_antisymm ((c.subr i).trans_eq h) (c.tail i)
  exact ⟨le_antisymm (by simpa [h] using c.tail_ceiling) c.spos,
    by simpa [hr] using c.ent.tsum_eq.symm⟩

theorem Block.pur_mem (b : Block) : b.pur ∈ Icc (0:ℝ) 1 :=
  ⟨b.purity.1,b.purity.2.trans (by nlinarith [b.bounds.1,b.bounds.2])⟩

theorem Block.exact (hc : 2*c.t ≤ c.wt) : clip (c.wt,c.pur) = c.re := by
  apply undo c.bounds.1
  nlinarith [c.floor,pow_le_pow_left₀ (by linarith [c.bounds.1] : 0 ≤ c.wt/2)
    (show c.wt/2 ≤ c.wt-c.t by linarith) 2]

namespace Prices
variable (h : Prices b c D a k E)
include h

theorem tail : b.t ≤ a := by
  obtain ⟨y,hy⟩ := h.phase
  exact (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => abs_nonneg _)).trans hy

theorem coeff (i : Fin 4) : |b.x i-c.x i| ≤ D :=
  (Finset.single_le_sum (f:=fun i => |b.x i-c.x i|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ i)).trans
    ((le_add_of_nonneg_right b.tpos).trans h.stage)

theorem weight : |b.wt-c.wt| ≤ D := by
  unfold Block.wt
  rw [h.clean,add_zero,add_sub_right_comm,← Finset.sum_sub_distrib]
  exact (abs_add_le _ _).trans ((add_le_add (Finset.abs_sum_le_sum_abs _ _)
    (abs_of_nonneg b.tpos).le).trans h.stage)

theorem squares : |b.pur-c.pur| ≤ 2*D := by
  have hs : b.s ≤ 2*b.t := b.tail_ceiling.trans (by
    nlinarith [b.subt.trans b.bounds.2,b.tpos])
  have ht (i : Fin 4) : |b.x i ^2 - c.x i ^2| ≤ 2*|b.x i - c.x i| := by
    rw [sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg (b.pos i) (c.pos i))]
    exact mul_le_mul_of_nonneg_right (by linarith [b.subx i,b.bounds.2,c.subx i,c.bounds.2])
      (abs_nonneg _)
  unfold Block.pur
  rw [(Block.empty h.clean).1,add_zero,add_sub_right_comm,← Finset.sum_sub_distrib]
  refine (abs_add_le _ _).trans ?_
  have hb := (Finset.abs_sum_le_sum_abs _ Finset.univ).trans
    (Finset.sum_le_sum (fun i _ => ht i))
  rw [← Finset.mul_sum] at hb
  rw [abs_of_nonneg b.spos]
  linarith [h.stage]

end Prices

#print axioms Block.empty
#print axioms Block.pur_mem
#print axioms Block.exact
#print axioms Prices.tail
#print axioms Prices.coeff
#print axioms Prices.weight
#print axioms Prices.squares
end SixBirdsBH.Closure.Smoothness.GuardedJump
