import SixBirdsBH.Closure.Smoothness.JumpPrice

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.GuardedJump
open Filter Set Real
open scoped Topology BigOperators
set_option maxHeartbeats 1300000
variable {x y t z e u : ℝ}

/-- Eigenvalues of the remaining unnormalized flag after one visible
history of the first fine measurement, in decreasing order. -/
structure Flag where
  a : ℝ
  b : ℝ
  pos : 0 ≤ b
  order : b ≤ a
  mass : a+b ≤ 1

namespace Flag
variable (f : Flag)

theorem left : 0 ≤ f.a := f.pos.trans f.order
def p := f.a+f.b
theorem nonneg : 0 ≤ f.p := add_nonneg f.left f.pos

def finite (x : Fin 4 → ℝ) (h : ∀ i, 0 ≤ x i) (hs : ∑ i, x i ≤ 1) : Block where
  x := x
  r := fun _ => 0
  t := 0
  T := 0
  s := 0
  pos := h
  tail _ := le_rfl
  mass := hasSum_zero
  square := by simp
  ent := by simp
  cap := by simpa

def before : Block :=
  finite ![f.a/2,f.a/2,f.b/2,f.b/2] (by
    intro i; fin_cases i <;> simp <;> linarith [f.left,f.pos]) (by
    simp [Fin.sum_univ_four]; linarith [f.mass])

def after : Block :=
  finite ![f.a/2,f.b/2,0,0] (by
    intro i; fin_cases i <;> simp <;> linarith [f.left,f.pos]) (by
    simp [Fin.sum_univ_four]; linarith [f.mass])

theorem before_weight : f.before.wt = f.p := by
  simp [before,finite,Block.wt,p,Fin.sum_univ_four]
  ring

theorem after_weight : f.after.wt = f.p/2 := by
  simp [after,finite,Block.wt,p,Fin.sum_univ_four]
  ring

theorem ratio : f.before.pur = 2*f.after.pur := by
  simp [before,after,finite,Block.pur,Fin.sum_univ_four]
  ring

theorem split (x : ℝ) : 2*negMulLog (x/2) = negMulLog x+x*log 2 := by
  rw [div_eq_mul_inv,negMulLog_mul]
  simp only [negMulLog,log_inv]
  ring

theorem first : f.before.vn - 2*f.after.vn = f.p*log 2 := by
  unfold Block.vn
  rw [before_weight,after_weight]
  simp [before,after,finite,Fin.sum_univ_four]
  linarith [split f.p]

theorem two : f.before.re - 2*f.after.re = f.p*log 2 := by
  unfold Block.re second
  rw [before_weight,after_weight,ratio]
  rcases f.nonneg.eq_or_lt with h|h
  · simp [← h]
  have hp := f.after.real_purity (by rw [after_weight]; linarith)
  rw [log_mul (by norm_num) hp.ne']
  linarith [split f.p]

end Flag

#print axioms Flag.before_weight
#print axioms Flag.after_weight
#print axioms Flag.ratio
#print axioms Flag.split
#print axioms Flag.first
#print axioms Flag.two
end SixBirdsBH.Closure.Smoothness.GuardedJump
