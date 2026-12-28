import SixBirdsBH.Closure.Smoothness.JumpClip
import SixBirdsBH.Closure.Smoothness.TrainAbelian

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.GuardedJump
open Filter Set Real
open scoped Topology BigOperators
set_option maxHeartbeats 1300000
variable {x y t z p e u : ℝ}

/-- Four largest subnormalized eigenvalues and the entire remaining
spectrum of a physical block. No ordering is used in this lemma. -/
structure Block where
  x : Fin 4 → ℝ
  r : ℕ → ℝ
  t : ℝ
  T : ℝ
  s : ℝ
  pos : ∀ i, 0 ≤ x i
  tail : ∀ i, 0 ≤ r i
  mass : HasSum r t
  square : HasSum (fun i => (r i)^2) s
  ent : HasSum (fun i => negMulLog (r i)) T
  cap : (∑ i, x i)+t ≤ 1

namespace Block
variable (b : Block)

def wt := (∑ i, b.x i)+b.t
def pur := (∑ i, b.x i ^2)+b.s
def vn := (∑ i, negMulLog (b.x i))+b.T-negMulLog b.wt
def re := second b.wt b.pur

theorem tpos : 0 ≤ b.t := b.mass.tsum_eq ▸ tsum_nonneg b.tail
theorem spos : 0 ≤ b.s := b.square.tsum_eq ▸ tsum_nonneg (fun _ => sq_nonneg _)
theorem top : 0 ≤ ∑ i, b.x i := Finset.sum_nonneg fun i _ => b.pos i

theorem bounds : b.wt ∈ Icc (0:ℝ) 1 :=
  ⟨add_nonneg b.top b.tpos,b.cap⟩

theorem subt : b.t ≤ b.wt := le_add_of_nonneg_left b.top

theorem subx (i : Fin 4) : b.x i ≤ b.wt :=
  (Finset.single_le_sum (f:=b.x) (fun i _ => b.pos i) (Finset.mem_univ i)).trans
    (le_add_of_nonneg_right b.tpos)

theorem subr (i : ℕ) : b.r i ≤ b.t := by
  rw [← b.mass.tsum_eq]
  exact b.mass.summable.le_tsum i (fun j _ => b.tail j)

theorem Tpos : 0 ≤ b.T :=
  b.ent.tsum_eq ▸ tsum_nonneg (fun i =>
    negMulLog_nonneg (b.tail i) ((b.subr i).trans (b.subt.trans b.bounds.2)))

theorem tail_ceiling : b.s ≤ b.t^2 := by
  rw [sq]
  exact hasSum_le (fun i => by
    simpa only [sq] using mul_le_mul_of_nonneg_left (b.subr i) (b.tail i))
    b.square (b.mass.mul_right b.t)

theorem purity : b.pur ∈ Icc (0:ℝ) (b.wt^2) := by
  have hh : ∑ i, b.x i^2 ≤ (∑ i, b.x i)*b.wt := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => by
      simpa only [sq] using mul_le_mul_of_nonneg_left (b.subx i) (b.pos i)
  refine ⟨add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) b.spos,?_⟩
  have h : b.s ≤ b.t*b.wt :=
    b.tail_ceiling.trans (by rw [sq]; exact mul_le_mul_of_nonneg_left b.subt b.tpos)
  have hu := add_le_add hh h
  rw [← add_mul] at hu
  exact hu.trans_eq (sq _).symm

theorem floor : (b.wt-b.t)^2 ≤ 4*b.pur := by
  have hy : (∑ i, b.x i)^2 ≤ 4 * (∑ i, b.x i ^2) := by
    let z := ∑ i, b.x i
    have hh := Finset.sum_nonneg (s:=Finset.univ) (fun i _ => sq_nonneg (b.x i - z/4))
    simp only [sub_sq,Finset.sum_add_distrib,Finset.sum_sub_distrib,
      ← Finset.sum_mul,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul] at hh
    unfold z at hh
    norm_num at hh
    linarith
  unfold wt pur
  rw [add_sub_cancel_right]
  linarith [b.spos]

end Block

#print axioms Block.bounds
#print axioms Block.subr
#print axioms Block.Tpos
#print axioms Block.tail_ceiling
#print axioms Block.purity
#print axioms Block.floor
end SixBirdsBH.Closure.Smoothness.GuardedJump
