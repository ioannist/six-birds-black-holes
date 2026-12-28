import SixBirdsBH.Closure.Smoothness.TrainNumber

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.CompactReader
open Filter Set Real Matrix
open scoped Topology BigOperators
set_option maxHeartbeats 1200000

variable {ι : Type*} [Fintype ι] {d : ι → ℝ} {D : ℝ}

namespace Law
variable (q : Law) {z : ℝ}

theorem extend (h : q.Thermal d) (hd : ∀ i, |d i| ≤ 1/8)
    (hz : z ∈ Icc (0:ℝ) 3) : Series q.p z (q.pg z) := by
  have hp := q.vacuum h hd
  refine Summable.hasSum (Summable.of_nonneg_of_le
    (fun n => mul_nonneg (q.pos n) (pow_nonneg hz.1 n)) ?_
    ((q.squared h hd z hz).summable.div_const (q.p 0)))
  intro n
  rw [le_div_iff₀ hp,mul_right_comm]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg hz.1 _)
  have he : (n,0) ∈ Finset.antidiagonal n := Finset.mem_antidiagonal.mpr (by simp)
  exact Finset.single_le_sum (f:=fun p : ℕ × ℕ => q.p p.1*q.p p.2)
    (fun p _ => mul_nonneg (q.pos _) (q.pos _)) he

theorem price (h : q.Thermal d) (hd : ∀ i, |d i| ≤ D) (hs : D ≤ 1/8)
    (hz : z ∈ Icc (0:ℝ) 3) : q.pg z ≤ exp (2*(Fintype.card ι : ℝ)*D) := by
  have he := fun i => (hd i).trans hs
  have hq := q.extend h he hz
  have hm := (joined hq hq).unique (q.squared h he z hz)
  have hp : q.pg z*q.pg z ≤ ∏ _i : ι, exp (4*D) := by
    rw [hm]
    exact Finset.prod_le_prod (fun i _ => (factor_bound (hd i) hs hz).1.le)
      (fun i _ => (factor_bound (hd i) hs hz).2)
  rw [Finset.prod_const, Finset.card_univ, ← exp_nat_mul] at hp
  set a := 2*(Fintype.card ι : ℝ)*D
  have hr : (exp a)^2 = exp ((Fintype.card ι : ℝ)*(4*D)) := by
    rw [sq,← exp_add]
    unfold a
    ring_nf
  nlinarith [exp_pos a]

theorem moment (h : q.Thermal d) (hd : ∀ i, |d i| ≤ D) (hs : D ≤ 1/8)
    (hb : 2*(Fintype.card ι : ℝ)*D ≤ 1) :
    ∃ Z : ℝ, HasSum (fun n : ℕ => q.p n*exp n) Z ∧ Z ≤ 3 := by
  have he : exp 1 ∈ Icc (0:ℝ) 3 := ⟨(exp_pos _).le,exp_range.2⟩
  refine ⟨q.pg (exp 1),?_,(q.price h hd hs he).trans
    ((exp_le_exp.mpr hb).trans exp_range.2)⟩
  simpa only [Series,← exp_nat_mul,mul_one] using
    q.extend h (fun i => (hd i).trans hs) he
end Law

#print axioms Law.extend
#print axioms Law.price
#print axioms Law.moment
end SixBirdsBH.Closure.Smoothness.CompactReader
