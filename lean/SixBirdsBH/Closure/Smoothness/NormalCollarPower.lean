import SixBirdsBH.Closure.Smoothness.NormalCollarMember

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.NormalCollar
open Filter Set
open scoped Topology ContDiff
set_option maxHeartbeats 1000000
variable {δ r t a b u v : ℝ}

/-- Cartesian coframe components. A positive form on a fixed
physical annulus needs no uniform positive lower bound at infinity. -/
abbrev V := Fin 4 → ℝ
abbrev Form := Fin 4 → Fin 4 → ℝ
def form (T : Form) (x : V) := ∑ i, ∑ j, T i j * x i * x j
def norm2 (x : V) := ∑ i, x i ^ 2

theorem norm2_nn (x : V) : 0 ≤ norm2 x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem norm2_pos (x : V) (h : x ≠ 0) : 0 < norm2 x := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i,Finset.mem_univ _,sq_pos_of_ne_zero hi⟩

theorem entry_price {C : ℝ} (hC : 0 ≤ C) (T : Form)
    (ht : ∀ i j, |T i j| ≤ C) (x : V) :
    form T x ≤ 4*C*norm2 x := by
  have he (i j : Fin 4) :
      T i j * x i * x j ≤ C/2 * ((x i)^2 + (x j)^2) := by
    have hm := (le_abs_self (T i j * x i * x j))
    rw [abs_mul,abs_mul] at hm
    apply hm.trans
    rw [mul_assoc]
    have hn : |x i| * |x j| ≤ ((x i)^2 + (x j)^2)/2 := by
      nlinarith [sq_abs (x i),sq_abs (x j),sq_nonneg (|x i| - |x j|)]
    exact (mul_le_mul (ht i j) hn (by positivity) hC).trans (le_of_eq (by ring))
  apply (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => he i j).trans
  simp only [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,norm2]
  exact le_of_eq (by ring)

/-- M is fixed once, against the entire known source before
choosing the common constitutive tensor. -/
def scale (C D : ℝ) := 1+64*C/D

theorem suppress {C D : ℝ} (hc : 0 ≤ C) (hd : 0 < D)
    {M : ℝ} (hm : scale C D ≤ M) :
    1 ≤ M ∧ 4 * (C * (1+|Real.log M|)/M^4) ≤ D/(16*M^2) := by
  unfold scale at hm
  have hh : 1 ≤ M := by linarith [div_nonneg (by positivity : 0 ≤ 64*C) hd.le]
  have hp : 0 < M := by linarith
  have he : 64*C ≤ M*D := (div_le_iff₀ hd).mp (by linarith)
  have he' : 1+|Real.log M| ≤ M := by
    rw [abs_of_nonneg (Real.log_nonneg hh)]
    linarith [Real.log_le_sub_one_of_pos hp]
  refine ⟨hh,?_⟩
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right he hp.le, mul_le_mul_of_nonneg_left he' hc]

#print axioms norm2_nn
#print axioms norm2_pos
#print axioms entry_price
#print axioms suppress
end SixBirdsBH.Closure.Smoothness.NormalCollar
