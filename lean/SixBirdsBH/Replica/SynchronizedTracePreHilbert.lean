import SixBirdsBH.Replica.SynchronizedReplicaTrace
import Mathlib.Analysis.InnerProductSpace.Completion

/-! The positive synchronized trace as a real pre-Hilbert space.
Geometric growth of the vacuum moments bounds left multiplication on
the whole dense polynomial domain. -/
noncomputable section
open Filter
open scoped Topology RealInnerProductSpace

namespace SixBirdsBH.Replica

def SynchronizedPreHilbert {c : ℕ} (Q : Fin c → Fin c → ℝ)
    (_ : ∀ i j, Q i j ∈ Set.Icc (0 : ℝ) 1) (_ : ∀ i j, Q i j = Q j i) := SynchronizedAlgebra c

namespace SynchronizedPreHilbert

variable {c : ℕ} (Q : Fin c → Fin c → ℝ)
    (hQ : ∀ i j, Q i j ∈ Set.Icc (0 : ℝ) 1) (hs : ∀ i j, Q i j = Q j i)

instance : AddCommGroup (SynchronizedPreHilbert Q hQ hs) := inferInstanceAs (AddCommGroup (SynchronizedAlgebra c))
instance : Module ℝ (SynchronizedPreHilbert Q hQ hs) := inferInstanceAs (Module ℝ (SynchronizedAlgebra c))

def toPolynomial : SynchronizedPreHilbert Q hQ hs ≃ₗ[ℝ] SynchronizedAlgebra c := LinearEquiv.refl ℝ _

abbrev algebraicCore : PreInnerProductSpace.Core ℝ (SynchronizedPreHilbert Q hQ hs) where
  inner x y := synchronizedTrace Q (star (toPolynomial Q hQ hs x) * toPolynomial Q hQ hs y)
  conj_inner_symm x y := by
    have h := synchronized_trace_star Q hQ hs (star (toPolynomial Q hQ hs y) * toPolynomial Q hQ hs x)
    simpa only [StarMul.star_mul,star_star,star_trivial] using h.symm
  re_inner_nonneg x := synchronized_trace_positive Q hQ hs _
  add_left x y z := by rw [map_add,star_add,add_mul,map_add]
  smul_left x y r := by
    rw [map_smul,Algebra.smul_def,StarMul.star_mul,FreeAlgebra.star_algebraMap,
      ← Algebra.commutes r _,← Algebra.smul_def,smul_mul_assoc,map_smul]
    rfl

instance : SeminormedAddCommGroup (SynchronizedPreHilbert Q hQ hs) :=
  InnerProductSpace.Core.toSeminormedAddCommGroup (c := algebraicCore Q hQ hs)

instance : InnerProductSpace ℝ (SynchronizedPreHilbert Q hQ hs) :=
  InnerProductSpace.ofCore (algebraicCore Q hQ hs)

def evaluate (p : SynchronizedAlgebra c) : SynchronizedPreHilbert Q hQ hs := (toPolynomial Q hQ hs).symm p

theorem inner_polynomial (p q : SynchronizedAlgebra c) :
    ⟪evaluate Q hQ hs p, evaluate Q hQ hs q⟫ = synchronizedTrace Q (star p*q) := rfl

theorem norm_sq_polynomial (p : SynchronizedAlgebra c) :
    ‖evaluate Q hQ hs p‖^2 = synchronizedTrace Q (star p*p) := by
  rw [← real_inner_self_eq_norm_sq,inner_polynomial]

private theorem norm_sq_power_left (A p : SynchronizedAlgebra c) (hA : star A = A) (n : ℕ) :
    ‖evaluate Q hQ hs (A^n*p)‖^2 =
      ⟪evaluate Q hQ hs p, evaluate Q hQ hs (A^(2*n)*p)⟫ := by
  rw [norm_sq_polynomial,inner_polynomial,StarMul.star_mul,star_pow,hA,
    show 2*n=n+n by omega,pow_add]
  simp only [mul_assoc]

private theorem norm_sq_power_cs (A p : SynchronizedAlgebra c) (hA : star A = A) (n : ℕ) :
    ‖evaluate Q hQ hs (A^n*p)‖^2 ≤ ‖evaluate Q hQ hs p‖*‖evaluate Q hQ hs (A^(2*n)*p)‖ := by
  rw [norm_sq_power_left Q hQ hs A p hA n]
  exact real_inner_le_norm _ _

private theorem norm_sq_power_cyclic (A p : SynchronizedAlgebra c) (hA : star A = A) (n : ℕ) :
    ‖evaluate Q hQ hs (A^n*p)‖^2 ≤
      ‖evaluate Q hQ hs (A^(2*n))‖*‖evaluate Q hQ hs (p*star p)‖ := by
  rw [norm_sq_power_left Q hQ hs A p hA n,inner_polynomial,
    synchronized_trace_cyclic Q hQ hs (star p) (A^(2*n)*p),mul_assoc]
  have h := real_inner_le_norm (evaluate Q hQ hs (A^(2*n))) (evaluate Q hQ hs (p*star p))
  rw [inner_polynomial,star_pow,hA] at h
  exact h

/-- A geometric vacuum moment bound makes left multiplication bounded
on every polynomial in the same trace inner product. -/
theorem norm_left_mul_of_moment_growth (A p : SynchronizedAlgebra c) (hA : star A = A) (B R : ℝ)
    (hB : 0 ≤ B) (hR : 0 < R) (hM : ∀ n : ℕ, synchronizedTrace Q (A^n) ≤ B*R^n) :
    ‖evaluate Q hQ hs (A*p)‖ ≤ R*‖evaluate Q hQ hs p‖ := by
  let Z := ‖evaluate Q hQ hs p‖
  let F (n : ℕ) := ‖evaluate Q hQ hs (A^n*p)‖
  have hz : 0 ≤ Z := norm_nonneg _
  have hF (n : ℕ) : 0 ≤ F n := norm_nonneg _
  by_cases hZ : Z=0
  · have h := norm_sq_power_cs Q hQ hs A p hA 1
    change (F 1)^2 ≤ Z*F (2*1) at h
    rw [hZ,zero_mul] at h
    have hF₁ : F 1 = 0 := by nlinarith [hF 1]
    change ‖evaluate Q hQ hs (A*p)‖ ≤ R*Z
    simpa [F,pow_one,hZ] using hF₁.le
  · have hZ₀ : 0 < Z := lt_of_le_of_ne hz (Ne.symm hZ)
    have hA' (n : ℕ) : ‖evaluate Q hQ hs (A^n)‖ ≤ Real.sqrt B * R^n := by
      apply (sq_le_sq₀ (by positivity) (by positivity)).mp
      rw [norm_sq_polynomial,star_pow,hA,← pow_add,mul_pow,Real.sq_sqrt hB,← pow_mul,
        show n+n=n*2 by omega]
      exact hM _
    let M := Real.sqrt (Real.sqrt B*‖evaluate Q hQ hs (p*star p)‖)
    have hM₀ : 0 ≤ M := Real.sqrt_nonneg _
    have hbound (n : ℕ) : F n ≤ M*R^n := by
      apply (sq_le_sq₀ (hF n) (by positivity)).mp
      calc
        _ ≤ ‖evaluate Q hQ hs (A^(2*n))‖*‖evaluate Q hQ hs (p*star p)‖ :=
          norm_sq_power_cyclic Q hQ hs A p hA n
        _ ≤ (Real.sqrt B*R^(2*n))*‖evaluate Q hQ hs (p*star p)‖ :=
          mul_le_mul_of_nonneg_right (hA' _) (norm_nonneg _)
        _ = _ := by
          unfold M
          rw [mul_pow,Real.sq_sqrt (by positivity),← pow_mul,show n*2=2*n by omega]
          ring
    have hratio (n : ℕ) : (F n/Z)^2 ≤ F (2*n)/Z := by
      rw [div_pow]
      have h := norm_sq_power_cs Q hQ hs A p hA n
      change (F n)^2 ≤ Z*F (2*n) at h
      exact (div_le_div_of_nonneg_right h (sq_nonneg _)).trans_eq (by field_simp [hZ])
    have hdyadic (k : ℕ) : (F 1/Z)^(2^k) ≤ F (2^k)/Z := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ' (2 : ℕ),pow_mul']
        exact (pow_le_pow_left₀ (pow_nonneg (div_nonneg (hF _) hz) _) ih 2).trans (hratio (2^k))
    have hall (k : ℕ) : (F 1/Z/R)^(2^k) ≤ M/Z := by
      have h := (hdyadic k).trans (div_le_div_of_nonneg_right (hbound (2^k)) hz)
      have hR' : 0 < R^(2^k : ℕ) := pow_pos hR _
      rw [div_pow]
      apply (div_le_iff₀ hR').mpr
      convert h using 1
      ring
    have hratio₁ : F 1/Z/R ≤ 1 := by
      by_contra hn
      have ht := (tendsto_pow_atTop_atTop_of_one_lt (not_le.mp hn)).comp
        (tendsto_pow_atTop_atTop_of_one_lt (by decide : (1 : ℕ) < 2))
      have hev := (tendsto_atTop.1 ht (M/Z+1)).and (Eventually.of_forall hall)
      obtain ⟨k,hk,hk'⟩ := hev.exists
      change M/Z+1 ≤ (F 1/Z/R)^(2^k) at hk
      linarith
    have h₁ := (div_le_iff₀ hR).mp hratio₁
    rw [one_mul] at h₁
    have h₂ := (div_le_iff₀ hZ₀).mp h₁
    simpa only [F,Z,pow_one] using h₂

#print axioms norm_sq_polynomial
#print axioms norm_left_mul_of_moment_growth

end SynchronizedPreHilbert

end SixBirdsBH.Replica
