import SixBirdsBH.Limits.NativeEscapeBudget
import Mathlib.Algebra.Order.Floor.Semiring

/-!
An explicit sufficient initial native-word depth for the conditional finite
escape/budget return. The same independent QuarticEscapeInput remains the
only analytic source premise. Becker--Breuillard applicability, universality
density, and uniform real-algebraic degree bounds are mathematical imports
recorded separately, not formalized or discharged by this arithmetic leaf.
-/

noncomputable section
open scoped BigOperators

namespace SixBirdsBH.Limits.NativeEscapeDepth
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
open SixBirdsBH.Limits.NativeWordSource SixBirdsBH.Limits.NativeEscapeBudget
open SixBirdsBH.Limits.EarlyClassical

def alphabetSize (N : ℕ) : ℝ := ((N*(N+2) : ℕ) : ℝ)

theorem alphabetSize_pos (N : ℕ) (hN : 0 < N) : 0 < alphabetSize N := by
  unfold alphabetSize
  exact_mod_cast Nat.mul_pos hN (by omega : 0 < N+2)

/-- The actual natural ceiling; no source success or probability enters it. -/
def sufficientDepth (N : ℕ) (B decay : ℝ) : ℕ :=
  ⌈(alphabetSize N / decay) * (Real.log B + 5*(N : ℝ))⌉₊

theorem sufficientDepth_ceil_spec (N : ℕ) (B decay : ℝ) :
    (alphabetSize N / decay) * (Real.log B + 5*(N : ℝ)) ≤
      (sufficientDepth N B decay : ℝ) := Nat.le_ceil _

theorem sufficientDepth_pos (N : ℕ) (hN : 0 < N)
    (B decay : ℝ) (hB : 1 ≤ B) (hd : 0 < decay) : 0 < sufficientDepth N B decay := by
  apply Nat.ceil_pos.mpr
  have hs := alphabetSize_pos N hN
  have hlog := Real.log_nonneg hB
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  exact mul_pos (div_pos hs hd) (by linarith)

/-- Every larger declared initial word length pays the same exponent budget. -/
theorem sufficientDepth_exponent (N L : ℕ) (hN : 0 < N)
    (B decay : ℝ) (hd : 0 < decay) (hL : sufficientDepth N B decay ≤ L) :
    Real.log B + 5*(N : ℝ) ≤ decay*(L : ℝ)/alphabetSize N := by
  have hs := alphabetSize_pos N hN
  have hcast : (sufficientDepth N B decay : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hx := (sufficientDepth_ceil_spec N B decay).trans hcast
  have hx' : alphabetSize N * (Real.log B + 5*(N : ℝ)) / decay ≤ (L : ℝ) := by
    convert hx using 1 <;> ring
  have hm := (div_le_iff₀ hd).mp hx'
  apply (le_div_iff₀ hs).mpr
  simpa only [mul_comm] using hm

theorem two_mul_le_two_pow (N : ℕ) : 2 ≤ N → 2*N ≤ 2^N := by
  induction N with
  | zero => omega
  | succ N ih =>
    intro hN
    by_cases he : N=1
    · subst N
      norm_num
    · have hp : 2 ≤ N := by omega
      have h := ih hp
      rw [pow_succ]
      nlinarith

private theorem log_two_lt_one : Real.log 2 < 1 := by
  have h := Real.log_lt_sub_one_of_pos (x:=(2 : ℝ)) (by norm_num) (by norm_num)
  norm_num at h
  exact h

private theorem two_power_four_le_exp (N : ℕ) :
    (2 : ℝ)^(4*N) ≤ Real.exp (4*(N : ℝ)) := by
  rw [← Real.exp_log (pow_pos (by norm_num : (0 : ℝ) < 2) (4*N))]
  apply Real.exp_le_exp.mpr
  rw [Real.log_pow]
  calc
    ((4*N : ℕ) : ℝ) * Real.log 2 ≤ ((4*N : ℕ) : ℝ) * 1 :=
      mul_le_mul_of_nonneg_left log_two_lt_one.le (Nat.cast_nonneg _)
    _ = 4*(N : ℝ) := by norm_num

theorem union_prefactor_le_exp (N : ℕ) (hN : 4 ≤ N) :
    ((2*N*2^(3*N) : ℕ) : ℝ) ≤ Real.exp (4*(N : ℝ)) := by
  have h := Nat.mul_le_mul_right (2^(3*N)) (two_mul_le_two_pow N (by omega))
  have he : (2 : ℕ)^N * 2^(3*N) = 2^(4*N) := by
    rw [← pow_add]
    congr 1
    omega
  rw [he] at h
  have hr : ((2*N*2^(3*N) : ℕ) : ℝ) ≤ (2 : ℝ)^(4*N) := by exact_mod_cast h
  exact hr.trans (two_power_four_le_exp N)

def finiteFailureBound (N L : ℕ) (B decay : ℝ) : ℝ :=
  ((2*N*2^(3*N) : ℕ) : ℝ) * B * Real.exp (-decay*(L : ℝ)/alphabetSize N)

/-- The complete union bound is at most exp(-N) at the constructed depth
and at every larger initial depth, with the exact same constants. -/
theorem sufficientDepth_failure_bound (N L : ℕ) (hN : 4 ≤ N)
    (B decay : ℝ) (hB : 1 ≤ B) (hd : 0 < decay)
    (hL : sufficientDepth N B decay ≤ L) :
    finiteFailureBound N L B decay ≤ Real.exp (-(N : ℝ)) := by
  have hB0 : 0 < B := lt_of_lt_of_le zero_lt_one hB
  have hs := sufficientDepth_exponent N L (by omega) B decay hd hL
  have he : Real.exp (-decay*(L : ℝ)/alphabetSize N) ≤
      Real.exp (-(Real.log B + 5*(N : ℝ))) := by
    apply Real.exp_le_exp.mpr
    calc
      -decay*(L : ℝ)/alphabetSize N = -(decay*(L : ℝ)/alphabetSize N) := by ring
      _ ≤ -(Real.log B + 5*(N : ℝ)) := neg_le_neg hs
  unfold finiteFailureBound
  calc
    _ ≤ Real.exp (4*(N : ℝ)) *
        (B * Real.exp (-decay*(L : ℝ)/alphabetSize N)) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right (union_prefactor_le_exp N hN)
        (mul_nonneg hB0.le (Real.exp_pos _).le)
    _ ≤ Real.exp (4*(N : ℝ)) *
        (B * Real.exp (-(Real.log B + 5*(N : ℝ)))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he hB0.le) (Real.exp_pos _).le
    _ = Real.exp (4*(N : ℝ)) *
        (Real.exp (Real.log B) * Real.exp (-(Real.log B + 5*(N : ℝ)))) := by
      rw [Real.exp_log hB0]
    _ = Real.exp (4*(N : ℝ) + (Real.log B + -(Real.log B + 5*(N : ℝ)))) := by
      rw [Real.exp_add, Real.exp_add]
    _ = Real.exp (-(N : ℝ)) := by congr 1; ring

variable {D F Z : Type*} [Fintype D] [DecidableEq D] [Nonempty D]
  [Fintype F] [DecidableEq F] [Fintype Z] [DecidableEq Z]
variable {n : ℕ} (order : ClassicalWires D F Z ≃ Fin (n+1))

/-- Actual retained histories and physical minima/times, with no new source
tail field. The independent universal quartic-escape hypothesis stays visible. -/
theorem native_physical_failure_exp_bound {L : ℕ} {depth : Fin n → ℕ}
    (p : D) (hN : 4 ≤ n+1) (B decay : ℝ) (hB : 1 ≤ B) (hd : 0 < decay)
    (hL : sufficientDepth (n+1) B decay ≤ L)
    (hEscape : QuarticEscapeInput (ClassicalWires D F Z) L B decay) :
    eventMass (nativeHistoryLaw order L depth) (fun h => ¬PhysicalReturn order h) ≤
      Real.exp (-((n+1 : ℕ) : ℝ)) := by
  have hcard : Fintype.card (ClassicalWires D F Z) = n+1 := by
    simpa using Fintype.card_congr order
  have hW : 4 ≤ Fintype.card (ClassicalWires D F Z) := by simpa only [hcard] using hN
  have hb := native_physical_failure_bound order (depth := depth) p hW B decay (by linarith) hEscape
  have hb' : eventMass (nativeHistoryLaw order L depth) (fun h => ¬PhysicalReturn order h) ≤
      finiteFailureBound (n+1) L B decay := by
    simpa only [finiteFailureBound, escapeRate, alphabetSize, hcard, mul_assoc] using hb
  exact hb'.trans (sufficientDepth_failure_bound (n+1) L hN B decay hB hd hL)

/-- Instantiate the actual initial word length by the constructed ceiling. -/
theorem native_physical_at_sufficient_depth {depth : Fin n → ℕ}
    (p : D) (hN : 4 ≤ n+1) (B decay : ℝ) (hB : 1 ≤ B) (hd : 0 < decay)
    (hEscape : QuarticEscapeInput (ClassicalWires D F Z)
      (sufficientDepth (n+1) B decay) B decay) :
    eventMass (nativeHistoryLaw order (sufficientDepth (n+1) B decay) depth)
      (fun h => ¬PhysicalReturn order h) ≤ Real.exp (-((n+1 : ℕ) : ℝ)) :=
  native_physical_failure_exp_bound order p hN B decay hB hd le_rfl hEscape

#print axioms alphabetSize
#print axioms alphabetSize_pos
#print axioms sufficientDepth
#print axioms sufficientDepth_ceil_spec
#print axioms sufficientDepth_pos
#print axioms sufficientDepth_exponent
#print axioms two_mul_le_two_pow
#print axioms union_prefactor_le_exp
#print axioms finiteFailureBound
#print axioms sufficientDepth_failure_bound
#print axioms native_physical_failure_exp_bound
#print axioms native_physical_at_sufficient_depth

end SixBirdsBH.Limits.NativeEscapeDepth
