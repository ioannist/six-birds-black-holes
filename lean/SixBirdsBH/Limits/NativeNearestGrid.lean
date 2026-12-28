import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Fin.Basic
import Mathlib.Tactic

/-!
Source candidate only; no compiler receipt is asserted.

The actual nearest-grid, upward-tie convention specified in proposal section
1.1, for grid width 1/j with j>=1. This is a concrete function, not an arbitrary
rounding parameter. On 0<=x<=N it returns an index in the exact finite alphabet
0,1/j,...,N. No per-instance bin-boundary margin is asserted or assumed.
-/

noncomputable section

namespace SixBirdsBH.Limits.NativeNearestGrid

/-- Literal index of the proposal's nearest-up grid readout. -/
def nearestGridIndex (j : ℕ) (x : ℝ) : ℕ := ⌊(j : ℝ) * x + 1 / 2⌋₊

/-- The proposal's scalar grid readout. Its legal use has j>=1 and x>=0. -/
def nearestGrid (j : ℕ) (x : ℝ) : ℝ := (nearestGridIndex j x : ℝ) / (j : ℝ)

/-- Exact half-open bins: the lower midpoint belongs to the upper bin.
This identifies the convention beyond merely proving a distance estimate. -/
theorem nearestGridIndex_eq_iff (j : ℕ) (x : ℝ) (hx : 0 ≤ x) (k : ℕ) :
    nearestGridIndex j x = k ↔
      (k : ℝ) - 1 / 2 ≤ (j : ℝ) * x ∧ (j : ℝ) * x < (k : ℝ) + 1 / 2 := by
  have hy : 0 ≤ (j : ℝ) * x + 1 / 2 := by positivity
  rw [nearestGridIndex, Nat.floor_eq_iff hy]
  constructor
  · rintro ⟨hlo, hhi⟩
    constructor <;> linarith
  · rintro ⟨hlo, hhi⟩
    constructor <;> linarith

theorem nearestGridIndex_mono (j : ℕ) {x y : ℝ} (hxy : x ≤ y) :
    nearestGridIndex j x ≤ nearestGridIndex j y := by
  apply Nat.floor_mono
  have h := mul_le_mul_of_nonneg_left hxy (Nat.cast_nonneg j)
  linarith

/-- Every integer endpoint is represented exactly, including zero and N. -/
theorem nearestGridIndex_nat (j N : ℕ) : nearestGridIndex j (N : ℝ) = N * j := by
  unfold nearestGridIndex
  apply (Nat.floor_eq_iff (by positivity)).mpr
  constructor <;> push_cast <;>
    nlinarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ (j : ℝ)),
      (Nat.cast_nonneg N : (0 : ℝ) ≤ (N : ℝ))]

theorem nearestGrid_nat (j N : ℕ) (hj : 0 < j) : nearestGrid j (N : ℝ) = (N : ℝ) := by
  have hj0 : (j : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hj
  rw [nearestGrid, nearestGridIndex_nat, Nat.cast_mul, mul_div_cancel_right₀ _ hj0]

@[simp] theorem nearestGrid_zero (j : ℕ) (hj : 0 < j) : nearestGrid j 0 = 0 := by
  simpa using nearestGrid_nat j 0 hj

/-- Exact upward midpoint convention, at EVERY nonnegative grid midpoint. -/
theorem nearestGridIndex_midpoint_up (j k : ℕ) (hj : 0 < j) :
    nearestGridIndex j (((k : ℝ) + 1 / 2) / (j : ℝ)) = k + 1 := by
  have hj0 : (j : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hj
  have he : (j : ℝ) * (((k : ℝ) + 1 / 2) / (j : ℝ)) + 1 / 2 =
      ((k+1 : ℕ) : ℝ) := by
    push_cast
    field_simp [hj0] <;> ring
  rw [nearestGridIndex, he, Nat.floor_natCast]

theorem nearestGrid_midpoint_up (j k : ℕ) (hj : 0 < j) :
    nearestGrid j (((k : ℝ) + 1 / 2) / (j : ℝ)) = ((k+1 : ℕ) : ℝ) / (j : ℝ) := by
  rw [nearestGrid, nearestGridIndex_midpoint_up j k hj]

/-- Absolute quantization error is proved from the actual Nat.floor bounds. -/
theorem nearestGrid_error (j : ℕ) (hj : 0 < j) (x : ℝ) (hx : 0 ≤ x) :
    |nearestGrid j x - x| ≤ 1 / (2 * (j : ℝ)) := by
  have hjR : 0 < (j : ℝ) := by exact_mod_cast hj
  have hy : 0 ≤ (j : ℝ) * x + 1 / 2 := by positivity
  have hlo : (nearestGridIndex j x : ℝ) ≤ (j : ℝ) * x + 1 / 2 := Nat.floor_le hy
  have hhi : (j : ℝ) * x + 1 / 2 < (nearestGridIndex j x : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have herr : |(nearestGridIndex j x : ℝ) - (j : ℝ) * x| ≤ 1 / 2 := by
    apply abs_le.mpr
    constructor <;> linarith
  have he : nearestGrid j x - x =
      ((nearestGridIndex j x : ℝ) - (j : ℝ) * x) / (j : ℝ) := by
    unfold nearestGrid
    field_simp [ne_of_gt hjR] <;> ring
  rw [he, abs_div, abs_of_pos hjR]
  simpa only [div_div] using div_le_div_of_nonneg_right herr hjR.le

/-- Integer shifts preserve the exact grid, rather than accumulating a new
rounding convention at each emitted bit. -/
theorem nearestGridIndex_add_nat (j k : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    nearestGridIndex j (x + (k : ℝ)) = nearestGridIndex j x + k * j := by
  have hy : 0 ≤ (j : ℝ) * x + 1 / 2 := by positivity
  have he : (j : ℝ) * (x + (k : ℝ)) + 1 / 2 =
      ((j : ℝ) * x + 1 / 2) + ((k * j : ℕ) : ℝ) := by
    push_cast
    ring
  rw [nearestGridIndex, he, Nat.floor_add_natCast hy]
  rfl

theorem nearestGrid_add_nat (j k : ℕ) (hj : 0 < j) (x : ℝ) (hx : 0 ≤ x) :
    nearestGrid j (x + (k : ℝ)) = nearestGrid j x + (k : ℝ) := by
  have hj0 : (j : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hj
  rw [nearestGrid, nearestGridIndex_add_nat j k x hx, Nat.cast_add, Nat.cast_mul,
    add_div, mul_div_cancel_right₀ _ hj0]
  rfl

theorem nearestGrid_add_one (j : ℕ) (hj : 0 < j) (x : ℝ) (hx : 0 ≤ x) :
    nearestGrid j (x + 1) = nearestGrid j x + 1 := by
  simpa using nearestGrid_add_nat j 1 hj x hx

/-- The index cannot leave the ORIGINAL finite grid when raw entropy is
between 0 and N. No clipping operation or enlarged alphabet is added. -/
theorem nearestGridIndex_le (N j : ℕ) (x : ℝ) (hxN : x ≤ (N : ℝ)) :
    nearestGridIndex j x ≤ N * j := by
  simpa only [nearestGridIndex_nat] using nearestGridIndex_mono j hxN

def finiteGridIndex (N j : ℕ) (_hj : 0 < j) (x : ℝ)
    (_hx : 0 ≤ x) (hxN : x ≤ (N : ℝ)) : Fin (N * j + 1) :=
  ⟨nearestGridIndex j x, Nat.lt_succ_of_le (nearestGridIndex_le N j x hxN)⟩

/-- Literal scalar represented by an index in {0,1/j,...,N}. -/
def gridValue {N j : ℕ} (k : Fin (N * j + 1)) : ℝ := (k.val : ℝ) / (j : ℝ)

@[simp] theorem gridValue_finiteGridIndex (N j : ℕ) (hj : 0 < j) (x : ℝ)
    (hx : 0 ≤ x) (hxN : x ≤ (N : ℝ)) :
    gridValue (finiteGridIndex N j hj x hx hxN) = nearestGrid j x := rfl

theorem gridValue_nonneg {N j : ℕ} (k : Fin (N * j + 1)) : 0 ≤ gridValue k := by
  unfold gridValue
  positivity

theorem gridValue_le {N j : ℕ} (hj : 0 < j) (k : Fin (N * j + 1)) :
    gridValue k ≤ (N : ℝ) := by
  have hjR : 0 < (j : ℝ) := by exact_mod_cast hj
  have hk : k.val ≤ N * j := Nat.le_of_lt_succ k.isLt
  have hkR : (k.val : ℝ) ≤ (N : ℝ) * (j : ℝ) := by exact_mod_cast hk
  exact (div_le_iff₀ hjR).mpr hkR

/-- Distinct finite indices represent distinct physical scalar labels. -/
theorem gridValue_injective (N j : ℕ) (hj : 0 < j) :
    Function.Injective (gridValue (N := N) (j := j)) := by
  have hj0 : (j : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hj
  intro k l h
  have he := congrArg (fun z : ℝ => z * (j : ℝ)) h
  change (k.val : ℝ) / (j : ℝ) * (j : ℝ) =
    (l.val : ℝ) / (j : ℝ) * (j : ℝ) at he
  rw [div_mul_cancel₀ _ hj0, div_mul_cancel₀ _ hj0] at he
  apply Fin.ext
  exact_mod_cast he

/-- Concrete rounded scalar on its original finite alphabet, with the exact
error bill required by the native fixed-grid saturation return. -/
theorem finiteGridIndex_error (N j : ℕ) (hj : 0 < j) (x : ℝ)
    (hx : 0 ≤ x) (hxN : x ≤ (N : ℝ)) :
    |gridValue (finiteGridIndex N j hj x hx hxN) - x| ≤ 1 / (2 * (j : ℝ)) :=
  nearestGrid_error j hj x hx

#print axioms nearestGridIndex_eq_iff
#print axioms nearestGridIndex_mono
#print axioms nearestGridIndex_nat
#print axioms nearestGrid_nat
#print axioms nearestGrid_zero
#print axioms nearestGridIndex_midpoint_up
#print axioms nearestGrid_midpoint_up
#print axioms nearestGrid_error
#print axioms nearestGridIndex_add_nat
#print axioms nearestGrid_add_nat
#print axioms nearestGrid_add_one
#print axioms nearestGridIndex_le
#print axioms gridValue_finiteGridIndex
#print axioms gridValue_nonneg
#print axioms gridValue_le
#print axioms gridValue_injective
#print axioms finiteGridIndex_error

end SixBirdsBH.Limits.NativeNearestGrid
