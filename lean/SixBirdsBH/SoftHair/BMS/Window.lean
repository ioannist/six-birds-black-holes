import Mathlib
import Mathlib.Data.ZMod.ValMinAbs

/-! Growing finite cyclic windows for a REAL supertranslation parameter.
The finite group law is exact. Its centered real decoder is additive only
on the earned no-wrap domain. Every fixed bounded family eventually lies in
that domain; the mesh tends to zero and the amplitude window tends to infinity.
No nontrivial finite-group homomorphism into real translations is asserted.
-/
noncomputable section

namespace SixBirdsBH.SoftHair.BMS.Window

open Filter Topology

def scale (j : ℕ) : ℕ := j+1
def period (j : ℕ) : ℕ := 2*(scale j)^2+1

theorem scale_pos (j : ℕ) : 0 < scale j := by unfold scale; omega
theorem period_ge_three (j : ℕ) : 3 ≤ period j := by
  have h := scale_pos j
  unfold period
  nlinarith

instance period_neZero (j : ℕ) : NeZero (period j) :=
  ⟨by have := period_ge_three j; omega⟩

def step (j : ℕ) : ℝ := 1/(scale j : ℝ)

theorem step_pos (j : ℕ) : 0 < step j :=
  div_pos (by norm_num) (by exact_mod_cast scale_pos j)

theorem scale_real_limit : Tendsto (fun j => (scale j : ℝ)) atTop atTop := by
  apply tendsto_atTop_mono (f := fun j : ℕ => (j : ℝ))
    (fun j => by dsimp [scale]; simp only [Nat.cast_add, Nat.cast_one]; linarith)
  exact tendsto_natCast_atTop_atTop

theorem step_limit : Tendsto step atTop (𝓝 0) := by
  change Tendsto (fun j => step j) atTop (𝓝 0)
  simpa only [step, one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp scale_real_limit

def encode (j : ℕ) (x : ℝ) : ZMod (period j) :=
  (Int.floor ((scale j : ℝ)*x) : ZMod (period j))

def decode (j : ℕ) (z : ZMod (period j)) : ℝ :=
  (z.valMinAbs : ℝ)/(scale j : ℝ)

/-- The explicit centered-domain condition, checked before real decoding. -/
def Centered (j : ℕ) (a : ℤ) : Prop :=
  -(period j : ℤ) < 2*a ∧ 2*a ≤ (period j : ℤ)

theorem centered_cast (j : ℕ) (a : ℤ) (ha : Centered j a) :
    (a : ZMod (period j)).valMinAbs = a := by
  apply (ZMod.valMinAbs_spec _ a).mpr
  exact ⟨rfl, by simpa only [Centered, Set.mem_Ioc, mul_comm] using ha⟩

theorem decode_cast (j : ℕ) (a : ℤ) (ha : Centered j a) :
    decode j (a : ZMod (period j)) = (a : ℝ)/(scale j : ℝ) := by
  rw [decode, centered_cast j a ha]

/-- Quantitative amplitude coverage of the finite centered window. -/
theorem centered_of_bound (j : ℕ) (a : ℤ) (B : ℝ) (hB : 0 ≤ B)
    (ha : |(a : ℝ)| ≤ (scale j : ℝ)*B+2)
    (guard : B+3 ≤ (scale j : ℝ)) : Centered j a := by
  have hN : (1 : ℝ) ≤ scale j := by exact_mod_cast scale_pos j
  have hgap : 0 ≤ (scale j : ℝ)*((scale j : ℝ)-B-3) :=
    mul_nonneg (by linarith) (by linarith)
  have hper : (period j : ℝ) = 2*(scale j : ℝ)^2+1 := by
    simp only [period, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  have ha' := abs_le.mp ha
  have hreal : -(period j : ℝ) < 2*(a : ℝ) ∧ 2*(a : ℝ) ≤ (period j : ℝ) := by
    rw [hper]
    constructor <;> nlinarith
  exact_mod_cast hreal

theorem floor_bound (j : ℕ) (x B : ℝ) (hB : 0 ≤ B) (hx : |x| ≤ B) :
    |(Int.floor ((scale j : ℝ)*x) : ℝ)| ≤ (scale j : ℝ)*B+1 := by
  have hN : (0 : ℝ) < scale j := by exact_mod_cast scale_pos j
  have hf := Int.floor_le ((scale j : ℝ)*x)
  have hl := Int.lt_floor_add_one ((scale j : ℝ)*x)
  have hx' := abs_le.mp hx
  have hup := mul_le_mul_of_nonneg_left hx'.2 hN.le
  have hlo := mul_le_mul_of_nonneg_left hx'.1 hN.le
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

theorem encode_centered (j : ℕ) (x B : ℝ) (hB : 0 ≤ B) (hx : |x| ≤ B)
    (guard : B+3 ≤ (scale j : ℝ)) :
    Centered j (Int.floor ((scale j : ℝ)*x)) := by
  apply centered_of_bound j _ B hB _ guard
  exact (floor_bound j x B hB hx).trans (by linarith)

theorem decode_encode_eq (j : ℕ) (x B : ℝ) (hB : 0 ≤ B) (hx : |x| ≤ B)
    (guard : B+3 ≤ (scale j : ℝ)) :
    decode j (encode j x) = (Int.floor ((scale j : ℝ)*x) : ℝ)/(scale j : ℝ) :=
  decode_cast j _ (encode_centered j x B hB hx guard)

theorem floor_lattice_error (j : ℕ) (x : ℝ) :
    |(Int.floor ((scale j : ℝ)*x) : ℝ)/(scale j : ℝ)-x| ≤ step j := by
  have hN : (0 : ℝ) < scale j := by exact_mod_cast scale_pos j
  have hf := Int.floor_le ((scale j : ℝ)*x)
  have hl := Int.lt_floor_add_one ((scale j : ℝ)*x)
  have hquot := div_mul_cancel₀ (Int.floor ((scale j : ℝ)*x) : ℝ) (ne_of_gt hN)
  have hstep : step j*(scale j : ℝ)=1 := by
    unfold step
    exact one_div_mul_cancel (ne_of_gt hN)
  have hupper : (Int.floor ((scale j : ℝ)*x) : ℝ)/(scale j : ℝ) ≤ x :=
    (div_le_iff₀ hN).mpr (by nlinarith)
  have hgap : x-(Int.floor ((scale j : ℝ)*x) : ℝ)/(scale j : ℝ) < step j := by
    exact lt_of_mul_lt_mul_right (a := (scale j : ℝ)) (by nlinarith) hN.le
  rw [abs_of_nonpos (sub_nonpos.mpr hupper)]
  linarith

theorem encode_error (j : ℕ) (x B : ℝ) (hB : 0 ≤ B) (hx : |x| ≤ B)
    (guard : B+3 ≤ (scale j : ℝ)) :
    |decode j (encode j x)-x| ≤ step j := by
  rw [decode_encode_eq j x B hB hx guard]
  exact floor_lattice_error j x

theorem add_encode_exact (j : ℕ) (x y B : ℝ) (hB : 0 ≤ B)
    (hx : |x| ≤ B) (hy : |y| ≤ B) (guard : 2*B+3 ≤ (scale j : ℝ)) :
    decode j (encode j x+encode j y) = decode j (encode j x)+decode j (encode j y) := by
  have hN : (0 : ℝ) < scale j := by exact_mod_cast scale_pos j
  have hxy : |((Int.floor ((scale j : ℝ)*x)+Int.floor ((scale j : ℝ)*y) : ℤ) : ℝ)| ≤
      (scale j : ℝ)*(2*B)+2 := by
    push_cast
    calc
      _ ≤ |(Int.floor ((scale j : ℝ)*x) : ℝ)|+
          |(Int.floor ((scale j : ℝ)*y) : ℝ)| := abs_add_le _ _
      _ ≤ _ := by linarith [floor_bound j x B hB hx, floor_bound j y B hB hy]
  have hc := centered_of_bound j _ (2*B) (by linarith) hxy guard
  have hg : B+3 ≤ (scale j : ℝ) := by linarith
  rw [decode_encode_eq j x B hB hx hg, decode_encode_eq j y B hB hy hg]
  unfold encode
  rw [← Int.cast_add, decode_cast j _ hc]
  push_cast
  ring

theorem neg_encode_exact (j : ℕ) (x B : ℝ) (hB : 0 ≤ B)
    (hx : |x| ≤ B) (guard : B+3 ≤ (scale j : ℝ)) :
    decode j (-encode j x) = -decode j (encode j x) := by
  have hneg : |((-Int.floor ((scale j : ℝ)*x) : ℤ) : ℝ)| ≤ (scale j : ℝ)*B+2 := by
    simpa only [Int.cast_neg, abs_neg] using
      (floor_bound j x B hB hx).trans (show (scale j : ℝ)*B+1 ≤ (scale j : ℝ)*B+2 by linarith)
  have hc := centered_of_bound j _ B hB hneg guard
  rw [decode_encode_eq j x B hB hx guard]
  unfold encode
  rw [← Int.cast_neg, decode_cast j _ hc]
  push_cast
  ring

theorem eventual_guard (B : ℝ) : ∀ᶠ j in atTop, B+3 ≤ (scale j : ℝ) :=
  scale_real_limit.eventually (eventually_ge_atTop (B+3))

theorem eventual_uniform_error {X : Type*} (f : X → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hf : ∀ x, |f x| ≤ B) :
    ∀ᶠ j in atTop, ∀ x, |decode j (encode j (f x))-f x| ≤ step j := by
  filter_upwards [eventual_guard B] with j hj
  exact fun x => encode_error j (f x) B hB (hf x) hj

/-- Finite torsion cannot embed as a nontrivial exact real additive group.
The explicit no-wrap/limit return above is mathematically necessary. -/
theorem finite_real_hom_zero {G : Type*} [AddGroup G] [Fintype G]
    (phi : G →+ ℝ) (g : G) : phi g = 0 := by
  have hc : (Fintype.card G : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have h := congrArg phi (show Fintype.card G • g = 0 from card_nsmul_eq_zero)
  rw [map_nsmul, map_zero, nsmul_eq_mul] at h
  exact (mul_eq_zero.mp h).resolve_left hc

#print axioms scale
#print axioms period
#print axioms scale_pos
#print axioms period_ge_three
#print axioms period_neZero
#print axioms step
#print axioms step_pos
#print axioms scale_real_limit
#print axioms step_limit
#print axioms encode
#print axioms decode
#print axioms Centered
#print axioms centered_cast
#print axioms decode_cast
#print axioms centered_of_bound
#print axioms floor_bound
#print axioms encode_centered
#print axioms decode_encode_eq
#print axioms floor_lattice_error
#print axioms encode_error
#print axioms add_encode_exact
#print axioms neg_encode_exact
#print axioms eventual_guard
#print axioms eventual_uniform_error
#print axioms finite_real_hom_zero

end SixBirdsBH.SoftHair.BMS.Window
