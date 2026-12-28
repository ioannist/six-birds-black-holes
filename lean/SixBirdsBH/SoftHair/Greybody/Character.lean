import SixBirdsBH.SoftHair.BMS.Window
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-! Actual finite U(1) characters of the SAME BMS growing cyclic windows.
The integer Fourier mode is rounded independently from the desired real
frequency; its physical frequency converges with an earned mesh bound. Exact
character laws hold globally, while the real centered decoder is not asserted
to be an additive homomorphism. No scattering amplitude or spectrum is inferred.
Source-only construction; root owns compiler checks and routine repairs. -/
noncomputable section

namespace SixBirdsBH.SoftHair.Greybody.Character

open Filter Topology
open SixBirdsBH.SoftHair.BMS

def mode (j : ℕ) (nu : ℝ) : ℤ :=
  Int.floor (nu*(Window.period j:ℝ)/(2*Real.pi*(Window.scale j:ℝ)))

def frequency (j : ℕ) (nu : ℝ) : ℝ :=
  2*Real.pi*(mode j nu:ℝ)*(Window.scale j:ℝ)/(Window.period j:ℝ)

/-- The ordinary floor error gives a physical frequency error of at most one
finite-window Fourier spacing, for positive, zero and negative real nu. -/
theorem frequency_error_sharp (j : ℕ) (nu : ℝ) :
    |frequency j nu-nu| ≤ 2*Real.pi*(Window.scale j:ℝ)/(Window.period j:ℝ) := by
  have hN : (0:ℝ) < Window.scale j := by exact_mod_cast Window.scale_pos j
  have hQ : (0:ℝ) < Window.period j := by
    exact_mod_cast (show 0 < Window.period j from lt_of_lt_of_le (by norm_num) (Window.period_ge_three j))
  have hA : 0 < 2*Real.pi*(Window.scale j:ℝ) := mul_pos Real.two_pi_pos hN
  have hf := Int.floor_le (nu*(Window.period j:ℝ)/(2*Real.pi*(Window.scale j:ℝ)))
  have hl := Int.lt_floor_add_one (nu*(Window.period j:ℝ)/(2*Real.pi*(Window.scale j:ℝ)))
  change (mode j nu:ℝ) ≤ nu*(Window.period j:ℝ)/(2*Real.pi*(Window.scale j:ℝ)) at hf
  change nu*(Window.period j:ℝ)/(2*Real.pi*(Window.scale j:ℝ)) < (mode j nu:ℝ)+1 at hl
  have hf' := (le_div_iff₀ hA).mp hf
  have hl' := (div_lt_iff₀ hA).mp hl
  have htime : frequency j nu*(Window.period j:ℝ) =
      (mode j nu:ℝ)*(2*Real.pi*(Window.scale j:ℝ)) := by
    unfold frequency
    field_simp [ne_of_gt hQ]
    <;> ring
  have hup : frequency j nu ≤ nu := by
    apply (le_of_mul_le_mul_right (a := (Window.period j:ℝ)) _ hQ)
    nlinarith [hf', htime]
  have hgap : nu-frequency j nu < 2*Real.pi*(Window.scale j:ℝ)/(Window.period j:ℝ) := by
    apply (lt_div_iff₀ hQ).mpr
    nlinarith [hl', htime]
  rw [abs_of_nonpos (sub_nonpos.mpr hup)]
  linarith

theorem frequency_error (j : ℕ) (nu : ℝ) :
    |frequency j nu-nu| ≤ 2*Real.pi*Window.step j := by
  apply (frequency_error_sharp j nu).trans
  have hN : (0:ℝ) < Window.scale j := by exact_mod_cast Window.scale_pos j
  have hQ : (0:ℝ) < Window.period j := by
    exact_mod_cast (show 0 < Window.period j from lt_of_lt_of_le (by norm_num) (Window.period_ge_three j))
  have hper : (Window.period j:ℝ) = 2*(Window.scale j:ℝ)^2+1 := by
    simp only [Window.period, Nat.cast_add, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_ofNat, Nat.cast_one]
  have hsq : (Window.scale j:ℝ)^2 ≤ (Window.period j:ℝ) := by
    rw [hper]
    nlinarith [sq_nonneg (Window.scale j:ℝ)]
  have hmul := mul_le_mul_of_nonneg_left hsq Real.two_pi_pos.le
  simp only [Window.step, mul_one_div]
  apply (div_le_div_iff₀ hQ hN).mpr
  nlinarith [hmul]

theorem frequency_tendsto (nu : ℝ) :
    Tendsto (fun j => frequency j nu) atTop (𝓝 nu) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact squeeze_zero (fun j => norm_nonneg _) (fun j => by
      simpa only [Real.norm_eq_abs] using frequency_error j nu)
    (by simpa using Window.step_limit.const_mul (2*Real.pi))

/-- Passive inverse-pullback sign: the finite phase tends to exp(-i*nu*f).
The value lies on U(1) by its actual finite additive character construction. -/
def finiteCharacter (j : ℕ) (nu : ℝ) (z : ZMod (Window.period j)) : ℂ :=
  ((ZMod.toCircle (-(mode j nu:ZMod (Window.period j))*z):Circle):ℂ)

theorem finiteCharacter_norm_one (j : ℕ) (nu : ℝ) (z : ZMod (Window.period j)) :
    ‖finiteCharacter j nu z‖ = 1 := Circle.norm_coe _

theorem finiteCharacter_zero (j : ℕ) (nu : ℝ) : finiteCharacter j nu 0 = 1 := by
  simp [finiteCharacter]

theorem finiteCharacter_add (j : ℕ) (nu : ℝ) (z w : ZMod (Window.period j)) :
    finiteCharacter j nu (z+w) = finiteCharacter j nu z*finiteCharacter j nu w := by
  simp only [finiteCharacter, mul_add, AddChar.map_add_eq_mul, Circle.coe_mul]

theorem finiteCharacter_neg (j : ℕ) (nu : ℝ) (z : ZMod (Window.period j)) :
    finiteCharacter j nu (-z) = (finiteCharacter j nu z)⁻¹ := by
  simp only [finiteCharacter, mul_neg, AddChar.map_neg_eq_inv, Circle.coe_inv]

/-- Exact global decoder identity. The integer centered representative casts
back to z; periodicity is carried by U(1), not a false real additive decoder. -/
theorem finiteCharacter_decode (j : ℕ) (nu : ℝ) (z : ZMod (Window.period j)) :
    finiteCharacter j nu z =
      Complex.exp (Complex.I*((-(frequency j nu*Window.decode j z):ℝ):ℂ)) := by
  have hz : -(mode j nu:ZMod (Window.period j))*z =
      ((-(mode j nu)*z.valMinAbs:ℤ):ZMod (Window.period j)) := by
    simp only [Int.cast_mul, Int.cast_neg, ZMod.coe_valMinAbs]
  unfold finiteCharacter
  rw [hz, ZMod.toCircle_intCast]
  congr 1
  have hN : (Window.scale j:ℂ) ≠ 0 := by exact_mod_cast ne_of_gt (Window.scale_pos j)
  have hQ : (Window.period j:ℂ) ≠ 0 := by
    exact_mod_cast (show Window.period j ≠ 0 from NeZero.ne _)
  unfold frequency Window.decode
  push_cast
  field_simp [hN, hQ]
  <;> ring

#print axioms mode
#print axioms frequency
#print axioms frequency_error_sharp
#print axioms frequency_error
#print axioms frequency_tendsto
#print axioms finiteCharacter
#print axioms finiteCharacter_norm_one
#print axioms finiteCharacter_zero
#print axioms finiteCharacter_add
#print axioms finiteCharacter_neg
#print axioms finiteCharacter_decode

end SixBirdsBH.SoftHair.Greybody.Character
