import SixBirdsBH.Certificates.PhysicalInput

namespace SixBirdsBH.Certificates

/-- The exact mask/shift/OR expression used by the original simulator. -/
def physicalRestriction (n radiation x z : ℕ) : ℕ :=
  let complement := (2^n-1) ^^^ radiation
  (x &&& complement) ||| ((z &&& complement) <<< n)

theorem physicalRestriction_x (n radiation x z : ℕ) (q : Fin n) :
    (physicalRestriction n radiation x z).testBit q.val =
      (x.testBit q.val && !radiation.testBit q.val) := by
  simp [physicalRestriction,Nat.testBit_or,Nat.testBit_and,Nat.testBit_xor,
    Nat.testBit_shiftLeft,Nat.testBit_two_pow_sub_one,q.isLt,show ¬q.val≥n by omega]

theorem physicalRestriction_z (n radiation x z : ℕ) (hx : x<2^n) (q : Fin n) :
    (physicalRestriction n radiation x z).testBit (n+q.val) =
      (z.testBit q.val && !radiation.testBit q.val) := by
  have hx' : x<2^(n+q.val) := hx.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  simp [physicalRestriction,Nat.testBit_or,Nat.testBit_and,Nat.testBit_xor,
    Nat.testBit_shiftLeft,Nat.testBit_two_pow_sub_one,q.isLt,
    Nat.testBit_eq_false_of_lt hx']

theorem physicalRestriction_bound (n radiation x z : ℕ) (hx : x<2^n) (hz : z<2^n) :
    physicalRestriction n radiation x z<2^(n+n) := by
  let complement := (2^n-1) ^^^ radiation
  have hx0 : x &&& complement<2^n := lt_of_le_of_lt Nat.and_le_left hx
  have hz0 : z &&& complement<2^n := lt_of_le_of_lt Nat.and_le_left hz
  have hx1 : x &&& complement<2^(n+n) :=
    hx0.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have hz1 : (z &&& complement) <<< n<2^(n+n) := by
    rw [Nat.shiftLeft_eq,Nat.pow_add]
    exact Nat.mul_lt_mul_of_pos_right hz0 (Nat.two_pow_pos n)
  exact Nat.or_lt_two_pow hx1 hz1

end SixBirdsBH.Certificates
