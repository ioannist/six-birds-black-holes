import SixBirdsBH.Evaporation.SignedTableau
import Mathlib.Data.Nat.Bitwise
import Mathlib.Algebra.CharP.Two

open scoped BigOperators

namespace SixBirdsBH.Certificates
open SixBirdsBH.Evaporation

abbrev BitVector (width : ℕ) := Fin width → ZMod 2

/-- Bit q is coordinate q, as in the integer tableau implementation. Only
the declared width is decoded; high-bit rejection is a separate check. -/
def packedVector (width row : ℕ) : BitVector width :=
  fun q => bitValue (row.testBit q.val)

theorem packedVector_xor (width a b : ℕ) :
    packedVector width (a ^^^ b) = packedVector width a + packedVector width b := by
  funext q
  exact (congrArg bitValue (Nat.testBit_xor a b q.val)).trans (bitValue_xor _ _)

@[simp] theorem packedVector_zero (width : ℕ) : packedVector width 0 = 0 := by
  funext q
  simp [packedVector,bitValue]

def extendBits (n : ℕ) : BitVector n →ₗ[ZMod 2] BitVector (n+1) where
  toFun v := Fin.lastCases 0 v
  map_add' v w := by funext i; refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
  map_smul' c v := by funext i; refine Fin.lastCases ?_ (fun i => ?_) i <;> simp

def dropBits (n : ℕ) : BitVector (n+1) →ₗ[ZMod 2] BitVector n where
  toFun v := fun i => v i.castSucc
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem extendBits_last (n : ℕ) (v : BitVector n) : extendBits n v (Fin.last n) = 0 := by
  simp [extendBits]

@[simp] theorem extendBits_castSucc (n : ℕ) (v : BitVector n) (q : Fin n) :
    extendBits n v q.castSucc = v q := by simp [extendBits]

@[simp] theorem drop_extendBits (n : ℕ) : (dropBits n).comp (extendBits n) = LinearMap.id := by
  ext v q
  simp [dropBits]

theorem packedVector_extend {n row : ℕ} (h : row.testBit n=false) :
    packedVector (n+1) row = extendBits n (packedVector n row) := by
  funext q
  refine Fin.lastCases ?_ (fun q => ?_) q
  · simp [packedVector,h,bitValue]
  · rw [extendBits_castSucc]
    rfl

/-- Clear one column with a pivot; retaining the pivot's resulting zero row
avoids any unproved row-deletion or duplicate-handling step. -/
def clearColumn (column pivot row : ℕ) : ℕ :=
  if row.testBit column then row ^^^ pivot else row

theorem clearColumn_zero_top {column pivot : ℕ} (hp : pivot.testBit column=true) (row : ℕ) :
    (clearColumn column pivot row).testBit column=false := by
  cases h : row.testBit column <;> simp [clearColumn,h,hp]

theorem packedVector_clearColumn (width column pivot row : ℕ) :
    packedVector width (clearColumn column pivot row) =
      packedVector width row + bitValue (row.testBit column) • packedVector width pivot := by
  cases h : row.testBit column <;>
    simp [clearColumn,h,packedVector_xor,bitValue]

theorem packedVector_recover (width column pivot row : ℕ) :
    packedVector width row = packedVector width (clearColumn column pivot row) +
      bitValue (row.testBit column) • packedVector width pivot := by
  rw [packedVector_clearColumn]
  cases h : row.testBit column
  · simp [h,bitValue]
  · ext q
    simp [bitValue,add_assoc,CharTwo.add_self_eq_zero]

theorem packedVector_injective_bounded {width a b : ℕ} (ha : a<2^width) (hb : b<2^width)
    (h : packedVector width a=packedVector width b) : a=b := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i<width
  · have he := congrFun h ⟨i,hi⟩
    change bitValue (a.testBit i)=bitValue (b.testBit i) at he
    cases h₁ : a.testBit i <;> cases h₂ : b.testBit i <;> simp_all [bitValue]
  · have ha' : a<2^i := ha.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    have hb' : b<2^i := hb.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    rw [Nat.testBit_eq_false_of_lt ha',Nat.testBit_eq_false_of_lt hb']

end SixBirdsBH.Certificates
