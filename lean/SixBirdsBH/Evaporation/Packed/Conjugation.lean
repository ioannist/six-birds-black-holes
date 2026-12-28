import SixBirdsBH.Evaporation.TableauState
import SixBirdsBH.Certificates.PhysicalMask
import Mathlib.Data.Nat.Bitwise

/-! UNCOMPILED P86 draft. No compiler allocation has been used.

This is a Lean model of the production Pauli.conjugate arithmetic, not an
interpretation theorem for Python execution. Low-bit extraction is literally
shift-right AND 1, masks are literal left shifts/XOR, and phase is an integer
reduced modulo four AFTER each gate. In particular Sdg subtracts the X bit.
The typed gate parameter supplies wire bounds and distinct CX endpoints;
no nonempty-register hypothesis or caller-supplied row recognition is used.
-/
namespace SixBirdsBH.Evaporation.PackedConjugation
open SixBirdsBH.Evaporation SixBirdsBH.Certificates SixBirdsQGGR
open scoped BigOperators Matrix

structure PackedPauli where
  x : ℕ
  z : ℕ
  phase : ℤ
  deriving DecidableEq, Repr

def lowBit (x q : ℕ) : ℕ := (x >>> q) &&& 1

def phaseOfInt (r : ℤ) : Fin 4 :=
  ⟨(r % 4).toNat, by
    have h₀ := Int.emod_nonneg r (by decide : (4 : ℤ) ≠ 0)
    have h₁ := Int.emod_lt_of_pos r (by decide : (0 : ℤ) < 4)
    omega⟩

def decode (n : ℕ) (p : PackedPauli) : Pauli (Fin n) :=
  ⟨phaseOfInt p.phase, fun q => p.x.testBit q.val, fun q => p.z.testBit q.val⟩

def normalize (p : PackedPauli) : PackedPauli := { p with phase := p.phase % 4 }

/-- Operations and order copied from stabilizer.Pauli.conjugate, except that
normalization is factored out once at the end, as in its return statement. -/
def singleRaw (g : SingleClifford) (a : ℕ) (p : PackedPauli) : PackedPauli :=
  let xa := lowBit p.x a
  let za := lowBit p.z a
  match g with
  | .h => ⟨if xa ≠ za then p.x ^^^ (1 <<< a) else p.x,
      if xa ≠ za then p.z ^^^ (1 <<< a) else p.z,
      p.phase + 2 * (xa : ℤ) * (za : ℤ)⟩
  | .s => ⟨p.x, p.z ^^^ (xa <<< a), p.phase + (xa : ℤ)⟩
  | .sdg => ⟨p.x, p.z ^^^ (xa <<< a), p.phase - (xa : ℤ)⟩
  | .x => ⟨p.x, p.z, p.phase + 2 * (za : ℤ)⟩
  | .z => ⟨p.x, p.z, p.phase + 2 * (xa : ℤ)⟩

def cxRaw (c t : ℕ) (p : PackedPauli) : PackedPauli :=
  ⟨p.x ^^^ (lowBit p.x c <<< t),
    p.z ^^^ (lowBit p.z t <<< c), p.phase⟩

def conjugate {n : ℕ} (g : CliffordGate (Fin n)) (p : PackedPauli) : PackedPauli :=
  normalize (match g with
    | .single sg a => singleRaw sg a.val p
    | .cx c t _ => cxRaw c.val t.val p)

/-- The chronological list head acts first, exactly as the production loop. -/
def after {n : ℕ} : List (CliffordGate (Fin n)) → PackedPauli → PackedPauli
  | [], p => p
  | g :: gs, p => after gs (conjugate g p)

/-- Exact extraction identity; high bits do not affect the selected bit. -/
theorem lowBit_eq (x q : ℕ) : lowBit x q = (x.testBit q).toNat := by
  change (x >>> q) &&& 2^0 = _
  rw [Nat.and_two_pow]
  simp [Nat.testBit_shiftRight]

theorem shifted_lowBit (x a b j : ℕ) :
    ((lowBit x a) <<< b).testBit j = if b = j then x.testBit a else false := by
  rw [lowBit_eq]
  cases h : x.testBit a <;> simp [h, Nat.shiftLeft_eq, Nat.testBit_two_pow]

theorem phaseOfInt_mod (r : ℤ) : phaseOfInt (r % 4) = phaseOfInt r := by
  apply Fin.ext
  simp [phaseOfInt]

/-- These residues pay the Y/H and S-dagger signs, including negative r. -/
theorem phaseOfInt_shift (r : ℤ) (s : Fin 4) :
    phaseOfInt (r + (s.val : ℤ)) = phaseAdd (phaseOfInt r) s := by
  apply Fin.ext
  simp only [phaseOfInt, phaseAdd]
  have h₀ := Int.emod_nonneg r (by decide : (4 : ℤ) ≠ 0)
  have h₁ := Int.emod_lt_of_pos r (by decide : (0 : ℤ) < 4)
  have h₂ := Int.emod_nonneg (r + (s.val : ℤ)) (by decide : (4 : ℤ) ≠ 0)
  have h₃ := Int.emod_lt_of_pos (r + (s.val : ℤ)) (by decide : (0 : ℤ) < 4)
  have hs := s.isLt
  omega

theorem phaseOfInt_sub_one (r : ℤ) :
    phaseOfInt (r - 1) = phaseAdd (phaseOfInt r) 3 := by
  have h := phaseOfInt_shift r (3 : Fin 4)
  apply Fin.ext
  have hh := congrArg Fin.val h
  simp only [phaseOfInt, phaseAdd] at hh ⊢
  have h₀ := Int.emod_nonneg (r - 1) (by decide : (4 : ℤ) ≠ 0)
  have h₁ := Int.emod_lt_of_pos (r - 1) (by decide : (0 : ℤ) < 4)
  have h₂ := Int.emod_nonneg (r + 3) (by decide : (4 : ℤ) ≠ 0)
  have h₃ := Int.emod_lt_of_pos (r + 3) (by decide : (0 : ℤ) < 4)
  omega

@[simp] theorem phase_add_zero_right (r : Fin 4) : phaseAdd r 0 = r := by
  apply Fin.ext
  simp [phaseAdd, Nat.mod_eq_of_lt r.isLt]

@[simp] theorem phaseOfInt_add_one (r : ℤ) :
    phaseOfInt (r + 1) = phaseAdd (phaseOfInt r) 1 := by
  simpa using phaseOfInt_shift r (1 : Fin 4)

@[simp] theorem phaseOfInt_add_two (r : ℤ) :
    phaseOfInt (r + 2) = phaseAdd (phaseOfInt r) 2 := by
  simpa using phaseOfInt_shift r (2 : Fin 4)

@[simp] theorem decode_normalize (n : ℕ) (p : PackedPauli) :
    decode n (normalize p) = decode n p := by
  apply Pauli.ext_labels
  · exact phaseOfInt_mod _
  · intro q; rfl
  · intro q; rfl

/-- The first substantive unpaid bridge in the pre-P86 tree: raw integer
arithmetic returns the actual proved signed local Pauli updater. -/
theorem singleRaw_decode {n : ℕ} (g : SingleClifford) (a : Fin n) (p : PackedPauli) :
    decode n (singleRaw g a.val p) = (.single g a : CliffordGate (Fin n)).updateBits (decode n p) := by
  apply Pauli.ext_labels
  · cases g <;> cases hx : p.x.testBit a.val <;> cases hz : p.z.testBit a.val <;>
      simp [singleRaw, decode, CliffordGate.updateBits, SingleClifford.update,
        lowBit_eq, hx, hz, phaseOfInt_add_one, phaseOfInt_add_two, phaseOfInt_sub_one]
  · intro q
    by_cases hq : q = a
    · subst q
      cases g <;> cases hx : p.x.testBit a.val <;> cases hz : p.z.testBit a.val <;>
        simp [singleRaw, decode, CliffordGate.updateBits, SingleClifford.update,
          lowBit_eq, hx, hz, Nat.testBit_xor, Nat.shiftLeft_eq, Nat.testBit_two_pow]
    · have hqa : q.val ≠ a.val := fun h => hq (Fin.ext h)
      have haq : a.val ≠ q.val := Ne.symm hqa
      cases g <;> cases hx : p.x.testBit a.val <;> cases hz : p.z.testBit a.val <;>
        simp [singleRaw, decode, CliffordGate.updateBits, SingleClifford.update,
          lowBit_eq, hx, hz, hq, hqa, haq, Nat.testBit_xor, Nat.shiftLeft_eq, Nat.testBit_two_pow]
  · intro q
    by_cases hq : q = a
    · subst q
      cases g <;> cases hx : p.x.testBit a.val <;> cases hz : p.z.testBit a.val <;>
        simp [singleRaw, decode, CliffordGate.updateBits, SingleClifford.update,
          lowBit_eq, hx, hz, Nat.testBit_xor, Nat.shiftLeft_eq, Nat.testBit_two_pow]
    · have hqa : q.val ≠ a.val := fun h => hq (Fin.ext h)
      have haq : a.val ≠ q.val := Ne.symm hqa
      cases g <;> cases hx : p.x.testBit a.val <;> cases hz : p.z.testBit a.val <;>
        simp [singleRaw, decode, CliffordGate.updateBits, SingleClifford.update,
          lowBit_eq, hx, hz, hq, hqa, haq, Nat.testBit_xor, Nat.shiftLeft_eq, Nat.testBit_two_pow]

theorem cxRaw_decode {n : ℕ} (c t : Fin n) (hct : c ≠ t) (p : PackedPauli) :
    decode n (cxRaw c.val t.val p) = (.cx c t hct : CliffordGate (Fin n)).updateBits (decode n p) := by
  apply Pauli.ext_labels
  · rfl
  · intro q
    change (p.x ^^^ (lowBit p.x c.val <<< t.val)).testBit q.val =
      if q = t then p.x.testBit t.val ^^ p.x.testBit c.val else p.x.testBit q.val
    rw [Nat.testBit_xor, shifted_lowBit]
    by_cases hq : q = t
    · subst q; simp
    · have hqt : q.val ≠ t.val := fun h => hq (Fin.ext h)
      simp [hq, Ne.symm hqt]
  · intro q
    change (p.z ^^^ (lowBit p.z t.val <<< c.val)).testBit q.val =
      if q = c then p.z.testBit c.val ^^ p.z.testBit t.val else p.z.testBit q.val
    rw [Nat.testBit_xor, shifted_lowBit]
    by_cases hq : q = c
    · subst q; simp
    · have hqc : q.val ≠ c.val := fun h => hq (Fin.ext h)
      simp [hq, Ne.symm hqc]

theorem conjugate_decode {n : ℕ} (g : CliffordGate (Fin n)) (p : PackedPauli) :
    decode n (conjugate g p) = g.updatePauli (decode n p) := by
  rw [g.updatePauli_eq_updateBits]
  cases g with
  | single sg q => simpa [conjugate] using singleRaw_decode sg q p
  | cx c t h => simpa [conjugate] using cxRaw_decode c t h p

theorem after_decode {n : ℕ} (word : List (CliffordGate (Fin n))) (p : PackedPauli) :
    decode n (after word p) = pauliAfter word (decode n p) := by
  induction word generalizing p with
  | nil => rfl
  | cons g gs ih => rw [after, ih, conjugate_decode]; rfl

/-- Full signed matrix return for EVERY integer row and word, not merely X/Z
bit agreement or a finite test. Arbitrary phase and truncated high bits remain explicit. -/
theorem after_matrix {n : ℕ} (word : List (CliffordGate (Fin n))) (p : PackedPauli) :
    cliffordCircuitMatrix word * (decode n p).matrix * (cliffordCircuitMatrix word)ᴴ =
      (decode n (after word p)).matrix := by
  rw [after_decode]
  exact pauliAfter_matrix word _

def initialZ {n : ℕ} (q : Fin n) : PackedPauli := ⟨0, 1 <<< q.val, 0⟩

theorem initialZ_decode {n : ℕ} (q : Fin n) : decode n (initialZ q) = zGenerator q := by
  apply Pauli.ext_labels
  · rfl
  · intro j; simp [decode, initialZ, zGenerator, zPauli]
  · intro j
    by_cases hj : j = q
    · subst j
      simp [decode, initialZ, zGenerator, zPauli, coefficientEquiv,
        Nat.shiftLeft_eq, Nat.testBit_two_pow] <;> decide
    · have hv : q.val ≠ j.val := fun he => hj (Fin.ext he.symm)
      simp [decode, initialZ, zGenerator, zPauli, coefficientEquiv, hj,
        Nat.shiftLeft_eq, Nat.testBit_two_pow, hv] <;> decide

def rows {n : ℕ} (word : List (CliffordGate (Fin n))) (q : Fin n) : Pauli (Fin n) :=
  decode n (after word (initialZ q))

theorem rows_eq_signedTableau {n : ℕ} (word : List (CliffordGate (Fin n))) :
    rows word = signedTableau word := by
  funext q
  rw [rows, after_decode, initialZ_decode]
  rfl

/-- The full state represented by actual integer-updated signed rows. The
coefficient product does not erase phase or replace a state by its entropy. -/
theorem circuitZeroDensity_packed_expansion {n : ℕ} (word : List (CliffordGate (Fin n))) :
    (circuitZeroDensity word).matrix = (Fintype.card (Basis (Fin n)) : ℂ)⁻¹ •
      ∑ v : Fin n → ZMod 2,
        (selectedRowProduct (rows word) v Finset.univ.toList).matrix := by
  rw [rows_eq_signedTableau]
  exact circuitZeroDensity_tableau_expansion word

#print axioms lowBit_eq
#print axioms singleRaw_decode
#print axioms cxRaw_decode
#print axioms conjugate_decode
#print axioms after_decode
#print axioms after_matrix
#print axioms circuitZeroDensity_packed_expansion
end SixBirdsBH.Evaporation.PackedConjugation
