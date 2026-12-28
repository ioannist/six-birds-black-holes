import SixBirdsBH.Evaporation.PauliArithmetic
import SixBirdsBH.Evaporation.StabilizerRank

noncomputable section
open scoped BigOperators Matrix

namespace SixBirdsBH.Evaporation
open SixBirdsQGGR

def bitValue (b : Bool) : ZMod 2 := if b then 1 else 0

theorem bitValue_xor (a b : Bool) : bitValue (a ^^ b) = bitValue a + bitValue b := by
  cases a <;> cases b <;> decide

theorem bitValue_zero (a : Bool) : bitValue a=0 ↔ a=false := by cases a <;> decide

abbrev BinaryLabel (W : Type*) := (W → ZMod 2) × (W → ZMod 2)

def Pauli.binary {W : Type*} (p : Pauli W) : BinaryLabel W :=
  (fun w => bitValue (p.x w),fun w => bitValue (p.z w))

variable {W : Type*} [Fintype W] [DecidableEq W]

theorem Pauli.binary_of_matrix_eq (p q : Pauli W) (h : p.matrix=q.matrix) : p.binary=q.binary := by
  obtain ⟨hx,hz⟩ := p.bits_of_matrix_eq q h
  simp only [Pauli.binary,hx,hz]

theorem Pauli.binary_multiply (p q : Pauli W) : (p.multiply q).binary = p.binary+q.binary := by
  apply Prod.ext <;> funext w <;> exact bitValue_xor _ _

theorem Pauli.binary_zero_iff (p : Pauli W) : p.binary=0 ↔ p.TrivialBits := by
  constructor
  · intro h
    constructor
    · intro w
      exact (bitValue_zero _).mp (congrFun (congrArg Prod.fst h) w)
    · intro w
      exact (bitValue_zero _).mp (congrFun (congrArg Prod.snd h) w)
  · rintro ⟨hx,hz⟩
    apply Prod.ext <;> funext w <;> simp [Pauli.binary,bitValue,hx,hz]

theorem transported_binary_zero (word : List (CliffordGate W)) :
    (stabilizerFamily word (coefficientEquiv W 0)).binary = 0 := by
  have hm : (stabilizerFamily word (coefficientEquiv W 0)).matrix = (identityPauli W).matrix := by
    rw [← stabilizerFamily_conjugation]
    change transportedCoefficient word 0 = _
    rw [transportedCoefficient_zero,identityPauli_matrix]
  simpa [identityPauli,Pauli.binary,bitValue] using
    Pauli.binary_of_matrix_eq _ _ hm

theorem transported_binary_add (word : List (CliffordGate W)) (v w : W → ZMod 2) :
    (stabilizerFamily word (coefficientEquiv W (v+w))).binary =
      (stabilizerFamily word (coefficientEquiv W v)).binary +
      (stabilizerFamily word (coefficientEquiv W w)).binary := by
  have hm : (stabilizerFamily word (coefficientEquiv W (v+w))).matrix =
      ((stabilizerFamily word (coefficientEquiv W v)).multiply
        (stabilizerFamily word (coefficientEquiv W w))).matrix := by
    rw [Pauli.multiply_matrix,← stabilizerFamily_conjugation,← stabilizerFamily_conjugation,
      ← stabilizerFamily_conjugation]
    exact transportedCoefficient_add word v w
  rw [← Pauli.binary_multiply]
  exact Pauli.binary_of_matrix_eq _ _ hm

/-- Binary labels of the actual transported Z operators form a linear map.
Its additivity is derived from signed matrix multiplication and label recovery. -/
def circuitBinaryMap (word : List (CliffordGate W)) :
    (W → ZMod 2) →ₗ[ZMod 2] BinaryLabel W where
  toFun v := (stabilizerFamily word (coefficientEquiv W v)).binary
  map_add' := transported_binary_add word
  map_smul' := by
    intro c v
    have hc : c=0 ∨ c=1 := by fin_cases c <;> simp
    rcases hc with rfl | rfl
    · simpa only [RingHom.id_apply,zero_smul] using transported_binary_zero word
    · simp only [RingHom.id_apply,one_smul]

variable {R B : Type*} [Fintype R] [DecidableEq R] [Fintype B] [DecidableEq B]

def complementBinary : BinaryLabel (R ⊕ B) →ₗ[ZMod 2] BinaryLabel B where
  toFun p := (fun b => p.1 (.inr b),fun b => p.2 (.inr b))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The complement-restriction map whose columns are the actual generator
rows. No kernel or target entropy occurs in its definition. -/
def circuitRestriction (word : List (CliffordGate (R ⊕ B))) :
    ((R ⊕ B) → ZMod 2) →ₗ[ZMod 2] BinaryLabel B :=
  complementBinary.comp (circuitBinaryMap word)

theorem circuitRestriction_ker (word : List (CliffordGate (R ⊕ B))) :
    (circuitRestriction word).ker = coefficientSupport word := by
  ext v
  rw [LinearMap.mem_ker,coefficientSupport_mem]
  change (stabilizerFamily word (coefficientEquiv (R ⊕ B) v)).rightPart.binary=0 ↔ _
  simpa only [supportedZ,Finset.mem_filter,Finset.mem_univ,true_and] using
    Pauli.binary_zero_iff (stabilizerFamily word (coefficientEquiv (R ⊕ B) v)).rightPart

theorem circuitRestriction_rank_nullity (word : List (CliffordGate (R ⊕ B))) :
    Module.finrank (ZMod 2) (circuitRestriction word).range +
      Module.finrank (ZMod 2) (coefficientSupport word) = Fintype.card (R ⊕ B) := by
  have h := LinearMap.finrank_range_add_finrank_ker (circuitRestriction word)
  rw [circuitRestriction_ker] at h
  simpa using h

/-- The n - rank(restriction) formula now returns to the actual quantum
entropy. Rank is the mathematical row-map rank, not an elimination result. -/
theorem stabilizerRadiation_restriction_rank (word : List (CliffordGate (R ⊕ B))) :
    renyiTwoBits (stabilizerRadiation word) =
      (Fintype.card R - (Fintype.card (R ⊕ B) -
        Module.finrank (ZMod 2) (circuitRestriction word).range) : ℕ) := by
  have h := circuitRestriction_rank_nullity word
  have hn : Fintype.card (R ⊕ B) - Module.finrank (ZMod 2) (circuitRestriction word).range =
      Module.finrank (ZMod 2) (coefficientSupport word) := by omega
  rw [hn,Nat.cast_sub (stabilizer_support_rank_le word),stabilizerRadiation_entropy_rank]

end SixBirdsBH.Evaporation
