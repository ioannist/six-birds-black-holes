import SixBirdsBH.Certificates.ExactNativeMatrix.Coefficient

noncomputable section
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Certificates.ExactNativeMatrix
open SixBirdsQGGR SixBirdsQGGR.Certificate SixBirdsBH.Evaporation SixBirdsBH.Decoding
open SixBirdsBH.Decoding.LiteralNative SixBirdsBH.Decoding.LiteralChart SixBirdsBH.Certificates.NativeVacuum
set_option maxHeartbeats 2400000

def exactHalf : ExactScalar := ⟨1/2,0,0,0⟩
theorem exact_half_value : exactHalf.value=(1/2:ℂ) := by norm_num [exactHalf,ExactScalar.value]

def identityCoefficient {a : ℕ} (u v : Basis (Fin a)) : ExactScalar :=
  if u=v then ExactScalar.one else ExactScalar.zero

theorem identity_coefficient_value {a : ℕ} (u v : Basis (Fin a)) :
    (identityCoefficient u v).value=(1 : CMatrix (Basis (Fin a)) _) u v := by
  by_cases h:u=v <;> simp [identityCoefficient,h,Matrix.one_apply]

/-- Ordinary exact scalar operations on the actual signed Pauli entries. -/
def kickbackCoefficient {a : ℕ} (p : Pauli (Fin a))
    (i : Fin (2^(a+1))) (j : Fin (2^a)) : ExactScalar :=
  ExactScalar.mul exactHalf (ExactScalar.add
    (identityCoefficient (lowTail i) (lowBasis a j))
    (if readBit i a=0 then exactPauliCoefficient p (lowTail i) (lowBasis a j)
     else ExactScalar.neg (exactPauliCoefficient p (lowTail i) (lowBasis a j))))

def swapCoefficient {a : ℕ} (p q : Pauli (Fin a))
    (i : Fin (2^(a+1))) (j : Fin (2^a)) : ExactScalar :=
  ExactScalar.mul exactHalf
    (if readBit i a=0 then ExactScalar.add
      (identityCoefficient (lowTail i) (lowBasis a j))
      (exactPauliCoefficient q (lowTail i) (lowBasis a j))
     else ExactScalar.add (exactPauliCoefficient p (lowTail i) (lowBasis a j))
      (ExactScalar.neg (exactPauliCoefficient (p.multiply q) (lowTail i) (lowBasis a j))))

def kickbackExact {a : ℕ} (p : Pauli (Fin a)) : ExactMatrix (2^(a+1)) (2^a) := kickbackCoefficient p
def swapExact {a : ℕ} (p q : Pauli (Fin a)) : ExactMatrix (2^(a+1)) (2^a) := swapCoefficient p q

/-- Equality to the ACTUAL literal circuit vacuum matrix, not a supplied
success/isometry criterion. Every complex output row and input column is paid. -/
theorem kickback_exact_value {a : ℕ} (p : Pauli (Fin a)) (qs : List (Fin a))
    (hn : qs.Nodup) (hall : qs.toFinset=Finset.univ) :
    (kickbackExact p).value=numericVacuumMatrix (orderedKickback p qs) := by
  ext i j
  change (kickbackCoefficient p i j).value=_
  rw [numeric_kickback_entry p qs hn hall]
  unfold kickbackCoefficient
  rw [ExactScalar.value_mul,exact_half_value,ExactScalar.value_add,identity_coefficient_value]
  by_cases h:readBit i a=0
  · simp [h,exact_pauli_coefficient_value]
  · simp [h,ExactScalar.value_neg,exact_pauli_coefficient_value]

theorem swap_exact_value {a : ℕ} (p q : Pauli (Fin a)) (qs : List (Fin a))
    (hn : qs.Nodup) (hall : qs.toFinset=Finset.univ) :
    (swapExact p q).value=numericVacuumMatrix (orderedSwap p q qs) := by
  ext i j
  change (swapCoefficient p q i j).value=_
  rw [numeric_swap_entry p q qs hn hall]
  unfold swapCoefficient
  rw [ExactScalar.value_mul,exact_half_value]
  by_cases h:readBit i a=0
  · simp [h,ExactScalar.value_add,identity_coefficient_value,exact_pauli_coefficient_value]
  · simp [h,ExactScalar.value_add,ExactScalar.value_neg,exact_pauli_coefficient_value,sub_eq_add_neg]

#print axioms exact_half_value
#print axioms identity_coefficient_value
#print axioms kickback_exact_value
#print axioms swap_exact_value
end SixBirdsBH.Certificates.ExactNativeMatrix
