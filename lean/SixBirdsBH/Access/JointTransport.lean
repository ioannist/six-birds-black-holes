import SixBirdsBH.Access.PhaseCuts
import SixBirdsBH.Access.TomographyPrograms
import SixBirdsBH.Evaporation.SignedTableau

noncomputable section
set_option maxHeartbeats 2000000
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Access
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Decoding

/-- The fixed fourteen-gate scout, in chronological A/B/C wire order. -/
def jointWord : List (CliffordGate (Fin 3)) :=
  [.cx 0 2 (by decide), .single .h 0, .cx 0 1 (by decide), .cx 0 2 (by decide),
   .single .h 0, .single .s 0, .single .h 0,
   .single .h 1, .single .s 1, .single .h 1,
   .single .h 2, .single .s 2, .single .h 2, .single .x 0]

def jointBasis : Basis (Fin 3) ≃ ThreeQubits where
  toFun b := (b 0,b 1,b 2)
  invFun p := ![p.1,p.2.1,p.2.2]
  left_inv b := by funext i; fin_cases i <;> rfl
  right_inv _ := rfl

def jointInput (d : Bool) : Density (Basis (Fin 3)) :=
  basisState (jointBasis.symm (diaryBit d,0,0))

def jointDensity (d : Bool) : Density ThreeQubits :=
  ((jointInput d).encode (cliffordCircuitMatrix jointWord)
    (cliffordCircuit_isClifford jointWord).1).reindex jointBasis

def jointMask (m : Fin 8) (i : Fin 3) : Bool := decide (m.val / 2^i.val % 2=1)
def jointInputPauli (m : Fin 8) : Pauli (Fin 3) := ⟨0,fun _ => false,jointMask m⟩
def jointWeight (d : Bool) (m : Fin 8) : ℂ := if d && jointMask m 0 then -1 else 1

/-- Signed XZ labels computed from the word, not installed as state data. -/
def jointBits (a b c : Bool) (i : Fin 3) : Bool := if i.val=0 then a else if i.val=1 then b else c

def jointOutputPauli (m : Fin 8) : Pauli (Fin 3) :=
  match m.val with
  | 0 => ⟨0,jointBits false false false,jointBits false false false⟩
  | 1 => ⟨0,jointBits true true true,jointBits false false false⟩
  | 2 => ⟨0,jointBits true true false,jointBits true true false⟩
  | 3 => ⟨0,jointBits false false true,jointBits true true false⟩
  | 4 => ⟨0,jointBits false true false,jointBits true false true⟩
  | 5 => ⟨0,jointBits true false true,jointBits true false true⟩
  | 6 => ⟨2,jointBits true false false,jointBits false true true⟩
  | _ => ⟨2,jointBits false true true,jointBits false true true⟩

def pauliBitsAfter : List (CliffordGate (Fin 3)) → Pauli (Fin 3) → Pauli (Fin 3)
  | [],p => p
  | g::gs,p => pauliBitsAfter gs (g.updateBits p)

theorem pauli_after_bits (w : List (CliffordGate (Fin 3))) (p : Pauli (Fin 3)) :
    pauliAfter w p=pauliBitsAfter w p := by
  induction w generalizing p with
  | nil => rfl
  | cons g gs ih =>
    simp only [pauliAfter,pauliBitsAfter,CliffordGate.updatePauli_eq_updateBits,ih]

theorem joint_signed_transport (m : Fin 8) :
    pauliAfter jointWord (jointInputPauli m)=jointOutputPauli m := by
  rw [pauli_after_bits]
  apply Pauli.ext_labels
  · fin_cases m <;> decide
  · intro i; fin_cases m <;> fin_cases i <;> decide
  · intro i; fin_cases m <;> fin_cases i <;> decide

end SixBirdsBH.Access
