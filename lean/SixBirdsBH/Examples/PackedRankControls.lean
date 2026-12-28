import SixBirdsBH.Certificates.CutRank

namespace SixBirdsBH.Examples
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Certificates

def packedBellWord : List (CliffordGate (Fin 1 ⊕ Fin 1)) :=
  [.single .h (.inl 0),.cx (.inl 0) (.inr 0) (by decide)]

def packedSlots : List (Fin 1 ⊕ Fin 1) := [.inl 0,.inr 0]

def packedBellRows : (Fin 1 ⊕ Fin 1) → ℕ := Sum.elim (fun _ => 1) (fun _ => 2)

theorem packedBell_accepted : checkCutRank packedBellWord packedSlots packedBellRows 1=true := by
  decide

theorem packedBell_actual_entropy : renyiTwoBits (stabilizerRadiation packedBellWord)=1 := by
  simpa using checkCutRank_sound _ _ _ _ packedBell_accepted

theorem packedProduct_accepted :
    checkCutRank [] packedSlots (Sum.elim (fun _ => 0) (fun _ => 2)) 0=true := by decide

theorem packed_wrong_source_row_rejected :
    checkCutRank packedBellWord packedSlots (Sum.elim (fun _ => 0) (fun _ => 2)) 0=false := by decide

theorem packed_wrong_scalar_rejected : checkCutRank packedBellWord packedSlots packedBellRows 0=false := by
  decide

/-- Low decoded bits are correct, but undeclared high bits are rejected. -/
theorem packed_high_bit_rejected :
    checkCutRank packedBellWord packedSlots (Sum.elim (fun _ => 17) (fun _ => 2)) 1=false := by decide

theorem packed_duplicate_slots_rejected :
    checkCutRank packedBellWord [.inl 0,.inl 0] packedBellRows 1=false := by decide

theorem packed_dependent_rows : packedRank 4 [1,3,2,0,3]=2 := by decide

theorem packed_zero_width : packedRank 0 []=0 ∧ packedRank 0 [0,0]=0 := by decide

theorem packed_empty_complement_accepted :
    checkCutRank ([] : List (CliffordGate (Fin 1 ⊕ Fin 0))) [.inl 0] (fun _ => 0) 0=true := by decide

theorem packed_empty_radiation_accepted :
    checkCutRank ([] : List (CliffordGate (Fin 0 ⊕ Fin 1))) [.inr 0] (fun _ => 2) 0=true := by decide

theorem packed_no_wires_accepted :
    checkCutRank ([] : List (CliffordGate (Fin 0 ⊕ Fin 0))) [] (fun _ => 0) 0=true := by decide

end SixBirdsBH.Examples
