import SixBirdsBH.Certificates.RankInput

namespace SixBirdsBH.Examples
open SixBirdsBH.Certificates SixBirdsBH.Evaporation SixBirdsQGGR

def rawBellRank : RankInput := ⟨[⟨0,0,0⟩,⟨5,0,1⟩],[1,2],1⟩

theorem rawBell_accepted : checkRankInput 1 1 rawBellRank=true := by decide

theorem rawBell_entropy_return : ∃ word,decodeWord 1 1 rawBellRank.gates=some word ∧
    renyiTwoBits (stabilizerRadiation word)=1 := by
  simpa [rawBellRank] using checkRankInput_sound 1 1 rawBellRank rawBell_accepted

theorem rawProduct_accepted : checkRankInput 1 1 ⟨[],[0,2],0⟩=true := by decide

theorem raw_unknown_gate_rejected : checkRankInput 1 1 ⟨[⟨6,0,0⟩],[0,2],0⟩=false := by decide

theorem raw_outside_wire_rejected : checkRankInput 1 1 ⟨[⟨0,2,0⟩],[0,2],0⟩=false := by decide

theorem raw_self_cx_rejected : checkRankInput 1 1 ⟨[⟨5,0,0⟩],[0,2],0⟩=false := by decide

theorem raw_unused_field_rejected : checkRankInput 1 1 ⟨[⟨0,0,1⟩],[0,2],0⟩=false := by decide

theorem raw_wrong_row_count_rejected : checkRankInput 1 1 ⟨[],[0],0⟩=false := by decide

theorem raw_source_word_mutation_rejected : checkRankInput 1 1 ⟨[],[1,2],1⟩=false := by decide

theorem raw_wrong_row_rejected :
    checkRankInput 1 1 {rawBellRank with rows := [0,2],claimed := 0}=false := by decide

theorem raw_high_bit_rejected : checkRankInput 1 1 {rawBellRank with rows := [17,2]}=false := by decide

theorem raw_wrong_claim_rejected : checkRankInput 1 1 {rawBellRank with claimed := 0}=false := by decide

theorem raw_zero_registers_accepted : checkRankInput 0 0 ⟨[],[],0⟩=true := by decide

end SixBirdsBH.Examples
