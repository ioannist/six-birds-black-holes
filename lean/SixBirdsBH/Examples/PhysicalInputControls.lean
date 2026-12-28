import SixBirdsBH.Certificates.PhysicalMask

namespace SixBirdsBH.Examples
open SixBirdsBH.Certificates

/-- The original physical encoding has Z bits shifted by n, not complement size. -/
def physicalBell : PhysicalRankInput := ⟨[⟨0,0,0⟩,⟨5,0,1⟩],1,[2,8],1⟩

theorem physicalBell_accepted : checkPhysicalInput 2 physicalBell=true := by decide

/-- Non-prefix radiation {wire 1} retains the physical bit order. -/
theorem physicalBell_reverse_cut :
    checkPhysicalInput 2 {physicalBell with radiationMask := 2,rows := [1,4]}=true := by decide

theorem physical_compact_rows_rejected :
    checkPhysicalInput 2 {physicalBell with rows := [1,2]}=false := by decide

theorem physical_missing_environment_rejected : checkPhysicalInput 1 physicalBell=false := by decide

theorem physical_mask_outside_rejected :
    checkPhysicalInput 2 {physicalBell with radiationMask := 5}=false := by decide

theorem physical_extra_rows_rejected :
    checkPhysicalInput 2 {physicalBell with rows := [2,8,0]}=false := by decide

theorem physical_zero_wires : checkPhysicalInput 0 ⟨[],0,[],0⟩=true := by decide

end SixBirdsBH.Examples
