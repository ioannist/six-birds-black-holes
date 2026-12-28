import SixBirdsBH.SoftHair.MemoryCompiled

/-! Public finite memory entry point. Actions are on the H1 catalog with an
explicit fresh traced record. The following loop changes a predictive state
and preserves the complete already-emitted radiation at the same cut. -/
noncomputable section
namespace SixBirdsBH.SoftHair.Memory
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Horizon SixBirdsBH.Architecture
open SixBirdsBH.SoftHair.FunctionChannel SixBirdsBH.SoftHair.FunctionWord
open SixBirdsBH.SoftHair.MemoryCatalog SixBirdsBH.SoftHair.MemoryCompiled

theorem native_loop_asymmetry :
    compiledOpenControl tripletSwapA (catalog unevenSector (1 : Fin 4)) ≠
      catalog unevenSector (1 : Fin 4) ∧
    radiationOfPhysical sectorEmissionOrder (Fintype.card Bool)
      (compiledOpenControl tripletSwapA (catalog unevenSector (1 : Fin 4))) =
    radiationOfPhysical sectorEmissionOrder (Fintype.card Bool)
      (catalog unevenSector (1 : Fin 4)) := by
  constructor
  · rw [compiled_catalog_return unevenSector tripletSwapA triplet_swapA_preserves]
    intro he
    have hh := catalog_injective unevenSector he
    exact (by decide : tripletSwapA (1 : Fin 4) ≠ 1) hh
  · exact compiled_complete_old_radiation _ _

end SixBirdsBH.SoftHair.Memory
