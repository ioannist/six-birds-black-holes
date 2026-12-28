import SixBirdsBH.Evaporation.ClassicalFormation

noncomputable section
open scoped Matrix Kronecker

namespace SixBirdsBH.Examples
open SixBirdsQGGR SixBirdsBH.Evaporation

private abbrev TwoPhysical := Basis (ClassicalWires Unit Unit (Fin 0))
private abbrev OnePhysical := Basis (ClassicalWires (Fin 0) (Fin 0) Unit)
private def twoPhysicalIdentity : CMatrix TwoPhysical TwoPhysical := 1
private theorem twoPhysicalIdentity_isEncoding : IsEncoding twoPhysicalIdentity := by
  simp [twoPhysicalIdentity, IsEncoding]
private def onePhysicalIdentity : CMatrix OnePhysical OnePhysical := 1
private theorem onePhysicalIdentity_isEncoding : IsEncoding onePhysicalIdentity := by
  simp [onePhysicalIdentity, IsEncoding]

/-- Actual two-physical-qubit quantum diary: conditioning formation gives one
bit, while the returned complete formation mixture gives two bits. -/
theorem quantum_formation_one_vs_two :
    renyiTwoBits
      ((interiorEvolution ((quantumConditioned (D:=Unit) (F:=Unit) (Z:=Fin 0)
        (fun _ => false)).reindex quantumPhysicalReferenceEquiv)
          twoPhysicalIdentity twoPhysicalIdentity_isEncoding).reindex (Equiv.prodComm _ _)).marginalRight = 1 ∧
    renyiTwoBits
      (((((quantumFormationAverage (D:=Unit) (F:=Unit) (Z:=Fin 0)).reindex
        quantumPhysicalReferenceEquiv).reindex (Equiv.prodComm _ _)).marginalRight).encode
          twoPhysicalIdentity twoPhysicalIdentity_isEncoding) = 2 := by
  constructor
  · simpa only [Fintype.card_unique, Nat.cast_one] using quantumConditioned_full_physical_entropy (D:=Unit) (F:=Unit) (Z:=Fin 0)
      (fun _ => false) twoPhysicalIdentity twoPhysicalIdentity_isEncoding
  · simpa only [Fintype.card_unique, Nat.cast_one, one_add_one_eq_two] using quantumFormationAverage_full_physical_entropy (D:=Unit) (F:=Unit) (Z:=Fin 0)
      twoPhysicalIdentity twoPhysicalIdentity_isEncoding

/-- A nonzero classical diary is fixed across the formation mixture. -/
theorem classical_formation_zero_vs_one :
    renyiTwoBits ((classicalConditioned (D:=Unit) (F:=Unit) (Z:=Fin 0)
      (fun _ => true) (fun _ => false)).encode twoPhysicalIdentity twoPhysicalIdentity_isEncoding) = 0 ∧
    renyiTwoBits ((classicalFormationAverage (F:=Unit) (Z:=Fin 0)
      (fun _ : Unit => true)).encode twoPhysicalIdentity twoPhysicalIdentity_isEncoding) = 1 := by
  constructor
  · exact classical_full_entropy_zero _ _ twoPhysicalIdentity twoPhysicalIdentity_isEncoding
  · simpa only [Fintype.card_unique, Nat.cast_one] using classicalFormationAverage_full_emission_entropy (F:=Unit) (Z:=Fin 0)
      (fun _ : Unit => true) twoPhysicalIdentity twoPhysicalIdentity_isEncoding

/-- m=k=0 still has one physical spectator qubit; the theorem is not restricted
to an empty physical carrier and no division by zero is used. -/
theorem no_diary_or_formation_terminal_zero :
    renyiTwoBits
      (((((quantumFormationAverage (D:=Fin 0) (F:=Fin 0) (Z:=Unit)).reindex
        quantumPhysicalReferenceEquiv).reindex (Equiv.prodComm _ _)).marginalRight).encode
          onePhysicalIdentity onePhysicalIdentity_isEncoding) = 0 := by
  simpa only [Fintype.card_fin, Nat.cast_zero, add_zero] using quantumFormationAverage_full_physical_entropy (D:=Fin 0) (F:=Fin 0) (Z:=Unit)
    onePhysicalIdentity onePhysicalIdentity_isEncoding

end SixBirdsBH.Examples
