import SixBirdsBH.Evaporation.FiniteBell
import SixBirdsBH.Evaporation.WireCatalog

noncomputable section
open scoped Matrix Kronecker

namespace SixBirdsBH.Evaporation
open SixBirdsQGGR

abbrev ClassicalWires (D F Z : Type*) := D ⊕ (F ⊕ Z)
abbrev QuantumWires (D F Z : Type*) := (D ⊕ D) ⊕ (F ⊕ Z)

def classicalFlags {D F Z : Type*} (d : D → Bool) (f : F → Bool) :
    ClassicalWires D F Z → Bool := Sum.elim d (Sum.elim f (fun _ => false))

def formationFlags {F Z : Type*} (f : F → Bool) : F ⊕ Z → Bool :=
  Sum.elim f (fun _ => false)

variable {D F Z : Type*} [Fintype D] [DecidableEq D]
  [Fintype F] [DecidableEq F] [Fintype Z] [DecidableEq Z]

/-- Actual |d> |f> |0> density. D and F are independent catalog coordinates. -/
def classicalConditioned (d : D → Bool) (f : F → Bool) :
    Density (Basis (ClassicalWires D F Z)) := basisState (flagWord (classicalFlags d f))

theorem classicalConditioned_frame (d : D → Bool) (f : F → Bool) :
    (basisState (zeroWord (ClassicalWires D F Z))).encode
      (flipPauli (classicalFlags d f)).matrix (flipPauli (classicalFlags d f)).isometry =
      classicalConditioned (Z:=Z) d f := flipPauli_prepares_basis _

def quantumBaseline : Density (Basis (QuantumWires D F Z)) :=
  wireTensor (bellWireDensity D) (basisState (zeroWord (F ⊕ Z)))

/-- Actual Bell(D,Ref) tensor |f>_F |0>_Z density. The two copies of D are
distinct sum tags; the second is the inaccessible reference. -/
def quantumConditioned (f : F → Bool) : Density (Basis (QuantumWires D F Z)) :=
  wireTensor (bellWireDensity D) (basisState (flagWord (formationFlags (Z:=Z) f)))

def quantumFormationFrame (f : F → Bool) : Pauli (QuantumWires D F Z) :=
  (identityPauli (D ⊕ D)).join (flipPauli (formationFlags (Z:=Z) f))

theorem quantumConditioned_frame (f : F → Bool) :
    (quantumBaseline (D:=D) (F:=F) (Z:=Z)).encode
        (quantumFormationFrame (D:=D) (Z:=Z) f).matrix
        (quantumFormationFrame (D:=D) (Z:=Z) f).isometry =
      quantumConditioned (D:=D) (Z:=Z) f := wireTensor_basis_frame _ _

/-- The entire initial radiation-at-full-emission versus reference split.
The map constructs the physical carrier, rather than identifying the reference
with a physical diary coordinate. -/
def quantumPhysicalSplit : QuantumWires D F Z ≃ (ClassicalWires D F Z ⊕ D) where
  toFun
    | .inl (.inl d) => .inl (.inl d)
    | .inl (.inr r) => .inr r
    | .inr fz => .inl (.inr fz)
  invFun
    | .inl (.inl d) => .inl (.inl d)
    | .inl (.inr fz) => .inr fz
    | .inr r => .inl (.inr r)
  left_inv w := by rcases w with (d | r) | fz <;> rfl
  right_inv w := by rcases w with (d | fz) | r <;> rfl

variable {R B : Type*} [Fintype R] [DecidableEq R] [Fintype B] [DecidableEq B]

theorem classical_catalog_entropy (d : D → Bool) (f : F → Bool)
    (cut : ClassicalWires D F Z ≃ (R ⊕ B))
    (word : List (CliffordGate (ClassicalWires D F Z))) :
    renyiTwoBits (evolvedAtCut cut word (classicalConditioned d f)).marginalRight =
      renyiTwoBits (evolvedAtCut cut word (basisState (zeroWord (ClassicalWires D F Z)))).marginalRight := by
  rw [← classicalConditioned_frame]
  exact evolvedAtCut_frame_entropy _ _ _ _

theorem quantum_catalog_entropy (f : F → Bool)
    (cut : QuantumWires D F Z ≃ (R ⊕ B))
    (word : List (CliffordGate (QuantumWires D F Z))) :
    renyiTwoBits (evolvedAtCut cut word (quantumConditioned f)).marginalRight =
      renyiTwoBits (evolvedAtCut cut word (quantumBaseline (D:=D) (F:=F) (Z:=Z))).marginalRight := by
  rw [← quantumConditioned_frame]
  exact evolvedAtCut_frame_entropy _ _ _ _

theorem classical_catalog_charpoly (d : D → Bool) (f : F → Bool)
    (cut : ClassicalWires D F Z ≃ (R ⊕ B))
    (word : List (CliffordGate (ClassicalWires D F Z))) :
    (evolvedAtCut cut word (classicalConditioned d f)).marginalRight.matrix.charpoly =
      (evolvedAtCut cut word (basisState (zeroWord (ClassicalWires D F Z)))).marginalRight.matrix.charpoly := by
  rw [← classicalConditioned_frame]
  exact evolvedAtCut_frame_charpoly _ _ _ _

theorem quantum_catalog_charpoly (f : F → Bool)
    (cut : QuantumWires D F Z ≃ (R ⊕ B))
    (word : List (CliffordGate (QuantumWires D F Z))) :
    (evolvedAtCut cut word (quantumConditioned f)).marginalRight.matrix.charpoly =
      (evolvedAtCut cut word (quantumBaseline (D:=D) (F:=F) (Z:=Z))).marginalRight.matrix.charpoly := by
  rw [← quantumConditioned_frame]
  exact evolvedAtCut_frame_charpoly _ _ _ _

end SixBirdsBH.Evaporation
