import SixBirdsBH.Evaporation.StateTransport

noncomputable section
open scoped Matrix Kronecker

namespace SixBirdsBH.Evaporation
open SixBirdsQGGR
variable {W R B : Type*} [Fintype W] [DecidableEq W]
  [Fintype R] [DecidableEq R] [Fintype B] [DecidableEq B]

def cutBasisEquiv (cut : W ≃ (R ⊕ B)) : Basis W ≃ JointBasis R B :=
  (wireBasisEquiv cut).trans (sumBasisEquiv R B)

theorem relocate_trans {I J K : Type*} (e : I ≃ J) (f : J ≃ K) (M : CMatrix I I) :
    relocate f (relocate e M) = relocate (e.trans f) M := rfl

def Pauli.atCut (cut : W ≃ (R ⊕ B)) (p : Pauli W) : CutPauli R B :=
  ⟨(p.relabel cut).leftPart,(p.relabel cut).rightPart⟩

theorem Pauli.atCut_matrix (cut : W ≃ (R ⊕ B)) (p : Pauli W) :
    (p.atCut cut).matrix = relocate (cutBasisEquiv cut) p.matrix := by
  unfold cutBasisEquiv
  rw [← relocate_trans]
  change _ = relocate (sumBasisEquiv R B) (relocate (wireBasisEquiv cut) p.matrix)
  rw [← Pauli.relabel_matrix, Pauli.split_matrix]
  rfl

theorem cliffordCutMatrix_relocate (cut : W ≃ (R ⊕ B)) (word : List (CliffordGate W)) :
    cliffordCutMatrix cut word = relocate (cutBasisEquiv cut) (cliffordCircuitMatrix word) := rfl

/-- Direct evolution of the supplied full density, followed by the actual
cut coordinate map. The input is not defined through a desired entropy. -/
def evolvedAtCut (cut : W ≃ (R ⊕ B)) (word : List (CliffordGate W))
    (ρ : Density (Basis W)) : Density (JointBasis R B) :=
  (ρ.encode (cliffordCircuitMatrix word) (cliffordCircuit_isClifford word).1).reindex
    (cutBasisEquiv cut)

theorem evolvedAtCut_frame (cut : W ≃ (R ⊕ B)) (word : List (CliffordGate W))
    (ρ : Density (Basis W)) (p : Pauli W) :
    evolvedAtCut cut word (ρ.encode p.matrix p.isometry) =
      evolvedCatalog (ρ.reindex (cutBasisEquiv cut)) (cliffordCutMatrix cut word)
        (cliffordCut_isClifford cut word).1 (p.atCut cut) := by
  unfold evolvedAtCut
  rw [density_reindex_encode, density_reindex_encode]
  apply density_ext
  simp only [Density.encode, evolvedCatalog, ← Pauli.atCut_matrix,
    ← cliffordCutMatrix_relocate]

theorem evolvedAtCut_frame_entropy (cut : W ≃ (R ⊕ B)) (word : List (CliffordGate W))
    (ρ : Density (Basis W)) (p : Pauli W) :
    renyiTwoBits (evolvedAtCut cut word (ρ.encode p.matrix p.isometry)).marginalRight =
      renyiTwoBits (evolvedAtCut cut word ρ).marginalRight := by
  rw [evolvedAtCut_frame, pauli_catalog_renyiTwoBits _ _ (cliffordCut_isClifford cut word)]
  unfold evolvedAtCut
  rw [density_reindex_encode]
  rfl

theorem evolvedAtCut_frame_charpoly (cut : W ≃ (R ⊕ B)) (word : List (CliffordGate W))
    (ρ : Density (Basis W)) (p : Pauli W) :
    (evolvedAtCut cut word (ρ.encode p.matrix p.isometry)).marginalRight.matrix.charpoly =
      (evolvedAtCut cut word ρ).marginalRight.matrix.charpoly := by
  rw [evolvedAtCut_frame, pauli_catalog_charpoly _ _ (cliffordCut_isClifford cut word)]
  unfold evolvedAtCut
  rw [density_reindex_encode]
  rfl

end SixBirdsBH.Evaporation
