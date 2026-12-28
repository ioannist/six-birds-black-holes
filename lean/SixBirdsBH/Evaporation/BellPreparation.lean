import SixBirdsBH.Evaporation.WordPreparation
import SixBirdsBH.Evaporation.BellFactorization
import SixBirdsBH.Examples.StabilizerControls

noncomputable section
open scoped Matrix Kronecker

namespace SixBirdsBH.Evaporation
open SixBirdsQGGR

theorem bellCircuitDensity_eq_bell : SixBirdsBH.Examples.bellCircuitDensity=bellDensity Qubit := by
  apply density_ext
  ext a b
  change ((basisState (0,0)).encode _ _).matrix a b=(bellDensity Qubit).matrix a b
  rw [SixBirdsBH.Examples.basis_encoded_matrix,
    SixBirdsBH.Examples.bellCircuit_zero_column,SixBirdsBH.Examples.bellCircuit_zero_column,
    bellDensity_matrix]
  have hr : hadamardCoefficient*star hadamardCoefficient=(1/2 : ℂ) := by
    simpa only [mul_comm] using hadamardCoefficient_norm
  by_cases ha : a.1=a.2 <;> by_cases hb : b.1=b.2 <;> simp [ha,hb,hr,Qubit]
  change hadamardCoefficient*star hadamardCoefficient=(2 : ℂ)⁻¹
  simpa only [one_div] using hr

theorem unit_bell_prepared : HasCliffordPreparation (bellWireDensity Unit) := by
  refine ⟨SixBirdsBH.Examples.bellCutWord,?_⟩
  apply density_reindex_injective (sumBasisEquiv Unit Unit)
  apply density_reindex_injective (Equiv.prodCongr unitBasisEquiv unitBasisEquiv)
  rw [SixBirdsBH.Examples.bellCut_full_density,bellCircuitDensity_eq_bell]
  unfold bellWireDensity
  rw [density_reindex_trans]
  change bellDensity Qubit=(bellDensity (Basis Unit)).reindex (Equiv.prodCongr unitBasisEquiv unitBasisEquiv)
  exact (bellDensity_reindex unitBasisEquiv).symm

/-- Construct a finite H/CX Bell preparation for every named diary register.
Finite induction tensors the actual one-pair word, retaining both sum tags.
The conclusion is equality of the full original Bell density. -/
theorem bell_hasCliffordPreparation (W : Type*) [Fintype W] [DecidableEq W] :
    HasCliffordPreparation (bellWireDensity W) := by
  classical
  let P := fun A : Type _ => ∀ [Fintype A] [DecidableEq A],
    HasCliffordPreparation (bellWireDensity A)
  have hP : P W := by
    apply Finite.induction_empty_option (P:=P)
    · intro A B e hA _ _
      letI : Fintype A := Fintype.ofEquiv B e.symm
      have h := (hA).relabel (Equiv.sumCongr e e)
      rwa [bellWire_relabel] at h
    · intro _ _
      rw [bellWire_empty]
      exact HasCliffordPreparation.zero
    · intro A _ hA _ _
      have h := (unit_bell_prepared.tensor hA).relabel (bellPairRegroup Unit A).symm
      rw [← bellWire_sum] at h
      change HasCliffordPreparation (((bellWireDensity (Unit ⊕ A)).reindex
        (wireBasisEquiv (bellPairRegroup Unit A))).reindex
          (wireBasisEquiv (bellPairRegroup Unit A)).symm) at h
      rw [density_reindex_symm] at h
      have he := h.relabel (Equiv.sumCongr (optionSplit A) (optionSplit A))
      rwa [bellWire_relabel] at he
  exact hP

def bellPreparationWord (W : Type*) [Fintype W] [DecidableEq W] : List (CliffordGate (W ⊕ W)) :=
  Classical.choose (bell_hasCliffordPreparation W)

theorem bellPreparationWord_density (W : Type*) [Fintype W] [DecidableEq W] :
    circuitZeroDensity (bellPreparationWord W)=bellWireDensity W :=
  Classical.choose_spec (bell_hasCliffordPreparation W)

end SixBirdsBH.Evaporation
