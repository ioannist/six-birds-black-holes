import SixBirdsBH.Evaporation.StabilizerReturn
import SixBirdsBH.Examples.CompilerControls

noncomputable section
open scoped BigOperators Matrix Kronecker

namespace SixBirdsBH.Examples
open SixBirdsQGGR SixBirdsBH.Evaporation

def boolSumUnit : Bool ≃ (Unit ⊕ Unit) where
  toFun b := if b then .inr () else .inl ()
  invFun := Sum.elim (fun _ => false) (fun _ => true)
  left_inv b := by cases b <;> rfl
  right_inv p := by rcases p with u | u <;> cases u <;> rfl

def bellCutWord : List (CliffordGate (Unit ⊕ Unit)) :=
  bellWord.map (CliffordGate.map boolSumUnit.toEmbedding)

theorem bellCut_full_density :
    (((circuitZeroDensity bellCutWord).reindex (sumBasisEquiv Unit Unit)).reindex
      (Equiv.prodCongr unitBasisEquiv unitBasisEquiv)) = bellCircuitDensity := by
  rw [bellCutWord,circuitZeroDensity_map,density_reindex_trans,density_reindex_trans]
  have he : (wireBasisEquiv boolSumUnit).trans ((sumBasisEquiv Unit Unit).trans
      (Equiv.prodCongr unitBasisEquiv unitBasisEquiv)) = twoBasisEquiv := by
    apply Equiv.ext
    intro a
    rfl
  rw [he]
  unfold circuitZeroDensity
  rw [density_reindex_encode,basisState_reindex]
  rfl

theorem bellCut_entropy_one : renyiTwoBits (stabilizerRadiation bellCutWord) = 1 := by
  have he := density_marginal_reindex_prod
    ((circuitZeroDensity bellCutWord).reindex (sumBasisEquiv Unit Unit)) unitBasisEquiv unitBasisEquiv
  rw [bellCut_full_density] at he
  have hs := renyiTwoBits_reindex (stabilizerRadiation bellCutWord) unitBasisEquiv
  unfold stabilizerRadiation at hs
  rw [← he,bellCircuit_entropy_one] at hs
  exact hs.symm

theorem bellCut_support_rank_zero : Module.finrank (ZMod 2) (coefficientSupport bellCutWord) = 0 := by
  have h := stabilizerRadiation_entropy_rank bellCutWord
  rw [bellCut_entropy_one,Fintype.card_unique,Nat.cast_one] at h
  exact_mod_cast (show (Module.finrank (ZMod 2) (coefficientSupport bellCutWord) : ℝ) = 0 by linarith)

theorem bellCut_supported_card_one : (supportedZ bellCutWord).card = 1 := by
  rw [supportedZ_card_pow,bellCut_support_rank_zero,pow_zero]

theorem bellCut_purity_half : purity (stabilizerRadiation bellCutWord) = 1/2 := by
  rw [stabilizerRadiation_purity,bellCut_supported_card_one]
  norm_num [Basis,Qubit]

variable {R B : Type*} [Fintype R] [DecidableEq R] [Fintype B] [DecidableEq B]

theorem zeroCut_entropy : renyiTwoBits (stabilizerRadiation ([] : List (CliffordGate (R ⊕ B)))) = 0 := by
  unfold stabilizerRadiation circuitZeroDensity
  simp only [cliffordCircuitMatrix]
  rw [density_encode_identity,basisState_reindex]
  change renyiTwoBits (basisState (zeroWord R,zeroWord B)).marginalRight = 0
  rw [← basisState_tensor,density_tensor_marginal]
  exact (basisState_hasPureKet _).entropy_zero

theorem zeroCut_support_rank :
    Module.finrank (ZMod 2) (coefficientSupport ([] : List (CliffordGate (R ⊕ B)))) = Fintype.card R := by
  have h := stabilizerRadiation_entropy_rank ([] : List (CliffordGate (R ⊕ B)))
  rw [zeroCut_entropy] at h
  exact_mod_cast (show
    (Module.finrank (ZMod 2) (coefficientSupport ([] : List (CliffordGate (R ⊕ B)))) : ℝ) =
      Fintype.card R by linarith)

/-- Discarding the sign of a stabilizer changes the actual normalized state,
even though the full-state entropy stays zero. -/
theorem signed_projector_control :
    (basisState (0 : Qubit)).matrix = (1/2 : ℂ) • (1+zMatrix) ∧
    (basisState (1 : Qubit)).matrix = (1/2 : ℂ) • (1-zMatrix) ∧
    basisState (0 : Qubit) ≠ basisState (1 : Qubit) ∧
    renyiTwoBits (basisState (0 : Qubit)) = 0 ∧ renyiTwoBits (basisState (1 : Qubit)) = 0 := by
  refine ⟨?_,?_,?_,(basisState_hasPureKet _).entropy_zero,(basisState_hasPureKet _).entropy_zero⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [basisState,Density.pure,Matrix.vecMulVec,zMatrix,Matrix.one_apply]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [basisState,Density.pure,Matrix.vecMulVec,zMatrix,Matrix.one_apply]
  · intro h
    have he := congrArg (fun ρ : Density Qubit => ρ.matrix 0 0) h
    norm_num [basisState,Density.pure,Matrix.vecMulVec] at he

end SixBirdsBH.Examples
