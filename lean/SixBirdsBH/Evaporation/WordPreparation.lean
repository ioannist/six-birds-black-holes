import SixBirdsBH.Evaporation.StabilizerReturn
import SixBirdsBH.Evaporation.ClassicalFormation
import SixBirdsBH.Examples.CliffordRecognition
import Mathlib.Data.Fintype.Option

noncomputable section
open scoped BigOperators Matrix Kronecker

namespace SixBirdsBH.Evaporation
open SixBirdsQGGR

variable {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]

/-- A source has an actual finite typed Clifford preparation from zero.
The witness is a gate word with full density equality, not a rank premise. -/
def HasCliffordPreparation (ρ : Density (Basis W)) : Prop :=
  ∃ word : List (CliffordGate W),circuitZeroDensity word=ρ

theorem HasCliffordPreparation.zero :
    HasCliffordPreparation (basisState (zeroWord W)) := by
  refine ⟨[],?_⟩
  unfold circuitZeroDensity
  exact density_encode_identity _ _

theorem HasCliffordPreparation.relabel {ρ : Density (Basis W)}
    (h : HasCliffordPreparation ρ) (e : W ≃ V) :
    HasCliffordPreparation (ρ.reindex (wireBasisEquiv e)) := by
  obtain ⟨word,rfl⟩ := h
  exact ⟨word.map (CliffordGate.map e.toEmbedding),circuitZeroDensity_map e word⟩

theorem wireTensor_basis (a : Basis W) (b : Basis V) :
    wireTensor (basisState a) (basisState b) = basisState (Sum.elim a b) := by
  rw [wireTensor,basisState_tensor,basisState_reindex]
  rfl

theorem circuitZeroDensity_tensor (first : List (CliffordGate W)) (second : List (CliffordGate V)) :
    circuitZeroDensity ((first.map (CliffordGate.map (Function.Embedding.inl : W ↪ W ⊕ V))) ++
      (second.map (CliffordGate.map (Function.Embedding.inr : V ↪ W ⊕ V)))) =
      wireTensor (circuitZeroDensity first) (circuitZeroDensity second) := by
  have hm : cliffordCircuitMatrix ((first.map (CliffordGate.map (Function.Embedding.inl : W ↪ W ⊕ V))) ++
      (second.map (CliffordGate.map (Function.Embedding.inr : V ↪ W ⊕ V)))) =
      tensorOnSum (cliffordCircuitMatrix first) (cliffordCircuitMatrix second) := by
    rw [cliffordCircuit_append,cliffordWord_map_inr,cliffordWord_map_inl,← tensorOnSum_mul]
    simp
  apply density_reindex_injective (sumBasisEquiv W V)
  unfold wireTensor
  rw [density_reindex_trans]
  simp only [Equiv.symm_trans_self]
  unfold circuitZeroDensity
  rw [density_reindex_encode,basisState_reindex]
  apply density_ext
  change relocate (sumBasisEquiv W V) (cliffordCircuitMatrix _) *
      (basisState (zeroWord W,zeroWord V)).matrix *
      (relocate (sumBasisEquiv W V) (cliffordCircuitMatrix _))ᴴ = _
  rw [hm]
  simp only [tensorOnSum,relocate_inverse]
  rw [← basisState_tensor]
  change (_ ⊗ₖ _) * (_ ⊗ₖ _) * (_ ⊗ₖ _)ᴴ = _
  rw [Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul]
  rfl

theorem HasCliffordPreparation.tensor {ρ : Density (Basis W)} {σ : Density (Basis V)}
    (hρ : HasCliffordPreparation ρ) (hσ : HasCliffordPreparation σ) :
    HasCliffordPreparation (wireTensor ρ σ) := by
  obtain ⟨first,rfl⟩ := hρ
  obtain ⟨second,rfl⟩ := hσ
  exact ⟨_,circuitZeroDensity_tensor first second⟩

theorem HasCliffordPreparation.evolve {ρ : Density (Basis W)}
    (hρ : HasCliffordPreparation ρ) (word : List (CliffordGate W)) :
    HasCliffordPreparation (ρ.encode (cliffordCircuitMatrix word) (cliffordCircuit_isClifford word).1) := by
  obtain ⟨prep,rfl⟩ := hρ
  refine ⟨prep++word,?_⟩
  unfold circuitZeroDensity
  apply density_ext
  simp only [Density.encode,cliffordCircuit_append,Matrix.conjTranspose_mul,Matrix.mul_assoc]

theorem unit_basis_prepared (a : Qubit) :
    HasCliffordPreparation (basisState (fun _ : Unit => a)) := by
  fin_cases a
  · exact HasCliffordPreparation.zero
  · refine ⟨[.single .x ()],?_⟩
    apply density_reindex_injective unitBasisEquiv
    unfold circuitZeroDensity
    rw [density_reindex_encode,basisState_reindex,basisState_reindex]
    have hm : relocate unitBasisEquiv (cliffordCircuitMatrix [CliffordGate.single .x ()])=xMatrix := by
      ext i j
      have he : (fun _ : {w : Unit // w ≠ ()} => i)=(fun _ => j) := by
        funext w
        exact (w.property (Subsingleton.elim _ _)).elim
      simp [cliffordCircuitMatrix,relocate,unitBasisEquiv,singleGate_matrix_apply,SingleClifford.matrix,he]
    apply density_ext
    rw [show ((basisState _).encode _ _).matrix =
      _ * (basisState _).matrix * (relocate unitBasisEquiv (cliffordCircuitMatrix [CliffordGate.single .x ()]))ᴴ from rfl,hm]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Density.encode,basisState,Density.pure,Matrix.vecMulVec,xMatrix,
        Matrix.mul_apply,Matrix.conjTranspose_apply,Fin.sum_univ_succ,unitBasisEquiv,zeroWord,
        Matrix.vecHead,Matrix.vecTail]

def optionSplit (A : Type*) : (Unit ⊕ A) ≃ Option A where
  toFun := Sum.elim (fun _ => none) some
  invFun w := Option.elim w (Sum.inl ()) Sum.inr
  left_inv w := by rcases w with u | a; cases u; rfl; rfl
  right_inv w := by cases w <;> rfl

/-- Every actual computational basis density has a constructed X-word
preparation. Finite induction supplies the word; no basis-preparation field
is assumed. Empty named registers are included. -/
theorem basis_hasCliffordPreparation (b : Basis W) : HasCliffordPreparation (basisState b) := by
  classical
  let P := fun A : Type _ => ∀ [Fintype A] [DecidableEq A],
    ∀ b : Basis A,HasCliffordPreparation (basisState b)
  have hP : P W := by
    apply Finite.induction_empty_option (P:=P)
    · intro A B e hA _ _ b
      letI : Fintype A := Fintype.ofEquiv B e.symm
      have h := (hA (b ∘ e)).relabel e
      rw [basisState_reindex] at h
      have hb : wireBasisEquiv e (b ∘ e)=b := by funext i; simp [wireBasisEquiv]
      rwa [hb] at h
    · intro _ _ b
      have hb : b=zeroWord PEmpty := Subsingleton.elim _ _
      rw [hb]
      exact HasCliffordPreparation.zero
    · intro A _ hA _ _ b
      have h := ((unit_basis_prepared (b none)).tensor (hA (fun a => b (some a)))).relabel (optionSplit A)
      rw [wireTensor_basis,basisState_reindex] at h
      have hb : wireBasisEquiv (optionSplit A) (Sum.elim (fun _ => b none) (fun a => b (some a)))=b := by
        funext w
        cases w <;> rfl
      rwa [hb] at h
  exact hP b

end SixBirdsBH.Evaporation
