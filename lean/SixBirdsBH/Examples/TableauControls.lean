import SixBirdsBH.Evaporation.SignedTableau
import SixBirdsBH.Examples.StabilizerControls

noncomputable section
open scoped Matrix

namespace SixBirdsBH.Examples
open SixBirdsQGGR SixBirdsBH.Evaporation

theorem bell_signedTableau_first :
    signedTableau bellWord false = (⟨0,fun _ => true,fun _ => false⟩ : Pauli Bool) := by
  apply Pauli.ext_labels
  · rfl
  · intro w; cases w <;> rfl
  · intro w; cases w <;> rfl

theorem bell_signedTableau_second :
    signedTableau bellWord true = (⟨0,fun _ => false,fun _ => true⟩ : Pauli Bool) := by
  apply Pauli.ext_labels
  · rfl
  · intro w; cases w <;> rfl
  · intro w; cases w <;> rfl

/-- Acting on Z with X must retain the minus sign. -/
theorem x_signedTableau :
    signedTableau [CliffordGate.single .x ()] () =
      (⟨2,fun _ => false,fun _ => true⟩ : Pauli Unit) := by
  apply Pauli.ext_labels
  · rfl
  · intro w; cases w; rfl
  · intro w; cases w; rfl

/-- H then Sdg sends Z to -Y = i^3 XZ in the declared convention. -/
theorem sdg_signedTableau :
    signedTableau [CliffordGate.single .h (),CliffordGate.single .sdg ()] () =
      (⟨3,fun _ => true,fun _ => true⟩ : Pauli Unit) := by
  apply Pauli.ext_labels
  · rfl
  · intro w; cases w; rfl
  · intro w; cases w; rfl

/-- A generator with the right binary row but wrong sign fails full matrix
recognition. This defeats a checker which only validates the entropy rank. -/
theorem wrong_sign_not_recognized :
    cliffordCircuitMatrix [CliffordGate.single .x ()] * (zGenerator ()).matrix *
      (cliffordCircuitMatrix [CliffordGate.single .x ()])ᴴ ≠ (zGenerator ()).matrix := by
  rw [signedTableau_recognized,x_signedTableau]
  intro h
  have hh := congrArg (fun M : CMatrix (Basis Unit) _ =>
    relocate unitBasisEquiv M 0 0) h
  change relocate unitBasisEquiv (⟨2,fun _ => false,fun _ => true⟩ : Pauli Unit).matrix 0 0 =
    relocate unitBasisEquiv (zGenerator ()).matrix 0 0 at hh
  have hz : zGenerator () = (⟨0,fun _ => false,fun _ => true⟩ : Pauli Unit) := by
    apply Pauli.ext_labels
    · rfl
    · intro w; cases w; rfl
    · intro w; cases w; rfl
  rw [hz] at hh
  rw [unitPauli_matrix,unitPauli_matrix] at hh
  norm_num [phase,qubitPauli,xMatrix,zMatrix,Matrix.mul_apply,
    Matrix.one_apply,Fin.sum_univ_succ] at hh

theorem bell_restriction_rank_two :
    Module.finrank (ZMod 2) (circuitRestriction bellCutWord).range = 2 := by
  have h := circuitRestriction_rank_nullity bellCutWord
  rw [bellCut_support_rank_zero] at h
  simpa using h

variable {R B : Type*} [Fintype R] [DecidableEq R] [Fintype B] [DecidableEq B]

theorem empty_restriction_rank :
    Module.finrank (ZMod 2)
      (circuitRestriction ([] : List (CliffordGate (R ⊕ B)))).range = Fintype.card B := by
  have h := circuitRestriction_rank_nullity ([] : List (CliffordGate (R ⊕ B)))
  rw [zeroCut_support_rank,Fintype.card_sum] at h
  omega

/-- Empty radiation and empty complement are included by the general finite
theorems. Neither route assumes a nonempty physical wire type. -/
theorem empty_radiation_entropy (word : List (CliffordGate (Empty ⊕ B))) :
    renyiTwoBits (stabilizerRadiation word) = 0 := by
  rw [stabilizerRadiation_signedTableau_rank,Fintype.card_empty,Nat.zero_sub,Nat.cast_zero]

theorem empty_complement_restriction (word : List (CliffordGate (R ⊕ Empty))) :
    circuitRestriction word = 0 := by
  apply LinearMap.ext
  intro v
  apply Prod.ext <;> funext b <;> exact b.elim

end SixBirdsBH.Examples
