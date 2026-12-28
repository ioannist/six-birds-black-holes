import SixBirdsBH.Access.MatchedBell

noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder
namespace SixBirdsBH.Access
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Decoding SixBirdsBH.Instruments
variable {A : Type*} [Fintype A] [DecidableEq A]

def liftedEarlyTarget (U : CMatrix Qubit Qubit) (hU : IsEncoding U) := referencePOVM (R:=A) (earlyTarget U hU)
def liftedOutgoingRecord := referencePOVM (R:=A) outgoingRecord

theorem lifted_early_projective (U : CMatrix Qubit Qubit) (hU : IsEncoding U) (t : Qubit) :
    (liftedEarlyTarget (A:=A) U hU).effect t*(liftedEarlyTarget U hU).effect t=(liftedEarlyTarget U hU).effect t :=
  reference_povm_projective _ (early_target_projective U hU) t

theorem lifted_outgoing_projective (z : Qubit) :
    (liftedOutgoingRecord (A:=A)).effect z*liftedOutgoingRecord.effect z=liftedOutgoingRecord.effect z :=
  reference_povm_projective _ outgoing_record_projective z

theorem lifted_early_outgoing_commute (U : CMatrix Qubit Qubit) (hU : IsEncoding U) (t z : Qubit) :
    Commute ((liftedEarlyTarget (A:=A) U hU).effect t) (liftedOutgoingRecord.effect z) := by
  change ((1 : CMatrix A A) ⊗ₖ (earlyTarget U hU).effect t)*(1 ⊗ₖ outgoingRecord.effect z)=
    ((1 : CMatrix A A) ⊗ₖ outgoingRecord.effect z)*(1 ⊗ₖ (earlyTarget U hU).effect t)
  rw [← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,(early_outgoing_commute U hU t z).eq]

/-- Matched Bell correlation is derived on the full complement-retaining
source, rather than assumed as a target factorization. -/
theorem lifted_bell_joint_probability (σ : Density A) (U : CMatrix Qubit Qubit)
    (hU : IsEncoding U) (t z : Qubit) :
    ((luders (liftedEarlyTarget U hU) (lifted_early_projective U hU)).comp
      (luders liftedOutgoingRecord lifted_outgoing_projective)).probability (t,z) (matchedBellSource σ U hU)=
      if t=z then 1/2 else 0 := by
  have hp := encoded_bell_joint_probability U hU t z
  unfold Instrument.probability at hp ⊢
  simp only [Instrument.comp_branch,luders_branch] at hp ⊢
  change (Matrix.trace (((1 : CMatrix A A) ⊗ₖ outgoingRecord.effect z)*
    (((1 : CMatrix A A) ⊗ₖ (earlyTarget U hU).effect t)*(σ.matrix ⊗ₖ (encodedBell U hU).matrix)*
      ((1 : CMatrix A A) ⊗ₖ (earlyTarget U hU).effect t))*
        ((1 : CMatrix A A) ⊗ₖ outgoingRecord.effect z))).re=_
  simp only [← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one,Matrix.trace_kronecker,
    σ.trace_one,one_mul]
  exact hp

variable {O Ψ K : Type*} [Fintype O] [DecidableEq O] [Fintype Ψ] [DecidableEq Ψ] [Fintype K]

def bellShortcutHistory (U : CMatrix Qubit Qubit) (hU : IsEncoding U)
    (N : Instrument (A × (Qubit × Qubit)) O Ψ K) :=
  ((luders (liftedEarlyTarget U hU) (lifted_early_projective U hU)).comp
    (luders liftedOutgoingRecord lifted_outgoing_projective)).comp N

theorem bell_shortcut_forget_target (σ : Density A) (U : CMatrix Qubit Qubit) (hU : IsEncoding U)
    (N : Instrument (A × (Qubit × Qubit)) O Ψ K) :
    ((bellShortcutHistory U hU N).outcomeLaw (matchedBellSource σ U hU)).push (fun h => (h.1.2,h.2))=
      ((luders liftedOutgoingRecord lifted_outgoing_projective).comp N).outcomeLaw (matchedBellSource σ U hU) := by
  apply matched_history_forget_target
  · exact lifted_early_outgoing_commute U hU
  · intro t z he
    rw [lifted_bell_joint_probability,if_neg he]

theorem bell_shortcut_factor (σ : Density A) (U : CMatrix Qubit Qubit) (hU : IsEncoding U)
    (N : Instrument (A × (Qubit × Qubit)) O Ψ K) (h : (Qubit × Qubit) × Ψ)
    (hh : 0<(bellShortcutHistory U hU N).probability h (matchedBellSource σ U hU)) : h.1.1=h.1.2 := by
  apply matched_history_factor _ _ _ _ (lifted_early_outgoing_commute U hU) _ _ N h hh
  intro t z he
  rw [lifted_bell_joint_probability,if_neg he]

end SixBirdsBH.Access
