import SixBirdsBH.Decoding.RuntimeRecord.Return
import SixBirdsBH.Recovery.CoherentFullAccess

/-! Thin returns for the actual original N5 formation purifier.  The physical
schedule is arbitrary and both external tags remain untouched.  No decoder
output, I/2 marginal, or literal payload equality is assumed. -/
noncomputable section
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Certificates.NativeField.SourceOutput
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
open SixBirdsBH.Evaporation.GeometricFrontier
open SixBirdsBH.Decoding.LiteralNative
open SixBirdsBH.Decoding.RuntimeRecord

/-- The actual CF source has a maximally mixed E_F marginal after every
legal physical prefix, for either diary label.  This is the density used by
the existing actual classical prefix and full-Z record return theorems. -/
theorem original_classical_EF_maximallyMixed
    (S : LegalSchedule originalOrder5) (c : EvaporationClock 5)
    (diary : OriginalD5 → Bool) :
    originalClassicalEF S c diary = maximallyMixed (Basis OriginalF5) := by
  classical
  apply density_ext
  ext e f
  have h := congrArg
    (fun σ : Density (Basis OriginalD5 × Basis OriginalF5) =>
      σ.matrix (flagWord diary, e) (flagWord diary, f))
    (coherent_reference_environment_preserved S c.val)
  rw [← maximallyMixed_tensor] at h
  change
    (∑ p : Basis OriginalP5,
      (S.state (coherentInitial (D := OriginalD5) (F := OriginalF5)
        (Z := OriginalZ5)) c.val).matrix
        (p, Sum.elim (flagWord diary) e) (p, Sum.elim (flagWord diary) f)) =
      (maximallyMixed (Basis OriginalD5)).matrix (flagWord diary) (flagWord diary) *
        (maximallyMixed (Basis OriginalF5)).matrix e f at h
  simp_rw [coherent_state_diary_diagonal] at h
  rw [← Finset.mul_sum] at h
  have hdiag :
      (maximallyMixed (Basis OriginalD5)).matrix (flagWord diary) (flagWord diary) =
        (Fintype.card (Basis OriginalD5) : ℂ)⁻¹ := by
    simp [maximallyMixed, Matrix.diagonal_apply]
  rw [hdiag] at h
  have hdim : (Fintype.card (Basis OriginalD5) : ℂ)⁻¹ ≠ 0 :=
    inv_ne_zero (by exact_mod_cast Fintype.card_ne_zero)
  apply (mul_left_cancel₀ hdim)
  exact h

/-- The actual full QF source retains distinct Ref and E_F.  Tracing Ref
from its proved joint maximally mixed external marginal gives this E_F;
no assertion is made that the full output factors from all physical wires. -/
theorem original_coherent_EF_maximallyMixed
    (S : LegalSchedule originalOrder5) (c : EvaporationClock 5) :
    originalCoherentEF S c = maximallyMixed (Basis OriginalF5) := by
  classical
  apply density_ext
  ext e f
  calc
    (originalCoherentEF S c).matrix e f =
        ∑ r : Basis OriginalD5,
          (((S.state (coherentInitial (D := OriginalD5) (F := OriginalF5)
            (Z := OriginalZ5)) c.val).reindex referenceEnvironmentChart).marginalRight).matrix
            (r, e) (r, f) := by
      rfl
    _ = ∑ r : Basis OriginalD5,
        (maximallyMixed (Basis OriginalD5 × Basis OriginalF5)).matrix (r, e) (r, f) := by
      rw [coherent_reference_environment_preserved]
    _ = (maximallyMixed (Basis OriginalF5)).matrix e f := by
      rw [← maximallyMixed_tensor]
      change
        (∑ r : Basis OriginalD5,
          (maximallyMixed (Basis OriginalD5)).matrix r r *
            (maximallyMixed (Basis OriginalF5)).matrix e f) = _
      rw [← Finset.sum_mul]
      change Matrix.trace (maximallyMixed (Basis OriginalD5)).matrix *
        (maximallyMixed (Basis OriginalF5)).matrix e f = _
      rw [(maximallyMixed (Basis OriginalD5)).trace_one, one_mul]

end SixBirdsBH.Certificates.NativeField.SourceOutput
