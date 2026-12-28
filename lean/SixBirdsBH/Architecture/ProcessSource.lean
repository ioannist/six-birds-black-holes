import SixBirdsBH.Architecture.ProcessChoi
import SixBirdsBH.Recovery.ClassicalEncoding

noncomputable section
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Architecture
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
variable {D F Z : Type*} [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]
  [Fintype Z] [DecidableEq Z] {n : ℕ} {order : ClassicalWires D F Z ≃ Fin n}

/-- Explicit prepare/evolve/discard response, averaged over the original hidden
formation inputs. This formula consumes actual channel constructors and words;
there is no observable formation label or measurement on the reference. -/
theorem original_access_response_entry (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (P : CMatrix (Basis D) _)
    (a b : Basis (Selected (accessSet (order:=order) c J))) :
    krausMap (accessEncodingChannel S c J).op P a b=
      (Fintype.card (F → Bool) : ℂ)⁻¹ * ∑ f : F → Bool,
        ∑ e : Basis (Unselected (accessSet (order:=order) c J)),
          (S.cumulative c.val *
            (P ⊗ₖ (basisState (flagWord (formationFlags (Z:=Z) f))).matrix).submatrix
              (sumBasisEquiv D (F ⊕ Z)) (sumBasisEquiv D (F ⊕ Z)) * (S.cumulative c.val)ᴴ)
            ((physicalSelectionChart (accessSet (order:=order) c J)).symm (a,e))
            ((physicalSelectionChart (accessSet (order:=order) c J)).symm (b,e)) := by
  rw [accessEncodingChannel_partialTrace]
  unfold physicalEncodingChannel
  rw [uniformFamily_map]
  simp_rw [conditionedPhysicalChannel,KrausFamily.comp_map,diaryPreparationChannel,appendBasisFamily_map]
  simp only [krausMap,isometryFamily,Fintype.sum_unique]
  simp only [partialTraceRight,Matrix.submatrix_apply,Matrix.smul_apply,smul_eq_mul,Matrix.sum_apply,
    Finset.mul_sum]
  exact Finset.sum_comm

theorem original_process_retains_classical_catalog (cap : ℕ) (S T : LegalSchedule order)
    (c : EvaporationClock n) (J : Finset (ClassicalWires D F Z))
    (he : ProcessLawEq cap (accessEncodingChannel S c J) (accessEncodingChannel T c J)) (d : D → Bool) :
    averagedClassicalAccessDensity S c J d=averagedClassicalAccessDensity T c J d := by
  apply density_ext
  have hh := congrArg Density.matrix
    (process_retains_basis_responses cap _ _ he (flagWord d))
  change krausMap (accessEncodingChannel S c J).op (basisState (flagWord d)).matrix=
    krausMap (accessEncodingChannel T c J).op (basisState (flagWord d)).matrix at hh
  simpa only [accessEncodingChannel_basis] using hh

theorem original_process_preserves_recovery (cap : ℕ) (S T : LegalSchedule order)
    (c : EvaporationClock n) (J : Finset (ClassicalWires D F Z))
    (he : ProcessLawEq cap (accessEncodingChannel S c J) (accessEncodingChannel T c J)) :
    CoherentRecovery (referenceAccess (coherentScheduleState S c J)) ↔
      CoherentRecovery (referenceAccess (coherentScheduleState T c J)) := by
  rw [(original_process_laws_iff_source cap S T c J).mp he]

end SixBirdsBH.Architecture
