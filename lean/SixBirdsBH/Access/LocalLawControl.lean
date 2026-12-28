import SixBirdsBH.Access.OperationalQuotient
import SixBirdsBH.Examples.CoherentControls

noncomputable section
open scoped Matrix Kronecker
namespace SixBirdsBH.Access
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Decoding SixBirdsBH.Examples

/-- Only the decoder's physical marginal is visible to these experiment laws;
the reference remains external to every admitted test. -/
def localLawInput (ρ : Density (Qubit × Qubit)) : Density (Basis Unit) :=
  ((ρ.reindex (Equiv.prodComm Qubit Qubit)).marginalRight).reindex unitBasisEquiv.symm

theorem bell_dephased_same_local_input : localLawInput (bellDensity Qubit)=localLawInput dephasedBell := by
  unfold localLawInput
  congr 1
  apply density_ext
  ext a b
  fin_cases a <;> fin_cases b <;>
    norm_num [Density.reindex,Density.marginalRight,partialTraceRight,dephasedBell_entries,
      bell_density_entry,Fin.sum_univ_succ,Qubit]

theorem bell_coherent_identity : CoherentRecovery (bellDensity Qubit) := by
  apply coherent_of_family (bellDensity Qubit) (isometryFamily 1 (by simp [IsEncoding]))
  rw [isometryFamily_reference]
  simpa only [Matrix.one_kronecker_one] using density_encode_identity (bellDensity Qubit) _

/-- Local experiment-law completeness does not make entanglement recovery a
function of that local density. This is an explicit general-channel control,
not a claim that the dephasing source is a primary closed unitary schedule. -/
theorem local_law_equality_does_not_determine_coherent_recovery :
    ProgramLawEq 2 (localLawInput (bellDensity Qubit)) (localLawInput dephasedBell) ∧
      CoherentRecovery (bellDensity Qubit) ∧ ¬CoherentRecovery dephasedBell := by
  exact ⟨(depth_two_law_eq_iff_density _ _).mpr bell_dephased_same_local_input,
    bell_coherent_identity,dephasedBell_no_coherent_recovery⟩

end SixBirdsBH.Access
