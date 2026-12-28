import SixBirdsBH.Architecture.PredictiveQuotient
import SixBirdsBH.Access.LocalLawControl

noncomputable section
open scoped BigOperators Matrix
namespace SixBirdsBH.Architecture
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Access SixBirdsBH.Examples

def environmentSource (ρ : Density (Qubit × Qubit)) : Density (Basis Unit × Basis Unit) :=
  (ρ.reindex (Equiv.prodComm Qubit Qubit)).reindex
    (Equiv.prodCongr unitBasisEquiv.symm unitBasisEquiv.symm)

theorem environment_source_physical (ρ : Density (Qubit × Qubit)) :
    (environmentSource ρ).marginalRight=localLawInput ρ := by
  unfold environmentSource
  rw [density_marginal_reindex_prod]
  rfl

theorem bell_dephased_joint_ne : environmentSource (bellDensity Qubit)≠environmentSource dephasedBell := by
  intro he
  have hh := density_reindex_injective (Equiv.prodComm Qubit Qubit)
    (density_reindex_injective (Equiv.prodCongr unitBasisEquiv.symm unitBasisEquiv.symm) he)
  have h := congrArg (fun ρ : Density (Qubit × Qubit) => ρ.matrix (0,0) (1,1)) hh
  norm_num [bell_density_entry,dephasedBell_entries] at h

/-- Complete physical future laws leave external correlations invisible, for
every known legal schedule. The dephased source is a general-channel control;
it is not asserted to be an original pure closed-unitary preparation. -/
theorem physical_predictive_laws_do_not_determine_joint_source {n : ℕ} {order : Unit ≃ Fin n}
    (cap : ℕ) (S : LegalSchedule order) :
    TerminalLawEq cap S (environmentSource (bellDensity Qubit)) (environmentSource dephasedBell) ∧
      environmentSource (bellDensity Qubit)≠environmentSource dephasedBell := by
  refine ⟨?_,bell_dephased_joint_ne⟩
  apply (terminal_laws_iff_retained cap S 0 (Nat.zero_le _) _ _).mpr
  apply (retained_eq_iff_initial_physical S 0 _ _).mpr
  rw [environment_source_physical,environment_source_physical]
  exact bell_dephased_same_local_input

end SixBirdsBH.Architecture
