import SixBirdsBH.Prediction.QuantumPrefixSplit.Hole

/-! UNCOMPILED draft. Constructed original cut-coordinate diagrams, then
named original schedule entropy, not an assumed marginal readout criterion.
-/
noncomputable section
set_option maxHeartbeats 2000000
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Prediction.QuantumPrefixSplit
open SixBirdsQGGR SixBirdsBH.Evaporation

private def singleBasis : Basis (Fin 1) ≃ Qubit where
  toFun a := a 0
  invFun a := fun _ => a
  left_inv a := by funext q; fin_cases q; rfl
  right_inv _ := rfl

def nextRadiationBasis : Basis (Radiation prefixOrder 2) ≃ (Qubit × Qubit) :=
  (wireBasisEquiv (radiationFinEquiv prefixOrder 2 (by decide))).trans pairBasis

def nextComplementBasis : (Basis (Hole prefixOrder 2) × Basis (Fin 1)) ≃ (Qubit × Qubit) :=
  Equiv.prodCongr ((wireBasisEquiv (holeFinEquiv prefixOrder 2)).trans singleBasis) singleBasis

/-- Every original physical/Ref coordinate follows the actual t=2 cut.
Observed radiation is physical0,1; discarded coordinates are physical2,Ref3. -/
theorem next_cut_diagram :
    (numericStateChart.trans holeActionChart).trans nextCutChart =
      (LegalSchedule.chart (E:=Fin 1) prefixOrder 2).trans
        (Equiv.prodCongr nextRadiationBasis nextComplementBasis) := by
  apply Equiv.ext
  rintro ⟨a,f⟩
  rfl

/-- Arbitrary correlated source version of the actual full original cut. -/
theorem next_cut_density (S : LegalSchedule prefixOrder)
    (ρ : Density (Basis (Fin 3) × Basis (Fin 1))) :
    (S.state ρ 2).reindex ((numericStateChart.trans holeActionChart).trans nextCutChart) =
      (S.atCut ρ 2).reindex (Equiv.prodCongr nextRadiationBasis nextComplementBasis) := by
  rw [next_cut_diagram]
  exact (density_reindex_trans _ _ _).symm

theorem next_cut_marginal (S : LegalSchedule prefixOrder)
    (ρ : Density (Basis (Fin 3) × Basis (Fin 1))) :
    ((S.state ρ 2).reindex ((numericStateChart.trans holeActionChart).trans nextCutChart)).marginalRight =
      ((S.atCut ρ 2).marginalRight).reindex nextRadiationBasis := by
  rw [next_cut_density,density_marginal_reindex_prod]

theorem next_entropy_actual (S : LegalSchedule prefixOrder)
    (ρ : Density (Basis (Fin 3) × Basis (Fin 1))) :
    S.entropy ρ 2 = renyiTwoBits
      ((S.state ρ 2).reindex ((numericStateChart.trans holeActionChart).trans nextCutChart)).marginalRight := by
  rw [next_cut_marginal,renyiTwoBits_reindex]
  rfl

/-- Actual original source and actual legal future word: the named schedule
entropy is strictly positive, with arbitrary reference correlation retained. -/
theorem original_ghz_next_entropy_pos (future : List (CliffordGate (Fin 2))) :
    0 < (prefixSchedule ghzPrefix future).entropy prefixInput 2 := by
  rw [next_entropy_actual,← density_reindex_trans,ghz_next_full]
  exact ghzRadiation_entropy_pos _ _

def currentCutChart : FourSource ≃ (Qubit × ((Qubit × Qubit) × Qubit)) where
  toFun a := (a.1.1,(a.2,a.1.2))
  invFun a := ((a.1,a.2.2),a.2.1)
  left_inv _ := rfl
  right_inv _ := rfl

def currentRadiationBasis : Basis (Radiation prefixOrder 1) ≃ Qubit :=
  (wireBasisEquiv (radiationFinEquiv prefixOrder 1 (by decide))).trans singleBasis

def currentComplementBasis : (Basis (Hole prefixOrder 1) × Basis (Fin 1)) ≃
    ((Qubit × Qubit) × Qubit) :=
  Equiv.prodCongr ((wireBasisEquiv (holeFinEquiv prefixOrder 1)).trans pairBasis) singleBasis

theorem current_cut_diagram :
    (numericStateChart.trans holeActionChart).trans currentCutChart =
      (LegalSchedule.chart (E:=Fin 1) prefixOrder 1).trans
        (Equiv.prodCongr currentRadiationBasis currentComplementBasis) := by
  apply Equiv.ext
  rintro ⟨a,f⟩
  rfl

theorem current_entropy_actual (S : LegalSchedule prefixOrder)
    (ρ : Density (Basis (Fin 3) × Basis (Fin 1))) :
    S.entropy ρ 1 = renyiTwoBits
      ((S.state ρ 1).reindex ((numericStateChart.trans holeActionChart).trans currentCutChart)).marginalRight := by
  have hc : (S.state ρ 1).reindex ((numericStateChart.trans holeActionChart).trans currentCutChart) =
      (S.atCut ρ 1).reindex (Equiv.prodCongr currentRadiationBasis currentComplementBasis) := by
    rw [current_cut_diagram]
    exact (density_reindex_trans _ _ _).symm
  rw [hc,density_marginal_reindex_prod,renyiTwoBits_reindex]
  rfl

theorem ghz_current_marginal :
    (ghzSource.reindex currentCutChart).marginalRight = maximallyMixed Qubit := by
  apply density_ext
  ext r s
  fin_cases r <;> fin_cases s <;>
    norm_num [Density.marginalRight,partialTraceRight,Density.reindex,
      currentCutChart,ghzSource_entry,maximallyMixed,Matrix.diagonal_apply,
      Fintype.sum_prod_type,Fin.sum_univ_succ,Qubit]

theorem original_ghz_current_entropy (future : List (CliffordGate (Fin 2))) :
    (prefixSchedule ghzPrefix future).entropy prefixInput 1 = 1 := by
  rw [current_entropy_actual,← density_reindex_trans,ghz_current_full,ghz_current_marginal,
    maximallyMixed_entropy]
  simp [Qubit,ne_of_gt (Real.log_pos (by norm_num : (1 : ℝ)<2))]

#print axioms next_cut_diagram
#print axioms next_cut_density
#print axioms next_cut_marginal
#print axioms next_entropy_actual
#print axioms original_ghz_next_entropy_pos
#print axioms current_cut_diagram
#print axioms current_entropy_actual
#print axioms ghz_current_marginal
#print axioms original_ghz_current_entropy
end SixBirdsBH.Prediction.QuantumPrefixSplit
