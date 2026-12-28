import SixBirdsBH.Closure.Approximate.SelectedNativePurity

/-! The reference-bearing subsystem has the purity of its physical
complement on the actual pure joint state. This transfers the selected
cut estimate to the original Bell-diary source with its reference kept. -/
noncomputable section
open scoped BigOperators Matrix Matrix.Norms.L2Operator

namespace SixBirdsBH.Closure.Approximate.SelectedReferencePurity
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Prediction
open SixBirdsBH.Limits.NativeWordSource SixBirdsBH.Limits.NativePurityLower
open SixBirdsBH.Limits.NativeMomentPurity SixBirdsBH.Limits.UniformPurity
open SixBirdsBH.Replica.Scrambling NativeLaw SelectedNativeHistory

variable {W R H E : Type*} [Fintype W] [DecidableEq W]
  [Fintype R] [DecidableEq R] [Fintype H] [DecidableEq H] [Fintype E] [DecidableEq E]

/-- Take the reference and the selected physical subsystem, in that order. -/
def referenceCut (cut : W ≃ R ⊕ H) : (Basis W × E) ≃ (E × Basis R) × Basis H :=
  (Equiv.prodComm _ _).trans
    ((Equiv.prodCongr (Equiv.refl _) (cutBasisEquiv cut)).trans (Equiv.prodAssoc _ _ _).symm)

theorem reference_cut_purity (cut : W ≃ R ⊕ H) (ρ : Density (Basis W × E))
    (hρ : HasPureKet ρ) (U : Matrix.unitaryGroup (Basis W) ℂ) :
    purity (((physicalEvolution ρ U.val U.property.1).reindex
      (referenceCut cut)).marginalRight) =
      encodedCutPurity (cut.trans (Equiv.sumComm R H)) ρ.marginalRight U := by
  let σ := physicalEvolution ρ U.val U.property.1
  let e := cutBasisEquiv (cut.trans (Equiv.sumComm R H))
  have hp : HasPureKet (σ.reindex (referenceCut cut)) :=
    (physicalEvolution_pure ρ hρ U.val U.property.1).reindex _
  have hchart : (referenceCut cut).trans (Equiv.prodComm (E × Basis R) (Basis H)) =
      (purificationCut e).trans (Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm (Basis R) E)) := by
    apply Equiv.ext
    intro p
    rfl
  change purity ((σ.reindex (referenceCut cut)).marginalRight) = _
  rw [hasPureKet_marginal_purity _ hp,density_reindex_trans,hchart,← density_reindex_trans,
    density_marginal_reindex_prod]
  have hrefl : (((σ.reindex (purificationCut e)).marginalRight).reindex (Equiv.refl _)) =
      (σ.reindex (purificationCut e)).marginalRight := by
    apply SixBirdsBH.Evaporation.density_ext
    rfl
  rw [hrefl,purificationCut_marginal]
  unfold σ encodedCutPurity
  rw [physicalEvolution_marginal]

variable {Z : Type*} [Fintype Z] [DecidableEq Z] {n : ℕ}
local instance : Nonempty (Physical Z) := ⟨.inl 0⟩
local instance : MeasurableSpace (CMatrix (Basis (Physical Z)) (Basis (Physical Z))) := borel _

/-- An arbitrary physical subset of the same original evolving joint
preparation, retaining the original Bell reference on the selected side. -/
def referenceMarginal (order : Physical Z ≃ Fin (n+1)) {L : ℕ}
    (x : History order L) (t : ℕ) (cut : Physical Z ≃ R ⊕ H) (f : QCatalog) :
    Density (Basis (Fin 1) × Basis R) :=
  ((physicalEvolution (quantumScheduleInitial (D:=Fin 1) (Z:=Z) f)
    ((nativeSampledSchedule order x).prefixMatrix t)
    ((nativeSampledSchedule order x).prefix_isometry t)).reindex
      (referenceCut cut)).marginalRight

/-- Mean reference-bearing purity for any fixed physical cut, on the one
actual selected law. Relative frame, padding, and purity rank are discharged. -/
theorem selected_reference_purity_mean (order : Physical Z ≃ Fin (n+1))
    (q : Physical Z) {η : ℝ} (net : SelectedNet (Physical Z) η)
    (t : ℕ) (ht : 0 < t) (cut : Physical Z ≃ R ⊕ H) (f : QCatalog) :
    (∑ x, (selectedLaw order q net).mass x * purity (referenceMarginal order x t cut f)) ≤
      invariantPurity (Fintype.card (Basis H)) (Fintype.card (Basis R)) 2 + 4*η := by
  rw [selected_law_average order q net (fun x => purity (referenceMarginal order x t cut f))]
  let ρ := quantumScheduleInitial (D:=Fin 1) (Z:=Z) f
  have hρ : purity ρ.marginalRight = 1/2 := by
    simpa [ρ,Basis,Qubit] using quantum_original_physical_purity (D:=Fin 1) (Z:=Z) f
  let V := nativeGramWordUnitary net.length net.word ∘ net.select
  have hp U :
      purity (referenceMarginal order (selectedHistory order q net U) t cut f) =
        encodedCutPurity (cut.trans (Equiv.sumComm R H)) ρ.marginalRight (V U) := by
    have hm := padded_history_matrix order q net.length net.word (net.select U) t ht
    have he : physicalEvolution ρ
        ((nativeSampledSchedule order (selectedHistory order q net U)).prefixMatrix t)
        ((nativeSampledSchedule order (selectedHistory order q net U)).prefix_isometry t) =
        physicalEvolution ρ (V U).val (V U).property.1 := by
      apply SixBirdsBH.Evaporation.density_ext
      simp only [selectedHistory,physicalEvolution,Density.encode,hm,V,Function.comp_apply,nativeGramWordUnitary]
    unfold referenceMarginal
    change purity (((physicalEvolution ρ _ _).reindex (referenceCut cut)).marginalRight) = _
    rw [he]
    exact reference_cut_purity cut ρ (quantumScheduleInitial_pure f) (V U)
  simp_rw [hp]
  exact selected_cut_purity_mean_bound (cut.trans (Equiv.sumComm R H)) ρ.marginalRight
    2 (by norm_num) hρ V ((measurable_of_countable _).comp net.measurable_select) net.close

#print axioms reference_cut_purity
#print axioms selected_reference_purity_mean

end SixBirdsBH.Closure.Approximate.SelectedReferencePurity
