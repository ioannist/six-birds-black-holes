import SixBirdsBH.Closure.SourceIndependence.OneGateScope
import SixBirdsBH.Recovery.Restriction

/-! A physical one-wire output read directly from the full state agrees with
the same wire read after the radiation marginal. Both traces retain the
diary reference and all its off-diagonal blocks. -/
noncomputable section
open scoped BigOperators Matrix Kronecker

namespace SixBirdsBH.Closure.Approximate.SelectedWireOutput
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Prediction
open SixBirdsBH.Recovery SixBirdsBH.Decoding
open SixBirdsBH.Closure.SourceIndependence.ZeroCodeScope
open SixBirdsBH.Closure.SourceIndependence.OneGateScope

variable {W R H E : Type*} [Fintype W] [DecidableEq W] [Fintype R] [DecidableEq R]
  [Fintype H] [DecidableEq H] [Fintype E] [DecidableEq E]

def singletonCut (w : W) : W ≃ Unit ⊕ Unselected ({w} : Finset W) :=
  (Equiv.sumCompl (fun p : W => p∈({w} : Finset W))).symm.trans
    (Equiv.sumCongr (singletonWireEquiv w) (Equiv.refl _))

omit [Fintype W] in
theorem singleton_basis_chart (w : W) :
    cutBasisEquiv (singletonCut w) = oneWireChart w := by
  apply Equiv.ext
  intro b
  apply Prod.ext
  · funext u
    cases u
    rfl
  · funext p
    rfl

private def omittedWires (cut : W ≃ R ⊕ H) (q : R) :
    Unselected ({cut.symm (.inl q)} : Finset W) ≃ Unselected ({q} : Finset R) ⊕ H := by
  let e : Unselected ({cut.symm (.inl q)} : Finset W) ≃ {s : R ⊕ H // s ≠ .inl q} :=
    Equiv.subtypeEquiv cut (fun a => by
      simp only [Finset.mem_singleton]
      exact not_congr cut.apply_eq_iff_eq_symm_apply.symm)
  let el : {r : R // (Sum.inl r : R ⊕ H) ≠ .inl q} ≃ Unselected ({q} : Finset R) :=
    Equiv.subtypeEquivRight (fun _ => by simp)
  let er : {h : H // (Sum.inr h : R ⊕ H) ≠ .inl q} ≃ H :=
    ⟨Subtype.val, fun h => ⟨h,by simp⟩, fun _ => rfl, fun _ => rfl⟩
  exact e.trans (Equiv.subtypeSum.trans (Equiv.sumCongr el er))

private def omittedBasis (cut : W ≃ R ⊕ H) (q : R) :
    Basis (Unselected ({cut.symm (.inl q)} : Finset W)) ≃
      Basis (Unselected ({q} : Finset R)) × Basis H :=
  (wireBasisEquiv (omittedWires cut q)).trans (sumBasisEquiv _ _)

omit [Fintype W] [Fintype R] [Fintype H] [DecidableEq H] [Fintype E] [DecidableEq E] in
private theorem wire_output_chart_diagram (cut : W ≃ R ⊕ H) (q : R) :
    (referenceTraceChart E (cutBasisEquiv cut)).trans
      ((Equiv.prodCongr (referenceTraceChart E (oneWireChart q)) (Equiv.refl _)).trans
        (Equiv.prodAssoc _ _ _)) =
      (referenceTraceChart E (oneWireChart (cut.symm (.inl q)))).trans
        (Equiv.prodCongr (Equiv.refl _) (omittedBasis cut q)) := by
  apply Equiv.ext
  intro p
  apply Prod.ext
  · rfl
  · rfl

theorem physical_output_after_cut (cut : W ≃ R ⊕ H) (q : R) (ρ : Density (E × Basis W)) :
    physicalOutput q ((ρ.reindex (referenceTraceChart E (cutBasisEquiv cut))).marginalRight) =
      physicalOutput (cut.symm (.inl q)) ρ := by
  rw [physical_output_trace,physical_output_trace,← density_marginal_reindex_prod _
    (referenceTraceChart E (oneWireChart q)) (Equiv.refl (Basis H)),
    density_marginal_assoc,density_reindex_trans,density_reindex_trans,
    wire_output_chart_diagram,← density_reindex_trans,density_marginal_reindex_prod]
  apply density_ext
  rfl

#print axioms singleton_basis_chart
#print axioms physical_output_after_cut

end SixBirdsBH.Closure.Approximate.SelectedWireOutput
