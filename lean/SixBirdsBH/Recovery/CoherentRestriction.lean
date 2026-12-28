import SixBirdsBH.Recovery.ChannelComposition
import SixBirdsBH.Recovery.CoherentFullAccess

noncomputable section
open scoped BigOperators Matrix
namespace SixBirdsBH.Recovery
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Prediction
variable {P : Type*} [Fintype P] [DecidableEq P]

def nestedComplementBasis {A B : Finset P} (h : A⊆B) :
    (Basis (Extra A B) × Basis (Unselected B)) ≃ Basis (Unselected A) where
  toFun b p := if hp : p.val∈B then b.1 ⟨p.val,hp,p.property⟩ else b.2 ⟨p.val,hp⟩
  invFun b := ((fun p => b ⟨p.val,p.property.2⟩),
    (fun p => b ⟨p.val,fun ha => p.property (h ha)⟩))
  left_inv b := by
    apply Prod.ext
    · funext p
      simp [p.property.1]
    · funext p
      simp [p.property]
  right_inv b := by
    funext p
    by_cases hp : p.val∈B <;> simp [hp]

variable {D F Z : Type*} [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]
  [Fintype Z] [DecidableEq Z]

theorem reference_nested_chart_diagram {A B : Finset (ClassicalWires D F Z)} (h : A⊆B) :
    (referenceAccessChart B).trans
      ((Equiv.prodCongr (referenceTraceChart (Basis D) (nestedChart h)) (Equiv.refl _)).trans
        (Equiv.prodAssoc _ _ _))=
      (referenceAccessChart A).trans (Equiv.prodCongr (Equiv.refl _) (nestedComplementBasis h).symm) := by
  apply Equiv.ext
  intro p
  rfl

/-- Discarding the extra accessible wires preserves the untouched reference
and returns the original smaller selected marginal, for every source state. -/
theorem reference_restrict_selected {A B : Finset (ClassicalWires D F Z)} (h : A⊆B)
    (ρ : Density (Basis (ClassicalWires D F Z) × Basis D)) :
    ((traceFamily (nestedChart h)).withReference (Basis D)).apply
      ((ρ.reindex (referenceAccessChart B)).marginalRight)=
      (ρ.reindex (referenceAccessChart A)).marginalRight := by
  classical
  rw [traceFamily_reference,← density_marginal_reindex_prod _ _ (Equiv.refl _),
    density_marginal_assoc,density_reindex_trans,density_reindex_trans,
    reference_nested_chart_diagram,← density_reindex_trans,density_marginal_reindex_prod]
  rfl

variable {n : ℕ} {order : ClassicalWires D F Z ≃ Fin n}

theorem coherent_uniform_mono (S : LegalSchedule order) (c : EvaporationClock n)
    {I J : Finset (ClassicalWires D F Z)} (hIJ : I⊆J) :
    UniformCoherentRecovery S c I → UniformCoherentRecovery S c J := by
  classical
  rintro ⟨k,M,hM⟩
  let h := Finset.union_subset_union (Finset.Subset.rfl (s:=radiationSet (order:=order) c)) hIJ
  let N := (traceFamily (nestedChart h)).comp M
  refine ⟨_,N.toFin,?_⟩
  intro f
  rw [KrausFamily.withReference_toFin]
  change (((traceFamily (nestedChart h)).comp M).withReference _).apply _ = _
  rw [KrausFamily.comp_reference_apply]
  exact (congrArg (M.withReference (Basis D)).apply
    (reference_restrict_selected h (S.state (quantumScheduleInitial (D:=D) (Z:=Z) f) c.val))).trans (hM f)

theorem coherent_success_mono (S : LegalSchedule order) (c : EvaporationClock n)
    {I J : Finset (ClassicalWires D F Z)} (hIJ : I⊆J) :
    Decoupled (coherentScheduleState S c I) → Decoupled (coherentScheduleState S c J) := by
  intro h
  exact (coherent_schedule_uniform_iff S c J).mpr
    (coherent_uniform_mono S c hIJ ((coherent_schedule_uniform_iff S c I).mp h))

end SixBirdsBH.Recovery
