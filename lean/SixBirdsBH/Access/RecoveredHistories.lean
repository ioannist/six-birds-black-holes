import SixBirdsBH.Instruments.CertainHistories
import SixBirdsBH.Recovery.AveragedCatalog

noncomputable section
open scoped BigOperators Matrix
namespace SixBirdsBH.Access
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Instruments
variable {D F Z : Type*} [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]
  [Fintype Z] [DecidableEq Z] {n : ℕ} {order : ClassicalWires D F Z ≃ Fin n}

local instance jointBasisDecidable {U V : Type*} : DecidableEq (Basis U × Basis V) := Classical.decEq _

/-- The actual full physical/formation-purified source, with only an explicit
selection chart. No inaccessible coordinate is traced or exposed as a record. -/
def recoveryJointSource (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (d : D → Bool) :
    Density ((Basis (Unselected (accessSet (order:=order) c J)) × Basis F) ×
      Basis (Selected (accessSet (order:=order) c J))) :=
  (((S.state (classicalFormationPurified (F:=F) (Z:=Z) d) c.val).reindex
    (accessChart (accessSet (order:=order) c J))).reindex (Equiv.prodComm _ _))

theorem recovery_joint_local_return (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (d : D → Bool) :
    localMarginal (recoveryJointSource S c J d)=averagedClassicalAccessDensity S c J d := by
  unfold recoveryJointSource localMarginal
  have he := congrArg Density.marginalRight (density_reindex_symm
    ((S.state (classicalFormationPurified (F:=F) (Z:=Z) d) c.val).reindex
      (accessChart (accessSet (order:=order) c J))) (Equiv.prodComm _ _))
  simpa only [Equiv.prodComm_symm] using he.trans (classical_purified_access_return S c J d)

theorem averaged_projective_readout (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z))
    (M : FinitePOVM (Basis (Selected (accessSet (order:=order) c J))) (Option (D → Bool)))
    (hM : ∀ d f r,outcomeProbability M (some r) (classicalAccessDensity S c J d f)=if d=r then 1 else 0)
    (d : D → Bool) (r : Option (D → Bool)) :
    outcomeProbability M r (averagedClassicalAccessDensity S c J d)=if r=some d then 1 else 0 := by
  rw [outcomeProbability_uniform_mixture M r _ _ (classical_access_average_matrix S c J d)]
  have hp (f : F → Bool) : outcomeProbability M r (classicalAccessDensity S c J d f)=
      if r=some d then 1 else 0 := by
    cases r with
    | none => simpa using certain_outcome_none_zero M _ d (hM d f)
    | some r => simpa only [Option.some.injEq,eq_comm] using hM d f r
  simp_rw [hp]
  have hn : (Fintype.card (F → Bool) : ℝ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  by_cases he : r=some d <;> simp [he,hn]

/-- One uniform original decoder physically records the diary and retains the
entire correlated purified source. Calling this C.5's early-partner record
would still require the separately named partner-system/target adapter. -/
theorem original_recovery_full_record (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (hs : ClassicalDescriptive S c J) :
    ∃ M : FinitePOVM (Basis (Selected (accessSet (order:=order) c J))) (Option (D → Bool)),
      ∃ hM : ∀ r,M.effect r*M.effect r=M.effect r,
        (∀ d r,outcomeProbability M r (averagedClassicalAccessDensity S c J d)=if r=some d then 1 else 0) ∧
        ∀ d,((luders M hM).withReference (Basis (Unselected (accessSet (order:=order) c J)) × Basis F)).recorded.apply
          (recoveryJointSource S c J d)=(basisState (some d)).tensor (recoveryJointSource S c J d) := by
  obtain ⟨M,hproj,hM⟩ := classical_projective_witness S c J hs
  refine ⟨M,hproj,averaged_projective_readout S c J M hM,?_⟩
  intro d
  apply reference_certain_recorded
  intro r
  rw [recovery_joint_local_return]
  exact averaged_projective_readout S c J M hM d r

/-- Return the actual sampled-history law to the original source family.
The preparation index is averaged; only measured outcomes are in the record. -/
theorem original_recovery_history_return {O Ψ K : Type*}
    [Fintype O] [DecidableEq O] [Fintype Ψ] [DecidableEq Ψ] [Fintype K]
    (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (hs : ClassicalDescriptive S c J)
    (μ : FiniteLaw (D → Bool))
    (N : Instrument ((Basis (Unselected (accessSet (order:=order) c J)) × Basis F) ×
      Basis (Selected (accessSet (order:=order) c J))) O Ψ K) :
    ∃ M : FinitePOVM (Basis (Selected (accessSet (order:=order) c J))) (Option (D → Bool)),
      ∃ hM : ∀ r,M.effect r*M.effect r=M.effect r,
        (∀ r ψ,(certainHistoryLaw μ (recoveryJointSource S c J) M hM N).mass (r,ψ)=
          ∑ d,if r=some d then μ.mass d*N.probability ψ (recoveryJointSource S c J d) else 0) ∧
        (certainHistoryLaw μ (recoveryJointSource S c J) M hM N).push Prod.snd=
          μ.mixture (fun d => N.outcomeLaw (recoveryJointSource S c J d)) := by
  obtain ⟨M,hM,hp,_⟩ := original_recovery_full_record S c J hs
  have hc (d : D → Bool) (r : Option (D → Bool)) :
      outcomeProbability M r (localMarginal (recoveryJointSource S c J d))=
        if r=some d then 1 else 0 := by
    rw [recovery_joint_local_return]
    exact hp d r
  exact ⟨M,hM,certain_history_mass μ _ some M hM hc N,
    certain_history_continuation_return μ _ some M hM hc N⟩

end SixBirdsBH.Access
