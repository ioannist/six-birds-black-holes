import SixBirdsBH.Recovery.CoherentRadiation

noncomputable section
namespace SixBirdsBH.Recovery
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Prediction
variable {D F Z : Type*} [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]
  [Fintype Z] [DecidableEq Z] {n : ℕ} {order : ClassicalWires D F Z ≃ Fin n}

def RadiationCoherentRecovery (S : LegalSchedule order) (c : EvaporationClock n) : Prop :=
  ∃ k : ℕ,∃ M : KrausFamily (Basis (Selected (radiationSet (order:=order) c))) (Basis D) (Fin k),
    ∀ f : F → Bool,(M.withReference (Basis D)).apply
      (((S.state (quantumScheduleInitial (D:=D) (Z:=Z) f) c.val).reindex
        (referenceAccessChart (radiationSet (order:=order) c))).marginalRight)=bellDensity (Basis D)

theorem coherent_uniform_empty_iff (S : LegalSchedule order) (c : EvaporationClock n) :
    UniformCoherentRecovery S c ∅ ↔ RadiationCoherentRecovery S c := by
  unfold UniformCoherentRecovery conditionedReferenceAccess RadiationCoherentRecovery
  rw [accessSet_empty]

theorem coherent_radiation_step (S : LegalSchedule order) (c : EvaporationClock n) :
    RadiationCoherentRecovery S c → RadiationCoherentRecovery S (nextClock c) := by
  classical
  intro hs
  by_cases hc : c.val<n
  · obtain ⟨k,M,hM⟩ := hs
    have hcd : c.val≤(nextClock c).val := by rw [nextClock_emission c hc]; omega
    let h := radiationSet_mono (order:=order) hcd
    let N := (traceFamily (nestedChart h)).comp M
    refine ⟨_,N.toFin,?_⟩
    intro f
    rw [KrausFamily.withReference_toFin]
    change (((traceFamily (nestedChart h)).comp M).withReference _).apply _ = _
    rw [KrausFamily.comp_reference_apply]
    have he := reference_restrict_selected h
      (S.state (quantumScheduleInitial (D:=D) (Z:=Z) f) (nextClock c).val)
    have hp := reference_radiation_preserved S c hc (quantumScheduleInitial (D:=D) (Z:=Z) f)
    have hp' :
        ((S.state (quantumScheduleInitial (D:=D) (Z:=Z) f) (nextClock c).val).reindex
          (referenceAccessChart (radiationSet (order:=order) c))).marginalRight=
        ((S.state (quantumScheduleInitial (D:=D) (Z:=Z) f) c.val).reindex
          (referenceAccessChart (radiationSet (order:=order) c))).marginalRight := by
      simpa only [nextClock_emission c hc] using hp
    exact (congrArg (M.withReference (Basis D)).apply he).trans
      ((congrArg (M.withReference (Basis D)).apply hp').trans (hM f))
  · have ht : c=terminalClock n := by apply Fin.ext; have := c.isLt; dsimp [terminalClock]; omega
    simpa only [ht,nextClock_terminal] using hs

theorem coherent_radiation_persistent (S : LegalSchedule order) (c d : EvaporationClock n)
    (hcd : c.val≤d.val) (h : CoherentSuccess S c ∅) : CoherentSuccess S d ∅ := by
  have hs := (coherent_uniform_empty_iff S c).mp ((coherent_schedule_uniform_iff S c ∅).mp h)
  have hchain : ∀ u,c.val≤u → ∀ hu : u<n+1,RadiationCoherentRecovery S ⟨u,hu⟩ := by
    intro u hcu
    induction u,hcu using Nat.le_induction with
    | base => intro hu; exact hs
    | succ u hcu ih =>
      intro hu
      have hn : u<n+1 := by omega
      have ht := coherent_radiation_step S ⟨u,hn⟩ (ih hn)
      have he : nextClock (⟨u,hn⟩ : EvaporationClock n)=⟨u+1,hu⟩ := by
        apply Fin.ext
        dsimp [nextClock]
        omega
      rw [he] at ht
      exact ht
  exact (coherent_schedule_uniform_iff S d ∅).mpr
    ((coherent_uniform_empty_iff S d).mpr (hchain d.val hcd d.isLt))

theorem coherent_zero_budget_persistent (S : LegalSchedule order) (c d : EvaporationClock n)
    (hcd : c.val≤d.val) (hz : coherentBudget S c=0) : coherentBudget S d=0 :=
  (coherentBudget_zero_iff S d).mpr
    (coherent_radiation_persistent S c d hcd ((coherentBudget_zero_iff S c).mp hz))

end SixBirdsBH.Recovery
