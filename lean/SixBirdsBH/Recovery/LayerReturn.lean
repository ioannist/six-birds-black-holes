import SixBirdsBH.Recovery.ClassicalRecovery

noncomputable section
namespace SixBirdsBH.Recovery
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Prediction
variable {D F Z : Type*} {n : ℕ} [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]
  [Fintype Z] [DecidableEq Z] {order : ClassicalWires D F Z ≃ Fin n}

def enrichedAccessView (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (l : (D → Bool) × (F → Bool)) :=
  (classicalGridObservation S (c,l),classicalAccessDensity S c J l.1 l.2)

theorem enrichedAccess_retains (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (l : (D → Bool) × (F → Bool)) :
    (enrichedAccessView S c J l).1=classicalGridObservation S (c,l) := rfl

theorem enrichedAccess_returns_diary (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z))
    (h : DescriptiveRecovery (fun l : (D → Bool) × (F → Bool) => classicalAccessDensity S c J l.1 l.2) Prod.fst) :
    ∃ decode : Set.range (enrichedAccessView S c J) → (D → Bool),∀ l,
      decode ⟨enrichedAccessView S c J l,⟨l,rfl⟩⟩=l.1 := by
  let pick := fun r : Set.range (enrichedAccessView S c J) => Classical.choose r.property
  have hp (r : Set.range (enrichedAccessView S c J)) : enrichedAccessView S c J (pick r)=r.val :=
    Classical.choose_spec r.property
  refine ⟨fun r => (pick r).1,?_⟩
  intro l
  exact h _ _ (congrArg Prod.snd (hp ⟨enrichedAccessView S c J l,⟨l,rfl⟩⟩))

theorem recovering_access_strictly_refines_spectrum [Nonempty D]
    (S : LegalSchedule order) (c : EvaporationClock n) (J : Finset (ClassicalWires D F Z))
    (h : DescriptiveRecovery (fun l : (D → Bool) × (F → Bool) => classicalAccessDensity S c J l.1 l.2) Prod.fst) :
    ¬∃ g : GridState n → Density (Basis (Selected (accessSet (order:=order) c J))),
      ∀ l : (D → Bool) × (F → Bool),classicalAccessDensity S c J l.1 l.2=g (classicalGridObservation S (c,l)) := by
  rintro ⟨g,hg⟩
  let w : D := Classical.choice inferInstance
  let d0 : D → Bool := fun _ => false
  let d1 : D → Bool := fun q => decide (q=w)
  let f0 : F → Bool := fun _ => false
  have hview : classicalGridObservation S (c,(d0,f0))=classicalGridObservation S (c,(d1,f0)) := by
    apply Prod.ext
    · rfl
    · exact congrArg (entropyIndex n) (classical_schedule_catalog_entropy S d0 d1 f0 f0 c.val)
  have he : classicalAccessDensity S c J d0 f0=classicalAccessDensity S c J d1 f0 := by
    rw [hg (d0,f0),hg (d1,f0),hview]
  have hd := congrFun (h (d0,f0) (d1,f0) he) w
  simp [d0,d1] at hd

end SixBirdsBH.Recovery
