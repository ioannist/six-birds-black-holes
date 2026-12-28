import SixBirdsBH.Recovery.Restriction
import SixBirdsBH.Recovery.ClassicalRecovery

noncomputable section
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Recovery
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Prediction

theorem basisState_injective {I : Type*} [Fintype I] [DecidableEq I] :
    Function.Injective (basisState (I:=I)) := by
  intro b c he
  by_contra hn
  have h := congrArg (fun ρ : Density I => ρ.matrix b b) he
  simp [basisState,Density.pure,Matrix.vecMulVec,hn] at h

theorem flagWord_injective {W : Type*} : Function.Injective (flagWord (W:=W)) := by
  intro a b he
  funext p
  have hp := congrFun he p
  cases ha : a p <;> cases hb : b p <;> simp [flagWord,ha,hb] at hp ⊢

variable {P E : Type*} [Fintype P] [DecidableEq P] [Fintype E] [DecidableEq E]

theorem selected_basis (A : Finset P) (b : Basis P) (e : Basis E) :
    selectedDensity A ((basisState b).tensor (basisState e))=
      basisState (fun p : Selected A => b p.val) := by
  unfold selectedDensity
  rw [basisState_tensor,basisState_reindex]
  change (basisState ((fun p : Selected A => b p.val),
    ((fun p : Unselected A => b p.val),e))).marginalRight= _
  rw [← basisState_tensor,density_tensor_marginal]

variable {n : ℕ} {order : P ≃ Fin n}

theorem schedule_state_zero (S : LegalSchedule order) (ρ : Density (Basis P × Basis E)) :
    S.state ρ 0=ρ := by
  apply density_ext
  simp [LegalSchedule.state,LegalSchedule.cumulative,Density.encode]

theorem accessSet_initial (J : Finset P) : accessSet (order:=order) (0 : EvaporationClock n) J=J := by
  ext p
  simp [accessSet,radiationSet]

variable {D F Z : Type*} [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]
  [Fintype Z] [DecidableEq Z] {physicalOrder : ClassicalWires D F Z ≃ Fin n}

theorem classical_initial_access (S : LegalSchedule physicalOrder)
    (J : Finset (ClassicalWires D F Z)) (d : D → Bool) (f : F → Bool) :
    classicalAccessDensity S (0 : EvaporationClock n) J d f=
      basisState (flagWord (fun p : Selected (accessSet (order:=physicalOrder) (0 : EvaporationClock n) J) =>
        classicalFlags (Z:=Z) d f p.val)) := by
  unfold classicalAccessDensity scheduleAccessDensity
  simp only [Fin.val_zero]
  rw [schedule_state_zero]
  exact selected_basis _ (flagWord (classicalFlags d f)) (zeroWord (Fin 0))

/-- At the initial clock, every diary wire must actually be selected. Unknown
formation data cannot replace a missing diary coordinate. -/
theorem classical_initial_descriptive_iff (S : LegalSchedule physicalOrder)
    (J : Finset (ClassicalWires D F Z)) :
    DescriptiveRecovery
      (fun l : (D → Bool) × (F → Bool) => classicalAccessDensity S (0 : EvaporationClock n) J l.1 l.2) Prod.fst ↔
        ∀ q : D,Sum.inl q∈J := by
  constructor
  · intro h q
    by_contra hq
    let a : D → Bool := fun _ => false
    let b : D → Bool := fun p => decide (p=q)
    let f : F → Bool := fun _ => false
    have he : classicalAccessDensity S (0 : EvaporationClock n) J a f=
        classicalAccessDensity S (0 : EvaporationClock n) J b f := by
      rw [classical_initial_access,classical_initial_access]
      apply congrArg basisState
      apply congrArg flagWord
      funext p
      rcases hp : p.val with d | fz
      · have hn : d≠q := by
          intro hd
          have hj : Sum.inl q∈J := by
            simpa only [accessSet_initial,hp,hd] using p.property
          exact hq hj
        simp [classicalFlags,a,b,hn]
      · rfl
    have hh := congrFun (h (a,f) (b,f) he) q
    simp [a,b] at hh
  · intro h a b he
    dsimp only at he
    rw [classical_initial_access,classical_initial_access] at he
    have hf := flagWord_injective (basisState_injective he)
    funext q
    have hq : Sum.inl q∈accessSet (order:=physicalOrder) (0 : EvaporationClock n) J := by
      rw [accessSet_initial]
      exact h q
    exact congrFun hf ⟨Sum.inl q,hq⟩

def diarySet : Finset (ClassicalWires D F Z) := Finset.univ.map ⟨Sum.inl,Sum.inl_injective⟩

theorem diarySet_card : (diarySet (D:=D) (F:=F) (Z:=Z)).card=Fintype.card D := by
  simp [diarySet]

theorem classical_initial_successful (S : LegalSchedule physicalOrder) :
    DescriptiveRecovery
      (fun l : (D → Bool) × (F → Bool) => classicalAccessDensity S (0 : EvaporationClock n) diarySet l.1 l.2) Prod.fst := by
  apply (classical_initial_descriptive_iff S _).mpr
  intro q
  simp [diarySet]

theorem classical_initial_card_lower (S : LegalSchedule physicalOrder)
    (J : Finset (ClassicalWires D F Z))
    (h : DescriptiveRecovery
      (fun l : (D → Bool) × (F → Bool) => classicalAccessDensity S (0 : EvaporationClock n) J l.1 l.2) Prod.fst) :
    Fintype.card D≤J.card := by
  rw [← diarySet_card (F:=F) (Z:=Z)]
  apply Finset.card_le_card
  intro p hp
  obtain ⟨q,_,rfl⟩ := Finset.mem_map.mp hp
  exact (classical_initial_descriptive_iff S J).mp h q

end SixBirdsBH.Recovery
