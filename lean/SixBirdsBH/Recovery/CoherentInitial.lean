import SixBirdsBH.Recovery.CoherentClassicalOrder
import SixBirdsBH.Recovery.ChannelReindex

noncomputable section
open scoped BigOperators Matrix
namespace SixBirdsBH.Recovery
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Prediction
variable {D F Z : Type*} [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]
  [Fintype Z] [DecidableEq Z]

def diarySelection : Selected (diarySet (D:=D) (F:=F) (Z:=Z)) ≃ D where
  toFun p := match hp : p.val with
    | .inl d => d
    | .inr fz => False.elim (by have := p.property; simp [hp,diarySet] at this)
  invFun d := ⟨.inl d,by simp [diarySet]⟩
  left_inv p := by rcases p with ⟨d | fz,hp⟩; rfl; simp [diarySet] at hp
  right_inv _ := rfl

def diaryComplement : Unselected (diarySet (D:=D) (F:=F) (Z:=Z)) ≃ (F ⊕ Z) where
  toFun p := match hp : p.val with
    | .inl d => False.elim (by have := p.property; simp [hp,diarySet] at this)
    | .inr fz => fz
  invFun fz := ⟨.inr fz,by simp [diarySet]⟩
  left_inv p := by rcases p with ⟨d | fz,hp⟩; simp [diarySet] at hp; rfl
  right_inv _ := rfl

def initialDiaryChart : (Basis (ClassicalWires D F Z) × Basis D) ≃
    ((Basis D × Basis D) × Basis (F ⊕ Z)) where
  toFun p := ((p.2,diaryPart p.1),restPart p.1)
  invFun p := (Sum.elim p.1.2 p.2,p.1.1)
  left_inv p := by apply Prod.ext; funext w; cases w <;> rfl; rfl
  right_inv _ := rfl

theorem diary_reference_chart_diagram :
    (referenceAccessChart (diarySet (D:=D) (F:=F) (Z:=Z))).trans
      (Equiv.prodCongr (Equiv.prodCongr (Equiv.refl _) (wireBasisEquiv diarySelection))
        (wireBasisEquiv diaryComplement))=initialDiaryChart := by
  apply Equiv.ext
  intro p
  rfl

theorem initial_diary_factor (f : F → Bool) :
    (quantumScheduleInitial (D:=D) (Z:=Z) f).reindex initialDiaryChart=
      (bellDensity (Basis D)).tensor (basisState (flagWord (formationFlags (Z:=Z) f))) := by
  apply density_ext
  ext ⟨⟨r,d⟩,u⟩ ⟨⟨s,e⟩,v⟩
  change (quantumScheduleInitial (D:=D) (Z:=Z) f).matrix (Sum.elim d u,r) (Sum.elim e v,s)= _
  rw [quantum_initial_kernel]
  change (bellDensity (Basis D)).matrix (d,r) (e,s)*_= (bellDensity (Basis D)).matrix (r,d) (s,e)*_
  rw [bell_density_entry,bell_density_entry]
  simp only [eq_comm]
  rfl

theorem initial_diary_access_return (f : F → Bool) :
    (((quantumScheduleInitial (D:=D) (Z:=Z) f).reindex (referenceAccessChart diarySet)).marginalRight).reindex
      (Equiv.prodCongr (Equiv.refl _) (wireBasisEquiv diarySelection))=bellDensity (Basis D) := by
  classical
  rw [← density_marginal_reindex_prod _ _ (wireBasisEquiv diaryComplement),
    density_reindex_trans,diary_reference_chart_diagram,initial_diary_factor,density_tensor_marginal]

variable {n : ℕ} {order : ClassicalWires D F Z ≃ Fin n}

theorem coherent_initial_successful (S : LegalSchedule order) :
    CoherentSuccess S (0 : EvaporationClock n) diarySet := by
  classical
  apply (coherent_schedule_uniform_iff S 0 diarySet).mpr
  unfold UniformCoherentRecovery conditionedReferenceAccess
  rw [accessSet_initial]
  let M := reindexFamily (wireBasisEquiv (diarySelection (D:=D) (F:=F) (Z:=Z)))
  refine ⟨_,M.toFin,?_⟩
  intro f
  rw [KrausFamily.withReference_toFin]
  change ((reindexFamily _).withReference _).apply _ = _
  rw [reindexFamily_reference]
  simp only [Fin.val_zero]
  rw [schedule_state_zero]
  exact initial_diary_access_return f

theorem coherentBudget_initial (S : LegalSchedule order) :
    coherentBudget S (0 : EvaporationClock n)=Fintype.card D := by
  apply Nat.le_antisymm
  · exact coherentBudget_le S 0
      ⟨diarySet,(by intro p _; exact Nat.zero_le _),diarySet_card,coherent_initial_successful S⟩
  · exact coherentBudget_initial_lower S

end SixBirdsBH.Recovery
