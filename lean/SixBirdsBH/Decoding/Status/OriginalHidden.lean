import SixBirdsBH.Decoding.Status.HiddenSource
import SixBirdsBH.Access.PhaseSource

noncomputable section
open scoped BigOperators Matrix
namespace SixBirdsBH.Decoding.Status.Native
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Prediction
open SixBirdsBH.Decoding SixBirdsBH.Access
open SixBirdsBH.Decoding.Status.Source

abbrev HiddenWires := ClassicalWires Unit (Fin 0) Unit
def hiddenA : HiddenWires := .inl ()
def hiddenB : HiddenWires := .inr (.inr ())

def hiddenToBool : HiddenWires ≃ Bool where
  toFun := Sum.elim (fun _ => false) (Sum.elim Fin.elim0 (fun _ => true))
  invFun b := if b then hiddenB else hiddenA
  left_inv p := by
    rcases p with u | p
    · cases u; rfl
    · rcases p with f | u
      · exact Fin.elim0 f
      · cases u; rfl
  right_inv b := by cases b <;> rfl

def hiddenOrder : HiddenWires ≃ Fin 2 := hiddenToBool.trans finTwoEquiv.symm

def hiddenCliffordWord : List (CliffordGate Bool) :=
  [.cx false true (by decide),.cx true false (by decide),.cx false true (by decide)]
def hiddenOriginalWord := hiddenCliffordWord.map (CliffordGate.map hiddenToBool.symm.toEmbedding)
def hiddenSchedule : LegalSchedule hiddenOrder := firstSchedule hiddenOrder hiddenOriginalWord

def hiddenPhysicalChart : Basis HiddenWires ≃ (Qubit × Qubit) :=
  (wireBasisEquiv hiddenToBool).trans twoBasisEquiv

theorem original_hidden_initial (d : Bool) :
    (classicalConditioned (Z:=Unit) (fun _ : Unit => d) (fun _ : Fin 0 => false)).reindex
      hiddenPhysicalChart=originalState d := by
  unfold classicalConditioned originalState
  rw [basisState_reindex]
  congr 1

theorem original_hidden_cumulative :
    relocate hiddenPhysicalChart (hiddenSchedule.cumulative 1)=
      relocate twoBasisEquiv (placedWordMatrix swapWord) := by
  have hh : relocate (wireBasisEquiv hiddenToBool) (hiddenSchedule.cumulative 1)=
      cliffordCircuitMatrix hiddenCliffordWord := by
    rw [← LegalSchedule.compiled_matrix]
    change relocate _ (cliffordCircuitMatrix
      ((firstSchedule hiddenOrder hiddenOriginalWord).compiled 1))=_
    rw [first_schedule_compiled_positive hiddenOrder hiddenOriginalWord (by decide) 1 (by omega)]
    unfold hiddenOriginalWord
    rw [cliffordWord_map_equiv]
    exact relocate_inverse _ _
  unfold hiddenPhysicalChart
  rw [← relocate_trans,hh]
  congr 1

/-- Actual original legal source, including its environment before taking the
physical marginal. One uniform Clifford source word works for both diaries. -/
theorem original_hidden_physical (d : Bool) :
    ((hiddenSchedule.state (classicalScheduleInitial (Z:=Unit)
      (fun _ : Unit => d) (fun _ : Fin 0 => false)) 1).marginalRight).reindex
      hiddenPhysicalChart=hiddenPair d := by
  rw [LegalSchedule.state_physical_marginal,classicalScheduleInitial,
    density_tensor_marginal,density_reindex_encode,original_hidden_initial]
  apply density_ext
  simp only [Density.encode,original_hidden_cumulative,hiddenPair]

/-- At the actual first cut only A is outside. B is still in the hole. -/
theorem original_hidden_access_set :
    accessSet (order:=hiddenOrder) (1 : EvaporationClock 2) ∅={hiddenA} := by
  ext p
  rcases p with u | p
  · cases u; simp [accessSet,radiationSet,hiddenOrder,hiddenToBool,hiddenA,finTwoEquiv]
  · rcases p with f | u
    · exact Fin.elim0 f
    · cases u; simp [accessSet,radiationSet,hiddenOrder,hiddenToBool,hiddenA,finTwoEquiv]

def hiddenSelectedChart : Basis (Selected ({hiddenA} : Finset HiddenWires)) ≃ Qubit where
  toFun b := b ⟨hiddenA,by simp⟩
  invFun q _ := q
  left_inv b := by
    funext p
    have hp : p=⟨hiddenA,by simp⟩ := Subtype.ext (Finset.mem_singleton.mp p.property)
    rw [hp]
  right_inv _ := rfl

theorem hidden_unselected (p : Unselected ({hiddenA} : Finset HiddenWires)) : p.val=hiddenB := by
  rcases p with ⟨p,hp⟩
  rcases p with u | p
  · cases u; exact (hp (by simp [hiddenA])).elim
  · rcases p with f | u
    · exact Fin.elim0 f
    · cases u; rfl

def hiddenComplementChart :
    (Basis (Unselected ({hiddenA} : Finset HiddenWires)) × Basis (Fin 0)) ≃ Qubit where
  toFun p := p.1 ⟨hiddenB,by simp [hiddenA,hiddenB]⟩
  invFun q := ((fun _ => q),zeroWord (Fin 0))
  left_inv p := by
    apply Prod.ext
    · funext b
      have he : b=⟨hiddenB,by simp [hiddenA,hiddenB]⟩ := Subtype.ext (hidden_unselected b)
      rw [he]
    · exact Subsingleton.elim _ _
  right_inv _ := rfl

def hiddenEmptyEnv : (Basis HiddenWires × Basis (Fin 0)) ≃ Basis HiddenWires where
  toFun := Prod.fst
  invFun b := (b,zeroWord (Fin 0))
  left_inv _ := Prod.ext rfl (Subsingleton.elim _ _)
  right_inv _ := rfl

theorem hidden_empty_env_reindex (ρ : Density (Basis HiddenWires × Basis (Fin 0))) :
    ρ.reindex hiddenEmptyEnv=ρ.marginalRight := by
  apply density_ext
  ext a b
  change ρ.matrix (a,zeroWord (Fin 0)) (b,zeroWord (Fin 0))=
    ∑ e : Basis (Fin 0),ρ.matrix (a,e) (b,e)
  simp only [Fintype.sum_unique]
  exact congrArg₂ (fun e f => ρ.matrix (a,e) (b,f)) (Subsingleton.elim _ _) (Subsingleton.elim _ _)

theorem hidden_selected_diagram :
    (accessChart (E:=Fin 0) ({hiddenA} : Finset HiddenWires)).trans
      (Equiv.prodCongr hiddenSelectedChart hiddenComplementChart)=
        hiddenEmptyEnv.trans hiddenPhysicalChart := by
  apply Equiv.ext
  intro p
  rfl

/-- Literal original selected-density return; the preceding access-set theorem
identifies this selected register with the entire current radiation at cut1. -/
theorem original_hidden_radiation_return (d : Bool) :
    (selectedDensity ({hiddenA} : Finset HiddenWires)
      (hiddenSchedule.state (classicalScheduleInitial (Z:=Unit)
        (fun _ : Unit => d) (fun _ : Fin 0 => false)) 1)).reindex
          (hiddenSelectedChart.trans unitBasisEquiv.symm)=hiddenRadiation d := by
  rw [← density_reindex_trans]
  unfold selectedDensity
  rw [← density_marginal_reindex_prod _ hiddenSelectedChart hiddenComplementChart,
    density_reindex_trans,hidden_selected_diagram,
    ← density_reindex_trans,hidden_empty_env_reindex,original_hidden_physical]
  rfl

#print axioms original_hidden_initial
#print axioms original_hidden_cumulative
#print axioms original_hidden_physical
#print axioms original_hidden_access_set
#print axioms hidden_selected_diagram
#print axioms original_hidden_radiation_return
end SixBirdsBH.Decoding.Status.Native
