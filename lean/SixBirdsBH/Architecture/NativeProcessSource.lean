import SixBirdsBH.Architecture.ProcessSource
import SixBirdsBH.Access.PhaseSource

noncomputable section
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Architecture
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Access

abbrev NativeProcessWires := ClassicalWires Unit Unit (Fin 0)
def nativeDiaryWire : NativeProcessWires := .inl ()
def nativeFormationWire : NativeProcessWires := .inr (.inl ())
def nativeProcessOrder : NativeProcessWires ≃ Fin 2 where
  toFun := Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) Fin.elim0)
  invFun i := if i=0 then nativeDiaryWire else nativeFormationWire
  left_inv p := by
    rcases p with u | u | z
    · cases u; rfl
    · cases u; rfl
    · exact Fin.elim0 z
  right_inv i := by fin_cases i <;> rfl

def nativeProcessClock : EvaporationClock 2 := 1
abbrev NativeProcessAccess := accessSet (order:=nativeProcessOrder) nativeProcessClock ∅

theorem native_process_mem (p : NativeProcessWires) : p∈NativeProcessAccess ↔ p=nativeDiaryWire := by
  rcases p with u | u | z
  · cases u; simp [NativeProcessAccess,accessSet,radiationSet,nativeProcessClock,nativeProcessOrder,nativeDiaryWire]
  · cases u; simp [NativeProcessAccess,accessSet,radiationSet,nativeProcessClock,nativeProcessOrder,nativeDiaryWire]
  · exact Fin.elim0 z

instance nativeProcessSelectedUnique : Unique (Selected NativeProcessAccess) where
  default := ⟨nativeDiaryWire,(native_process_mem _).mpr rfl⟩
  uniq p := Subtype.ext ((native_process_mem p.val).mp p.property)

instance nativeProcessUnselectedUnique : Unique (Unselected NativeProcessAccess) where
  default := ⟨nativeFormationWire,by simp [native_process_mem,nativeFormationWire,nativeDiaryWire]⟩
  uniq p := by
    apply Subtype.ext
    rcases p with ⟨p,hp⟩
    rcases p with u | u | z
    · exact (hp ((native_process_mem _).mpr rfl)).elim
    · cases u; rfl
    · exact Fin.elim0 z

def nativePhysicalPair : Basis NativeProcessWires ≃ Qubit × Qubit where
  toFun b := (b nativeDiaryWire,b nativeFormationWire)
  invFun b := Sum.elim (fun _ => b.1) (Sum.elim (fun _ => b.2) Fin.elim0)
  left_inv b := by
    funext p
    rcases p with u | u | z
    · cases u; rfl
    · cases u; rfl
    · exact Fin.elim0 z
  right_inv _ := rfl

theorem native_sum_physical (f : Basis NativeProcessWires → ℂ) :
    (∑ b,f b)=∑ d : Qubit,∑ g : Qubit,f (nativePhysicalPair.symm (d,g)) := by
  simpa only [Fintype.sum_prod_type] using (nativePhysicalPair.symm.sum_comp f).symm

theorem sum_unique_qubit {U : Type*} [Fintype U] [DecidableEq U] [Unique U] (f : (U → Qubit) → ℂ) :
    (∑ b,f b)=f (fun _ => 0)+f (fun _ => 1) := by
  simpa [Qubit,Fin.sum_univ_succ,Equiv.funUnique,Equiv.piUnique] using
    ((Equiv.funUnique U Qubit).symm.sum_comp f).symm

theorem native_sum_formation (f : (Unit → Bool) → ℂ) :
    (∑ b,f b)=f (fun _ => false)+f (fun _ => true) := by
  simpa [Fintype.sum_bool,Equiv.funUnique,Equiv.piUnique,add_comm] using
    ((Equiv.funUnique Unit Bool).symm.sum_comp f).symm

theorem native_sum_complement (f : Basis (Unselected NativeProcessAccess) → ℂ) :
    (∑ b,f b)=f (fun _ => 0)+f (fun _ => 1) := sum_unique_qubit f

def nativeProcessWord (dephase : Bool) : List (CliffordGate NativeProcessWires) :=
  if dephase then [.cx nativeDiaryWire nativeFormationWire (by simp [nativeDiaryWire,nativeFormationWire])] else []
def nativeProcessSchedule (dephase : Bool) : LegalSchedule nativeProcessOrder :=
  firstSchedule nativeProcessOrder (nativeProcessWord dephase)

theorem native_cumulative_entry (dephase : Bool) (a b : Basis NativeProcessWires) :
    (nativeProcessSchedule dephase).cumulative 1 a b=
      if dephase then cxMatrix (nativePhysicalPair a) (nativePhysicalPair b) else (1 : CMatrix _ _) a b := by
  have hc : (nativeProcessSchedule dephase).cumulative 1=cliffordCircuitMatrix (nativeProcessWord dephase) := by
    rw [← LegalSchedule.compiled_matrix]
    congr 1
    exact first_schedule_compiled_positive nativeProcessOrder _ (by omega) 1 (by omega)
  rw [hc]
  cases dephase
  · simp [nativeProcessWord,cliffordCircuitMatrix]
  · have he : (fun w : {w : NativeProcessWires // w≠nativeDiaryWire ∧ w≠nativeFormationWire} => a w.val)=
        (fun w => b w.val) := by
      funext w
      rcases w with ⟨p,hp⟩
      rcases p with u | u | z
      · cases u; exact (hp.1 rfl).elim
      · cases u; exact (hp.2 rfl).elim
      · exact Fin.elim0 z
    simp [nativeProcessWord,cliffordCircuitMatrix,cxGate_matrix_apply,he,nativePhysicalPair]

theorem native_selection_pair (d g : Qubit) :
    (physicalSelectionChart NativeProcessAccess).symm ((fun _ => d),(fun _ => g))=
      nativePhysicalPair.symm (d,g) := by
  funext p
  rcases p with u | u | z
  · cases u; simp [physicalSelectionChart,native_process_mem,nativePhysicalPair,nativeDiaryWire]
  · cases u; simp [physicalSelectionChart,native_process_mem,nativePhysicalPair,nativeDiaryWire]
  · exact Fin.elim0 z

/-- Both channels are actual original legal schedules. Only the declared
formation average and physical complement are discarded. -/
def nativeProcessChannel (dephase : Bool) :=
  accessEncodingChannel (nativeProcessSchedule dephase) nativeProcessClock ∅

set_option maxHeartbeats 1600000 in
theorem native_process_response (dephase : Bool) (P : CMatrix (Basis Unit) _) (a b : Qubit) :
    krausMap (nativeProcessChannel dephase).op P (fun _ => a) (fun _ => b)=
      if dephase=true ∧ a≠b then 0 else P (fun _ => a) (fun _ => b) := by
  rw [nativeProcessChannel,original_access_response_entry]
  rw [native_sum_formation]
  simp_rw [native_sum_complement,native_selection_pair]
  have hm : (nativeProcessSchedule dephase).cumulative nativeProcessClock.val=
      fun x y => if dephase then cxMatrix (nativePhysicalPair x) (nativePhysicalPair y) else (1 : CMatrix _ _) x y := by
    ext x y
    exact native_cumulative_entry dephase x y
  rw [hm]
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply]
  simp_rw [native_sum_physical]
  cases dephase <;> fin_cases a <;> fin_cases b <;>
    norm_num [nativePhysicalPair,Matrix.kronecker_apply,Matrix.submatrix_apply,
      Matrix.one_apply,cxMatrix,sumBasisEquiv,basisState,Density.pure,Matrix.vecMulVec,
      flagWord,formationFlags,nativeDiaryWire,nativeFormationWire,Fin.sum_univ_succ,
      Qubit,funext_iff,Sum.forall] <;> ring

end SixBirdsBH.Architecture
