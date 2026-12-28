import SixBirdsBH.Dictionary.NumberEnergy
import SixBirdsBH.Architecture.NativeExterior

/-! Actual six-wire native source: the Bool one-hot diary is copied to one
fixed sector wire by the original common CX preparation. Three other sector
wires stay in vacuum. Sector wires emit first, then the two diary wires.
The cut4→5→6→6 window is a closed restriction of the actual absorbing host.
Total number energy is two after formation; no source-dependent Hamiltonian.
-/
noncomputable section
open scoped BigOperators Matrix
namespace SixBirdsBH.Dictionary.ThermalPackaging
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Access
open SixBirdsBH.Horizon SixBirdsBH.Architecture

abbrev NativeWires := Bool ⊕ Fin 4
def nativeSector : Bool → Fin 4 := fun _ => 0

def nativeOrder : NativeWires ≃ Fin 6 where
  toFun := Sum.elim (fun b => if b then 5 else 4) (fun s => ⟨s.val,by omega⟩)
  invFun i := ![Sum.inr 0,Sum.inr 1,Sum.inr 2,Sum.inr 3,Sum.inl false,Sum.inl true] i
  left_inv p := by
    cases p with
    | inl b => cases b <;> rfl
    | inr s => fin_cases s <;> rfl
  right_inv i := by fin_cases i <;> rfl

def nativeInitial (d : Bool) := sectorInitial (S:=Fin 4) d
def nativeSchedule : LegalSchedule nativeOrder := firstSchedule nativeOrder (copyWord nativeSector)

theorem native_formation_gate_count : (copyWord nativeSector).length=2 := by simp [copyWord]

theorem native_cumulative_return (t : ℕ) (ht : 1≤t) :
    nativeSchedule.cumulative t=cliffordCircuitMatrix (copyWord nativeSector) := by
  rw [← LegalSchedule.compiled_matrix]
  exact congrArg cliffordCircuitMatrix
    (first_schedule_compiled_positive nativeOrder (copyWord nativeSector) (by decide) t ht)

/-- The original legal source/schedule returns its prepared physical state
for every unknown diary; the same word is used on both branches. -/
theorem native_physical_return (d : Bool) (t : ℕ) (ht : 1≤t) :
    retainedPhysical nativeOrder nativeSchedule (nativeInitial d) t=
      basisState (preparedBit nativeSector d) := by
  unfold retainedPhysical nativeInitial sectorInitial
  rw [LegalSchedule.state_physical_marginal,density_tensor_marginal]
  apply density_ext
  change nativeSchedule.cumulative t*(basisState (sourceBit (S:=Fin 4) d)).matrix*
    (nativeSchedule.cumulative t)ᴴ=(basisState (preparedBit nativeSector d)).matrix
  rw [native_cumulative_return t ht]
  exact congrArg Density.matrix (copy_word_source_return nativeSector d)

def radiationFinChart (t : ℕ) (ht : t≤6) : Radiation nativeOrder t ≃ Fin t where
  toFun p := ⟨(nativeOrder p.val).val,p.property⟩
  invFun i := ⟨nativeOrder.symm ⟨i.val,lt_of_lt_of_le i.isLt ht⟩,by simp⟩
  left_inv p := by
    apply Subtype.ext
    apply nativeOrder.injective
    apply Fin.ext
    simp
  right_inv i := by apply Fin.ext; simp

def nativeCurrentAtFin (t : ℕ) (ht : t≤6) (d : Bool) : Density (Basis (Fin t)) :=
  ((nativeSchedule.atCut (nativeInitial d) t).marginalRight).reindex
    (wireBasisEquiv (radiationFinChart t ht))

theorem radiation_basis_return (t : ℕ) (b : Basis NativeWires) :
    radiationOfPhysical nativeOrder t (basisState b)=
      basisState (fun p : Radiation nativeOrder t => b p.val) := by
  unfold radiationOfPhysical
  rw [basisState_reindex]
  change (basisState ((fun p : Radiation nativeOrder t => b p.val),
    (fun p : Hole nativeOrder t => b p.val))).marginalRight=_
  rw [← basisState_tensor,density_tensor_marginal]

theorem native_current_basis_return (t : ℕ) (ht : t≤6) (ht1 : 1≤t) (d : Bool) :
    nativeCurrentAtFin t ht d=basisState (fun i =>
      preparedBit nativeSector d ((radiationFinChart t ht).symm i).val) := by
  unfold nativeCurrentAtFin
  rw [← retained_current_return nativeOrder nativeSchedule (nativeInitial d) t,
    native_physical_return d t ht1,radiation_basis_return,basisState_reindex]
  rfl

def radiationWordFour : Basis (Fin 4) := ![1,0,0,0]
def radiationWordFive (d : Bool) : Basis (Fin 5) := ![1,0,0,0,if d then 0 else 1]
def radiationWordSix (d : Bool) : Basis (Fin 6) := ![1,0,0,0,if d then 0 else 1,if d then 1 else 0]

theorem native_cut_four (d : Bool) :
    nativeCurrentAtFin 4 (by decide) d=basisState radiationWordFour := by
  rw [native_current_basis_return 4 (by decide) (by decide)]
  congr 1
  funext i
  fin_cases i <;> cases d <;> rfl

theorem native_cut_five (d : Bool) :
    nativeCurrentAtFin 5 (by decide) d=basisState (radiationWordFive d) := by
  rw [native_current_basis_return 5 (by decide) (by decide)]
  congr 1
  funext i
  fin_cases i <;> cases d <;> rfl

theorem native_cut_six (d : Bool) :
    nativeCurrentAtFin 6 (by decide) d=basisState (radiationWordSix d) := by
  rw [native_current_basis_return 6 (by decide) (by decide)]
  congr 1
  funext i
  fin_cases i <;> cases d <;> rfl

theorem native_current_equal :
    nativeCurrentAtFin 4 (by decide) false=nativeCurrentAtFin 4 (by decide) true := by
  rw [native_cut_four,native_cut_four]

theorem native_full_source_separates :
    nativeCurrentAtFin 6 (by decide) false≠nativeCurrentAtFin 6 (by decide) true := by
  rw [native_cut_six,native_cut_six]
  intro he
  have hi := congrFun (basisState_injective he) (4 : Fin 6)
  change (1 : Qubit)=0 at hi
  exact (by decide : (1 : Qubit)≠0) hi

theorem native_cut_four_energy (d : Bool) :
    numberEnergy (nativeCurrentAtFin 4 (by decide) d)=1 := by
  rw [native_cut_four,number_energy_basis]
  norm_num [numberCost,occupationNat,radiationWordFour,Fin.sum_univ_succ]

theorem native_cut_five_energy (d : Bool) :
    numberEnergy (nativeCurrentAtFin 5 (by decide) d)=if d then 1 else 2 := by
  rw [native_cut_five,number_energy_basis]
  cases d <;> norm_num [numberCost,occupationNat,radiationWordFive,Fin.sum_univ_succ]

theorem native_cut_six_energy (d : Bool) :
    numberEnergy (nativeCurrentAtFin 6 (by decide) d)=2 := by
  rw [native_cut_six,number_energy_basis]
  cases d <;> norm_num [numberCost,occupationNat,radiationWordSix,Fin.sum_univ_succ]

def nativePhysicalAtFin (d : Bool) (t : ℕ) : Density (Basis (Fin 6)) :=
  (retainedPhysical nativeOrder nativeSchedule (nativeInitial d) t).reindex (wireBasisEquiv nativeOrder)

theorem native_full_physical_word (d : Bool) (t : ℕ) (ht : 1≤t) :
    nativePhysicalAtFin d t=basisState (radiationWordSix d) := by
  rw [nativePhysicalAtFin,native_physical_return d t ht,basisState_reindex]
  congr 1
  funext i
  fin_cases i <;> cases d <;> rfl

/-- The common formation creates one background excitation. Thereafter BOTH
unknown source branches have total number energy two, including cuts4/5/6. -/
theorem native_total_number_after_formation (d : Bool) (t : ℕ) (ht : 1≤t) :
    numberEnergy (nativePhysicalAtFin d t)=2 := by
  rw [native_full_physical_word d t ht,number_energy_basis]
  cases d <;> norm_num [numberCost,occupationNat,radiationWordSix,Fin.sum_univ_succ]

def nativeFullDiaryReadout (ρ : Density (Basis (Fin 6))) : Bool :=
  decide ((ρ.matrix (radiationWordSix true) (radiationWordSix true)).re=1)

theorem native_full_diary_return (d : Bool) (t : ℕ) (ht : 1≤t) :
    nativeFullDiaryReadout (nativePhysicalAtFin d t)=d := by
  rw [native_full_physical_word d t ht]
  have hn : radiationWordSix false≠radiationWordSix true := by
    intro he
    have hi := congrFun he (4 : Fin 6)
    change (1 : Qubit)=0 at hi
    exact (by decide : (1 : Qubit)≠0) hi
  cases d <;> simp [nativeFullDiaryReadout,basisState,Density.pure,Matrix.vecMulVec,hn,Ne.symm hn]

/-- Pure spectra at every current cut are constant across diary branches.
The new number-energy packages do not repair the old spectral-H4 target. -/
theorem native_current_spectra_same (t : ℕ) (ht : t≤6) (ht1 : 1≤t) (d e : Bool) :
    (nativeCurrentAtFin t ht d).matrix.charpoly=(nativeCurrentAtFin t ht e).matrix.charpoly := by
  rw [native_current_basis_return t ht ht1 d,native_current_basis_return t ht ht1 e,
    basis_state_charpoly,basis_state_charpoly]

abbrev H4Host := EvaporationClock 2 × Bool
def actualCut (x : H4Host) : ℕ := 4+x.1.val
def actualCutBound (x : H4Host) : actualCut x≤6 := by
  have hx := x.1.isLt
  unfold actualCut
  omega

def nativeWindowState (x : H4Host) : Density (Basis (Fin (actualCut x))) :=
  nativeCurrentAtFin (actualCut x) (actualCutBound x) x.2

def nativeWindowNext (x : H4Host) : H4Host := scheduleMicroNext x
def originalHostEmbedding (x : H4Host) : EvaporationClock 6 × Bool :=
  (⟨actualCut x,by have := actualCutBound x; omega⟩,x.2)

/-- The three-window host does not introduce a fake absorbing cut5. Its
transition is the original actual cut4→5→6→6 schedule host. -/
theorem native_window_step (x : H4Host) :
    originalHostEmbedding (nativeWindowNext x)=scheduleMicroNext (originalHostEmbedding x) := by
  rcases x with ⟨t,d⟩
  fin_cases t <;> cases d <;> rfl

theorem native_window_energy (x : H4Host) :
    numberEnergy (nativeWindowState x)=if x.1.val=0 then 1 else if x.1.val=1 then (if x.2 then 1 else 2) else 2 := by
  rcases x with ⟨t,d⟩
  fin_cases t
  · exact native_cut_four_energy d
  · exact native_cut_five_energy d
  · exact native_cut_six_energy d

end SixBirdsBH.Dictionary.ThermalPackaging
