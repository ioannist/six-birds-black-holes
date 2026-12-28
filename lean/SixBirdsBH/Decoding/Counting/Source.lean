import SixBirdsBH.Decoding.Counting.NativeZero

/-! One ORIGINAL legal source and reached radiation carrier. The dynamics and
terminal cut stay fixed; reversible diary encoding uses p inverse, so the
actual diary is d(p x), not a target assigned after looking at output x.
The physical reindex encoders are total complete channels; no native circuit
compiler or encoding cost for all 24 permutations is claimed. -/
noncomputable section
open scoped BigOperators Matrix
namespace SixBirdsBH.Decoding.Counting.Source
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Decoding
open SixBirdsBH.Decoding.Counting.Core SixBirdsBH.Decoding.Counting.NativeZero

abbrev Physical := ClassicalWires Unit Unit (Fin 0)

def physicalWireChart : Physical ≃ Bool where
  toFun
    | .inl _ => false
    | .inr (.inl _) => true
    | .inr (.inr z) => Fin.elim0 z
  invFun b := if b then .inr (.inl ()) else .inl ()
  left_inv w := by
    rcases w with u | u | z
    · cases u; rfl
    · cases u; rfl
    · exact Fin.elim0 z
  right_inv b := by cases b <;> rfl

def bitOrder : Bool ≃ Fin 2 where
  toFun b := if b then 1 else 0
  invFun i := decide (i=1)
  left_inv b := by cases b <;> rfl
  right_inv i := by fin_cases i <;> rfl

def order : Physical ≃ Fin 2 := physicalWireChart.trans bitOrder

def idle : LegalSchedule order := ⟨fun _ => []⟩

theorem idle_matrix : idle.cumulative 2=1 := by
  rw [←idle.compiled_matrix 2,show idle.compiled 2=[] from rfl]
  rfl

/-- Original two emitted wires, no interior/environment access. -/
def radiation (x : Fin 4) : Density (Basis Bool) :=
  (terminalClassicalRadiation idle (fun _ => bit0 x) (fun _ => bit1 x)).reindex
    (wireBasisEquiv physicalWireChart)

theorem original_source_basis_return (x : Fin 4) : radiation x=basisState (catalogWord x) := by
  unfold radiation
  rw [terminal_classical_radiation_return]
  have hi : (classicalConditioned (Z:=Fin 0) (fun _ : Unit => bit0 x)
      (fun _ : Unit => bit1 x)).encode (idle.cumulative 2) (idle.cumulative_isClifford 2).1=
      classicalConditioned (Z:=Fin 0) (fun _ : Unit => bit0 x) (fun _ : Unit => bit1 x) := by
    apply density_ext
    simp [Density.encode,idle_matrix]
  rw [hi,classicalConditioned,basisState_reindex]
  apply congrArg basisState
  funext w
  cases w <;> rfl

/-- The source catalog chart is a genuine bijection, independently of labels. -/
def catalogChart : Fin 4 ≃ Basis Bool := Equiv.ofBijective catalogWord actual_catalog_bijective

/-- Encoding uses p inverse; physical output x retains target d(p x). -/
def encoder (p : Label) : Basis Bool ≃ Basis Bool :=
  (catalogChart.symm.trans p.symm).trans catalogChart

def encodedRadiation (p : Label) (z : Fin 4) : Density (Basis Bool) :=
  (reindexFamily (encoder p)).apply (radiation z)

theorem actual_encoded_source_return (p : Label) (z : Fin 4) :
    encodedRadiation p z=basisState (catalogWord (p.symm z)) := by
  rw [encodedRadiation,original_source_basis_return,
    SixBirdsBH.Access.IslandGrowth.reindex_basis_return]
  apply congrArg basisState
  exact congrArg catalogChart (by simp [encoder,catalogChart])

theorem same_reached_radiation_family (p : Label) (x : Fin 4) :
    ∃ z : Fin 4, encodedRadiation p z=radiation x := by
  refine ⟨p x,?_⟩
  rw [actual_encoded_source_return,p.symm_apply_apply,original_source_basis_return]

theorem actual_original_diary_target (p : Label) (z : Fin 4) :
    permTarget p (p.symm z)=bit0 z := by simp [permTarget]

/-- Specified member of the SAME source family: CNOT's catalog permutation. -/
def parityLabel : Label := Equiv.swap 0 2

theorem parity_label_target : permTarget parityLabel=parity := by decide +kernel

/-- The actual native zero-budget class fails on this actual source encoding,
uniformly over all four original diary/formation catalog labels. -/
theorem original_parity_source_zero_failure (c : QuantumCode Bool Unit 0 0) :
    ¬∀ z : Fin 4, quantumCodeRun c ((basisState (zeroWord Unit)).tensor (encodedRadiation parityLabel z))=
      basisState (zeroWord Unit,flagWord (fun _ : Unit => bit0 z)) := by
  intro hs
  apply actual_native_parity_zero_failure c
  intro x
  have h := hs (parityLabel x)
  rw [actual_encoded_source_return,parityLabel.symm_apply_apply,basisState_tensor] at h
  rw [show bit0 (parityLabel x)=parity x from congrFun parity_label_target x] at h
  exact h

#print axioms idle_matrix
#print axioms original_source_basis_return
#print axioms actual_encoded_source_return
#print axioms same_reached_radiation_family
#print axioms actual_original_diary_target
#print axioms parity_label_target
#print axioms original_parity_source_zero_failure
end SixBirdsBH.Decoding.Counting.Source
