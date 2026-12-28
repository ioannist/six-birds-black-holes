import SixBirdsBH.Closure.SourceIndependence.RainbowFive
import SixBirdsBH.Recovery.InputKernel.Decision
import SixBirdsBH.Closure.Translation.Recovery

/-! Literal tagged original n5 source and ORIGINAL recovery predicates.
The success/minimum computations below use the accepted input-kernel return,
not an inference from the entropy path or a numeric marginal surrogate. -/
noncomputable section
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Closure.SourceIndependence.RainbowFiveOriginal
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Access
  SixBirdsBH.Recovery SixBirdsBH.Decoding SixBirdsBH.Prediction
open SixBirdsBH.Evaporation.CanonicalPreparation
open SixBirdsBH.Evaporation.OriginalCircuitReturn
open SixBirdsBH.Recovery.InputKernel SixBirdsBH.Recovery.InputKernel.Decision

set_option maxHeartbeats 8000000
set_option maxRecDepth 50000
attribute [local instance] Classical.propDecidable

abbrev Physical := ClassicalWires (Fin 1) (Fin 0) (Fin 4)
def coord : Physical ≃ Fin 5 := physicalChart 5 1 0 (by decide)
def order : Physical ≃ Fin 5 := coord.trans RainbowFive.order
def word : List (CliffordGate Physical) :=
  RainbowFive.word.map (CliffordGate.map coord.symm.toEmbedding)
def schedule : LegalSchedule order := firstSchedule order word
def diary : Physical := .inl 0
def formation : Fin 0 → Bool := fun q=>(0:ℕ).testBit q.val
def diaryFlags (d : Fin 2) : Fin 1 → Bool := fun q=>d.val.testBit q.val

theorem actual_order :
    order diary=2 ∧ order (.inr (.inr 0))=0 ∧ order (.inr (.inr 1))=1 ∧
      order (.inr (.inr 2))=3 ∧ order (.inr (.inr 3))=4 := by decide

theorem compiled_literal (c : EvaporationClock 5) :
    schedule.compiled c.val=if c.val=0 then [] else word := by
  by_cases hc : c.val=0
  · simp [hc,LegalSchedule.compiled]
  · rw [if_neg hc]
    exact first_schedule_compiled_positive order word (by decide) c.val (by omega)

def chosenInterior (c : EvaporationClock 5) : Finset Physical :=
  if c.val≤2 then {diary} else ∅

theorem chosen_legal (c : EvaporationClock 5) :
    LegalInterior (order:=order) c (chosenInterior c) := by
  unfold chosenInterior
  split_ifs with hc
  · intro p hp
    have he : p=diary := Finset.mem_singleton.mp hp
    subst p
    change c.val≤2
    exact hc
  · intro p hp
    simp at hp

theorem chosen_card (c : EvaporationClock 5) :
    (chosenInterior c).card=if c.val≤2 then 1 else 0 := by
  unfold chosenInterior
  split_ifs <;> simp

/-- Exact binary-Pauli kernel criterion on the literal ORIGINAL tagged word. -/
theorem chosen_quantum_check (c : EvaporationClock 5) :
    checkNoBadQ (schedule.compiled c.val) (accessSet (order:=order) c (chosenInterior c))=true := by
  rw [compiled_literal]
  fin_cases c <;> decide

theorem chosen_classical_check (c : EvaporationClock 5) :
    checkNoBadC (schedule.compiled c.val) (accessSet (order:=order) c (chosenInterior c))=true := by
  apply (checkNoBadC_true _ _).mpr
  exact noBadQ_implies_noBadC _ _ ((checkNoBadQ_true _ _).mp (chosen_quantum_check c))

/-- ALL zero-interior classical candidates fail before the actual diary release. -/
theorem early_classical_empty_check (c : EvaporationClock 5) (hc : c.val≤2) :
    checkNoBadC (schedule.compiled c.val) (accessSet (order:=order) c ∅)=false := by
  rw [compiled_literal]
  fin_cases c
  · decide
  · decide
  · decide
  · norm_num at hc
  · norm_num at hc
  · norm_num at hc

theorem early_quantum_empty_check (c : EvaporationClock 5) (hc : c.val≤2) :
    checkNoBadQ (schedule.compiled c.val) (accessSet (order:=order) c ∅)=false := by
  apply (checkNoBadQ_false _ _).mpr
  intro h
  exact ((checkNoBadC_false _ _).mp (early_classical_empty_check c hc))
    (noBadQ_implies_noBadC _ _ h)

private theorem all_smaller_classical (c : EvaporationClock 5)
    (K : Finset Physical) (_hK : LegalInterior (order:=order) c K)
    (hcard : K.card<(chosenInterior c).card) :
    checkNoBadC (schedule.compiled c.val) (accessSet (order:=order) c K)=false := by
  by_cases hc : c.val≤2
  · have hz : K.card=0 := by rw [chosen_card,if_pos hc] at hcard; omega
    have he : K=∅ := Finset.card_eq_zero.mp hz
    subst K
    exact early_classical_empty_check c hc
  · rw [chosen_card,if_neg hc] at hcard
    omega

private theorem all_smaller_quantum (c : EvaporationClock 5)
    (K : Finset Physical) (hK : LegalInterior (order:=order) c K)
    (hcard : K.card<(chosenInterior c).card) :
    checkNoBadQ (schedule.compiled c.val) (accessSet (order:=order) c K)=false := by
  apply (checkNoBadQ_false _ _).mpr
  intro h
  exact ((checkNoBadC_false _ _).mp (all_smaller_classical c K hK hcard))
    (noBadQ_implies_noBadC _ _ h)

/-- Direct ORIGINAL descriptive, uniform classical POVM, and coherent minima. -/
theorem original_budgets (c : EvaporationClock 5) :
    descriptiveBudget schedule c=(if c.val≤2 then 1 else 0) ∧
    operationalBudget schedule c=(if c.val≤2 then 1 else 0) ∧
    coherentBudget schedule c=(if c.val≤2 then 1 else 0) := by
  have hC := original_classical_minimum schedule c (chosenInterior c)
    (chosen_legal c) (chosen_classical_check c) (all_smaller_classical c)
  have hQ := original_coherent_minimum schedule c (chosenInterior c)
    (chosen_legal c) (chosen_quantum_check c) (all_smaller_quantum c)
  rw [chosen_card] at hC hQ
  exact ⟨hC.1,hC.2,hQ⟩

theorem original_budgets_early (c : EvaporationClock 5) (hc : c.val≤2) :
    descriptiveBudget schedule c=1 ∧ operationalBudget schedule c=1 ∧ coherentBudget schedule c=1 := by
  simpa only [if_pos hc] using original_budgets c

theorem original_budgets_late (c : EvaporationClock 5) (hc : 3≤c.val) :
    descriptiveBudget schedule c=0 ∧ operationalBudget schedule c=0 ∧ coherentBudget schedule c=0 := by
  simpa only [if_neg (show ¬c.val≤2 by omega)] using original_budgets c

section SourceTransport
variable {E V : Type*} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]

def fullChart (e : E ≃ V) : (Basis Physical × Basis E) ≃ (Basis (Fin 5) × Basis V) :=
  Equiv.prodCongr (wireBasisEquiv coord) (wireBasisEquiv e)

/-- Independent full operator transport; no input-source symmetry is used. -/
theorem cumulative_transport (t : ℕ) :
    relocate (wireBasisEquiv coord) (schedule.cumulative t)=RainbowFive.schedule.cumulative t := by
  cases t with
  | zero => simp [LegalSchedule.cumulative,relocate_one]
  | succ t =>
    rw [← LegalSchedule.compiled_matrix,← LegalSchedule.compiled_matrix]
    change relocate (wireBasisEquiv coord)
      (cliffordCircuitMatrix ((firstSchedule order word).compiled (t+1))) =
      cliffordCircuitMatrix ((firstSchedule RainbowFive.order RainbowFive.word).compiled (t+1))
    rw [first_schedule_compiled_positive order word (by decide) (t+1) (by omega),
      first_schedule_compiled_positive RainbowFive.order RainbowFive.word (by decide) (t+1) (by omega)]
    rw [word,cliffordWord_map_equiv]
    change relocate (wireBasisEquiv coord)
      (relocate (wireBasisEquiv coord).symm (cliffordCircuitMatrix RainbowFive.word))=_
    exact relocate_inverse _ _

theorem full_operator_transport (e : E ≃ V) (t : ℕ) :
    relocate (fullChart e) (schedule.cumulative t ⊗ₖ (1 : CMatrix (Basis E) _))=
      RainbowFive.schedule.cumulative t ⊗ₖ (1 : CMatrix (Basis V) _) := by
  ext ⟨p,a⟩ ⟨q,b⟩
  have h := congrArg (fun M : CMatrix (Basis (Fin 5)) _=>M p q) (cumulative_transport t)
  change schedule.cumulative t ((wireBasisEquiv coord).symm p) ((wireBasisEquiv coord).symm q)=_ at h
  simp [fullChart,relocate,Matrix.kronecker_apply,Matrix.one_apply,
    (wireBasisEquiv e).symm.injective.eq_iff,h]

/-- Every original reference/environment block, at ALL clocks including0/terminal. -/
theorem state_transport (e : E ≃ V) (rho : Density (Basis Physical × Basis E)) (t : ℕ) :
    (schedule.state rho t).reindex (fullChart e)=
      RainbowFive.schedule.state (rho.reindex (fullChart e)) t := by
  rw [LegalSchedule.state,density_reindex_encode,LegalSchedule.state]
  apply density_ext
  simp only [Density.encode]
  rw [full_operator_transport]

end SourceTransport

/-- Both original classical diary words, with the true trivial external factor. -/
theorem classical_initial_transport (d : Fin 2) :
    (classicalScheduleInitial (Z:=Fin 4) (diaryFlags d) formation).reindex
      (fullChart (Equiv.refl (Fin 0))) = RainbowFive.classicalInput d := by
  unfold classicalScheduleInitial classicalConditioned RainbowFive.classicalInput
    OriginalCircuitReturn.classicalInput originalClassical productSource
  unfold classicalConditioned
  rw [basisState_tensor]
  simp only [basisState_reindex]
  congr 1
  apply Prod.ext
  · funext q
    fin_cases d <;> fin_cases q <;> rfl
  · funext q
    exact Fin.elim0 q

/-- Conditioned quantum primary source, retaining the ORIGINAL Ref wire. -/
theorem quantum_initial_transport :
    (quantumScheduleInitial (D:=Fin 1) (Z:=Fin 4) formation).reindex
      (fullChart (Equiv.refl (Fin 1))) = RainbowFive.quantumInput := by
  unfold quantumScheduleInitial RainbowFive.quantumInput OriginalCircuitReturn.quantumInput
    originalQuantum productSource
  simp only [density_reindex_trans]
  congr 1
  apply Equiv.ext
  intro p
  apply Prod.ext
  · funext q
    fin_cases q <;> rfl
  · funext q
    fin_cases q <;> rfl

def environmentChart : (Fin 1 ⊕ Fin 0) ≃ Fin 1 where
  toFun := Sum.elim id Fin.elim0
  invFun := Sum.inl
  left_inv q := by rcases q with q | q; rfl; exact Fin.elim0 q
  right_inv _ := rfl

/-- Actual FULL formation purification; the original E_F has zero wires here. -/
theorem coherent_initial_transport :
    (coherentInitial (D:=Fin 1) (F:=Fin 0) (Z:=Fin 4)).reindex
      (fullChart environmentChart) = RainbowFive.quantumInput := by
  have hpurified :
      (coherentInitial (D:=Fin 1) (F:=Fin 0) (Z:=Fin 4)).reindex
        (fullChart environmentChart) =
      productSource (n:=5) (e:=1) (N:=6) rfl (originalQuantumPurified 5 1 0 (by decide)) := by
    unfold coherentInitial productSource originalQuantumPurified
    simp only [density_reindex_trans]
    congr 1
    apply Equiv.ext
    intro p
    apply Prod.ext
    · funext q
      fin_cases q <;> rfl
    · funext q
      fin_cases q <;> rfl
  have hp : originalQuantumPurified 5 1 0 (by decide)=originalQuantum 5 1 0 (by decide) 0 := by
    unfold originalQuantumPurified originalQuantum
    rw [← numericQuantumPurified_density,← numericQuantum_density]
    rfl
  rw [hpurified,hp]
  rfl

theorem classical_state_transport (d : Fin 2) (t : ℕ) :
    (schedule.state (classicalScheduleInitial (Z:=Fin 4) (diaryFlags d) formation) t).reindex
      (fullChart (Equiv.refl (Fin 0))) = RainbowFive.schedule.state (RainbowFive.classicalInput d) t := by
  rw [state_transport,classical_initial_transport]

theorem quantum_state_transport (t : ℕ) :
    (schedule.state (quantumScheduleInitial (D:=Fin 1) (Z:=Fin 4) formation) t).reindex
      (fullChart (Equiv.refl (Fin 1))) = RainbowFive.schedule.state RainbowFive.quantumInput t := by
  rw [state_transport,quantum_initial_transport]

theorem coherent_state_transport (t : ℕ) :
    (schedule.state (coherentInitial (D:=Fin 1) (F:=Fin 0) (Z:=Fin 4)) t).reindex
      (fullChart environmentChart) = RainbowFive.schedule.state RainbowFive.quantumInput t := by
  rw [state_transport,coherent_initial_transport]

/-- Every original diary/formation word is covered, not a selected subcatalog. -/
theorem original_flags_covered (d : Fin 1 → Bool) (f : Fin 0 → Bool) :
    ∃ i : Fin 2, diaryFlags i=d ∧ formation=f := by
  have hf : formation=f := by funext q; exact Fin.elim0 q
  cases hd : d 0
  · refine ⟨0,?_,hf⟩
    funext q
    fin_cases q
    exact hd.symm
  · refine ⟨1,?_,hf⟩
    funext q
    fin_cases q
    exact hd.symm

def radiationChart (t : ℕ) : Radiation order t ≃ Radiation RainbowFive.order t where
  toFun p := ⟨coord p.val,p.property⟩
  invFun p := ⟨coord.symm p.val,by simpa [order] using p.property⟩
  left_inv p := by apply Subtype.ext; simp
  right_inv p := by apply Subtype.ext; simp

def holeChart (t : ℕ) : Hole order t ≃ Hole RainbowFive.order t where
  toFun p := ⟨coord p.val,p.property⟩
  invFun p := ⟨coord.symm p.val,by simpa [order] using p.property⟩
  left_inv p := by apply Subtype.ext; simp
  right_inv p := by apply Subtype.ext; simp

section CutTransport
variable {E V : Type*} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]

def cutChart (e : E ≃ V) (t : ℕ) :=
  Equiv.prodCongr (wireBasisEquiv (radiationChart t))
    (Equiv.prodCongr (wireBasisEquiv (holeChart t)) (wireBasisEquiv e))

theorem full_cut_diagram (e : E ≃ V) (t : ℕ) :
    (fullChart e).trans (LegalSchedule.chart RainbowFive.order t)=
      (LegalSchedule.chart order t).trans (cutChart e t) := by
  apply Equiv.ext
  intro p
  apply Prod.ext
  · funext q
    rfl
  · apply Prod.ext <;> funext q <;> rfl

theorem atCut_transport (e : E ≃ V) (rho : Density (Basis Physical × Basis E)) (t : ℕ) :
    RainbowFive.schedule.atCut (rho.reindex (fullChart e)) t=
      (schedule.atCut rho t).reindex (cutChart e t) := by
  unfold LegalSchedule.atCut
  rw [← state_transport,density_reindex_trans,full_cut_diagram,← density_reindex_trans]

theorem entropy_transport (e : E ≃ V) (rho : Density (Basis Physical × Basis E)) (t : ℕ) :
    schedule.entropy rho t=RainbowFive.schedule.entropy (rho.reindex (fullChart e)) t := by
  unfold LegalSchedule.entropy
  rw [atCut_transport]
  unfold cutChart
  rw [density_marginal_reindex_prod,renyiTwoBits_reindex]

end CutTransport

/-- Typed ORIGINAL entropy return; recovery minima above did not use this theorem. -/
theorem classical_entropy (d : Fin 2) (c : EvaporationClock 5) :
    schedule.entropy (classicalScheduleInitial (Z:=Fin 4) (diaryFlags d) formation) c.val=
      (![0,1,2,2,1,0] c : ℕ) := by
  rw [entropy_transport (Equiv.refl (Fin 0)),classical_initial_transport]
  exact RainbowFive.classical_entropy d c

theorem quantum_entropy (c : EvaporationClock 5) :
    schedule.entropy (quantumScheduleInitial (D:=Fin 1) (Z:=Fin 4) formation) c.val=
      (![0,1,2,3,2,1] c : ℕ) := by
  rw [entropy_transport (Equiv.refl (Fin 1)),quantum_initial_transport]
  exact RainbowFive.quantum_entropy c

theorem coherent_entropy (c : EvaporationClock 5) :
    schedule.entropy (coherentInitial (D:=Fin 1) (F:=Fin 0) (Z:=Fin 4)) c.val=
      (![0,1,2,3,2,1] c : ℕ) := by
  rw [entropy_transport environmentChart,coherent_initial_transport]
  exact RainbowFive.quantum_entropy c

theorem classical_path (d : Fin 2) (c : EvaporationClock 5) :
    entropyIndex 5 (schedule.entropy
      (classicalScheduleInitial (Z:=Fin 4) (diaryFlags d) formation) c.val)=
      RainbowFive.classicalPath d c := by
  unfold RainbowFive.classicalPath
  rw [entropy_transport (Equiv.refl (Fin 0)),classical_initial_transport]

theorem quantum_path (c : EvaporationClock 5) :
    entropyIndex 5 (schedule.entropy
      (quantumScheduleInitial (D:=Fin 1) (Z:=Fin 4) formation) c.val)=
      RainbowFive.quantumPath () c := by
  unfold RainbowFive.quantumPath
  rw [entropy_transport (Equiv.refl (Fin 1)),quantum_initial_transport]

#print axioms actual_order
#print axioms compiled_literal
#print axioms chosen_legal
#print axioms chosen_card
#print axioms chosen_quantum_check
#print axioms chosen_classical_check
#print axioms early_classical_empty_check
#print axioms early_quantum_empty_check
#print axioms original_budgets
#print axioms original_budgets_early
#print axioms original_budgets_late
#print axioms cumulative_transport
#print axioms full_operator_transport
#print axioms state_transport
#print axioms classical_initial_transport
#print axioms quantum_initial_transport
#print axioms coherent_initial_transport
#print axioms classical_state_transport
#print axioms quantum_state_transport
#print axioms coherent_state_transport
#print axioms original_flags_covered
#print axioms full_cut_diagram
#print axioms atCut_transport
#print axioms entropy_transport
#print axioms classical_entropy
#print axioms quantum_entropy
#print axioms coherent_entropy
#print axioms classical_path
#print axioms quantum_path

end SixBirdsBH.Closure.SourceIndependence.RainbowFiveOriginal
