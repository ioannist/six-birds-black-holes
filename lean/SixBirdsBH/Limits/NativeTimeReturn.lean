import SixBirdsBH.Limits.NativeBudgetReturn
import SixBirdsBH.Recovery.CoherentInitial

/-!
The isolated native clock-zero budgets and actual first zero-budget clocks.
Initial semantics are transferred to the accepted initial Clifford source;
positive clocks use the concrete native polynomial good-event return.
-/

noncomputable section
open scoped BigOperators Matrix Kronecker

namespace SixBirdsBH.Limits.NativeTimeReturn
attribute [local instance] Classical.propDecidable
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
open SixBirdsBH.Limits.NativeWordSource SixBirdsBH.Limits.NativeCoherentClassical

variable {D F Z : Type*} [Fintype D] [DecidableEq D]
  [Fintype F] [DecidableEq F] [Fintype Z] [DecidableEq Z]
variable {n : ℕ} {order : ClassicalWires D F Z ≃ Fin (n+1)}

/-- A legal comparison carrier is used only at clock zero, before any gates. -/
def initialComparison (order : ClassicalWires D F Z ≃ Fin (n+1)) : LegalSchedule order :=
  ⟨fun _ => []⟩

theorem initial_classical_cut (S : NativeSchedule order) (C : LegalSchedule order)
    (J : Finset (ClassicalWires D F Z)) (d : D → Bool) (f : F → Bool) :
    classicalCut (S.prefixMatrix 0) (S.prefix_isometry 0)
      (accessSet (order:=order) (0 : EvaporationClock (n+1)) J) d f =
        classicalAccessDensity C (0 : EvaporationClock (n+1)) J d f := by
  rw [classical_initial_access, accessSet_initial]
  change SixBirdsBH.Limits.NativeSwapWitness.physicalMarginal J
    ((basisState (flagWord (classicalFlags (Z:=Z) d f))).encode
      (S.prefixMatrix 0) (S.prefix_isometry 0)) = _
  have he : (basisState (flagWord (classicalFlags (Z:=Z) d f))).encode
      (S.prefixMatrix 0) (S.prefix_isometry 0) =
        basisState (flagWord (classicalFlags (Z:=Z) d f)) := by
    apply density_ext
    simp [Density.encode, S.zero_prefix]
  rw [he, SixBirdsBH.Limits.NativeSwapWitness.physicalMarginal_basis]
  rfl

theorem initial_coherent_state (S : NativeSchedule order) (C : LegalSchedule order)
    (J : Finset (ClassicalWires D F Z)) :
    coherentState (S.prefixMatrix 0) (S.prefix_isometry 0)
      (accessSet (order:=order) (0 : EvaporationClock (n+1)) J) =
        coherentScheduleState C (0 : EvaporationClock (n+1)) J := by
  have he : physicalEvolution (S.prefixMatrix 0) (S.prefix_isometry 0)
      (coherentInitial (D:=D) (F:=F) (Z:=Z)) =
        C.state (coherentInitial (D:=D) (F:=F) (Z:=Z)) 0 := by
    rw [schedule_state_zero]
    apply density_ext
    simp [physicalEvolution, Density.encode, S.zero_prefix, Matrix.one_kronecker_one]
  simpa only [coherentState, coherentScheduleState, Fin.val_zero, he]

theorem initial_descriptive_iff (S : NativeSchedule order) (C : LegalSchedule order)
    (J : Finset (ClassicalWires D F Z)) :
    NativeBudgetReturn.Descriptive S (0 : EvaporationClock (n+1)) J ↔
      ClassicalDescriptive C (0 : EvaporationClock (n+1)) J := by
  change DescriptiveRecovery
    (fun l : (D → Bool) × (F → Bool) => classicalCut (S.prefixMatrix 0)
      (S.prefix_isometry 0) (accessSet (order:=order) (0 : EvaporationClock (n+1)) J) l.1 l.2)
    Prod.fst ↔ ClassicalDescriptive C (0 : EvaporationClock (n+1)) J
  simp only [initial_classical_cut S C]

theorem initial_classical_iff (S : NativeSchedule order) (C : LegalSchedule order)
    (J : Finset (ClassicalWires D F Z)) :
    NativeBudgetReturn.Classical S (0 : EvaporationClock (n+1)) J ↔
      ClassicalOperational C (0 : EvaporationClock (n+1)) J := by
  change OperationalClassicalRecovery
    (fun l : (D → Bool) × (F → Bool) => classicalCut (S.prefixMatrix 0)
      (S.prefix_isometry 0) (accessSet (order:=order) (0 : EvaporationClock (n+1)) J) l.1 l.2)
    Prod.fst ↔ ClassicalOperational C (0 : EvaporationClock (n+1)) J
  simp only [initial_classical_cut S C]

theorem initial_coherent_iff (S : NativeSchedule order) (C : LegalSchedule order)
    (J : Finset (ClassicalWires D F Z)) :
    NativeBudgetReturn.Coherent S (0 : EvaporationClock (n+1)) J ↔
      CoherentSuccess C (0 : EvaporationClock (n+1)) J := by
  change Decoupled (coherentState (S.prefixMatrix 0) (S.prefix_isometry 0)
    (accessSet (order:=order) (0 : EvaporationClock (n+1)) J)) ↔ _
  rw [initial_coherent_state S C]

/-- Every actual legal interior subset and its cardinality is preserved. -/
theorem initial_descriptiveAtBudget_iff (S : NativeSchedule order) (C : LegalSchedule order) (b : ℕ) :
    NativeBudgetReturn.DescriptiveAtBudget S (0 : EvaporationClock (n+1)) b ↔
      DescriptiveAtBudget C (0 : EvaporationClock (n+1)) b := by
  simp only [NativeBudgetReturn.DescriptiveAtBudget, DescriptiveAtBudget, initial_descriptive_iff S C]

theorem initial_classicalAtBudget_iff (S : NativeSchedule order) (C : LegalSchedule order) (b : ℕ) :
    NativeBudgetReturn.ClassicalAtBudget S (0 : EvaporationClock (n+1)) b ↔
      OperationalAtBudget C (0 : EvaporationClock (n+1)) b := by
  simp only [NativeBudgetReturn.ClassicalAtBudget, OperationalAtBudget, initial_classical_iff S C]

theorem initial_coherentAtBudget_iff (S : NativeSchedule order) (C : LegalSchedule order) (b : ℕ) :
    NativeBudgetReturn.CoherentAtBudget S (0 : EvaporationClock (n+1)) b ↔
      CoherentAtBudget C (0 : EvaporationClock (n+1)) b := by
  simp only [NativeBudgetReturn.CoherentAtBudget, CoherentAtBudget, initial_coherent_iff S C]

theorem native_descriptiveBudget_initial (S : NativeSchedule order) :
    NativeBudgetReturn.descriptiveBudget S (0 : EvaporationClock (n+1)) = Fintype.card D := by
  let C := initialComparison order
  have he : NativeBudgetReturn.descriptiveBudget S (0 : EvaporationClock (n+1)) =
      descriptiveBudget C (0 : EvaporationClock (n+1)) := by
    unfold NativeBudgetReturn.descriptiveBudget descriptiveBudget
    apply Nat.find_congr'
    intro b
    exact initial_descriptiveAtBudget_iff S C b
  rw [he]
  exact descriptiveBudget_initial C

theorem native_classicalBudget_initial (S : NativeSchedule order) :
    NativeBudgetReturn.classicalBudget S (0 : EvaporationClock (n+1)) = Fintype.card D := by
  let C := initialComparison order
  have he : NativeBudgetReturn.classicalBudget S (0 : EvaporationClock (n+1)) =
      operationalBudget C (0 : EvaporationClock (n+1)) := by
    unfold NativeBudgetReturn.classicalBudget operationalBudget
    apply Nat.find_congr'
    intro b
    exact initial_classicalAtBudget_iff S C b
  rw [he]
  exact operationalBudget_initial C

theorem native_coherentBudget_initial (S : NativeSchedule order) :
    NativeBudgetReturn.coherentBudget S (0 : EvaporationClock (n+1)) = Fintype.card D := by
  let C := initialComparison order
  have he : NativeBudgetReturn.coherentBudget S (0 : EvaporationClock (n+1)) =
      coherentBudget C (0 : EvaporationClock (n+1)) := by
    unfold NativeBudgetReturn.coherentBudget coherentBudget
    apply Nat.find_congr'
    intro b
    exact initial_coherentAtBudget_iff S C b
  rw [he]
  exact coherentBudget_initial C

theorem native_initial_budget_profile (S : NativeSchedule order) :
    NativeBudgetReturn.descriptiveBudget S (0 : EvaporationClock (n+1)) = Fintype.card D ∧
    NativeBudgetReturn.classicalBudget S (0 : EvaporationClock (n+1)) = Fintype.card D ∧
    NativeBudgetReturn.coherentBudget S (0 : EvaporationClock (n+1)) = Fintype.card D :=
  ⟨native_descriptiveBudget_initial S, native_classicalBudget_initial S,
    native_coherentBudget_initial S⟩

theorem native_terminal_budgets (S : NativeSchedule order) :
    NativeBudgetReturn.descriptiveBudget S (terminalClock (n+1)) = 0 ∧
    NativeBudgetReturn.classicalBudget S (terminalClock (n+1)) = 0 ∧
    NativeBudgetReturn.coherentBudget S (terminalClock (n+1)) = 0 := by
  have hc : (interiorSet (order:=order) (terminalClock (n+1))).card = 0 := by
    rw [interiorSet_card]
    simp [terminalClock]
  constructor
  · apply Nat.eq_zero_of_le_zero
    apply Nat.find_min'
    exact ⟨_, interiorSet_legal _, hc, NativeBudgetReturn.schedule_descriptive_full S _⟩
  constructor
  · apply Nat.eq_zero_of_le_zero
    apply Nat.find_min'
    exact ⟨_, interiorSet_legal _, hc, NativeBudgetReturn.schedule_classical_full S _⟩
  · apply Nat.eq_zero_of_le_zero
    apply Nat.find_min'
    exact ⟨_, interiorSet_legal _, hc, NativeBudgetReturn.schedule_coherent_full S _⟩

/-- A natural time is admitted only through an actual evaporation clock. -/
def ZeroAt (B : EvaporationClock (n+1) → ℕ) (t : ℕ) : Prop :=
  ∃ c : EvaporationClock (n+1), c.val=t ∧ B c=0

theorem zeroAt_exists (B : EvaporationClock (n+1) → ℕ) (h : ∃ c, B c=0) :
    ∃ t, ZeroAt B t := by
  obtain ⟨c,hc⟩ := h
  exact ⟨c.val,c,rfl,hc⟩

def firstZero (B : EvaporationClock (n+1) → ℕ) (h : ∃ c, B c=0) : ℕ :=
  Nat.find (zeroAt_exists B h)

theorem firstZero_spec (B : EvaporationClock (n+1) → ℕ) (h : ∃ c, B c=0) :
    ZeroAt B (firstZero B h) := Nat.find_spec (zeroAt_exists B h)

theorem firstZero_le (B : EvaporationClock (n+1) → ℕ) (h : ∃ c, B c=0)
    (c : EvaporationClock (n+1)) (hc : B c=0) : firstZero B h ≤ c.val :=
  Nat.find_min' _ ⟨c,rfl,hc⟩

def descriptiveCollapse (S : NativeSchedule order) : ℕ :=
  firstZero (NativeBudgetReturn.descriptiveBudget S)
    ⟨terminalClock (n+1),(native_terminal_budgets S).1⟩

def classicalCollapse (S : NativeSchedule order) : ℕ :=
  firstZero (NativeBudgetReturn.classicalBudget S)
    ⟨terminalClock (n+1),(native_terminal_budgets S).2.1⟩

def coherentCollapse (S : NativeSchedule order) : ℕ :=
  firstZero (NativeBudgetReturn.coherentBudget S)
    ⟨terminalClock (n+1),(native_terminal_budgets S).2.2⟩

variable [Nonempty D]

theorem good_descriptive_zero_iff {L : ℕ} {depth : Fin n → ℕ}
    (h : NativeHistory order L depth) (d0 d1 : D → Bool) (f0 : F → Bool)
    (hg : NativeBudgetReturn.GoodEvent h d0 d1 f0) (c : EvaporationClock (n+1)) :
    NativeBudgetReturn.descriptiveBudget (nativeSampledSchedule order h) c = 0 ↔ 0 < c.val := by
  by_cases hc : c.val=0
  · have he : c=(0 : EvaporationClock (n+1)) := Fin.ext hc
    subst c
    rw [native_descriptiveBudget_initial]
    have hm := Fintype.card_pos (α:=D)
    simp only [Fin.val_zero]
    omega
  · have hp : 0 < c.val := Nat.pos_of_ne_zero hc
    rw [NativeBudgetReturn.good_descriptiveBudget h d0 d1 f0 hg c hp]
    exact ⟨fun _ => hp, fun _ => rfl⟩

theorem good_classical_zero_iff {L : ℕ} {depth : Fin n → ℕ}
    (h : NativeHistory order L depth) (d0 d1 : D → Bool) (f0 : F → Bool)
    (hne : d0≠d1) (hg : NativeBudgetReturn.GoodEvent h d0 d1 f0)
    (c : EvaporationClock (n+1)) :
    NativeBudgetReturn.classicalBudget (nativeSampledSchedule order h) c = 0 ↔ c.val=n+1 := by
  by_cases hc : c.val=0
  · have he : c=(0 : EvaporationClock (n+1)) := Fin.ext hc
    subst c
    rw [native_classicalBudget_initial]
    have hm := Fintype.card_pos (α:=D)
    simp only [Fin.val_zero]
    omega
  · rw [NativeBudgetReturn.good_classicalBudget h d0 d1 f0 hne hg c (Nat.pos_of_ne_zero hc)]
    have ht := c.isLt
    omega

theorem good_coherent_zero_iff {L : ℕ} {depth : Fin n → ℕ}
    (h : NativeHistory order L depth) (d0 d1 : D → Bool) (f0 : F → Bool)
    (hne : d0≠d1) (hg : NativeBudgetReturn.GoodEvent h d0 d1 f0)
    (c : EvaporationClock (n+1)) :
    NativeBudgetReturn.coherentBudget (nativeSampledSchedule order h) c = 0 ↔ c.val=n+1 := by
  by_cases hc : c.val=0
  · have he : c=(0 : EvaporationClock (n+1)) := Fin.ext hc
    subst c
    rw [native_coherentBudget_initial]
    have hm := Fintype.card_pos (α:=D)
    simp only [Fin.val_zero]
    omega
  · rw [NativeBudgetReturn.good_coherentBudget h d0 d1 f0 hne hg c (Nat.pos_of_ne_zero hc)]
    have ht := c.isLt
    omega

theorem good_descriptiveCollapse {L : ℕ} {depth : Fin n → ℕ}
    (h : NativeHistory order L depth) (d0 d1 : D → Bool) (f0 : F → Bool)
    (hg : NativeBudgetReturn.GoodEvent h d0 d1 f0) :
    descriptiveCollapse (nativeSampledSchedule order h) = 1 := by
  let S := nativeSampledSchedule order h
  change descriptiveCollapse S = 1
  let c1 : EvaporationClock (n+1) := ⟨1,by omega⟩
  have h1 : NativeBudgetReturn.descriptiveBudget S c1=0 :=
    (good_descriptive_zero_iff h d0 d1 f0 hg c1).mpr (by simp [c1])
  have hu : descriptiveCollapse S ≤ 1 :=
    firstZero_le _ _ c1 h1
  change descriptiveCollapse S ≤ 1 at hu
  obtain ⟨c,hc,hz⟩ := firstZero_spec (NativeBudgetReturn.descriptiveBudget S)
    ⟨terminalClock (n+1),(native_terminal_budgets S).1⟩
  have hp := (good_descriptive_zero_iff h d0 d1 f0 hg c).mp hz
  change c.val=descriptiveCollapse S at hc
  omega

theorem good_classicalCollapse {L : ℕ} {depth : Fin n → ℕ}
    (h : NativeHistory order L depth) (d0 d1 : D → Bool) (f0 : F → Bool)
    (hne : d0≠d1) (hg : NativeBudgetReturn.GoodEvent h d0 d1 f0) :
    classicalCollapse (nativeSampledSchedule order h) = n+1 := by
  let S := nativeSampledSchedule order h
  obtain ⟨c,hc,hz⟩ := firstZero_spec (NativeBudgetReturn.classicalBudget S)
    ⟨terminalClock (n+1),(native_terminal_budgets S).2.1⟩
  have ht := (good_classical_zero_iff h d0 d1 f0 hne hg c).mp hz
  change c.val=classicalCollapse S at hc
  exact hc.symm.trans ht

theorem good_coherentCollapse {L : ℕ} {depth : Fin n → ℕ}
    (h : NativeHistory order L depth) (d0 d1 : D → Bool) (f0 : F → Bool)
    (hne : d0≠d1) (hg : NativeBudgetReturn.GoodEvent h d0 d1 f0) :
    coherentCollapse (nativeSampledSchedule order h) = n+1 := by
  let S := nativeSampledSchedule order h
  obtain ⟨c,hc,hz⟩ := firstZero_spec (NativeBudgetReturn.coherentBudget S)
    ⟨terminalClock (n+1),(native_terminal_budgets S).2.2⟩
  have ht := (good_coherent_zero_iff h d0 d1 f0 hne hg c).mp hz
  change c.val=coherentCollapse S at hc
  exact hc.symm.trans ht

/-- The three actual first zero-budget times on one retained native history. -/
theorem good_collapse_times {L : ℕ} {depth : Fin n → ℕ}
    (h : NativeHistory order L depth) (d0 d1 : D → Bool) (f0 : F → Bool)
    (hne : d0≠d1) (hg : NativeBudgetReturn.GoodEvent h d0 d1 f0) :
    descriptiveCollapse (nativeSampledSchedule order h)=1 ∧
    classicalCollapse (nativeSampledSchedule order h)=n+1 ∧
    coherentCollapse (nativeSampledSchedule order h)=n+1 :=
  ⟨good_descriptiveCollapse h d0 d1 f0 hg,
    good_classicalCollapse h d0 d1 f0 hne hg,
    good_coherentCollapse h d0 d1 f0 hne hg⟩

#print axioms initialComparison
#print axioms initial_classical_cut
#print axioms initial_coherent_state
#print axioms initial_descriptive_iff
#print axioms initial_classical_iff
#print axioms initial_coherent_iff
#print axioms initial_descriptiveAtBudget_iff
#print axioms initial_classicalAtBudget_iff
#print axioms initial_coherentAtBudget_iff
#print axioms native_descriptiveBudget_initial
#print axioms native_classicalBudget_initial
#print axioms native_coherentBudget_initial
#print axioms native_initial_budget_profile
#print axioms native_terminal_budgets
#print axioms ZeroAt
#print axioms zeroAt_exists
#print axioms firstZero
#print axioms firstZero_spec
#print axioms firstZero_le
#print axioms descriptiveCollapse
#print axioms classicalCollapse
#print axioms coherentCollapse
#print axioms good_descriptive_zero_iff
#print axioms good_classical_zero_iff
#print axioms good_coherent_zero_iff
#print axioms good_descriptiveCollapse
#print axioms good_classicalCollapse
#print axioms good_coherentCollapse
#print axioms good_collapse_times

end SixBirdsBH.Limits.NativeTimeReturn
