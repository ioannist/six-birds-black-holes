import SixBirdsBH.Closure.SourceIndependence.DesignFailure
import SixBirdsBH.Closure.SourceIndependence.RainbowFiveNative
import SixBirdsBH.Closure.SourceIndependence.RainbowFiveOriginal
import SixBirdsBH.Closure.SourceIndependence.RainbowFiveLaw
import SixBirdsBH.Closure.SourceIndependence.RainbowFiveRecovery
import SixBirdsBH.Closure.SourceIndependence.RainbowFivePair
import SixBirdsBH.Closure.Translation

/-! Common-domain actual-source independence construction.

The kernel part returns the literal n5 original source, its entropy paths,
named pair and full native recovery minimum together with an independently
chosen raw moment obstruction. The selected Gamma is the FULL two-copy
diamond design predicate. The Haar-integral identification and diamond-to-HS
norm bridge, the growing-family uniformity and prescribed finite-cell
chronology/formation return are written mathematics in the companion return.
They are not replaced by the necessary HS test defined in DesignFailure.

No implication A and Gamma -> X is asserted here. That is the subsequent
exact/approximate closure work, on its own matching source and prior.
-/
noncomputable section
open scoped BigOperators Matrix Kronecker

namespace SixBirdsBH.Closure.SourceIndependence
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
  SixBirdsBH.Instruments SixBirdsBH.Decoding SixBirdsBH.Access
open SixBirdsBH.Prediction

attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2400000

/-- The actual full-input source matrix, including its action away from the
prepared blank subspace. The index law below is genuinely deterministic. -/
def actualUnitary (_ : Unit) : CMatrix (Basis (Fin 5)) (Basis (Fin 5)) :=
  cliffordCircuitMatrix RainbowFive.word

theorem actual_unitary (u : Unit) : IsEncoding (actualUnitary u) :=
  (cliffordCircuit_isClifford RainbowFive.word).1

def dynamicsPrior : FiniteLaw Unit := FiniteLaw.point ()

/-- A raw operator test on two distinct full-input basis vectors, independent
of the blank state, entropy, decoding and named-pair readouts. -/
theorem actual_moment_obstruction :
    ¬DesignFailure.HSDesign dynamicsPrior actualUnitary actual_unitary (1/4) := by
  apply DesignFailure.point_not_quarter_design () actualUnitary actual_unitary
    (fun _ => (0 : Qubit)) (fun _ => (1 : Qubit))
  intro h
  have he := congrFun h (0 : Fin 5)
  norm_num at he

/-- The full-diamond norm bridge has the stated dimension and tolerance;
the matrix dimension is32 and is in the independently exposed native domain. -/
theorem actual_dimension_and_tolerance :
    Fintype.card (Basis (Fin 5))=32 ∧ 4≤5 ∧
      (32 : ℝ)*(1/(4*32))=1/4 := by
  norm_num [Basis,Qubit,Fintype.card_fun]

/-- SAME original source word: independent native cost and raw moment
obstruction are returned together, without a source or target field in A. -/
theorem actual_native_and_moment (cap : ℕ) :
    (∀ depth : ℕ,QuantumExactAt RainbowFiveCodeSource.source cap depth ↔ 1≤depth) ∧
    Translation.Status.optionalDepth cap RainbowFiveCodeSource.source=some 1 ∧
    ¬DesignFailure.HSDesign dynamicsPrior actualUnitary actual_unitary (1/4) :=
  ⟨RainbowFiveNative.quantum_at_budget_iff cap,
    RainbowFiveNative.optional_depth_one cap,actual_moment_obstruction⟩

/-- Independently computed original paths, pre-Page named pair, native
minimum and design-test failure on a single actual common-domain source.
This kernel conjunction is completed by the original typed recovery and
formed-layer/physical/family returns in the companion construction. -/
theorem actual_numeric_countermodel (cap : ℕ) :
    (∀ (d : Fin 2) (t : Fin 6),
      RainbowFive.schedule.entropy (RainbowFive.classicalInput d) t.val=
        (min t.val (5-t.val) : ℕ)) ∧
    (∀ t : Fin 6,RainbowFive.schedule.entropy RainbowFive.quantumInput t.val=
      (min t.val (5-t.val+1) : ℕ)) ∧
    (7/10 : ℝ)≤bellOverlap RainbowFive.namedAB ∧
    (1 : ℕ)<2 ∧ (1 : ℕ)<3 ∧
    (∀ depth : ℕ,QuantumExactAt RainbowFiveCodeSource.source cap depth ↔ 1≤depth) ∧
    ¬DesignFailure.HSDesign dynamicsPrior actualUnitary actual_unitary (1/4) := by
  refine ⟨RainbowFive.classical_tropical,RainbowFive.quantum_tropical,?_,by decide,
    by decide,RainbowFiveNative.quantum_at_budget_iff cap,actual_moment_obstruction⟩
  rw [RainbowFive.named_AB_overlap]
  norm_num

/-- Literal ORIGINAL tagged source, before its named physical-wire chart.
Its action on all input vectors is fixed independently of all target tests. -/
def originalUnitary (_ : Unit) :
    CMatrix (Basis RainbowFiveOriginal.Physical) (Basis RainbowFiveOriginal.Physical) :=
  cliffordCircuitMatrix RainbowFiveOriginal.word

theorem original_unitary (u : Unit) : IsEncoding (originalUnitary u) :=
  (cliffordCircuit_isClifford RainbowFiveOriginal.word).1

theorem original_moment_obstruction :
    ¬DesignFailure.HSDesign dynamicsPrior originalUnitary original_unitary (1/4) := by
  apply DesignFailure.point_not_quarter_design () originalUnitary original_unitary
    (fun _ => (0 : Qubit)) (fun _ => (1 : Qubit))
  intro h
  have he := congrFun h (Sum.inl (0 : Fin 1))
  norm_num at he

def originalQuantumSource (_ : Unit) :=
  quantumScheduleInitial (D:=Fin 1) (Z:=Fin 4) RainbowFiveOriginal.formation
def originalClassicalSource (d : Fin 2) :=
  classicalScheduleInitial (Z:=Fin 4) (RainbowFiveOriginal.diaryFlags d)
    RainbowFiveOriginal.formation

theorem original_quantum_observation (x : EvaporationClock 5 × Unit) :
    Translation.EntropyLaw.observation RainbowFiveOriginal.schedule originalQuantumSource x=
      Translation.EntropyLaw.observation RainbowFive.schedule
        (fun _ : Unit=>RainbowFive.quantumInput) x := by
  apply Prod.ext
  · rfl
  · exact RainbowFiveOriginal.quantum_path x.1

theorem original_classical_observation (x : EvaporationClock 5 × Fin 2) :
    Translation.EntropyLaw.observation RainbowFiveOriginal.schedule originalClassicalSource x=
      Translation.EntropyLaw.observation RainbowFive.schedule RainbowFive.classicalInput x := by
  apply Prod.ext
  · rfl
  · exact RainbowFiveOriginal.classical_path x.2 x.1

theorem original_quantum_next (x : EvaporationClock 5 × Unit) :
    Translation.EntropyLaw.observation RainbowFiveOriginal.schedule originalQuantumSource
        (scheduleMicroNext x)=
      islandNext 1 (Translation.EntropyLaw.observation RainbowFiveOriginal.schedule
        originalQuantumSource x) := by
  rw [original_quantum_observation,original_quantum_observation]
  exact RainbowFiveLaw.quantum_next x

theorem original_classical_next (x : EvaporationClock 5 × Fin 2) :
    Translation.EntropyLaw.observation RainbowFiveOriginal.schedule originalClassicalSource
        (scheduleMicroNext x)=
      islandNext 0 (Translation.EntropyLaw.observation RainbowFiveOriginal.schedule
        originalClassicalSource x) := by
  rw [original_classical_observation,original_classical_observation]
  exact RainbowFiveLaw.classical_next x

theorem original_quantum_law (mu : FiniteLaw (EvaporationClock 5 × Unit)) :
    Translation.EntropyLaw.lawError RainbowFiveOriginal.schedule originalQuantumSource
        mu (islandKernel 1)=0 ∧
      Translation.EntropyLaw.hiddenness RainbowFiveOriginal.schedule originalQuantumSource mu=0 := by
  constructor
  · exact (Translation.EntropyLaw.island_zero_iff _ _ mu 1).mpr
      (fun x _=>original_quantum_next x)
  · apply (Translation.EntropyLaw.hiddenness_zero_iff _ _ mu).mpr
    intro x z _ _ he
    rw [original_quantum_next,original_quantum_next,he]

theorem original_classical_law (mu : FiniteLaw (EvaporationClock 5 × Fin 2)) :
    Translation.EntropyLaw.lawError RainbowFiveOriginal.schedule originalClassicalSource
        mu (islandKernel 0)=0 ∧
      Translation.EntropyLaw.hiddenness RainbowFiveOriginal.schedule originalClassicalSource mu=0 := by
  constructor
  · exact (Translation.EntropyLaw.island_zero_iff _ _ mu 0).mpr
      (fun x _=>original_classical_next x)
  · apply (Translation.EntropyLaw.hiddenness_zero_iff _ _ mu).mpr
    intro x z _ _ he
    rw [original_classical_next,original_classical_next,he]

/-- Actual source predicates on the SAME tagged schedule: descriptive
separation, one uniform classical POVM and one full Ref recovery channel. -/
theorem original_recovery_targets (c : EvaporationClock 5) :
    Translation.Recovery.DescriptiveTarget RainbowFiveOriginal.schedule c
        (if c.val≤2 then 1 else 0) ∧
      Translation.Recovery.ClassicalTarget RainbowFiveOriginal.schedule c
        (if c.val≤2 then 1 else 0) ∧
      Translation.Recovery.CoherentTarget RainbowFiveOriginal.schedule c
        (if c.val≤2 then 1 else 0) := by
  have hb := RainbowFiveOriginal.original_budgets c
  have ht := Translation.Recovery.targets_iff_minima RainbowFiveOriginal.schedule c
    (if c.val≤2 then 1 else 0)
  exact ⟨ht.1.mpr hb.1.le,ht.2.1.mpr hb.2.1.le,ht.2.2.mpr hb.2.2.le⟩

/-- The ORIGINAL Ref/E_F radiation source has no exact channel before
clock3, independent of any native-code depth or ancillary cap. -/
theorem original_radiation_boundary (c : EvaporationClock 5) :
    CoherentRecovery (referenceAccess
      (coherentScheduleState RainbowFiveOriginal.schedule c ∅)) ↔ 3≤c.val := by
  rw [← coherent_schedule_decoupled_iff_recovery]
  change CoherentSuccess RainbowFiveOriginal.schedule c ∅ ↔ 3≤c.val
  rw [← coherentBudget_zero_iff,(RainbowFiveOriginal.original_budgets c).2.2]
  by_cases hc : c.val≤2
  · simp [hc,show ¬3≤c.val by omega]
  · simp [hc,show 3≤c.val by omega]

/-- The existing ORIGINAL target API is actually populated: statistical
law, original primary descriptive/classical/coherent recovery and the
same named outgoing/interior pair, all on ONE tagged source schedule.
Every clock/catalog prior is allowed; the pair test is strictly pre-Page.
Optional C5/Stage2 corollaries retain their own matched certificate gates. -/
theorem original_core_targets (mu : FiniteLaw (EvaporationClock 5 × Unit)) :
    Translation.CoreTargets RainbowFiveOriginal.schedule originalQuantumSource
      mu (islandKernel 1) RainbowFivePair.clock 1 1 1 ()
        RainbowFivePair.originalOutgoing RainbowFivePair.originalInterior (3/10) := by
  have hl := original_quantum_law mu
  have ht := original_recovery_targets RainbowFivePair.clock
  have hb : (if RainbowFivePair.clock.val≤2 then 1 else 0)=(1 : ℕ) := by decide
  rw [hb] at ht
  exact ⟨(Translation.EntropyLaw.hiddenness_zero_iff _ _ mu).mp hl.2,
    (Translation.EntropyLaw.law_zero_iff _ _ mu (islandKernel 1)).mp hl.1,
    ht.1,ht.2.1,ht.2.2,RainbowFivePair.original_threshold⟩

/-- Actual zero vector follows from the independently proved targets;
zero residuals were never assumptions of source/layer formation. -/
theorem original_core_residual_zero (mu : FiniteLaw (EvaporationClock 5 × Unit)) :
    Translation.coreResidual RainbowFiveOriginal.schedule originalQuantumSource
      mu (islandKernel 1) RainbowFivePair.clock 1 1 1 ()
        RainbowFivePair.originalOutgoing RainbowFivePair.originalInterior (3/10)=(0,0,0,0,0,0) :=
  (Translation.core_translation RainbowFiveOriginal.schedule originalQuantumSource
    mu (islandKernel 1) RainbowFivePair.clock 1 1 1 ()
      RainbowFivePair.originalOutgoing RainbowFivePair.originalInterior (3/10)
        (by norm_num) (by norm_num)).mpr (original_core_targets mu)

/-- Original finite target plus independent moment obstruction. The
companion derivation returns this necessary-test failure to the FULL
selected diamond Gamma and supplies the formed class and family A. -/
theorem original_target_and_moment (mu : FiniteLaw (EvaporationClock 5 × Unit))
    (cap : ℕ) :
    Translation.CoreTargets RainbowFiveOriginal.schedule originalQuantumSource
      mu (islandKernel 1) RainbowFivePair.clock 1 1 1 ()
        RainbowFivePair.originalOutgoing RainbowFivePair.originalInterior (3/10) ∧
    (∀ c : EvaporationClock 5,CoherentRecovery (referenceAccess
      (coherentScheduleState RainbowFiveOriginal.schedule c ∅)) ↔ 3≤c.val) ∧
    (∀ depth : ℕ,QuantumExactAt RainbowFiveCodeSource.source cap depth ↔ 1≤depth) ∧
    ¬DesignFailure.HSDesign dynamicsPrior originalUnitary original_unitary (1/4) :=
  ⟨original_core_targets mu,original_radiation_boundary,
    RainbowFiveNative.quantum_at_budget_iff cap,original_moment_obstruction⟩

#print axioms actual_unitary
#print axioms actual_moment_obstruction
#print axioms actual_dimension_and_tolerance
#print axioms actual_native_and_moment
#print axioms actual_numeric_countermodel
#print axioms original_unitary
#print axioms original_moment_obstruction
#print axioms original_quantum_observation
#print axioms original_classical_observation
#print axioms original_quantum_next
#print axioms original_classical_next
#print axioms original_quantum_law
#print axioms original_classical_law
#print axioms original_recovery_targets
#print axioms original_radiation_boundary
#print axioms original_core_targets
#print axioms original_core_residual_zero
#print axioms original_target_and_moment

end SixBirdsBH.Closure.SourceIndependence
