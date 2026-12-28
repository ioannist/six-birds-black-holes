import SixBirdsBH.Singularity.Curvature.Readout
import SixBirdsBH.Limits.Witness.CellCapacityReturn

/-! Extend the accepted P6 fixed-pool full quantum/capacity/sign payload by
the bounded readout of the actual P7 angular curvature expectation. The
underlying source, fixed tests, accepted quantum state, and Bool witness pool
are unchanged. The added fourth field tends to zero; its decoding as raw
divergent curvature is a separate readout/completion result. No normal spatial
density, finite-shot claim, or convergence for growing tests is asserted. -/
noncomputable section
open Filter Topology

namespace SixBirdsBH.Singularity.Curvature

open SixBirdsQGGR SixBirdsQGGR.Continuum
open SixBirdsBH.Limits.WitnessReturn
open SixBirdsBH.Singularity.Calibration.Sampling
open SixBirdsBH.Singularity.Localization
attribute [local instance] Classical.propDecidable

/-- SAME quantum functional, original capacity and analytic probe, with the
actual bounded curvature expectation added to the last metric carrier. -/
abbrev CurvatureData := (CellObservable → ℂ) × (ℝ × (ℝ × ℝ))

def curvatureObservedStage (p : Experiment) (b : Bool) (j : ℕ) : CurvatureData :=
  (cellRouteFunctional j b,(routeCapacity j b,(routeProbe j b,boundedCurvature p j b)))

def curvatureObservedLimit (b : Bool) : CurvatureData :=
  (cellLimitEval,(0,(analyticSign b,0)))

theorem curvatureObservedStage_limit (p : Experiment) (b : Bool) :
    Tendsto (curvatureObservedStage p b) atTop (𝓝 (curvatureObservedLimit b)) := by
  have hq : Tendsto (fun j => cellRouteFunctional j b) atTop (𝓝 cellLimitEval) :=
    tendsto_pi_nhds.2 (fun A => cellRouteFunctional_limit b A)
  simpa only [curvatureObservedStage,curvatureObservedLimit] using
    hq.prodMk_nhds ((routeCapacity_limit b).prodMk_nhds
      ((routeProbe_limit b).prodMk_nhds (boundedCurvature_limit p b)))

/-- Exactly the accepted P6 quantum-state predicate, carried unchanged. -/
def curvatureAccepted (w : Bool) : Prop := cellCapacityAccepted w

theorem curvatureAccepted_all (w : Bool) : curvatureAccepted w := cellCapacityAccepted_all w

def curvaturePayload (A : CellObservable) (w : Bool) :
    CompactWitness.FullPayload ℂ ℝ (ℝ × ℝ) :=
  (cellLimitEval A,(0,(analyticSign w,0)))

def curvatureTarget (A : CellObservable) (x : CurvatureData) :
    CompactWitness.FullPayload ℂ ℝ (ℝ × ℝ) :=
  (x.1 A,(x.2.1,x.2.2))

theorem curvatureAccepted_closed : IsClosed {w | curvatureAccepted w} :=
  cellCapacityAccepted_closed

theorem curvaturePayload_continuous (A : CellObservable) :
    Continuous (curvaturePayload A) := continuous_of_discreteTopology

theorem curvatureTarget_continuous (A : CellObservable) :
    Continuous (curvatureTarget A) :=
  ((continuous_apply A).comp continuous_fst).prodMk
    (continuous_snd.fst.prodMk continuous_snd.snd)

def curvatureInterface : GenericCompactWitness.PayloadInterface
    CurvatureData Bool CellObservable ℂ ℝ (ℝ × ℝ) where
  accepted := curvatureAccepted
  payload := curvaturePayload
  target := curvatureTarget
  accepted_closed := curvatureAccepted_closed
  payload_continuous := curvaturePayload_continuous
  target_continuous := curvatureTarget_continuous

/-- Closed validity is earned from the carried acceptance predicate and the
actual four projected fields, including the added curvature coordinate. -/
theorem curvature_validity_closed (tests : Finset CellObservable) :
    IsClosed {z : (CurvatureData × ℝ) × Bool |
      CompactWitness.Valid curvatureAccepted curvaturePayload curvatureTarget tests z.1 z.2} :=
  CompactWitness.closed_validity curvatureAccepted curvaturePayload curvatureTarget tests
    curvatureAccepted_closed curvaturePayload_continuous curvatureTarget_continuous

/-- One common vanishing error works for either branch without a new rate
estimate or any enlargement of the already accepted finite test alphabet. -/
def curvatureWitnessError (p : Experiment) (j : ℕ) : ℝ :=
  witnessError j + boundedCurvature p j true + boundedCurvature p j false

theorem curvatureWitnessError_nonneg (p : Experiment) (j : ℕ) :
    0 ≤ curvatureWitnessError p j :=
  add_nonneg (add_nonneg (witnessError_nonneg j) (boundedCurvature_nonneg p j true))
    (boundedCurvature_nonneg p j false)

theorem curvatureWitnessError_limit (p : Experiment) :
    Tendsto (curvatureWitnessError p) atTop (𝓝 0) := by
  simpa only [curvatureWitnessError,add_zero] using
    (witnessError_limit.add (boundedCurvature_limit p true)).add (boundedCurvature_limit p false)

theorem witnessError_le_curvatureWitnessError (p : Experiment) (j : ℕ) :
    witnessError j ≤ curvatureWitnessError p j := by
  unfold curvatureWitnessError
  linarith [boundedCurvature_nonneg p j true,boundedCurvature_nonneg p j false]

theorem boundedCurvature_le_curvatureWitnessError (p : Experiment) (j : ℕ) (b : Bool) :
    boundedCurvature p j b ≤ curvatureWitnessError p j := by
  have he := witnessError_nonneg j
  have ht := boundedCurvature_nonneg p j true
  have hf := boundedCurvature_nonneg p j false
  cases b <;> unfold curvatureWitnessError <;> linarith

/-- Lift accepted finite simultaneous coverage. The SAME old witness controls
the added sign×curvature carrier because its product distance is a maximum. -/
theorem curvature_finite_coverage (p : Experiment) (b : Bool)
    (tests : Finset CellObservable) :
    ∀ᶠ j in atTop, ∃ w ∈ capacityPool,
      CompactWitness.Valid curvatureAccepted curvaturePayload curvatureTarget tests
        (curvatureObservedStage p b j,curvatureWitnessError p j) w := by
  filter_upwards [cell_capacity_finite_coverage b tests] with j hj
  obtain ⟨w,hpool,ha,he,htests⟩ := hj
  refine ⟨w,hpool,ha,curvatureWitnessError_nonneg p j,?_⟩
  intro A hA
  have h := htests A hA
  change dist (cellLimitEval A) (cellRouteFunctional j b A) ≤ witnessError j ∧
    dist (0 : ℝ) (routeCapacity j b) ≤ witnessError j ∧
    dist (analyticSign w) (routeProbe j b) ≤ witnessError j at h
  change dist (cellLimitEval A) (cellRouteFunctional j b A) ≤ curvatureWitnessError p j ∧
    dist (0 : ℝ) (routeCapacity j b) ≤ curvatureWitnessError p j ∧
    dist (analyticSign w,(0 : ℝ)) (routeProbe j b,boundedCurvature p j b) ≤
      curvatureWitnessError p j
  have herr := witnessError_le_curvatureWitnessError p j
  refine ⟨h.1.trans herr,h.2.1.trans herr,?_⟩
  rw [Prod.dist_eq]
  refine max_le (h.2.2.trans herr) ?_
  rw [Real.dist_eq,zero_sub,abs_neg,abs_of_nonneg (boundedCurvature_nonneg p j b)]
  exact boundedCurvature_le_curvatureWitnessError p j b

/-- The retained analytic coordinate forces the returned fixed-pool witness
to be the original branch. It is not chosen separately for different tests. -/
theorem curvature_returned_witness_is_branch (b w : Bool)
    (h : ∀ A,curvaturePayload A w=curvatureTarget A (curvatureObservedLimit b)) : w=b := by
  have hs := congrArg
    (fun z : CompactWitness.FullPayload ℂ ℝ (ℝ × ℝ) => z.2.2.1) (h (0,0))
  change analyticSign w=analyticSign b at hs
  cases b <;> cases w <;> norm_num [analyticSign] at hs
  all_goals rfl

/-- ONE SAME witness in the SAME accepted Bool pool returns every fixed
quantum test together with actual capacity, analytic sign, and bounded
curvature. Finite simultaneous coverage, not testwise witness choice,
is the input to the imported all-test return theorem. -/
theorem curvature_full_payload_return (p : Experiment) (b : Bool) :
    ∃ w ∈ capacityPool, w=b ∧ curvatureAccepted w ∧
      ∀ A,curvaturePayload A w=curvatureTarget A (curvatureObservedLimit b) := by
  have hcoverage : ∀ tests : Finset CellObservable,
      ∀ᶠ j in atTop, ∃ w,
        CompactWitness.Valid curvatureInterface.accepted curvatureInterface.payload
          curvatureInterface.target tests
          (curvatureObservedStage p b j,curvatureWitnessError p j) w := by
    intro tests
    filter_upwards [curvature_finite_coverage p b tests] with j hj
    obtain ⟨w,_,hw⟩ := hj
    exact ⟨w,hw⟩
  obtain ⟨w,ha,hw⟩ := CompactWitness.compact_all_test_return
    curvatureInterface.accepted curvatureInterface.payload curvatureInterface.target
    curvatureInterface.accepted_closed curvatureInterface.payload_continuous
    curvatureInterface.target_continuous atTop (curvatureObservedStage p b)
    (curvatureObservedLimit b) (curvatureObservedStage_limit p b)
    (curvatureWitnessError p) (curvatureWitnessError_limit p) hcoverage
  exact ⟨w,by simp [capacityPool],curvature_returned_witness_is_branch b w hw,ha,hw⟩

/-- Exact carried quantum scope: the full cell-algebra limit is valid,
retains its internal plus density, and its scalar restriction still has no
finite matrix density representation. No stronger spatial-normality claim
is inserted by the curvature coordinate. -/
theorem curvature_quantum_scope (b : Bool) :
    ValidCellQuantumState (curvatureObservedLimit b).1 ∧
    (∀ A : CellObservable, (curvatureObservedLimit b).1 A =
      Matrix.trace (cellPlusState.matrix * A.1)) ∧
    (∀ D : FiniteMatrix, ¬ ∀ A : Observable,
      densityEval D A = (curvatureObservedLimit b).1 (scalarEmbed A)) :=
  ⟨cellLimitEval_valid,cellLimitEval_plus_trace,cellLimitEval_no_finite_density⟩

#print axioms CurvatureData
#print axioms curvatureObservedStage
#print axioms curvatureObservedLimit
#print axioms curvatureObservedStage_limit
#print axioms curvatureAccepted
#print axioms curvatureAccepted_all
#print axioms curvaturePayload
#print axioms curvatureTarget
#print axioms curvatureAccepted_closed
#print axioms curvaturePayload_continuous
#print axioms curvatureTarget_continuous
#print axioms curvatureInterface
#print axioms curvature_validity_closed
#print axioms curvatureWitnessError
#print axioms curvatureWitnessError_nonneg
#print axioms curvatureWitnessError_limit
#print axioms witnessError_le_curvatureWitnessError
#print axioms boundedCurvature_le_curvatureWitnessError
#print axioms curvature_finite_coverage
#print axioms curvature_returned_witness_is_branch
#print axioms curvature_full_payload_return
#print axioms curvature_quantum_scope

end SixBirdsBH.Singularity.Curvature
