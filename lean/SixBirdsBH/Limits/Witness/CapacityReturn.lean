import SixBirdsBH.Limits.Witness.Quantum
import SixBirdsBH.Singularity.Localization.Ladder
import SixBirdsQGGR.Continuum.GenericCompactWitness

/-! Actual P43 full-payload instance of the delivered compact witness API.
All quantum finite-matrix entries (including off-diagonals), the ORIGINAL
route symmetric capacity, and the ORIGINAL population-observable trace are
retained. The capacity bound/limit is consumed from P43, not inferred from
compactness. The accepted quantum type is algebraic, not a normal l² density.
Source-only construction; root owns compiler checks and routine repairs.
-/
noncomputable section
open Filter Topology
open scoped BigOperators Matrix
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

namespace SixBirdsBH.Limits.WitnessReturn
attribute [local instance] Classical.propDecidable
open SixBirdsQGGR SixBirdsQGGR.Continuum
open SixBirdsBH.Singularity.Localization
open SixBirdsBH.Singularity.Completion.Model

def routeFunctional (j : ℕ) (b : Bool) : Observable → ℂ :=
  fieldEval (fun n => (paddedRoute j b n : ℂ))

theorem routeFunctional_valid (j : ℕ) (b : Bool) :
    ValidQuantumState (routeFunctional j b) := actual_route_state_valid j b

/-- A uniform coordinate bound on the actual original normalized vectors. -/
theorem padded_route_square_bound (j : ℕ) (b : Bool) (n : ℕ) :
    (paddedRoute j b n)^2 ≤ 2*delta (resolutionDepth j) := by
  have hK : 4≤(cellCount (resolutionDepth j) : ℝ) := by
    exact_mod_cast shifted_cell_count_lower j
  have hK0 : 0<(cellCount (resolutionDepth j) : ℝ) := by linarith
  have hd0 : 0≤delta (resolutionDepth j) := (delta_pos _).le
  have hd1 : delta (resolutionDepth j)≤1 := by
    simpa only [delta, one_div] using (div_le_one hK0).mpr (by linarith :
      (1 : ℝ)≤cellCount (resolutionDepth j))
  have hdsq : (delta (resolutionDepth j))^2≤1 := by
    nlinarith [mul_nonneg hd0 (sub_nonneg.mpr hd1)]
  have hneedle : needleNat n=0 ∨ needleNat n=1 ∨ needleNat n = -1 := by
    by_cases h0 : n=0
    · simp [needleNat,h0]
    · by_cases h1 : n=1
      · simp [needleNat,h0,h1]
      · simp [needleNat,h0,h1]
  have hraw : (1+(if b then (1 : ℝ) else -1)*
      delta (resolutionDepth j)*needleNat n)^2≤4 := by
    rcases hneedle with hn | hn | hn
    · rw [hn]
      norm_num
    · rw [hn]
      cases b <;> simp only [Bool.false_eq_true, if_false, if_true,
        neg_mul, one_mul, mul_one] <;> nlinarith
    · rw [hn]
      cases b <;> simp only [Bool.false_eq_true, if_false, if_true,
        neg_mul, one_mul, mul_neg, mul_one] <;> nlinarith
  have hKd : (cellCount (resolutionDepth j) : ℝ)*delta (resolutionDepth j)=1 := by
    unfold delta
    exact mul_inv_cancel₀ (ne_of_gt hK0)
  by_cases hinside : n < cellCount (resolutionDepth j)*2
  · rw [paddedRoute, if_pos hinside, div_pow, Real.sq_sqrt (route_norm_sq_pos _).le]
    apply (div_le_iff₀ (route_norm_sq_pos (resolutionDepth j))).mpr
    apply hraw.trans
    unfold routeNormSq
    nlinarith [mul_nonneg hd0 (sq_nonneg (delta (resolutionDepth j)))]
  · simpa only [paddedRoute, if_neg hinside, zero_pow (by decide : 2≠0)] using
      mul_nonneg (by norm_num : (0 : ℝ)≤2) hd0

theorem padded_route_pair_bound (j : ℕ) (b : Bool) (m n : ℕ) :
    |paddedRoute j b m * paddedRoute j b n| ≤ 2*delta (resolutionDepth j) := by
  have hm := padded_route_square_bound j b m
  have hn := padded_route_square_bound j b n
  have h := sq_nonneg (|paddedRoute j b m|-|paddedRoute j b n|)
  have hmabs := sq_abs (paddedRoute j b m)
  have hnabs := sq_abs (paddedRoute j b n)
  rw [abs_mul]
  nlinarith

/-- Explicit coefficient bill for ALL complex matrix entries of one fixed test. -/
def testConstant (A : Observable) : ℝ :=
  2 * ∑ ij ∈ A.2.support, ‖A.2 ij‖

theorem testConstant_nonneg (A : Observable) : 0≤testConstant A := by
  unfold testConstant
  positivity

theorem routeFunctional_rate (j : ℕ) (b : Bool) (A : Observable) :
    ‖routeFunctional j b A-limitEval A‖ ≤
      testConstant A*delta (resolutionDepth j) := by
  have he : routeFunctional j b A-limitEval A =
      A.2.sum (fun ij c => star (paddedRoute j b ij.1 : ℂ)*c*
        (paddedRoute j b ij.2 : ℂ)) := by
    dsimp [routeFunctional,fieldEval,limitEval]
    ring
  rw [he]
  change ‖∑ ij ∈ A.2.support,
    star (paddedRoute j b ij.1 : ℂ)*A.2 ij*(paddedRoute j b ij.2 : ℂ)‖ ≤ _
  calc
    _ ≤ ∑ ij ∈ A.2.support,
        ‖star (paddedRoute j b ij.1 : ℂ)*A.2 ij*(paddedRoute j b ij.2 : ℂ)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ ij ∈ A.2.support, (2*delta (resolutionDepth j))*‖A.2 ij‖ := by
      apply Finset.sum_le_sum
      intro ij _
      have hn :
          ‖star (paddedRoute j b ij.1 : ℂ)*A.2 ij*(paddedRoute j b ij.2 : ℂ)‖ =
            |paddedRoute j b ij.1*paddedRoute j b ij.2| * ‖A.2 ij‖ := by
        simp only [norm_mul,norm_star,Complex.norm_real,Real.norm_eq_abs,abs_mul]
        ring
      rw [hn]
      exact mul_le_mul_of_nonneg_right (padded_route_pair_bound j b ij.1 ij.2)
        (norm_nonneg _)
    _ = testConstant A*delta (resolutionDepth j) := by
      rw [← Finset.mul_sum]
      unfold testConstant
      ring

theorem routeFunctional_limit (b : Bool) (A : Observable) :
    Tendsto (fun j => routeFunctional j b A) atTop (𝓝 (limitEval A)) := by
  have hz : Tendsto (fun j => ‖routeFunctional j b A-limitEval A‖)
      atTop (𝓝 0) :=
    squeeze_zero (fun j => norm_nonneg _) (fun j => routeFunctional_rate j b A)
      (by simpa using route_delta_limit.const_mul (testConstant A))
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hz

def routeCapacity (j : ℕ) (b : Bool) : ℝ :=
  symmetricCapacity (routeFrame (resolutionDepth j) b) (cellCount (resolutionDepth j))

theorem routeCapacity_nonneg (j : ℕ) (b : Bool) : 0≤routeCapacity j b := by
  unfold routeCapacity symmetricCapacity
  positivity

theorem routeCapacity_bound (j : ℕ) (b : Bool) :
    routeCapacity j b≤4*delta (resolutionDepth j) := by
  simpa only [routeCapacity,delta,div_eq_mul_inv] using
    route_capacity_vanishing_upper (resolutionDepth j) b (shifted_cell_count_lower j)

theorem routeCapacity_limit (b : Bool) :
    Tendsto (fun j => routeCapacity j b) atTop (𝓝 0) :=
  shifted_route_capacity_limit b

def analyticSign (b : Bool) : ℝ := if b then 1 else -1

/-- Literal ORIGINAL density/observable expectation; no sign field is supplied. -/
def routeProbe (j : ℕ) (b : Bool) : ℝ :=
  (Matrix.trace ((routeDensity j b).matrix*populationObservable j)).re

theorem routeProbe_return (j : ℕ) (b : Bool) : routeProbe j b=analyticSign b :=
  route_density_observable_return j b

theorem routeProbe_limit (b : Bool) :
    Tendsto (fun j => routeProbe j b) atTop (𝓝 (analyticSign b)) := by
  simpa only [routeProbe_return] using
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => analyticSign b) atTop (𝓝 (analyticSign b)))

/-- The topology is the genuine pointwise functional topology × two usual
real topologies. There is no uniform norm topology on all unbounded tests. -/
abbrev CapacityData := (Observable → ℂ) × (ℝ × ℝ)

def observedStage (b : Bool) (j : ℕ) : CapacityData :=
  (routeFunctional j b,(routeCapacity j b,routeProbe j b))

def observedLimit (b : Bool) : CapacityData := (limitEval,(0,analyticSign b))

theorem observedStage_quantum_valid (j : ℕ) (b : Bool) :
    ValidQuantumState (observedStage b j).1 := routeFunctional_valid j b

theorem observedStage_limit (b : Bool) :
    Tendsto (observedStage b) atTop (𝓝 (observedLimit b)) := by
  have hq : Tendsto (fun j => routeFunctional j b) atTop (𝓝 limitEval) :=
    tendsto_pi_nhds.2 (fun A => routeFunctional_limit b A)
  simpa only [observedStage,observedLimit] using
    hq.prodMk_nhds ((routeCapacity_limit b).prodMk_nhds (routeProbe_limit b))

def capacityPool : Finset Bool := Finset.univ

/-- Accepted at the normalized ALGEBRAIC state type proved by Quantum.
This predicate does not assert normal-density or curvature recognition. -/
def capacityAccepted (_w : Bool) : Prop := ValidQuantumState limitEval

theorem capacityAccepted_all (w : Bool) : capacityAccepted w := limitEval_valid

def capacityPayload (A : Observable) (w : Bool) : CompactWitness.FullPayload ℂ ℝ ℝ :=
  (limitEval A,(0,analyticSign w))

def capacityTarget (A : Observable) (x : CapacityData) : CompactWitness.FullPayload ℂ ℝ ℝ :=
  (x.1 A,(x.2.1,x.2.2))

theorem capacityAccepted_closed : IsClosed {w | capacityAccepted w} := by
  have he : {w : Bool | capacityAccepted w} = Set.univ := by
    ext w
    simp [capacityAccepted,limitEval_valid]
  rw [he]
  exact isClosed_univ

theorem capacityPayload_continuous (A : Observable) : Continuous (capacityPayload A) :=
  continuous_of_discreteTopology

theorem capacityTarget_continuous (A : Observable) : Continuous (capacityTarget A) := by
  exact ((continuous_apply A).comp continuous_fst).prodMk
    (continuous_snd.fst.prodMk continuous_snd.snd)

/-- Actual populated shared API instance: inputs and regularity only. -/
def capacityInterface : GenericCompactWitness.PayloadInterface
    CapacityData Bool Observable ℂ ℝ ℝ where
  accepted := capacityAccepted
  payload := capacityPayload
  target := capacityTarget
  accepted_closed := capacityAccepted_closed
  payload_continuous := capacityPayload_continuous
  target_continuous := capacityTarget_continuous

def witnessError (j : ℕ) : ℝ := Real.sqrt (delta (resolutionDepth j))

theorem witnessError_nonneg (j : ℕ) : 0≤witnessError j := Real.sqrt_nonneg _

theorem witnessError_square (j : ℕ) : (witnessError j)^2=delta (resolutionDepth j) :=
  Real.sq_sqrt (delta_pos _).le

theorem witnessError_limit : Tendsto witnessError atTop (𝓝 0) := by
  simpa only [witnessError,Real.sqrt_zero] using route_delta_limit.sqrt

theorem eventual_scaled_delta (c : ℝ) :
    ∀ᶠ j in atTop,c*delta (resolutionDepth j)≤witnessError j := by
  have hc : Tendsto (fun j => c*witnessError j) atTop (𝓝 0) := by
    simpa using witnessError_limit.const_mul c
  filter_upwards [hc.eventually_le_const (by norm_num : (0 : ℝ)<1)] with j hj
  have hm := mul_le_mul_of_nonneg_right hj (witnessError_nonneg j)
  rw [← witnessError_square j]
  nlinarith

/-- Finite simultaneous coverage is PROVED from the original source bounds.
The pool, error sequence and witness choice are independent of the test family. -/
theorem capacity_finite_coverage (b : Bool) (tests : Finset Observable) :
    ∀ᶠ j in atTop, ∃ w ∈ capacityPool,
      CompactWitness.Valid capacityAccepted capacityPayload capacityTarget tests
        (observedStage b j,witnessError j) w := by
  classical
  have hq : ∀ᶠ j in atTop, ∀ A∈tests,
      testConstant A*delta (resolutionDepth j)≤witnessError j := by
    induction tests using Finset.induction_on with
    | empty => exact Eventually.of_forall (by simp)
    | @insert A tests hA ih =>
      filter_upwards [eventual_scaled_delta (testConstant A),ih] with j hj hrest
      intro B hB
      rcases Finset.mem_insert.mp hB with rfl | hB
      · exact hj
      · exact hrest B hB
  filter_upwards [hq,eventual_scaled_delta 4] with j hj hcap
  refine ⟨b,by simp [capacityPool],capacityAccepted_all b,witnessError_nonneg j,?_⟩
  intro A hA
  change dist (limitEval A) (routeFunctional j b A)≤witnessError j ∧
    dist (0 : ℝ) (routeCapacity j b)≤witnessError j ∧
    dist (analyticSign b) (routeProbe j b)≤witnessError j
  refine ⟨?_,?_,?_⟩
  · rw [dist_comm,dist_eq_norm]
    exact (routeFunctional_rate j b A).trans (hj A hA)
  · rw [Real.dist_eq,zero_sub,abs_neg,abs_of_nonneg (routeCapacity_nonneg j b)]
    exact (routeCapacity_bound j b).trans hcap
  · rw [routeProbe_return]
    simpa using witnessError_nonneg j

/-- ONE SAME accepted witness for ALL complex quantum tests, per original
branch. BOTH branches use the SAME fixed Bool pool. This is a direct
application of the delivered compact full-payload theorem. -/
theorem full_capacity_payload_return (b : Bool) :
    ∃ w ∈ capacityPool, capacityAccepted w ∧
      ∀ A,capacityPayload A w=capacityTarget A (observedLimit b) := by
  have hcoverage : ∀ tests : Finset Observable,
      ∀ᶠ j in atTop, ∃ w,
        CompactWitness.Valid capacityInterface.accepted capacityInterface.payload
          capacityInterface.target tests (observedStage b j,witnessError j) w := by
    intro tests
    filter_upwards [capacity_finite_coverage b tests] with j hj
    obtain ⟨w,_,hw⟩ := hj
    exact ⟨w,hw⟩
  obtain ⟨w,ha,hw⟩ := CompactWitness.compact_all_test_return
    capacityInterface.accepted capacityInterface.payload capacityInterface.target
    capacityInterface.accepted_closed capacityInterface.payload_continuous
    capacityInterface.target_continuous atTop (observedStage b) (observedLimit b)
    (observedStage_limit b) witnessError witnessError_limit hcoverage
  exact ⟨w,by simp [capacityPool],ha,hw⟩

theorem returned_witness_is_branch (b w : Bool)
    (h : ∀ A,capacityPayload A w=capacityTarget A (observedLimit b)) : w=b := by
  have hs := congrArg (fun p : CompactWitness.FullPayload ℂ ℝ ℝ => p.2.2)
    (h (0,0))
  change analyticSign w=analyticSign b at hs
  cases b <;> cases w <;> norm_num [analyticSign] at hs <;> rfl

theorem identified_full_capacity_return (b : Bool) :
    ∃ w ∈ capacityPool, capacityAccepted w ∧ w=b ∧
      ∀ A,capacityPayload A w=capacityTarget A (observedLimit b) := by
  obtain ⟨w,hp,ha,hw⟩ := full_capacity_payload_return b
  exact ⟨w,hp,ha,returned_witness_is_branch b w hw,hw⟩

theorem parents_agree :
    (observedLimit true).1=(observedLimit false).1 ∧
    (observedLimit true).2.1=(observedLimit false).2.1 := ⟨rfl,rfl⟩

/-- Dropping the analytic coordinate cannot return the original target,
despite identical limiting quantum state and capacity. -/
theorem no_parent_only_sign_return :
    ¬∃ f : ((Observable→ℂ) × ℝ) → ℝ,
      ∀ b : Bool,f ((observedLimit b).1,(observedLimit b).2.1)=analyticSign b := by
  rintro ⟨f,h⟩
  have hp := h true
  have hm := h false
  norm_num [observedLimit,analyticSign] at hp hm
  linarith

#print axioms routeFunctional
#print axioms routeFunctional_valid
#print axioms padded_route_square_bound
#print axioms padded_route_pair_bound
#print axioms testConstant
#print axioms testConstant_nonneg
#print axioms routeFunctional_rate
#print axioms routeFunctional_limit
#print axioms routeCapacity
#print axioms routeCapacity_nonneg
#print axioms routeCapacity_bound
#print axioms routeCapacity_limit
#print axioms analyticSign
#print axioms routeProbe
#print axioms routeProbe_return
#print axioms routeProbe_limit
#print axioms CapacityData
#print axioms observedStage
#print axioms observedLimit
#print axioms observedStage_quantum_valid
#print axioms observedStage_limit
#print axioms capacityPool
#print axioms capacityAccepted
#print axioms capacityAccepted_all
#print axioms capacityPayload
#print axioms capacityTarget
#print axioms capacityAccepted_closed
#print axioms capacityPayload_continuous
#print axioms capacityTarget_continuous
#print axioms capacityInterface
#print axioms witnessError
#print axioms witnessError_nonneg
#print axioms witnessError_square
#print axioms witnessError_limit
#print axioms eventual_scaled_delta
#print axioms capacity_finite_coverage
#print axioms full_capacity_payload_return
#print axioms returned_witness_is_branch
#print axioms identified_full_capacity_return
#print axioms parents_agree
#print axioms no_parent_only_sign_return
end SixBirdsBH.Limits.WitnessReturn
