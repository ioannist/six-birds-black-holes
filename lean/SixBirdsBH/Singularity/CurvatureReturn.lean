import SixBirdsBH.Singularity.Curvature.Payload
import SixBirdsBH.Singularity.Curvature.Completion
import SixBirdsBH.Singularity.Localization.UnionLedger
import SixBirdsBH.Singularity.Localization.Limits
import SixBirdsBH.Singularity.Completion.Validity

/-! Original P7.CURVATURE consuming return on the declared SAME stationary
geometric/P43 source construction. Capacity estimates, actual metric curvature,
valid typed witness delivery and F36 extended-curvature completion are proved
separately and joined here. Infinite curvature is retained; no regular metric
extension, normal spatial density, infaller proper time or evaporating-source
recognition is asserted. Accepted route-span/escape/sign controls are carried.
-/
noncomputable section
open scoped ENNReal

namespace SixBirdsBH.Singularity.Curvature

open Filter Topology
open SixBirdsBH.Singularity.Calibration
open SixBirdsBH.Singularity.Calibration.Sampling
open SixBirdsBH.Singularity.Localization
open SixBirdsBH.Singularity.Completion.Model
open SixBirdsBH.Singularity.Completion.Core
open SixBirdsBH.Limits.WitnessReturn
open BoundaryCompletion

/-- The REAL bounded field in the delivered payload is exactly the injective
extended-curvature encoding, not a second unrelated bounded observable. -/
theorem actual_bounded_encoding (p : Experiment) (j : ℕ) (b : Bool) :
    ENNReal.ofReal (boundedCurvature p j b) =
      encodeCurvature (ENNReal.ofReal (meanCurvature p j b)) := by
  have hm := (meanCurvature_pos p j b).le
  have hden : 0 < 1+meanCurvature p j b := by linarith
  rw [boundedCurvature, ENNReal.ofReal_div_of_pos hden,
    ENNReal.ofReal_add (by norm_num) hm]
  simp [encodeCurvature]

theorem actual_bounded_decoding (p : Experiment) (j : ℕ) (b : Bool) :
    decodeCurvature (ENNReal.ofReal (boundedCurvature p j b)) =
      ENNReal.ofReal (meanCurvature p j b) := by
  rw [actual_bounded_encoding, decode_encodeCurvature]

/-- Concrete failure of finite-curvature inference from vanishing capacity.
Both limits concern the same original finite densities and geometric mesh. -/
theorem finite_curvature_inference_obstruction (p : Experiment) (b : Bool) :
    Tendsto (fun j => routeCapacity j b) atTop (𝓝 0) ∧
    Tendsto (fun j => meanCurvature p j b) atTop atTop ∧
    ∀ L : ℝ, ¬ Tendsto (fun j => meanCurvature p j b) atTop (𝓝 L) :=
  ⟨routeCapacity_limit b, meanCurvature_limit p b, no_finite_route_curvature p b⟩

/-- All three original payloads on the actual SAME source: separately earned
capacity estimate, actual geometric/density readout and its raw limit, and a
single valid full-payload witness with the original F36 boundary completion.
The actual final event and its full conditional internal density are retained.
-/
theorem actual_curvature_return (p : Experiment) (b : Bool) :
    (∀ j, count (stageExperiment p j) = stageCount j ∧
      Exit.lastSample (stageExperiment p j) = some (cellSample p j (terminalCell j)) ∧
      (∀ c : Fin (stageCount j), sourceLens (stageExperiment p j) (sourceTrace (stageExperiment p j) c.val) =
        some (cellSample p j c)) ∧
      0 ≤ routeCapacity j b ∧ routeCapacity j b ≤ 4*delta (resolutionDepth j) ∧
      (backgroundCurvature p/2)*(stageCount j : ℝ)^2 ≤ meanCurvature p j b ∧
      0 < cellProbability j b (terminalCell j) ∧
      terminalDensity j b = cellPlusState ∧
      cellWeightedMass j b (curvatureWeight p j) (terminalCell j) /
        cellProbability j b (terminalCell j) = terminalCurvature p j ∧
      decodeCurvature (ENNReal.ofReal (boundedCurvature p j b)) =
        ENNReal.ofReal (meanCurvature p j b)) ∧
    Tendsto (fun j => routeCapacity j b) atTop (𝓝 0) ∧
    Tendsto (fun j => meanCurvature p j b) atTop atTop ∧
    (∃ w ∈ capacityPool, w=b ∧ curvatureAccepted w ∧
      ∀ A, curvaturePayload A w = curvatureTarget A (curvatureObservedLimit b)) ∧
    (∀ process, Tendsto (fun j => ENNReal.ofReal (processMean p process j))
      atTop (𝓝 (curvatureLimit p process))) ∧
    RemovableByCompletion classicalEmbedding ell (curvatureLimit p) p0 ∧
    curvatureLimit p p0 = ⊤ := by
  refine ⟨?_, routeCapacity_limit b, meanCurvature_limit p b,
    curvature_full_payload_return p b, processMean_limit p,
    curvature_relative_removable p, rfl⟩
  intro j
  exact ⟨stageExperiment_count p j, actual_last_curvature_sample p j,
    cell_source_event p j, routeCapacity_nonneg j b, routeCapacity_bound j b,
    meanCurvature_lower_bound p j b, terminal_probability_pos j b,
    terminalDensity_eq_plus j b, terminal_conditional_curvature p j b,
    actual_bounded_decoding p j b⟩

/-- The coherent union and product-vector escape controls retain their exact
accepted scopes. Per-route capacity is not substituted for union capacity,
and extended-curvature descent does not erase the independent sign split. -/
theorem retained_curvature_controls :
    (∀ j, localizationIndex (routeUnion (resolutionDepth j))
      (routeCell (resolutionDepth j)) = 1) ∧
    (∀ j, 1 < symmetricCapacity (unionFrame (resolutionDepth j))
      (cellCount (resolutionDepth j))) ∧
    Tendsto (fun j => symmetricCapacity (unionFrame (resolutionDepth j))
      (cellCount (resolutionDepth j))) atTop (𝓝 1) ∧
    ¬ IsClosed {f : ℕ → ℝ | Completion.Validity.FiniteNormalizedField f} ∧
    ¬ TargetLimitCompleted ell target := by
  exact ⟨fun j => actual_coherent_localization (resolutionDepth j),
    fun j => union_capacity_strictly_above_one (resolutionDepth j),
    shifted_union_actual_capacity_limit,
    Completion.Validity.normalized_field_validity_not_closed, raw_not_completed⟩

#print axioms actual_bounded_encoding
#print axioms actual_bounded_decoding
#print axioms finite_curvature_inference_obstruction
#print axioms actual_curvature_return
#print axioms retained_curvature_controls

end SixBirdsBH.Singularity.Curvature
