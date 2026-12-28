import SixBirdsBH.Singularity.Curvature.Readout
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! Actual curvature-limit instance of F36 on the ORIGINAL P43 three-process
quotient. Every finite curvature readout is the source-density expectation of
the geometric cell pullback imported from Readout. The singular branches have
raw curvature +infinity, not finite curvature. F36's relative Removable predicate
here means descent of that extended target at a non-current boundary object.
No regular metric extension, normal spatial density, or sign repair is asserted.
Source-only substantive construction; root owns all runtime and routine repair.
-/
noncomputable section
open scoped ENNReal

namespace SixBirdsBH.Singularity.Curvature.BoundaryCompletion

open Filter Topology
open SixBirdsBH.Singularity.Calibration.Sampling
open SixBirdsBH.Singularity.Completion.Model
open SixBirdsBH.Singularity.Completion.Core

/-- Finite, actual density-trace readout on the unchanged P43 processes. -/
def processMean (p : Experiment) (process : Process) (j : ℕ) : ℝ :=
  match process with
  | .smooth => smoothCurvature p j
  | .plus => meanCurvature p j true
  | .minus => meanCurvature p j false

theorem processMean_pos (p : Experiment) (process : Process) (j : ℕ) :
    0 < processMean p process j := by
  cases process
  · exact smoothCurvature_pos p j
  · exact meanCurvature_pos p j true
  · exact meanCurvature_pos p j false

/-- Genuine raw extended curvature, with the ordinary finite smooth control. -/
def curvatureLimit (p : Experiment) : Process → ℝ≥0∞
  | .smooth => ENNReal.ofReal (backgroundCurvature p)
  | .plus => ⊤
  | .minus => ⊤

/-- This limit is earned by the actual smooth and route-density readouts,
not assumed as an F36 parameter or inferred from compactness. -/
theorem processMean_limit (p : Experiment) (process : Process) :
    Tendsto (fun j => ENNReal.ofReal (processMean p process j))
      atTop (𝓝 (curvatureLimit p process)) := by
  cases process
  · exact ENNReal.tendsto_ofReal (smoothCurvature_limit p)
  · exact ENNReal.tendsto_ofReal_nhds_top.mpr (meanCurvature_limit p true)
  · exact ENNReal.tendsto_ofReal_nhds_top.mpr (meanCurvature_limit p false)

/-- The original quotient retains exactly the smooth/boundary distinction
needed by the genuine extended curvature-limit target. -/
def curvatureFactor (p : Experiment) (q : Bool) : ℝ≥0∞ :=
  if q then ENNReal.ofReal (backgroundCurvature p) else ⊤

theorem curvature_factorization (p : Experiment) :
    curvatureFactor p ∘ ell = curvatureLimit p := by
  funext process
  cases process <;> rfl

theorem curvature_completed (p : Experiment) :
    TargetLimitCompleted ell (curvatureLimit p) :=
  (target_limit_completed_iff_factorization ell (curvatureLimit p)).mpr
    ⟨curvatureFactor p, curvature_factorization p⟩

theorem curvature_obstruction_empty (p : Experiment) :
    SingularTargetObstructionEmpty ell (curvatureLimit p) :=
  (target_limit_completed_iff_no_obstruction ell (curvatureLimit p)
    ell_surjective).mp (curvature_completed p)

/-- Reuse the accepted original current map, selected process, and quotient. -/
theorem selected_boundary : BoundaryCompletedLimit classicalEmbedding ell p0 :=
  selected_not_current

/-- Target-relative F36 completion of extended curvature. The value at p0 is
infinity; this theorem does not assert removal of raw curvature divergence. -/
theorem curvature_relative_removable (p : Experiment) :
    RemovableByCompletion classicalEmbedding ell (curvatureLimit p) p0 :=
  ⟨selected_boundary, curvature_completed p⟩

/-- The singular branch means admit no finite real curvature limit. -/
theorem no_finite_route_curvature (p : Experiment) (b : Bool) (L : ℝ) :
    ¬ Tendsto (fun j => meanCurvature p j b) atTop (𝓝 L) :=
  not_tendsto_nhds_of_tendsto_atTop (meanCurvature_limit p b) L

/-- A bounded coordinate for the ENTIRE nonnegative extended target.
The zero code means raw infinity and is never decoded using real inverse. -/
def encodeCurvature (x : ℝ≥0∞) : ℝ≥0∞ := (1+x)⁻¹

/-- Exact raw-target decoder on the image of encodeCurvature. -/
def decodeCurvature (q : ℝ≥0∞) : ℝ≥0∞ := q⁻¹-1

theorem encodeCurvature_le_one (x : ℝ≥0∞) : encodeCurvature x ≤ 1 := by
  exact ENNReal.inv_le_one.mpr (le_add_of_nonneg_right (zero_le x))

theorem encodeCurvature_continuous : Continuous encodeCurvature := by
  unfold encodeCurvature
  have hadd : Continuous (fun x : ℝ≥0∞ => (1 : ℝ≥0∞)+x) := by fun_prop
  exact continuous_inv.comp hadd

theorem decodeCurvature_continuous : Continuous decodeCurvature := by
  exact (ENNReal.continuous_sub_right 1).comp continuous_inv

theorem decode_encodeCurvature (x : ℝ≥0∞) :
    decodeCurvature (encodeCurvature x) = x := by
  simp only [decodeCurvature, encodeCurvature, inv_inv]
  exact ENNReal.add_sub_cancel_left (by simp)

theorem encodeCurvature_injective : Function.Injective encodeCurvature := by
  intro x y h
  have h' := congrArg decodeCurvature h
  simpa only [decode_encodeCurvature] using h'

@[simp] theorem encodeCurvature_top : encodeCurvature ⊤ = 0 := by
  simp [encodeCurvature]

@[simp] theorem decodeCurvature_zero : decodeCurvature 0 = ⊤ := by
  simp [decodeCurvature]

/-- Equivalence at the RAW extended endpoint, with both directions proved. -/
theorem encoded_limit_iff_raw_limit (f : ℕ → ℝ≥0∞) (x : ℝ≥0∞) :
    Tendsto (fun j => encodeCurvature (f j)) atTop (𝓝 (encodeCurvature x)) ↔
      Tendsto f atTop (𝓝 x) := by
  constructor
  · intro h
    have hd := (decodeCurvature_continuous.tendsto (encodeCurvature x)).comp h
    simpa only [Function.comp_def, decode_encodeCurvature] using hd
  · intro h
    exact (encodeCurvature_continuous.tendsto x).comp h

/-- In particular code zero is equivalent to divergence of the actual raw
real readout. Thus bounded coding does not silently change the target. -/
theorem encoded_zero_iff_raw_divergence (f : ℕ → ℝ) :
    Tendsto (fun j => encodeCurvature (ENNReal.ofReal (f j))) atTop (𝓝 0) ↔
      Tendsto f atTop atTop := by
  rw [← encodeCurvature_top]
  exact (encoded_limit_iff_raw_limit (fun j => ENNReal.ofReal (f j)) ⊤).trans
    ENNReal.tendsto_ofReal_nhds_top

def encodedCurvatureLimit (p : Experiment) (process : Process) : ℝ≥0∞ :=
  encodeCurvature (curvatureLimit p process)

theorem encoded_processMean_limit (p : Experiment) (process : Process) :
    Tendsto (fun j => encodeCurvature (ENNReal.ofReal (processMean p process j)))
      atTop (𝓝 (encodedCurvatureLimit p process)) :=
  (encodeCurvature_continuous.tendsto _).comp (processMean_limit p process)

theorem encoded_curvature_completed (p : Experiment) :
    TargetLimitCompleted ell (encodedCurvatureLimit p) := by
  apply (target_limit_completed_iff_factorization ell (encodedCurvatureLimit p)).mpr
  refine ⟨encodeCurvature ∘ curvatureFactor p, ?_⟩
  funext process
  cases process <;> rfl

/-- Full strengthened F36 applied to the NEW actual curvature target. Its
renormalized-coordinate slot is injective encoding, with exact decoder above.
The old amplified sign obstruction and target-preserving path repair remain
the unchanged accepted imported control, and receive no new proof credit here. -/
def actual_curvature_F36_return (p : Experiment) :=
  singular_limit_completion_paper_strengthened classicalEmbedding ell
    (curvatureLimit p) (curvatureLimit p) (encodedCurvatureLimit p) p0 ell_surjective

/-- The source limits, boundary classification and raw-divergence control are
returned together, so the formal F36 instance cannot stand in for convergence. -/
theorem actual_curvature_boundary_return (p : Experiment) :
    (∀ process, Tendsto (fun j => ENNReal.ofReal (processMean p process j))
      atTop (𝓝 (curvatureLimit p process))) ∧
    RemovableByCompletion classicalEmbedding ell (curvatureLimit p) p0 ∧
    curvatureLimit p p0 = ⊤ ∧
    (∀ b L, ¬ Tendsto (fun j => meanCurvature p j b) atTop (𝓝 L)) := by
  exact ⟨processMean_limit p, curvature_relative_removable p, rfl,
    no_finite_route_curvature p⟩

#print axioms processMean
#print axioms processMean_pos
#print axioms curvatureLimit
#print axioms processMean_limit
#print axioms curvatureFactor
#print axioms curvature_factorization
#print axioms curvature_completed
#print axioms curvature_obstruction_empty
#print axioms selected_boundary
#print axioms curvature_relative_removable
#print axioms no_finite_route_curvature
#print axioms encodeCurvature
#print axioms decodeCurvature
#print axioms encodeCurvature_le_one
#print axioms encodeCurvature_continuous
#print axioms decodeCurvature_continuous
#print axioms decode_encodeCurvature
#print axioms encodeCurvature_injective
#print axioms encodeCurvature_top
#print axioms decodeCurvature_zero
#print axioms encoded_limit_iff_raw_limit
#print axioms encoded_zero_iff_raw_divergence
#print axioms encodedCurvatureLimit
#print axioms encoded_processMean_limit
#print axioms encoded_curvature_completed
#print axioms actual_curvature_F36_return
#print axioms actual_curvature_boundary_return

end SixBirdsBH.Singularity.Curvature.BoundaryCompletion
