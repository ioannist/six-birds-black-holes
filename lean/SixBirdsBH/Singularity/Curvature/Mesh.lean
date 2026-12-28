import SixBirdsBH.Singularity.Calibration
import SixBirdsBH.Singularity.Completion.History

/-! Uniform finite-volume matching of the original P43 cells to the SAME
accepted geometric acquisition source. The cell count fixes the spatial mesh,
before any capacity or curvature is evaluated. Cell c is acquisition c, with
radius R-c*(R/K); no capacity-dependent choice of radius is made. -/
noncomputable section

namespace SixBirdsBH.Singularity.Curvature

open Filter Topology
open SixBirdsBH.Singularity.Calibration
open SixBirdsBH.Singularity.Calibration.Sampling
open SixBirdsBH.Singularity.Completion.Model
open SixBirdsBH.Singularity.Localization
attribute [local instance] Classical.propDecidable

def stageCount (j : ℕ) : ℕ := cellCount (resolutionDepth j)

theorem stageCount_ge_four (j : ℕ) : 4 ≤ stageCount j :=
  shifted_cell_count_lower j

theorem stageCount_pos (j : ℕ) : 0 < stageCount j := by
  have := stageCount_ge_four j
  omega

def stageMesh (p : Experiment) (j : ℕ) : ℝ := p.r0 / (stageCount j : ℝ)

theorem stageMesh_pos (p : Experiment) (j : ℕ) : 0 < stageMesh p j :=
  div_pos p.radius_pos (by exact_mod_cast stageCount_pos j)

def stageExperiment (p : Experiment) (j : ℕ) : Experiment :=
  Exit.withMesh p (stageMesh p j) (stageMesh_pos p j)

/-- Exact whole-cell count, earned from the independently fixed spatial mesh. -/
theorem stageExperiment_count (p : Experiment) (j : ℕ) :
    count (stageExperiment p j) = stageCount j := by
  change Nat.ceil (p.r0 / (p.r0 / (stageCount j : ℝ))) = stageCount j
  have hR : p.r0 ≠ 0 := ne_of_gt p.radius_pos
  have hK : (stageCount j : ℝ) ≠ 0 := by
    exact_mod_cast ne_of_gt (stageCount_pos j)
  have hquot : p.r0 / (p.r0 / (stageCount j : ℝ)) = (stageCount j : ℝ) := by
    field_simp
  rw [hquot]
  exact Nat.ceil_natCast _

theorem stage_mass_pos (p : Experiment) : 0 < p.M := by
  linarith [p.radius_pos, p.initially_trapped]

theorem stageMesh_limit (p : Experiment) :
    Tendsto (stageMesh p) atTop (𝓝 0) := by
  simpa only [stageMesh, stageCount, delta, div_eq_mul_inv, mul_zero] using
    route_delta_limit.const_mul p.r0

theorem stageCount_real_limit :
    Tendsto (fun j => (stageCount j : ℝ)) atTop atTop :=
  cell_count_real_limit

/-- The original P43 cell and the geometric sampler use the same index. -/
def cellSample (p : Experiment) (j : ℕ) (c : Fin (stageCount j)) : GeometricSample :=
  sample (stageExperiment p j) c.val

theorem cell_radius (p : Experiment) (j : ℕ) (c : Fin (stageCount j)) :
    (cellSample p j c).position 1 = p.r0 - (c.val : ℝ)*stageMesh p j := by
  rfl

theorem cell_radius_positive (p : Experiment) (j : ℕ) (c : Fin (stageCount j)) :
    0 < (cellSample p j c).position 1 := by
  have hlegal : legal (stageExperiment p j) c.val :=
    (legal_iff_lt_count _ _).mpr (by simpa only [stageExperiment_count] using c.isLt)
  exact hlegal

theorem cell_source_event (p : Experiment) (j : ℕ) (c : Fin (stageCount j)) :
    sourceLens (stageExperiment p j)
      (sourceTrace (stageExperiment p j) c.val) = some (cellSample p j c) := by
  rw [source_lens_at_round]
  simp only [stageExperiment_count, c.isLt, if_true, cellSample]

theorem cell_regular (p : Experiment) (j : ℕ) (c : Fin (stageCount j)) :
    regular (cellSample p j c).position := by
  refine ⟨cell_radius_positive p j c, ?_⟩
  exact p.angular_regular

/-- A P43 cell is the full geometric acquisition on the fixed normalized ray. -/
theorem cell_affine_payload (p : Experiment) (j : ℕ) (c : Fin (stageCount j)) :
    (cellSample p j c).position =
      point p.r0 p.kappa p.v0 p.theta0 p.phi0
        ((c.val : ℝ)*stageMesh p j/p.kappa) ∧
    (cellSample p j c).metricTensor = metric p.M (cellSample p j c).position ∧
    (cellSample p j c).tangent = inward p.kappa ∧
    (cellSample p j c).screenFrame = frame p.M (cellSample p j c).position := by
  exact ⟨sample_position_at_affine (stageExperiment p j) c.val, rfl, rfl, rfl⟩

theorem stage_lastIndex (p : Experiment) (j : ℕ) :
    Exit.lastIndex (stageExperiment p j) = some (stageCount j-1) := by
  rw [Exit.lastIndex_some, stageExperiment_count]

theorem stage_last_radius (p : Experiment) (j : ℕ) :
    (sample (stageExperiment p j) (stageCount j-1)).position 1 = stageMesh p j := by
  have hKnat : 1 ≤ stageCount j := Nat.succ_le_of_lt (stageCount_pos j)
  have hK : (stageCount j : ℝ) ≠ 0 := by
    exact_mod_cast ne_of_gt (stageCount_pos j)
  change p.r0 - ((stageCount j-1 : ℕ) : ℝ)*(p.r0/(stageCount j : ℝ)) =
    p.r0/(stageCount j : ℝ)
  rw [Nat.cast_sub hKnat, Nat.cast_one]
  field_simp
  <;> ring

theorem stage_lastTime (p : Experiment) (j : ℕ) :
    Exit.lastTime (stageExperiment p j) = p.r0/p.kappa-stageMesh p j/p.kappa := by
  have hKnat : 1 ≤ stageCount j := Nat.succ_le_of_lt (stageCount_pos j)
  have hK : (stageCount j : ℝ) ≠ 0 := by
    exact_mod_cast ne_of_gt (stageCount_pos j)
  have hk : p.kappa ≠ 0 := ne_of_gt p.normalization_pos
  simp only [Exit.lastTime, stage_lastIndex, Option.getD_some]
  change ((stageCount j-1 : ℕ) : ℝ)*(stageMesh p j/p.kappa) = _
  rw [Nat.cast_sub hKnat, Nat.cast_one]
  unfold stageMesh
  field_simp
  <;> ring

theorem stage_lastTime_limit (p : Experiment) :
    Tendsto (fun j => Exit.lastTime (stageExperiment p j)) atTop (𝓝 (p.r0/p.kappa)) :=
  Exit.lastTime_tendsto p (stageMesh p) (stageMesh_pos p) (stageMesh_limit p)

theorem stage_last_radius_limit (p : Experiment) :
    Tendsto (fun j => (sample (stageExperiment p j) (stageCount j-1)).position 1)
      atTop (𝓝 0) := by
  simpa only [stage_last_radius] using stageMesh_limit p

#print axioms stageCount
#print axioms stageCount_ge_four
#print axioms stageCount_pos
#print axioms stageMesh
#print axioms stageMesh_pos
#print axioms stageExperiment
#print axioms stageExperiment_count
#print axioms stage_mass_pos
#print axioms stageMesh_limit
#print axioms stageCount_real_limit
#print axioms cellSample
#print axioms cell_radius
#print axioms cell_radius_positive
#print axioms cell_source_event
#print axioms cell_regular
#print axioms cell_affine_payload
#print axioms stage_lastIndex
#print axioms stage_last_radius
#print axioms stage_lastTime
#print axioms stage_lastTime_limit
#print axioms stage_last_radius_limit

end SixBirdsBH.Singularity.Curvature
