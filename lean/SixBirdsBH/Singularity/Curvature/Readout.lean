import SixBirdsBH.Singularity.Curvature.Mesh
import SixBirdsBH.Singularity.Curvature.CellReadout
import SixBirdsBH.Singularity.Calibration.Curvature

/-! The actual angular curvature of every acquired cell is pulled back to a
Hermitian operator on the SAME finite P43 density. A vanishing probability of
the final cell does not bound this growing geometric observable. Its actual
mean diverges; the bounded coordinate below retains that extended endpoint.
No finite-curvature regularity or normal spatial density is asserted. -/
noncomputable section
open scoped BigOperators Matrix

namespace SixBirdsBH.Singularity.Curvature

open Filter Topology
open SixBirdsBH.Singularity.Calibration
open SixBirdsBH.Singularity.Calibration.Sampling
open SixBirdsBH.Singularity.Completion.Model
open SixBirdsBH.Singularity.Localization
open SixBirdsBH.Limits.WitnessReturn
attribute [local instance] Classical.propDecidable

def backgroundCurvature (p : Experiment) : ℝ := 2*p.M/p.r0^3

theorem backgroundCurvature_pos (p : Experiment) : 0 < backgroundCurvature p :=
  div_pos (mul_pos (by norm_num) (stage_mass_pos p)) (pow_pos p.radius_pos 3)

/-- Actual geometric curvature at the SAME full source sample of cell c. -/
def curvatureWeight (p : Experiment) (j : ℕ) (c : Fin (stageCount j)) : ℝ :=
  angularSectional p.M (cellSample p j c).position

theorem curvatureWeight_eq (p : Experiment) (j : ℕ) (c : Fin (stageCount j)) :
    curvatureWeight p j c = 2*p.M/(p.r0-(c.val : ℝ)*stageMesh p j)^3 := by
  rw [curvatureWeight, angularSectional_eq p.M _ (cell_regular p j c), cell_radius]

theorem curvatureWeight_pos (p : Experiment) (j : ℕ) (c : Fin (stageCount j)) :
    0 < curvatureWeight p j c :=
  angularSectional_pos (stage_mass_pos p) (cell_regular p j c)

def terminalCurvature (p : Experiment) (j : ℕ) : ℝ :=
  curvatureWeight p j (terminalCell j)

theorem terminalCurvature_eq (p : Experiment) (j : ℕ) :
    terminalCurvature p j = backgroundCurvature p*(stageCount j : ℝ)^3 := by
  have hR : p.r0 ≠ 0 := ne_of_gt p.radius_pos
  have hK : (stageCount j : ℝ) ≠ 0 := by
    exact_mod_cast ne_of_gt (stageCount_pos j)
  unfold terminalCurvature curvatureWeight
  rw [angularSectional_eq p.M _ (cell_regular p j (terminalCell j))]
  change 2*p.M/((sample (stageExperiment p j) (stageCount j-1)).position 1)^3 = _
  rw [stage_last_radius]
  unfold stageMesh backgroundCurvature
  field_simp [hR,hK]
  <;> ring

theorem terminalCurvature_limit (p : Experiment) :
    Tendsto (terminalCurvature p) atTop atTop := by
  change Tendsto (fun j => terminalCurvature p j) atTop atTop
  simp_rw [terminalCurvature_eq]
  exact Tendsto.const_mul_atTop (backgroundCurvature_pos p)
    ((tendsto_pow_atTop (by decide : 3 ≠ 0)).comp stageCount_real_limit)

/-- This is the curvature of an actual last event, not of an absent endpoint. -/
theorem actual_last_curvature_sample (p : Experiment) (j : ℕ) :
    Exit.lastSample (stageExperiment p j) = some (cellSample p j (terminalCell j)) := by
  rw [Exit.lastSample, stage_lastIndex]
  simp only [Option.bind_some]
  exact cell_source_event p j (terminalCell j)

def meanCurvature (p : Experiment) (j : ℕ) (b : Bool) : ℝ :=
  routeMean j b (curvatureWeight p j)

theorem meanCurvature_sum (p : Experiment) (j : ℕ) (b : Bool) :
    meanCurvature p j b = ∑ c, curvatureWeight p j c*cellProbability j b c :=
  routeMean_sum j b (curvatureWeight p j)

/-- The terminal cell's actual Born probability supplies an explicit lower
bound on the actual curvature expectation. No limit exchange is used. -/
theorem meanCurvature_lower_bound (p : Experiment) (j : ℕ) (b : Bool) :
    (backgroundCurvature p/2)*(stageCount j : ℝ)^2 ≤ meanCurvature p j b := by
  have hK : (0 : ℝ) < stageCount j := by exact_mod_cast stageCount_pos j
  have hK1 : (1 : ℝ) ≤ stageCount j := by
    have h := stageCount_ge_four j
    exact_mod_cast (show 1 ≤ stageCount j by omega)
  have heps : delta (resolutionDepth j) ≤ 1 := by
    have h : (1 : ℝ)/(stageCount j : ℝ) ≤ 1 :=
      (div_le_iff₀ hK).2 (by simpa using hK1)
    simpa only [stageCount, delta, one_div] using h
  have heps0 := (delta_pos (resolutionDepth j)).le
  have heps2 : (delta (resolutionDepth j))^2 ≤ (stageCount j : ℝ) := by
    nlinarith
  have hD : (0 : ℝ) < (stageCount j : ℝ)+(delta (resolutionDepth j))^2 := by
    positivity
  have hDle : (stageCount j : ℝ)+(delta (resolutionDepth j))^2 ≤ 2*(stageCount j : ℝ) := by
    linarith
  have hnum : 0 ≤ backgroundCurvature p*(stageCount j : ℝ)^3 := by
    exact mul_nonneg (backgroundCurvature_pos p).le (pow_nonneg hK.le 3)
  have hterm : (backgroundCurvature p/2)*(stageCount j : ℝ)^2 ≤
      curvatureWeight p j (terminalCell j)*cellProbability j b (terminalCell j) := by
    calc
      (backgroundCurvature p/2)*(stageCount j : ℝ)^2 =
          (backgroundCurvature p*(stageCount j : ℝ)^3)/(2*(stageCount j : ℝ)) := by
        field_simp
        <;> ring
      _ ≤ (backgroundCurvature p*(stageCount j : ℝ)^3)/
          ((stageCount j : ℝ)+(delta (resolutionDepth j))^2) :=
        div_le_div_of_nonneg_left hnum hD hDle
      _ = curvatureWeight p j (terminalCell j)*cellProbability j b (terminalCell j) := by
        rw [show curvatureWeight p j (terminalCell j) =
          backgroundCurvature p*(stageCount j : ℝ)^3 from terminalCurvature_eq p j,
          terminal_probability_exact]
        simp only [mul_one_div, stageCount]
  exact hterm.trans (terminal_contribution_le_mean j b (curvatureWeight p j)
    (fun c => (curvatureWeight_pos p j c).le))

theorem meanCurvature_pos (p : Experiment) (j : ℕ) (b : Bool) :
    0 < meanCurvature p j b := by
  have hK : (0 : ℝ) < stageCount j := by exact_mod_cast stageCount_pos j
  exact lt_of_lt_of_le
    (mul_pos (div_pos (backgroundCurvature_pos p) (by norm_num)) (pow_pos hK 2))
    (meanCurvature_lower_bound p j b)

theorem meanCurvature_limit (p : Experiment) (b : Bool) :
    Tendsto (fun j => meanCurvature p j b) atTop atTop := by
  apply tendsto_atTop_mono (fun j => meanCurvature_lower_bound p j b)
  exact Tendsto.const_mul_atTop (div_pos (backgroundCurvature_pos p) (by norm_num))
    ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp stageCount_real_limit)

theorem terminal_probability_limit (b : Bool) :
    Tendsto (fun j => cellProbability j b (terminalCell j)) atTop (𝓝 0) :=
  squeeze_zero (fun j => cellProbability_nonneg j b (terminalCell j))
    (fun j => cellProbability_le_capacity j b (terminalCell j)) (routeCapacity_limit b)

theorem terminal_conditional_curvature (p : Experiment) (j : ℕ) (b : Bool) :
    cellWeightedMass j b (curvatureWeight p j) (terminalCell j) /
        cellProbability j b (terminalCell j) = terminalCurvature p j :=
  terminal_conditional_weight j b (curvatureWeight p j)

/-- A bounded coordinate for the genuine nonnegative extended curvature.
The actual raw divergence is proved above and is not replaced by this scalar. -/
def boundedCurvature (p : Experiment) (j : ℕ) (b : Bool) : ℝ :=
  1/(1+meanCurvature p j b)

theorem boundedCurvature_pos (p : Experiment) (j : ℕ) (b : Bool) :
    0 < boundedCurvature p j b := by
  unfold boundedCurvature
  exact div_pos (by norm_num) (by linarith [meanCurvature_pos p j b])

theorem boundedCurvature_nonneg (p : Experiment) (j : ℕ) (b : Bool) :
    0 ≤ boundedCurvature p j b := (boundedCurvature_pos p j b).le

theorem boundedCurvature_limit (p : Experiment) (b : Bool) :
    Tendsto (fun j => boundedCurvature p j b) atTop (𝓝 0) := by
  have h : Tendsto (fun j => 1+meanCurvature p j b) atTop atTop :=
    tendsto_atTop_mono (fun j => (by linarith : meanCurvature p j b ≤ 1+meanCurvature p j b))
      (meanCurvature_limit p b)
  simpa only [boundedCurvature, one_div] using tendsto_inv_atTop_zero.comp h

theorem boundedCurvature_threshold (p : Experiment) (j : ℕ) (b : Bool)
    (L : ℝ) (hL : 0 ≤ L) :
    L < meanCurvature p j b ↔ boundedCurvature p j b < 1/(1+L) := by
  have hmu : 0 < 1+meanCurvature p j b := by linarith [meanCurvature_pos p j b]
  have hL1 : 0 < 1+L := by linarith
  rw [boundedCurvature, div_lt_div_iff₀ hmu hL1]
  constructor <;> intro h <;> linarith

/-- Original P43 smooth control, tested by the SAME geometric observable. -/
def smoothCurvature (p : Experiment) (j : ℕ) : ℝ :=
  (Matrix.trace ((smoothDensity j).matrix*weightedObservable j (curvatureWeight p j))).re

theorem smoothCurvature_cell (p : Experiment) (j : ℕ) :
    smoothCurvature p j = curvatureWeight p j (smoothSite j).1 := by
  unfold smoothCurvature smoothDensity weightedObservable
  rw [real_pure_diagonal_trace]
  simp [smoothVector]

theorem smoothCurvature_eq (p : Experiment) (j : ℕ) :
    smoothCurvature p j = 2*p.M/(p.r0-stageMesh p j)^3 := by
  rw [smoothCurvature_cell, curvatureWeight_eq]
  simp only [smoothSite, Fin.val_mk, Nat.cast_one, one_mul]

theorem smoothCurvature_pos (p : Experiment) (j : ℕ) :
    0 < smoothCurvature p j := by
  rw [smoothCurvature_cell]
  exact curvatureWeight_pos p j _

theorem smoothCurvature_limit (p : Experiment) :
    Tendsto (smoothCurvature p) atTop (𝓝 (backgroundCurvature p)) := by
  have hR : p.r0^3 ≠ 0 := pow_ne_zero 3 (ne_of_gt p.radius_pos)
  have hr : Tendsto (fun j => p.r0-stageMesh p j) atTop (𝓝 p.r0) := by
    simpa using (tendsto_const_nhds (x := p.r0)).sub (stageMesh_limit p)
  change Tendsto (fun j => smoothCurvature p j) atTop (𝓝 (backgroundCurvature p))
  simpa only [smoothCurvature_eq, backgroundCurvature] using
    (tendsto_const_nhds (x := 2*p.M)).div (hr.pow 3) hR

#print axioms backgroundCurvature
#print axioms backgroundCurvature_pos
#print axioms curvatureWeight
#print axioms curvatureWeight_eq
#print axioms curvatureWeight_pos
#print axioms terminalCurvature
#print axioms terminalCurvature_eq
#print axioms terminalCurvature_limit
#print axioms actual_last_curvature_sample
#print axioms meanCurvature
#print axioms meanCurvature_sum
#print axioms meanCurvature_lower_bound
#print axioms meanCurvature_pos
#print axioms meanCurvature_limit
#print axioms terminal_probability_limit
#print axioms terminal_conditional_curvature
#print axioms boundedCurvature
#print axioms boundedCurvature_pos
#print axioms boundedCurvature_nonneg
#print axioms boundedCurvature_limit
#print axioms boundedCurvature_threshold
#print axioms smoothCurvature
#print axioms smoothCurvature_cell
#print axioms smoothCurvature_eq
#print axioms smoothCurvature_pos
#print axioms smoothCurvature_limit

end SixBirdsBH.Singularity.Curvature
