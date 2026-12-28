import SixBirdsBH.Singularity.Localization.Mixture
import SixBirdsBH.Limits.Witness.CellQuantum
import SixBirdsBH.Limits.Witness.CapacityReturn

/-! Actual P43 route-density cell probabilities and real cell-diagonal
readouts. Weights are generic: a separate geometry consumer supplies curvature.
The terminal conditional qubit is obtained from the actual density block and
its actual strictly positive probability. No desired probability or density is
an input. This file does not identify an exact expectation with a finite-shot
physical measurement or with an admissible limiting quantum observable. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder

namespace SixBirdsBH.Singularity.Curvature

open SixBirdsQGGR
open SixBirdsBH.Singularity.Localization
open SixBirdsBH.Singularity.Completion.Model
open SixBirdsBH.Limits.WitnessReturn
attribute [local instance] Classical.propDecidable

/-- Natural final spatial cell. Cell zero remains the outer/dipole cell. -/
def terminalCell (j : ℕ) : Fin (cellCount (resolutionDepth j)) :=
  ⟨cellCount (resolutionDepth j)-1, by have := cellCount_pos (resolutionDepth j); omega⟩

theorem terminalCell_ne_zero (j : ℕ) : (terminalCell j).val ≠ 0 := by
  have := shifted_cell_count_lower j
  change cellCount (resolutionDepth j)-1 ≠ 0
  omega

/-- Actual source probability of a cell projector, using ordinary trace-one
routeDensity, with no supplied probability table. -/
def cellProbability (j : ℕ) (b : Bool) (c : Fin (cellCount (resolutionDepth j))) : ℝ :=
  densityCellMass (routeDensity j b) (routeCell (resolutionDepth j) c)

theorem cellProbability_eq_cellEnergy (j : ℕ) (b : Bool)
    (c : Fin (cellCount (resolutionDepth j))) :
    cellProbability j b c =
      cellEnergy (routeCell (resolutionDepth j) c) (routeVector (resolutionDepth j) b) := by
  simp [cellProbability, densityCellMass, routeDensity, realDensity, Density.pure,
    Matrix.vecMulVec, cellEnergy, routeVector, Complex.normSq_ofReal, pow_two]

theorem cellProbability_sum (j : ℕ) (b : Bool)
    (c : Fin (cellCount (resolutionDepth j))) :
    cellProbability j b c = ∑ s : Fin 2, (normalizedRoute (resolutionDepth j) b (c,s))^2 := by
  rw [cellProbability_eq_cellEnergy]
  simp [cellEnergy, routeCell, routeVector, Finset.sum_product, Complex.normSq_ofReal,
    ← pow_two]

theorem cellProbability_exact (j : ℕ) (b : Bool)
    (c : Fin (cellCount (resolutionDepth j))) :
    cellProbability j b c =
      if c.val = 0 then (1+(delta (resolutionDepth j))^2)/
        ((cellCount (resolutionDepth j):ℝ)+(delta (resolutionDepth j))^2)
      else 1/((cellCount (resolutionDepth j):ℝ)+(delta (resolutionDepth j))^2) := by
  rw [cellProbability_eq_cellEnergy, actual_route_cell_energy]

theorem cellProbability_nonneg (j : ℕ) (b : Bool)
    (c : Fin (cellCount (resolutionDepth j))) : 0 ≤ cellProbability j b c := by
  rw [cellProbability_eq_cellEnergy]
  exact cell_energy_nonneg _ _

theorem terminal_probability_exact (j : ℕ) (b : Bool) :
    cellProbability j b (terminalCell j) =
      1/((cellCount (resolutionDepth j):ℝ)+(delta (resolutionDepth j))^2) := by
  rw [cellProbability_exact]
  rw [if_neg (terminalCell_ne_zero j)]

theorem terminal_probability_pos (j : ℕ) (b : Bool) :
    0 < cellProbability j b (terminalCell j) := by
  rw [terminal_probability_exact]
  have hk : (0:ℝ) < cellCount (resolutionDepth j) := by
    exact_mod_cast cellCount_pos (resolutionDepth j)
  positivity

theorem cellProbability_le_localization (j : ℕ) (b : Bool)
    (c : Fin (cellCount (resolutionDepth j))) :
    cellProbability j b c ≤
      localizationIndex (routeSpace (resolutionDepth j) b) (routeCell (resolutionDepth j)) := by
  have h := ratio_le_localization (routeSpace (resolutionDepth j) b)
    (routeCell (resolutionDepth j)) (routeVector (resolutionDepth j) b)
    (normalized_route_in_actual_carrier _ b) (route_vector_nonzero _ b) c
  simpa only [cellRatio, route_vector_unit_energy, div_one,
    ← cellProbability_eq_cellEnergy] using h

theorem cellProbability_le_capacity (j : ℕ) (b : Bool)
    (c : Fin (cellCount (resolutionDepth j))) :
    cellProbability j b c ≤ routeCapacity j b :=
  (cellProbability_le_localization j b c).trans
    ((route_actual_clipped_capacity (resolutionDepth j) b).trans (min_le_right _ _))

/-- All entries in a non-dipole cell's actual density block, including
off-diagonals, are computed from the original normalized source vector. -/
theorem nonzero_cell_density_entry (j : ℕ) (b : Bool)
    (c : Fin (cellCount (resolutionDepth j))) (hc : c.val ≠ 0) (s t : Fin 2) :
    (routeDensity j b).matrix (c,s) (c,t) =
      ((1/routeNormSq (resolutionDepth j):ℝ):ℂ) := by
  have hv (a : Fin 2) : normalizedRoute (resolutionDepth j) b (c,a) =
      1/Real.sqrt (routeNormSq (resolutionDepth j)) := by
    simp [normalizedRoute, rawRoute, broad, needle, hc]
  have he : (1/Real.sqrt (routeNormSq (resolutionDepth j))) *
      (1/Real.sqrt (routeNormSq (resolutionDepth j))) =
      1/routeNormSq (resolutionDepth j) := by
    rw [← pow_two, div_pow, Real.sq_sqrt (route_norm_sq_pos _).le]
    norm_num
  change (normalizedRoute (resolutionDepth j) b (c,s):ℂ) *
    star (normalizedRoute (resolutionDepth j) b (c,t):ℂ) = _
  rw [hv, hv]
  simpa only [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
    using congrArg (fun x : ℝ => (x:ℂ)) he

/-- The actual compressed two-by-two block divided by its actual cell mass.
Only the positive terminal probability is used for its quantum interpretation. -/
def conditionalMatrix (j : ℕ) (b : Bool)
    (c : Fin (cellCount (resolutionDepth j))) : CMatrix (Fin 2) (Fin 2) :=
  fun s t => (routeDensity j b).matrix (c,s) (c,t) / (cellProbability j b c:ℂ)

theorem terminal_conditional_plus (j : ℕ) (b : Bool) :
    conditionalMatrix j b (terminalCell j) = cellPlusState.matrix := by
  rw [cellPlusState_matrix]
  ext s t
  unfold conditionalMatrix
  rw [nonzero_cell_density_entry j b _ (terminalCell_ne_zero j), terminal_probability_exact]
  have hk : (0:ℝ) < cellCount (resolutionDepth j) := by
    exact_mod_cast cellCount_pos (resolutionDepth j)
  have hd : (cellCount (resolutionDepth j):ℝ)+(delta (resolutionDepth j))^2 ≠ 0 := by
    positivity
  have hn := ne_of_gt (route_norm_sq_pos (resolutionDepth j))
  have hreal : (1/routeNormSq (resolutionDepth j)) /
      (1/((cellCount (resolutionDepth j):ℝ)+(delta (resolutionDepth j))^2)) =
        (1/2 : ℝ) := by
    unfold routeNormSq at hn ⊢
    field_simp [hd, hn]
    <;> ring
  convert congrArg (fun r : ℝ => (r : ℂ)) hreal using 1 <;>
    push_cast <;> norm_num

/-- A genuine normalized positive quantum state, with the actual conditional
matrix as its matrix field. Positivity is transported along the earned entry
identity, not assumed as a recognition field. -/
def terminalDensity (j : ℕ) (b : Bool) : Density (Fin 2) where
  matrix := conditionalMatrix j b (terminalCell j)
  positive := by rw [terminal_conditional_plus]; exact cellPlusState.positive
  trace_one := by rw [terminal_conditional_plus]; exact cellPlusState.trace_one

theorem terminalDensity_eq_plus (j : ℕ) (b : Bool) : terminalDensity j b = cellPlusState := by
  have hm : (terminalDensity j b).matrix = cellPlusState.matrix := terminal_conditional_plus j b
  have matrix_ext (rho sigma : Density (Fin 2)) (h : rho.matrix = sigma.matrix) :
      rho = sigma := by
    rcases rho with ⟨A,hA,hT⟩
    rcases sigma with ⟨B,hB,hS⟩
    change A = B at h
    cases h
    rfl
  exact matrix_ext _ _ hm

/-- Real cell weights tensored with the internal identity, represented as an
actual Hermitian diagonal operator on the original source sites. -/
def weightedObservable (j : ℕ) (w : Fin (cellCount (resolutionDepth j)) → ℝ) :
    CMatrix (Sites (resolutionDepth j)) (Sites (resolutionDepth j)) :=
  Matrix.diagonal (fun p => (w p.1:ℂ))

theorem weightedObservable_hermitian (j : ℕ)
    (w : Fin (cellCount (resolutionDepth j)) → ℝ) : (weightedObservable j w).IsHermitian := by
  apply Matrix.isHermitian_diagonal_iff.mpr
  intro p
  simp [isSelfAdjoint_iff]

def routeMean (j : ℕ) (b : Bool) (w : Fin (cellCount (resolutionDepth j)) → ℝ) : ℝ :=
  (Matrix.trace ((routeDensity j b).matrix * weightedObservable j w)).re

theorem routeMean_sum (j : ℕ) (b : Bool)
    (w : Fin (cellCount (resolutionDepth j)) → ℝ) :
    routeMean j b w = ∑ c, w c * cellProbability j b c := by
  unfold routeMean weightedObservable routeDensity
  rw [real_pure_diagonal_trace, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro c _
  rw [cellProbability_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  ring

theorem terminal_contribution_le_mean (j : ℕ) (b : Bool)
    (w : Fin (cellCount (resolutionDepth j)) → ℝ) (hw : ∀ c, 0 ≤ w c) :
    w (terminalCell j) * cellProbability j b (terminalCell j) ≤ routeMean j b w := by
  rw [routeMean_sum]
  exact Finset.single_le_sum
    (fun c _ => mul_nonneg (hw c) (cellProbability_nonneg j b c)) (Finset.mem_univ _)

/-- Actual trace numerator for the cell-restricted weighted projector. -/
def cellWeightedMass (j : ℕ) (b : Bool)
    (w : Fin (cellCount (resolutionDepth j)) → ℝ)
    (c : Fin (cellCount (resolutionDepth j))) : ℝ :=
  routeMean j b (fun a => if a = c then w c else 0)

theorem cellWeightedMass_eq (j : ℕ) (b : Bool)
    (w : Fin (cellCount (resolutionDepth j)) → ℝ)
    (c : Fin (cellCount (resolutionDepth j))) :
    cellWeightedMass j b w c = w c * cellProbability j b c := by
  rw [cellWeightedMass, routeMean_sum]
  simp

/-- Conditional cell readout: actual weighted projector trace divided by its
actual nonzero Born mass. This is not an unconditional expectation bound. -/
theorem terminal_conditional_weight (j : ℕ) (b : Bool)
    (w : Fin (cellCount (resolutionDepth j)) → ℝ) :
    cellWeightedMass j b w (terminalCell j) / cellProbability j b (terminalCell j) =
      w (terminalCell j) := by
  rw [cellWeightedMass_eq]
  exact mul_div_cancel_right₀ _ (ne_of_gt (terminal_probability_pos j b))

#print axioms terminalCell
#print axioms terminalCell_ne_zero
#print axioms cellProbability
#print axioms cellProbability_eq_cellEnergy
#print axioms cellProbability_sum
#print axioms cellProbability_exact
#print axioms cellProbability_nonneg
#print axioms terminal_probability_exact
#print axioms terminal_probability_pos
#print axioms cellProbability_le_localization
#print axioms cellProbability_le_capacity
#print axioms nonzero_cell_density_entry
#print axioms conditionalMatrix
#print axioms terminal_conditional_plus
#print axioms terminalDensity
#print axioms terminalDensity_eq_plus
#print axioms weightedObservable
#print axioms weightedObservable_hermitian
#print axioms routeMean
#print axioms routeMean_sum
#print axioms terminal_contribution_le_mean
#print axioms cellWeightedMass
#print axioms cellWeightedMass_eq
#print axioms terminal_conditional_weight

end SixBirdsBH.Singularity.Curvature
