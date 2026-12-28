import SixBirdsBH.Singularity.Localization.Ladder
import SixBirdsBH.Singularity.Localization.UnionLedger

/-! Discriminating physical mixture control. Mixing the two actual finite
pure source densities has trace one and the same cell masses as each route;
it is different from the coherent-span projector, whose trace is two. -/
noncomputable section
open scoped BigOperators Matrix
namespace SixBirdsBH.Singularity.Localization
open SixBirdsQGGR
open SixBirdsBH.Singularity.Completion.Model

def routeMixture (j : Nat) : Density (Sites (resolutionDepth j)) :=
  Density.mix (1/2) (by norm_num) (by norm_num) (routeDensity j true) (routeDensity j false)

def densityCellMass {I : Type*} [Fintype I] [DecidableEq I] (ρ : Density I) (B : Finset I) : ℝ :=
  ∑p∈B,(ρ.matrix p p).re

theorem mixture_diagonal (j : Nat) (p : Sites (resolutionDepth j)) :
    ((routeMixture j).matrix p p).re=
      (normalizedRoute (resolutionDepth j) true p)^2/2+
      (normalizedRoute (resolutionDepth j) false p)^2/2 := by
  simp [routeMixture,Density.mix,routeDensity,realDensity,Density.pure,Matrix.vecMulVec,
    Complex.real_smul,Complex.mul_re,pow_two]
  ring

theorem actual_mixture_cell_mass (j : Nat) (r : Fin (cellCount (resolutionDepth j))) :
    densityCellMass (routeMixture j) (routeCell (resolutionDepth j) r)=
      if r.val=0 then (1+(delta (resolutionDepth j))^2)/
        ((cellCount (resolutionDepth j) : ℝ)+(delta (resolutionDepth j))^2)
      else 1/((cellCount (resolutionDepth j) : ℝ)+(delta (resolutionDepth j))^2) := by
  have he : densityCellMass (routeMixture j) (routeCell (resolutionDepth j) r)=
      cellEnergy (routeCell (resolutionDepth j) r) (routeVector (resolutionDepth j) true)/2+
      cellEnergy (routeCell (resolutionDepth j) r) (routeVector (resolutionDepth j) false)/2 := by
    simp only [densityCellMass,mixture_diagonal,Finset.sum_add_distrib,←Finset.sum_div,
      cellEnergy,routeVector,Complex.normSq_ofReal,←pow_two]
  rw [he,actual_route_cell_energy,actual_route_cell_energy]
  ring

theorem actual_mixture_first_cell_not_needle (j : Nat) :
    densityCellMass (routeMixture j) (routeCell (resolutionDepth j) 0)<1 := by
  rw [actual_mixture_cell_mass]
  simp only [Fin.val_zero,ite_true]
  rw [←route_localization_exact _ true]
  have h := (route_actual_clipped_capacity (resolutionDepth j) true).trans (min_le_right _ _)
  exact lt_of_le_of_lt h (shifted_strict_route_capacity j true)

theorem actual_mixture_trace (j : Nat) : Matrix.trace (routeMixture j).matrix=1 :=
  (routeMixture j).trace_one

theorem actual_mixture_not_coherent_projector (j : Nat) :
    (routeMixture j).matrix≠frameProjector (unionFrame (resolutionDepth j)) := by
  intro he
  have ht := congrArg Matrix.trace he
  rw [actual_mixture_trace,union_actual_projection_trace] at ht
  norm_num at ht

end SixBirdsBH.Singularity.Localization
