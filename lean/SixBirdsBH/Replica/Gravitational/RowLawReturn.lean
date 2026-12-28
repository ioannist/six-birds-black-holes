import SixBirdsBH.Replica.Gravitational.RowLawOrder
import SixBirdsBH.Replica.Gravitational.RowLawRows
import SixBirdsBH.Replica.Gravitational.FrozenReturn

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.Pinch
open Filter MeasureTheory
open scoped BigOperators Topology
set_option maxHeartbeats 620000


open SixBirdsBH.Evaporation Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator
open SoftClock TwinRecord HardRecord BohrSpectralQuantiles Fermion Quenched
open SourceLimit hiding X
open Polynomial
variable {N P : ℕ → ℕ} {F : ∀ i, Fin 2 → Mat (N i)} {D : ℕ} {l : ℝ} {x : Alg} {p y : ℝ[X]}
variable (h : 0 < l) (H : Frozen N P (mixed l) F)
open BohrThermalEmissionContinuumReturn BohrBeyEquilibrium Set

include h in
theorem deleted (u : SquareTest l) :
    Tendsto (fun j => squaredAverage (offResidual h (slot H j) u)) atTop (𝓝 0) := by
  have ht := ((all_rows h H u).const_mul 2).add
    ((field_mass h H).const_mul (2 * (2*nativeB l * ‖u‖)^2))
  rw [mul_zero,mul_zero,add_zero] at ht
  exact squeeze_zero (fun _ => by unfold squaredAverage; positivity)
    (fun j => deletion_cost h (slot H j) u) ht

/-- All two-variable row tests for the original deterministic pair at once. -/
theorem frozen_rows (s : Sizes N P l) :
    DeterministicRows h (whole H) (fun j => Quenched.dim (N j)) := by
  intro u v hv
  have hv' : v = averageK h u := ContinuousMap.ext hv
  subst v
  have hn := (increasing s).tendsto_atTop
  have ht := ((deleted h H u).const_mul 2).add
    (((ref_limit hn (ordered_law h H s) u (averageK h u)).pow 2).const_mul 2)
  rw [zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,add_zero] at ht
  refine squeeze_zero (fun _ => by unfold detSq squaredAverage; positivity) ?_ ht
  intro j
  dsimp only
  rw [physical s]
  exact avg_le _ _ (reweight h (slot H j) u (averageK h u))

#print axioms deleted
#print axioms frozen_rows
end SixBirdsBH.Replica.Gravitational.Pinch
