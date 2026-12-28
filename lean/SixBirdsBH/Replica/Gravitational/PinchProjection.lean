import SixBirdsBH.Replica.Gravitational.PinchSeparation

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.Pinch
open Filter MeasureTheory
open scoped BigOperators Topology
set_option maxHeartbeats 620000


open Set BohrThermalEmissionContinuumReturn
open SourceLimit hiding X
variable {l : ℝ} (h : 0 < l)

open Polynomial BohrBeyEquilibrium
variable {u v f g p y : ℝ[X]} {n m : ℕ}

theorem symmetry (lam x y : ℝ) :
    bohrMehlerKernel lam y x = bohrMehlerKernel lam x y := by
  unfold bohrMehlerKernel
  dsimp only
  congr 1
  apply tprod_congr
  intro j
  unfold bohrMehlerDenomFactor
  ring

abbrev bary (h : 0 < l) (p : ℝ[X]) := averageK h (endpoint (probe l p))

theorem by_tests (u v : ℝ[X]) :
    T l (nativeK h) u v = ∫ x, bary h u x * probe l v x ∂law l := by
  haveI := bohr_raw_q_probability_measure_isProb h
  rw [T,integral_prod_symm _ (pair_int h u v)]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  dsimp only
  change _ = (∫ y, nativeK h (x,y) * u.eval y.val ∂law l) * v.eval x.val
  rw [←integral_mul_const]
  apply integral_congr_ae
  refine ae_of_all _ fun y => ?_
  exact congrArg (fun z => z * u.eval y.val * v.eval x.val) (symmetry l x.val y.val)

theorem project_eq (hp : Project (canonicalHeatQ l) u f) :
    probe l f = bary h u := by
  apply sub_eq_zero.mp
  apply separate h
  intro v
  haveI := bohr_raw_q_probability_measure_isProb h
  have hi (g : SingleTest l) : Integrable (fun x => g x * probe l v x) (law l) :=
    (g*probe l v).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  simp only [ContinuousMap.sub_apply,sub_mul,integral_sub (hi _) (hi _)]
  rw [←by_tests h u v,←insertion h,single_field hp,marginal h,sub_eq_zero]
  simp [probe]

#print axioms symmetry
#print axioms by_tests
#print axioms project_eq
end SixBirdsBH.Replica.Gravitational.Pinch
