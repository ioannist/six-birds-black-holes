import SixBirdsBH.Replica.Gravitational.PinchShared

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

theorem evaluated (p u v : ℝ[X]) (x : Cell l) :
    (∫ s, weightAt h p s x * probe l u s.1 * probe l v s.2 ∂pairLaw l) =
      2 * (probe l p x)^2 * (bary h u x * bary h v x) := by
  haveI := bohr_raw_q_probability_measure_isProb h
  let F (a : ℝ[X]) (y : Cell l) := nativeK h (x,y) * probe l a y
  change _ = 2 * (probe l p x)^2 *
    ((∫ y, F u y ∂law l) * (∫ y, F v y ∂law l))
  rw [←integral_prod_mul,←integral_const_mul]
  apply integral_congr_ae
  refine ae_of_all _ fun s => ?_
  dsimp only [weightAt,F]
  ring

theorem joint_measure (p : ℝ[X]) :
    majorant (canonicalHeatQ l) p = T l (shared h p) := by
  funext u v
  obtain ⟨f,hf⟩ := sandwich (dye (canonicalHeatQ l)) (by decide : A ≠ B) u
  obtain ⟨g,hg⟩ := sandwich (dye (canonicalHeatQ l)) (by decide : A ≠ B) v
  rw [bound (heat_ok h) _ hf hg, marginal h, ←integral_const_mul, swap_integrals]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  dsimp only
  rw [evaluated,← project_eq h hf,← project_eq h hg]
  simp only [probe,ContinuousMap.coe_mk,eval_mul]
  ring

#print axioms evaluated
#print axioms joint_measure
end SixBirdsBH.Replica.Gravitational.Pinch
