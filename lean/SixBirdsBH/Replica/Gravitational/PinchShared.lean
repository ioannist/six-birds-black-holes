import SixBirdsBH.Replica.Gravitational.PinchProjection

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

def weightAt (h : 0 < l) (p : ℝ[X]) (s : Cell l × Cell l) (x : Cell l) :=
  2 * (probe l p x)^2 * nativeK h (x,s.1) * nativeK h (x,s.2)

theorem weight_cont (p : ℝ[X]) : Continuous (Function.uncurry (weightAt h p)) := by
  unfold Function.uncurry weightAt
  have hc := (nativeK h).continuous
  have hf := (probe l p).continuous
  fun_prop

def shared (h : 0 < l) (p : ℝ[X]) : SquareTest l := by
  haveI := bohr_raw_q_probability_measure_isProb h
  refine ⟨fun s => ∫ x, weightAt h p s x ∂law l,?_⟩
  have ht := continuous_parametric_integral_of_continuous (μ := law l)
    (f := weightAt h p) (weight_cont h p) isCompact_univ
  simpa only [Measure.restrict_univ] using ht

theorem swap_integrals (p u v : ℝ[X]) :
    T l (shared h p) u v =
      ∫ x, ∫ s, weightAt h p s x * probe l u s.1 * probe l v s.2 ∂pairLaw l ∂law l := by
  haveI := bohr_raw_q_probability_measure_isProb h
  have hh : Continuous (fun z : (Cell l × Cell l) × Cell l =>
      weightAt h p z.1 z.2 * probe l u z.1.1 * probe l v z.1.2) :=
    ((weight_cont h p).mul ((probe l u).continuous.comp
      (continuous_fst.comp continuous_fst))).mul
        ((probe l v).continuous.comp (continuous_snd.comp continuous_fst))
  have hi : Integrable (fun z : (Cell l × Cell l) × Cell l =>
      weightAt h p z.1 z.2 * probe l u z.1.1 * probe l v z.1.2) ((pairLaw l).prod (law l)) :=
    hh.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [←integral_prod_symm _ hi,integral_prod _ hi]
  apply integral_congr_ae
  refine ae_of_all _ fun s => ?_
  dsimp only
  rw [integral_mul_const,integral_mul_const]
  rfl

#print axioms weight_cont
#print axioms swap_integrals
end SixBirdsBH.Replica.Gravitational.Pinch
