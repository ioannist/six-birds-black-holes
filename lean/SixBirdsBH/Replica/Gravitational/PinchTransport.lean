import SixBirdsBH.Replica.Gravitational.PinchInsertion
import SixBirdsBH.Replica.Gravitational.FrozenOuter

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

variable {W : Cell l × Cell l → ℝ}
def dif (p : Cell l × Cell l) := p.1.val - p.2.val

theorem dif_cont (l : ℝ) : Continuous (dif (l := l)) := by unfold dif;fun_prop

include h in
theorem test_int (hw : Continuous W) (u v : ℝ[X]) :
    Integrable (fun p => W p * u.eval p.1.val * v.eval p.2.val) (pairLaw l) := by
  haveI := bohr_raw_q_probability_measure_isProb h
  exact ((hw.mul ((probe l u).continuous.comp continuous_fst)).mul
    ((probe l v).continuous.comp continuous_snd)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

include h in
theorem delta_T (hw : Continuous W) :
    delta (T l W) = T l (fun s => dif s * W s) := by
  funext u v
  rw [delta,T,←integral_sub (test_int h hw (u*X) v) (test_int h hw u (X*v))]
  apply integral_congr_ae
  refine ae_of_all _ fun s => ?_
  simp only [eval_mul,eval_X,dif]
  ring

include h in
theorem step_T (hw : Continuous W) (r : ℝ) :
    step r (T l W) = T l (fun s => (1-r*(dif s)^2)*W s) := by
  funext u v
  have hc : Continuous (fun s => dif s * W s) := (dif_cont l).mul hw
  have hc' : Continuous (fun s => dif s * (dif s * W s)) := (dif_cont l).mul hc
  rw [step,delta_T h hw,delta_T h hc]
  simp only [T]
  rw [←integral_const_mul,←integral_sub (test_int h hw u v) ((test_int h hc' u v).const_mul _)]
  apply integral_congr_ae
  refine ae_of_all _ fun s => ?_
  dsimp only
  ring

#print axioms dif_cont
#print axioms test_int
#print axioms delta_T
#print axioms step_T
end SixBirdsBH.Replica.Gravitational.Pinch
