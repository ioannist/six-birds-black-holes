import SixBirdsBH.Replica.Gravitational.PinchPowers

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.Pinch
open Filter MeasureTheory
open scoped BigOperators Topology
set_option maxHeartbeats 620000


open Set AddCircle BohrThermalEmissionContinuumReturn
open SourceLimit hiding X
local instance : Fact (0 < (2*Real.pi : ℝ)) := ⟨by positivity⟩
variable {l : ℝ} (h : 0 < l)

open Polynomial
variable {u v f g p y : ℝ[X]} {n m : ℕ}

theorem pair_int (u v : ℝ[X]) : Integrable (fun p : Cell l × Cell l =>
    nativeK h p * u.eval p.1.val * v.eval p.2.val) (pairLaw l) := by
  haveI := bohr_raw_q_probability_measure_isProb h
  exact (((nativeK h).continuous.mul ((probe l u).continuous.comp continuous_fst)).mul
    ((probe l v).continuous.comp continuous_snd)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

theorem power_left (n : ℕ) (v : ℝ[X]) :
    form (canonicalHeatQ l) (Sym B) (X^n) v = T l (nativeK h) (X^n) v := by
  induction v using poly with
  | power i => exact powers h n i
  | plus f g hf hg =>
    simp only [form,link,T,map_add,mul_add,eval_add] at hf hg ⊢
    rw [integral_add (pair_int h _ f) (pair_int h _ g),hf,hg]
  | scale a f hf =>
    simp only [form,link,T,map_smul,mul_smul_comm,eval_smul,smul_eq_mul] at hf ⊢
    simp_rw [mul_left_comm _ a,integral_const_mul,hf]

theorem insertion (u v : ℝ[X]) :
    form (canonicalHeatQ l) (Sym B) u v = T l (nativeK h) u v := by
  induction u using poly with
  | power i => exact power_left h i v
  | plus f g hf hg =>
    simp only [form,link,T,map_add,mul_add,add_mul,eval_add] at hf hg ⊢
    rw [integral_add (pair_int h f v) (pair_int h g v),hf,hg]
  | scale a f hf =>
    simp only [form,link,T,map_smul,smul_mul_assoc,mul_smul_comm,eval_smul,smul_eq_mul] at hf ⊢
    simp_rw [mul_left_comm _ a, mul_assoc a, integral_const_mul,hf]

#print axioms pair_int
#print axioms power_left
#print axioms insertion
end SixBirdsBH.Replica.Gravitational.Pinch
