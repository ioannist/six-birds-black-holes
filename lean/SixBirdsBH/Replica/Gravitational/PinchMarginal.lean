import SixBirdsBH.Replica.Gravitational.PinchCircle
import SixBirdsBH.Replica.Gravitational.PinchMajorant
import SixBirdsBH.Replica.SynchronizedMarginalMoment

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.Pinch
open Filter MeasureTheory
open scoped BigOperators Topology
set_option maxHeartbeats 620000


open Set AddCircle SourceLimit BohrThermalEmissionContinuumReturn
local instance : Fact (0 < (2*Real.pi : ℝ)) := ⟨by positivity⟩
variable {l : ℝ} (h : 0 < l)

open Polynomial
variable {u v f g p y : ℝ[X]} {n m : ℕ}

abbrev law (l : ℝ) := bohrRawQProbabilityMeasure l
def probe (l : ℝ) (u : ℝ[X]) : SingleTest l :=
  ⟨fun x => u.eval x.val, u.continuous.comp continuous_subtype_val⟩

include h in
theorem monomial_integral (n : ℕ) :
    state (canonicalHeatQ l) ((Sym A)^n) = ∫ x, x.val^n ∂law l := by
  apply Complex.ofReal_injective
  have hc : Continuous (fun x : Cell l => x.val^n) := continuous_subtype_val.pow n
  rw [← fold h hc,←integral_complex_ofReal]
  simp only [Complex.ofReal_mul,Complex.ofReal_pow,wgt_cast h,coord_cast]
  have hT := canonical_q_bank_tail_spectral (T := 2*Real.pi) l h n 0
  have hd : dye (canonicalHeatQ l) A A = canonicalHeatQ l := by simp [dye,deg,A]
  rw [state,tr,Sym,synchronized_trace_single_colour_moment,hd,←Complex.ofRealHom_eq_coe,
    canonical_q_bank_tail_map]
  simpa only [Complex.ofRealHom_eq_coe,canonical_q_scaled_hermite_zero,mul_one] using hT.symm

include h in
theorem marginal (p : ℝ[X]) :
    state (canonicalHeatQ l) (onA p) = ∫ x, p.eval x.val ∂law l := by
  haveI := bohr_raw_q_probability_measure_isProb h
  have hi (u : ℝ[X]) : Integrable (fun x : Cell l => u.eval x.val) (law l) :=
    (probe l u).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  induction p using poly with
  | power i =>
    simp only [map_pow,Polynomial.aeval_X,eval_pow,eval_X]
    exact monomial_integral h i
  | plus f g hf hg =>
    simp only [map_add,eval_add,integral_add (hi f) (hi g),hf,hg]
  | scale a f hf =>
    simp only [map_smul,eval_smul,smul_eq_mul,integral_const_mul,hf]

#print axioms monomial_integral
#print axioms marginal
end SixBirdsBH.Replica.Gravitational.Pinch
