import SixBirdsBH.Replica.Gravitational.PinchMarginal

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

abbrev circle := (haarAddCircle : Measure CanonicalHalfAngle)
abbrev pairLaw (l : ℝ) := (law l).prod (law l)

theorem fold_pair {f : Cell l × Cell l → ℝ} (hf : Continuous f) :
    (∫ p, wgt l p.1 * (wgt l p.2 * f (coord h p.1,coord h p.2)) ∂circle.prod circle) =
      ∫ p, f p ∂pairLaw l := by
  haveI := bohr_raw_q_probability_measure_isProb h
  have hc : Continuous (fun p : CanonicalHalfAngle × CanonicalHalfAngle =>
      wgt l p.1 * (wgt l p.2 * f (coord h p.1,coord h p.2))) :=
    ((wgt_cont h).comp continuous_fst).mul (((wgt_cont h).comp continuous_snd).mul
      (hf.comp ((coord_cont h).prodMap (coord_cont h))))
  have ht := continuous_parametric_integral_of_continuous (μ := law l)
    (f := fun x y : Cell l => f (x,y)) hf isCompact_univ
  simp only [Measure.restrict_univ] at ht
  rw [integral_prod _ (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
    integral_prod f (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
    ←fold h ht]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  dsimp only
  rw [integral_const_mul,fold h (f := fun y => f (coord h x,y))
    (hf.comp (continuous_const.prodMk continuous_id))]

#print axioms fold_pair
end SixBirdsBH.Replica.Gravitational.Pinch
