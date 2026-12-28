import SixBirdsBH.Replica.Gravitational.PinchTransport
import SixBirdsBH.Replica.Gravitational.MarkedBand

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

include h in
theorem off_diagonal : ∀ᵐ s ∂pairLaw l, s.1 ≠ s.2 := by
  let μ : Measure ℝ := qLaw h
  haveI : NoAtoms μ := by
    change NoAtoms (volume.withDensity (fun x => ENNReal.ofReal (bohrRawQDensity l x)))
    infer_instance
  haveI := bohr_raw_q_probability_measure_isProb h
  refine (Measure.ae_prod_iff_ae_ae
    (measurableSet_eq_fun measurable_fst measurable_snd).compl).mpr (.of_forall fun x => ?_)
  rw [law,←MarkedLimit.projection h]
  refine (ae_map_iff (show Measurable (point h) from continuous_projIcc.measurable).aemeasurable
    (measurableSet_eq_fun measurable_const measurable_id).compl).mpr ?_
  filter_upwards [supported h,μ.ae_ne x.val] with y hy hn
  intro he
  apply hn
  rw [point,projIcc_of_mem _ (abs_le.mp hy)] at he
  exact (congrArg Subtype.val he).symm

def rate (l : ℝ) := 1/(1+4*bohrRawRadius l^2)
def multiplier (s : Cell l × Cell l) := 1-rate l*(dif s)^2
theorem multiplier_cont (l : ℝ) : Continuous (multiplier (l := l)) :=
  continuous_const.sub (continuous_const.mul ((dif_cont l).pow 2))

include h in
theorem contract : ∀ᵐ s ∂pairLaw l, 0 ≤ multiplier s ∧ multiplier s < 1 := by
  filter_upwards [off_diagonal h] with s hs
  have hr : 0 < 1 + 4*(bohrRawRadius l)^2 := by positivity
  have hg : 0 < (s.1.val - s.2.val)^2 :=
    sq_pos_of_ne_zero (sub_ne_zero.mpr (fun he => hs (Subtype.ext he)))
  unfold multiplier rate dif
  rw [one_div,inv_mul_eq_div]
  refine ⟨sub_nonneg.mpr ((div_le_iff₀ hr).mpr ?_),sub_lt_self _ (div_pos hg hr)⟩
  obtain ⟨a,b⟩ := s.1.2
  obtain ⟨c,d⟩ := s.2.2
  nlinarith [mul_nonneg (show 0 ≤ 2*bohrRawRadius l-(s.1.val-s.2.val) by linarith)
    (show 0 ≤ 2*bohrRawRadius l+(s.1.val-s.2.val) by linarith)]

#print axioms off_diagonal
#print axioms multiplier_cont
#print axioms contract
end SixBirdsBH.Replica.Gravitational.Pinch
