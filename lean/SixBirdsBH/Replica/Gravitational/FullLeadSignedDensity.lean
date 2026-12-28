import SixBirdsBH.Replica.Gravitational.FullLeadPhysicalReturn
import Mathlib.Analysis.Fourier.Inversion

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.FullLead
open SixBirdsQGGR SixBirdsBH.Replica.Scrambling Filter Set
open scoped Matrix Matrix.Norms.L2Operator Topology InnerProductSpace
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1300000
variable {Λ I R E G : Type} [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    {l : Filter Λ}

open MeasureTheory FourierTransform SchwartzMap
open scoped SchwartzMap Real ComplexConjugate ContDiff
namespace Gap
variable (d : Gap)

def power (x : ℝ) : ℂ := ↑(‖d.v x‖^2)

theorem power_id :
    d.power = (Ioi (0 : ℝ)).indicator (weighted d.tone : ℝ → ℂ) := by
  ext1 x
  by_cases hx : 0 < x
  · rw [indicator_of_mem (show x ∈ Ioi 0 from hx)]
    exact d.spectrum hx.le
  · simp [power,d.dim (le_of_not_gt hx),hx]

theorem power_cont : Continuous d.power := Complex.continuous_ofReal.comp
  (d.v_cont.norm.pow 2)

theorem power_mem : Integrable d.power := by
  rw [d.power_id]
  exact (weighted d.tone).integrable.indicator measurableSet_Ioi

theorem transform (t : ℝ) :
    𝓕 d.power t = d.correlation ((2*π)*t) := by
  rw [Real.fourier_real_eq_integral_exp_smul,d.power_id,correlation,half]
  rw [← integral_indicator measurableSet_Ioi]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [show -2 * π * x * t = -(2*π*t)*x by ring]
  by_cases hx : x ∈ Ioi (0:ℝ)
  · rw [indicator_of_mem hx,indicator_of_mem hx]
    exact mul_comm _ _
  · rw [indicator_of_notMem hx,indicator_of_notMem hx,smul_zero]

theorem mirror (t : ℝ) :
    d.correlation (-t) = conj (d.correlation t) := by
  unfold correlation half
  rw [← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp [weighted_eq,phase,← Complex.exp_conj]

end Gap

#print axioms Gap.power_id
#print axioms Gap.power_cont
#print axioms Gap.power_mem
#print axioms Gap.transform
#print axioms Gap.mirror
end SixBirdsBH.Replica.Gravitational.FullLead
