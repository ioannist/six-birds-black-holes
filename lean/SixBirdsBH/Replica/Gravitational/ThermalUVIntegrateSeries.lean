import SixBirdsBH.Replica.Gravitational.ThermalUVSeries
import SixBirdsBH.Replica.Gravitational.ThermalUVPrior

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.ThermalUV
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology BigOperators
set_option maxHeartbeats 560000
variable {l a C β lo hi Φ M K L q g Ω T F S : ℝ} {D : ℕ}
variable {u v t r x y z δ ε b : ℝ} {n m k : ℕ}


open SoftClock hiding unitCost window prior weight
open TwinRecord HardRecord BohrSpectralQuantiles BohrBeyEquilibrium
open BohrThermalEmissionContinuumReturn BohrBeyRigidity SourceLimit MarkedLimit
variable {J : Band}

variable (A : Rates) (f : Payoffs)

def answer (Φ β : ℝ) (J : Band) (T : ℝ) := law Φ β J (history A f T)

def partialLaw (Φ β : ℝ) (J : Band) (T : ℝ) (n : ℕ) :=
  ∑ k ∈ Finset.range n, law Φ β J (term A T f k)

theorem term_int (hΦ : 0 < Φ) (hβ : 0 < β) (J : Band) (ht : 0 ≤ T)
    (hf : ∀ k x, |f k x| ≤ F) (k : ℕ) : IntegrableOn
    (fun u => density Φ β J u * term A T f k u) (Ioi (0:ℝ)) := by
  have hd := density_int hΦ hβ J
  refine (hd.norm.mul_const F).mono' (hd.aestronglyMeasurable.mul
    (term_cont A f T k).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  rw [norm_mul,Real.norm_eq_abs (term _ _ _ _ _)]
  exact mul_le_mul_of_nonneg_left (A.run_le _ (insert k) (hf k) k ht (le_of_lt hu) _)
    (norm_nonneg _)

theorem prefix_limit (hΦ : 0 < Φ) (hβ : 0 < β) (J : Band) (ht : 0 ≤ T)
    (hF : 0 ≤ F) (hf : ∀ k x, |f k x| ≤ F) :
    Tendsto (partialLaw A f Φ β J T) atTop (𝓝 (answer A f Φ β J T)) := by
  have hd := density_int hΦ hβ J
  have he (n : ℕ) : partialLaw A f Φ β J T n =
      (∫ u in Ioi (0:ℝ), density Φ β J u * ∑ k ∈ Finset.range n, term A T f k u) / cap Φ β J := by
    simp_rw [partialLaw,law,Finset.mul_sum]
    rw [← Finset.sum_div,integral_finset_sum _ (fun k _ => term_int A f hΦ hβ J ht hf k)]
  unfold answer law
  rw [funext he]
  refine Tendsto.div_const (tendsto_integral_filter_of_dominated_convergence
    (fun u => ‖density Φ β J u‖*F) ?_ ?_ (hd.norm.mul_const F) ?_) _
  · exact .of_forall fun n => hd.aestronglyMeasurable.mul
      (continuous_finset_sum _ (fun k _ => term_cont A f T k)).aestronglyMeasurable
  · refine .of_forall fun n => ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [norm_mul,Real.norm_eq_abs (∑ _ ∈ _, _)]
    exact mul_le_mul_of_nonneg_left (prefix_le A f hF hf ht (le_of_lt hu) n) (norm_nonneg _)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  exact ((series A f hf ht (le_of_lt hu)).tendsto_sum_nat).const_mul _

#print axioms term_int
#print axioms prefix_limit
end SixBirdsBH.Replica.Gravitational.ThermalUV
