import SixBirdsBH.Replica.Gravitational.ThermalUVConservation
import SixBirdsBH.Replica.Gravitational.ThermalUVIdentify
import SixBirdsBH.Replica.Gravitational.MarkedReturn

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

def history (T u : ℝ) := ∑' k, term A T f k u

theorem term_cont (T : ℝ) (k : ℕ) : Continuous (term A T f k) :=
  (probe A T f k k).continuous.comp
    ((continuous_const.prodMk ((start k).continuous.comp A.en.continuous)).prodMk continuous_id)

theorem unit_term (T : ℝ) (k : ℕ) (u : ℝ) :
    term A T Setup.total k u = A.mass k (T,u) :=
  A.run_one _ _ _ _ _ _

theorem mass_law (ht : 0 ≤ T) (hu : 0 ≤ u) : HasSum (fun k => A.mass k (T,u)) 1 :=
  (hasSum_iff_tendsto_nat_of_nonneg (fun k => A.mass_nn k ht hu) 1).mpr (A.conservation ht hu)

theorem unit_history (ht : 0 ≤ T) (hu : 0 ≤ u) : history A Setup.total T u = 1 := by
  simp_rw [history,unit_term]
  exact (mass_law A ht hu).tsum_eq

theorem series (hf : ∀ k x, |f k x| ≤ F) (ht : 0 ≤ T) (hu : 0 ≤ u) :
    HasSum (fun k => term A T f k u) (history A f T u) := by
  refine Summable.hasSum (Summable.of_norm_bounded
    ((mass_law A ht hu).summable.mul_left F) ?_)
  intro k
  rw [Real.norm_eq_abs]
  exact A.domination T (insert k) (hf k) k ht hu _

theorem prefix_le (hF : 0 ≤ F) (hf : ∀ k x, |f k x| ≤ F) (ht : 0 ≤ T) (hu : 0 ≤ u)
    (n : ℕ) : |∑ k ∈ Finset.range n, term A T f k u| ≤ F := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
    (g:=fun k => F*A.mass k (T,u)) (fun k _ =>
      A.domination T (insert k) (hf k) k ht hu _)).trans ?_)
  rw [←Finset.mul_sum,A.mass_sum]
  exact mul_le_of_le_one_right hF (sub_le_self _ (A.tail_nn n ht hu))

#print axioms mass_law
#print axioms unit_history
#print axioms series
#print axioms prefix_le
end SixBirdsBH.Replica.Gravitational.ThermalUV
