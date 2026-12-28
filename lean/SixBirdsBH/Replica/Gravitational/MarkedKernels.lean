import SixBirdsBH.Replica.Gravitational.MarkedCompact
import SixBirdsBH.Replica.Gravitational.MarkedProcess
import SixBirdsBH.Replica.Gravitational.BohrPlusAbsorption

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.MarkedLimit
open Matrix Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix BigOperators Matrix.Norms.L2Operator
set_option maxHeartbeats 480000
open SoftClock TwinRecord HardRecord BohrSpectralQuantiles BohrBeyEquilibrium BohrThermalEmissionContinuumReturn BohrBeyRigidity
variable {l a C β lo hi Φ M K L q g Ω T F S : ℝ} {D : ℕ}
variable {W : Type*} [MeasurableSpace W]

open SourceLimit
variable {n : ℕ → ℕ} {δ ε η r : ℝ} {k m : ℕ}
variable {H : Type*} [MetricSpace H] [CompactSpace H]
variable (h : 0 < l) (ha : 0 < a) (g Φ : ℝ) (hΩ : 0 < Ω)

def native : Jump (Cell l) where
  μ := bohrRawQProbabilityMeasure l
  finite := by haveI := bohr_raw_q_probability_measure_isProb h; infer_instance
  kernel := nativeK h * test g Φ hΩ 1
  positive x y := by
    have hu (z : Cell l) : |z.val / bohrRawRadius l| ≤ 1 := by
      rw [abs_div,abs_of_pos (radius_pos h),div_le_one (radius_pos h)]
      exact abs_le.mpr z.2
    exact mul_nonneg (bohr_mehler_kernel_pos h (hu x) (hu y)).le
      (mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
        (div_nonneg (le_max_right _ _) (add_nonneg hΩ.le (le_max_right _ _)))) zero_le_one)
  en := ⟨energyAt l Φ,by unfold energyAt bohrSpectralEnergy; fun_prop⟩

theorem native_rate (u : SquareTest l) (x : Cell l) :
    (∫ y, (native h g Φ hΩ).kernel (x,y) * u (x,y) ∂(native h g Φ hΩ).μ) =
      averageK h (test g Φ hΩ u) x := by
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only [native,nativeK,ContinuousMap.mul_apply,test,ContinuousMap.coe_mk,
      ContinuousMap.one_apply]
  ring

def chain (E : ListOf D) (B : Coupling D) (g : ℝ) (hΩ : 0 < Ω) : Jump (Fin D) where
  μ := Measure.count
  finite := inferInstance
  kernel := ⟨fun p => bohrSimpleTransitionRate E B g Ω p.1 p.2,continuous_of_discreteTopology⟩
  positive _ _ := mul_nonneg (mul_nonneg (sq_nonneg _) (div_nonneg (le_max_right _ _)
    (add_nonneg hΩ.le (le_max_right _ _)))) (Complex.normSq_nonneg _)
  en := ⟨E,continuous_of_discreteTopology⟩

theorem chain_rate (E : ListOf D) (B : Coupling D) (g : ℝ) (hΩ : 0 < Ω) (i : Fin D) :
    (chain E B g hΩ).hazard i = bohrSimpleRate E B g Ω i := by
  change (∫ j, bohrSimpleTransitionRate E B g Ω i j ∂Measure.count) = _
  rw [integral_count,bohr_simple_rate_eq_transition_sum E B hΩ]

def actual (R : ∀ d, Reference d) (p : ℕ × Sample) :=
  chain (X l a Φ p.1 p.2) (O h ha (R p.1) p.2) g hΩ

def here (p : ℕ × Sample) : Fin p.1 → Cell l := live h a p.1 p.2

theorem physical_err (R : ∀ d, Reference d) (p : ℕ × Sample) (u : SquareTest l)
    (i : Fin p.1) :
    let x := here h (a := a) p
    let B := actual h ha g Φ hΩ R p
    let A := native h g Φ hΩ
    (∑ j, B.kernel (i,j) * u (x i,x j)) -
      (∫ y, A.kernel (x i,y) * u (x i,y) ∂A.μ) = err h ha R p (test g Φ hΩ u) i := by
  intro x B A
  unfold err SourceLimit.residual
  rw [marked h g Φ hΩ,native_rate]
  rfl

theorem physical_hazard (R : ∀ d, Reference d) (p : ℕ × Sample) (i : Fin p.1) :
    (actual h ha g Φ hΩ R p).hazard i - (native h g Φ hΩ).hazard (here h (a := a) p i) =
      err h ha R p (test g Φ hΩ 1) i := by
  have he := physical_err h ha g Φ hΩ R p 1 i
  simp only [ContinuousMap.one_apply,mul_one] at he
  rw [← he]
  congr 1
  exact integral_count _

#print axioms native_rate
#print axioms chain_rate
#print axioms physical_err
#print axioms physical_hazard
end SixBirdsBH.Replica.Gravitational.MarkedLimit
