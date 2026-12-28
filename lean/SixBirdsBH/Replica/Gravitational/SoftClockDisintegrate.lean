import SixBirdsBH.Replica.Gravitational.SoftClockReturn
import Mathlib.Probability.Kernel.CondDistrib

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.SoftClock
open Matrix Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix BigOperators Matrix.Norms.L2Operator
set_option maxHeartbeats 1500000

open SixBirdsQGGR SixBirdsBH.Decoding SixBirdsBH.Evaporation SixBirdsBH.Recovery
open SixBirdsBH.Limits.NativeWordSource SixBirdsBH.Replica.Scrambling

open ProbabilityTheory

variable {W : Type*} [MeasurableSpace W]

/-- Joint law of the unprojected old source, extending it by precisely
the same one scalar, with the original order of sampling. -/
theorem conditional_law {D : ℕ} (lam : ℝ) (μ : Measure W) [IsProbabilityMeasure μ]
    (raw : W → ListOf D) (hm : Measurable raw) (hl : μ.map raw = wallLaw lam D)
    (B : W → Coupling D) (hb : ∀ i j, Measurable fun w => B w i j) :
    let entries (w : W) : Entries D := fun i j => B w i j
    let K := condDistrib entries raw μ
    let T (w : W) := record (raw w,entries w)
    joint lam K = μ.map T ∧
    (joint lam K).prod softBohrUniform =
      (μ.prod softBohrUniform).map (Prod.map T id) ∧
    (∀ w, rawAt D (T w) = raw w ∧ pairAt D (T w) = B w) := by
  intro entries K T
  have he : Measurable entries :=
    measurable_pi_lambda _ fun i => measurable_pi_lambda _ (hb i)
  have ht : Measurable T := record_meas.comp (hm.prodMk he)
  have hk : joint lam K = μ.map T := by
    unfold joint K
    rw [← hl,compProd_map_condDistrib he.aemeasurable, Measure.map_map record_meas
      (hm.prodMk he)]
    rfl
  refine ⟨hk,?_,fun w => same_draw (raw w,entries w)⟩
  letI : IsProbabilityMeasure softBohrUniform := soft_bohr_uniform_probability
  rw [hk,← Measure.map_prod_map μ softBohrUniform ht measurable_id,Measure.map_id]

/-- The annular trace means are evaluated against the common raw marginal. -/
theorem center {D : ℕ} (lam b₀ Φ : ℝ) (μ : Measure W)
    (raw : W → ListOf D) (hm : Measurable raw) (hl : μ.map raw = wallLaw lam D)
    (w : W) : bohrNativeSoftEnergy μ raw lam b₀ Φ w =
      bohrNativeSoftEnergy (wallLaw lam D) id lam b₀ Φ (raw w) := by
  let m (j : ℕ) (x : ListOf D) :=
    ∑ i, (Polynomial.Chebyshev.T ℝ ((j:ℤ)+1)).eval (x i/bohrRawRadius lam)
  have he (j) : (∫ t, m j (raw t) ∂μ) = ∫ y, m j (id y) ∂wallLaw lam D := by
    have hc : Continuous (m j) := continuous_finset_sum _ (fun i _ =>
      (Polynomial.continuous _).comp ((continuous_apply i).div_const _))
    rw [← hl]
    exact (integral_map hm.aemeasurable hc.aestronglyMeasurable).symm
  unfold bohrNativeSoftEnergy
  congr 1
  funext i
  unfold hardBohrLatentSpectrum
  dsimp only
  congr 2
  funext j
  exact congrArg (fun c => m j (raw w) - c) (he j)

#print axioms conditional_law
#print axioms center
end SixBirdsBH.Replica.Gravitational.SoftClock
