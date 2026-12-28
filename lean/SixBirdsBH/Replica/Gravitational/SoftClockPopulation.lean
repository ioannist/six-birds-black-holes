import SixBirdsBH.Replica.Gravitational.BohrSoftClock

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.SoftClock
open Matrix Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix BigOperators Matrix.Norms.L2Operator
set_option maxHeartbeats 1500000

open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
open SixBirdsBH.Replica.Scrambling

/-- The gap and rate bounds use the actual measured levels. The same
tick count pays the explicit population target and the polar error. -/
theorem population {D : ℕ} (hD : 0 < D)
    {q g Ω δ gap cap R τ : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (hg : 0 < g) (hΩ : 0 < Ω) (hδ : 0 < δ)
    (hgap : 0 < gap) (hcap : 0 ≤ cap) (hR : 0 ≤ R) (hτ : 0 < τ) :
    ∃ N : ℕ, ∀ {E : Fin D → ℝ} {B : Matrix (Fin D) (Fin D) ℂ} {ξ : ℝ}
      (ground : Fin D) (n : ℕ), N ≤ n →
      let O := selectedBohrCoupling q (softBohrCoupling B ξ)
      Function.Injective E →
      (∀ i ≠ ground, E i - E ground ∈ Set.Icc gap cap ∧
        softBohrSmallBallRadius D ≤ ‖softBohrCoupling B ξ ground i‖) →
      g ^ 2 * ‖O‖ ^ 2 ≤ R →
      ∃ η : ℝ, 0 ≤ η ∧ η < 1 ∧ 3 * η ≤ τ ∧ 2 * (1 - Real.sqrt (1 - η)) + η ≤ τ ∧
        ∀ ρ : Density (Fin D), bohrExcitedPopulation ground
          (bohrTickDensity E O g Ω hδ.le ρ n) ≤ η := by
  let κ := g ^ 2 * selectedBohrCouplingScale q ^ 2 * softBohrSmallBallRadius D ^ 2 *
    gap / (Ω + cap)
  let θ := min (1 / 2) (κ * (δ / (1 + δ * R)))
  have hD' : 0 < (D : ℝ) := by exact_mod_cast hD
  have halpha : 0 < selectedBohrCouplingScale q := by
    unfold selectedBohrCouplingScale
    exact inv_pos.mpr (Real.sqrt_pos.mpr
      (mul_pos (neg_pos.mpr (Real.log_neg hq₀ hq₁)) (pow_pos (sub_pos.mpr hq₁) _)))
  have hb : 0 < softBohrSmallBallRadius D := by unfold softBohrSmallBallRadius plusBohrEpsilon; positivity
  have hκ : 0 < κ := by dsimp [κ]; positivity
  have hθ : 0 < θ := lt_min (by norm_num) (mul_pos hκ (div_pos hδ (by positivity)))
  have hθ₁ : θ ≤ 1 / 2 := min_le_left _ _
  have hstep : 0 ≤ 1 - θ := by linarith
  let N := ⌈Real.log (3 / τ) / θ⌉₊ + 1
  refine ⟨N, fun {E B ξ} ground n hn => ?_⟩
  dsimp only
  intro hs hGood hNorm
  let O := selectedBohrCoupling q (softBohrCoupling B ξ)
  let η := (1 - θ) ^ n
  have hmin (i : Fin D) : E ground ≤ E i := by
    by_cases hi : i = ground
    · rw [hi]
    · linarith [(hGood i hi).1.1]
  have hHazard (i : Fin D) (hi : i ≠ ground) : θ ≤ bohrTickPopulation E O g Ω δ i ground := by
    obtain ⟨hEi, hBi⟩ := hGood i hi
    have hki := soft_bohr_ground_rate_bound (q := q) (g := g) hD hΩ hgap E B ground i hEi hBi
    have hri := (bohr_total_rate_operator_bound E O (g := g) hΩ i).trans hNorm
    exact (min_le_right _ _).trans (bohr_fixed_tick_ground_hazard E O g Ω hδ.le hκ.le
      i ground hi hri hki)
  have hη₀ : 0 ≤ η := pow_nonneg hstep _
  have hn₀ : 0 < n := (by unfold N; omega : 0 < N).trans_le hn
  have hη₁ : η < 1 := pow_lt_one₀ hstep (by linarith) hn₀.ne'
  have hz : 1 - η ≤ Real.sqrt (1 - η) := Real.le_sqrt_of_sq_le
    (by nlinarith only [mul_nonneg hη₀ (sub_nonneg.mpr hη₁.le)])
  have hbnd : 2 * (1 - Real.sqrt (1 - η)) + η ≤ τ := by
    have h : 3 * η ≤ τ := bohr_geometric_recovery_tick hθ (hθ₁.trans (by norm_num)) hτ hn
    linarith
  exact ⟨η, hη₀, hη₁, bohr_geometric_recovery_tick hθ (hθ₁.trans (by norm_num)) hτ hn, hbnd, fun ρ => bohr_excited_population_decay E O hΩ hδ.le hs ground hmin
    hθ.le (hθ₁.trans (by norm_num)) hHazard ρ n⟩

#print axioms population
end SixBirdsBH.Replica.Gravitational.SoftClock
