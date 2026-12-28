import SixBirdsBH.Replica.Gravitational.BohrSoftSpectrum
import SixBirdsBH.Replica.Gravitational.BohrIdealDecoder

/-! A clock chosen before any source draw using only the deterministic
ground gap, small-ball radius and operator-norm ceiling. -/
noncomputable section
open Matrix Finset SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsQGGR
open SixBirdsBH.Replica.Scrambling
open scoped Matrix BigOperators Matrix.Norms.L2Operator

namespace SixBirdsBH.Replica.Gravitational

/-- Explicit before-input choice of tick for the geometric absorption
error. The extra tick also covers tolerances at least three. -/
theorem bohr_geometric_recovery_tick {θ τ : ℝ} (hθ : 0 < θ) (hθ₁ : θ ≤ 1) (hτ : 0 < τ)
    {n : ℕ} (hn : ⌈Real.log (3 / τ) / θ⌉₊ + 1 ≤ n) :
    3 * (1 - θ) ^ n ≤ τ := by
  have hceil := Nat.le_ceil (Real.log (3 / τ) / θ)
  have hn' : (⌈Real.log (3 / τ) / θ⌉₊ : ℝ) ≤ n := by
    exact_mod_cast Nat.le_of_succ_le hn
  have htime := (div_le_iff₀ hθ).mp (hceil.trans hn')
  have hbase : 1 - θ ≤ Real.exp (-θ) := by linarith [Real.add_one_le_exp (-θ)]
  have hpow : (1 - θ) ^ n ≤ Real.exp (-(θ * n)) := by
    calc
      _ ≤ Real.exp (-θ) ^ n := pow_le_pow_left₀ (sub_nonneg.mpr hθ₁) hbase n
      _ = Real.exp (-(θ * n)) := by rw [← Real.exp_nat_mul]; congr 1; ring
  have hexp : Real.exp (-(θ * n)) ≤ Real.exp (-Real.log (3 / τ)) :=
    Real.exp_le_exp.mpr (neg_le_neg (by simpa only [mul_comm] using htime))
  refine (mul_le_mul_of_nonneg_left (hpow.trans hexp) (by norm_num)).trans_eq ?_
  rw [Real.exp_neg, Real.exp_log (div_pos (by norm_num) hτ)]
  field_simp

theorem soft_bohr_ground_rate_bound {D : ℕ} (hD : 0 < D) {q g Ω gap cap : ℝ}
    (hΩ : 0 < Ω) (hgap : 0 < gap) (E : Fin D → ℝ)
    (B : Matrix (Fin D) (Fin D) ℂ) {ξ : ℝ} (ground i : Fin D)
    (hE : E i - E ground ∈ Set.Icc gap cap)
    (hB : softBohrSmallBallRadius D ≤ ‖softBohrCoupling B ξ ground i‖) :
    g ^ 2 * selectedBohrCouplingScale q ^ 2 * softBohrSmallBallRadius D ^ 2 *
      gap / (Ω + cap) ≤
      bohrSimpleTransitionRate E (selectedBohrCoupling q (softBohrCoupling B ξ)) g Ω i ground := by
  let w := E i - E ground
  let z := softBohrCoupling B ξ ground i
  let b := softBohrSmallBallRadius D
  have hD' : 0 < (D : ℝ) := by exact_mod_cast hD
  have hb : 0 ≤ b := by unfold b softBohrSmallBallRadius plusBohrEpsilon; positivity
  have hw : 0 < w := hgap.trans_le hE.1
  have hcap : 0 < cap := hw.trans_le hE.2
  have hJ : gap / (Ω + cap) ≤ emissionBath Ω w := by
    rw [emissionBath, max_eq_left hw.le]
    exact div_le_div₀ hw.le hE.1 (by positivity) (add_le_add_right hE.2 Ω)
  have hp := pow_le_pow_left₀ hb hB 2
  change b ^ 2 ≤ ‖z‖ ^ 2 at hp
  unfold bohrSimpleTransitionRate selectedBohrCoupling
  rw [Matrix.smul_apply, smul_eq_mul, Complex.normSq_mul, Complex.normSq_ofReal,
    ← pow_two (selectedBohrCouplingScale q), Complex.normSq_eq_norm_sq]
  change g ^ 2 * selectedBohrCouplingScale q ^ 2 * b ^ 2 * gap / (Ω + cap) ≤
    g ^ 2 * emissionBath Ω w * (selectedBohrCouplingScale q ^ 2 * ‖z‖ ^ 2)
  have h := mul_le_mul hp hJ (div_nonneg hgap.le (add_nonneg hΩ.le hcap.le)) (sq_nonneg _)
  have h' := mul_le_mul_of_nonneg_left h
    (by positivity : 0 ≤ g ^ 2 * selectedBohrCouplingScale q ^ 2)
  convert h' using 1 <;> ring

/-- On every draw satisfying the displayed soft-source gap, coupling and
norm bounds, an ideal radiation-only decoder meets the tolerance at every
tick after the single prechosen clock. The channel includes all retained
packets and the estimate is uniform over finite references. -/
theorem soft_bohr_deterministic_ideal_clock {D : ℕ} (hD : 0 < D)
    {q Φ g Ω δ gap cap R τ : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (hg : 0 < g) (hΩ : 0 < Ω) (hδ : 0 < δ)
    (hgap : 0 < gap) (hcap : 0 ≤ cap) (hR : 0 ≤ R) (hτ : 0 < τ) :
    ∃ N : ℕ, ∀ {y : Fin D → ℝ} {B : Matrix (Fin D) (Fin D) ℂ} {ξ : ℝ}
      (ground : Fin D) (n : ℕ), N ≤ n →
      let E := softBohrEnergy q Φ y
      let O := selectedBohrCoupling q (softBohrCoupling B ξ)
      Function.Injective E →
      (∀ i ≠ ground, E i - E ground ∈ Set.Icc gap cap ∧
        softBohrSmallBallRadius D ≤ ‖softBohrCoupling B ξ ground i‖) →
      g ^ 2 * ‖O‖ ^ 2 ≤ R →
      ∃ decoder : KrausFamily (BohrRadiation E n) (Fin D) (Option (BohrRadiation E n)),
        ∀ (r : ℕ) (X : Matrix (Fin r × Fin D) (Fin r × Fin D) ℂ),
          traceNorm (krausMap (KrausFamily.withReference (Fin r)
            ((bohrRetainedRadiationChannel E O g Ω hδ.le n).comp decoder)).op X - X) ≤
              τ * traceNorm X := by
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
  refine ⟨N, fun {y B ξ} ground n hn => ?_⟩
  dsimp only
  intro hs hGood hNorm
  let E := softBohrEnergy q Φ y
  let O := selectedBohrCoupling q (softBohrCoupling B ξ)
  let η := (1 - θ) ^ n
  have hmin (i : Fin D) : E ground ≤ E i := by
    by_cases hi : i = ground
    · rw [hi]
    · have h := (hGood i hi).1.1
      linarith
  have hHazard (i : Fin D) (hi : i ≠ ground) : θ ≤ bohrTickPopulation E O g Ω δ i ground := by
    obtain ⟨hEi, hBi⟩ := hGood i hi
    have hki := soft_bohr_ground_rate_bound (q := q) (g := g) hD hΩ hgap E B ground i hEi hBi
    have hri := (bohr_total_rate_operator_bound E O (g := g) hΩ i).trans hNorm
    exact (min_le_right _ _).trans (bohr_fixed_tick_ground_hazard E O g Ω hδ.le hκ.le
      i ground hi hri hki)
  have hη₀ : 0 ≤ η := pow_nonneg hstep _
  have hn₀ : 0 < n := by
    have hN : 0 < N := by unfold N; omega
    exact hN.trans_le hn
  have hη₁ : η < 1 := pow_lt_one₀ hstep (by linarith) hn₀.ne'
  obtain ⟨decoder, hdec⟩ := bohr_retained_ideal_decoder_error E O g Ω hδ.le hs ground n hη₀ hη₁
    (fun i => bohr_excited_population_decay E O hΩ hδ.le hs ground hmin hθ.le
      (hθ₁.trans (by norm_num)) hHazard (basisState i) n)
  have hz : 1 - η ≤ Real.sqrt (1 - η) := Real.le_sqrt_of_sq_le
    (by nlinarith only [mul_nonneg hη₀ (sub_nonneg.mpr hη₁.le)])
  have hbnd : 2 * (1 - Real.sqrt (1 - η)) + η ≤ τ := by
    have h : 3 * η ≤ τ := bohr_geometric_recovery_tick hθ (hθ₁.trans (by norm_num)) hτ hn
    linarith
  exact ⟨decoder, fun r X => (hdec r X).trans
    (mul_le_mul_of_nonneg_right hbnd (traceNorm_nonneg_all X))⟩

#print axioms soft_bohr_ground_rate_bound
#print axioms soft_bohr_deterministic_ideal_clock
#print axioms bohr_geometric_recovery_tick

end SixBirdsBH.Replica.Gravitational
