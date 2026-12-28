import SixBirdsBH.Replica.Gravitational.SoftClockThreshold
import SixBirdsBH.Replica.Gravitational.SoftClockJoint

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.SoftClock
open Matrix Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix BigOperators Matrix.Norms.L2Operator
set_option maxHeartbeats 1500000

open SixBirdsQGGR SixBirdsBH.Decoding SixBirdsBH.Evaporation SixBirdsBH.Recovery
open SixBirdsBH.Limits.NativeWordSource SixBirdsBH.Replica.Scrambling

open ProbabilityTheory

theorem Recovered.reference {C g Ω ε δ : ℝ} {d n : ℕ} {hδ : 0 < δ}
    {E : Fin (2 ^ d) → ℝ} {O : Coupling (2^d)} (h : Recovered C E O g Ω hδ ε n) :
    ∃ i : Fin (2^d), ∀ (R : Type) [Fintype R] [DecidableEq R]
        (ρ : Density (R × Fin (2^d))),
      bohrExcitedPopulation i (bohrBodyMarginal
        (bohrTickWithReference E O g Ω hδ.le ρ n)) ≤ ε / 6 := by
  obtain ⟨i,hi⟩ := h.1
  refine ⟨i,?_⟩
  intro R _ _ ρ
  rw [bohr_tick_reference_marginal]
  exact hi _

/-- All joint coupling laws with the original ordered spectrum. The
compiler constant does not depend on dimension. The clock may depend on
the dimension and old law, but never on either draw or the encoded input. -/
theorem before_draw {lam b₀ Φ g Ω δ ε : ℝ} (h : 0 < lam) (hb : 0 < b₀)
    (hΦ : 0 < Φ) (hg : 0 < g) (hΩ : 0 < Ω) (hδ : 0 < δ)
    (hε : 0 < ε) (hε' : ε ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℕ in atTop,
      let D := 2 ^ d
      ∀ (K : Kernel (ListOf D) (Entries D)) [IsMarkovKernel K],
      let μ := joint lam K
      let raw := rawAt D
      let E := bohrNativeSoftEnergy μ raw lam b₀ Φ
      (∀ᵐ w ∂μ, StrictAnti (E w)) ∧
      (∃ i : Fin D, ∀ᵐ p ∂(μ.prod softBohrUniform), ∀ j, j ≠ i →
        let O := selectedBohrCoupling (canonicalHeatQ lam)
          (softBohrCoupling (pairAt D p.1) p.2)
        E p.1 i < E p.1 j ∧ 0 < bohrSimpleTransitionRate (E p.1) O g Ω j i) ∧
      Ready C lam b₀ Φ g Ω ε hδ μ raw (pairAt D) := by
  obtain ⟨C,hC,hc⟩ := of_tail (W := Draw) h hb hΦ hg hΩ hδ hε hε'
  have hp : Tendsto (fun d : ℕ => 2^d) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b => ⟨b,fun d hd => hd.trans Nat.lt_two_pow_self.le⟩
  refine ⟨C,hC,?_⟩
  filter_upwards [hc,hp.eventually (eventually_ge_atTop 2),
    hp.eventually (bohr_native_soft_spectral_gap (W := Draw) h hb hΦ),
    hp.eventually (bohr_native_soft_ground_rates (W := Draw) h hb hΦ hg hΩ)]
    with d hc' hD hs hr
  intro D K _ μ raw E
  obtain ⟨hμ,he⟩ := original h hD K
  letI : IsProbabilityMeasure μ := hμ
  have hm := raw_meas D
  obtain ⟨M,hM,ht⟩ := quantile μ (show 0 < D by exact lt_of_lt_of_le (by decide : 0 < 2) hD)
    (pairAt D) (measured_norm _ (pair_meas D))
  exact ⟨(hs μ raw hm he).1,hr μ raw hm he (pairAt D) (pair_meas D),
    hc' μ raw hm he (pairAt D) (pair_meas D) M hM ht⟩

#print axioms Recovered.reference
#print axioms before_draw
end SixBirdsBH.Replica.Gravitational.SoftClock
