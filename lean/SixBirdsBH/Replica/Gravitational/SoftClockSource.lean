import SixBirdsBH.Replica.Gravitational.SoftClockDisintegrate

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.SoftClock
open Matrix Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix BigOperators Matrix.Norms.L2Operator
set_option maxHeartbeats 1500000

open SixBirdsQGGR SixBirdsBH.Decoding SixBirdsBH.Evaporation SixBirdsBH.Recovery
open SixBirdsBH.Limits.NativeWordSource SixBirdsBH.Replica.Scrambling


open ProbabilityTheory

variable {W : Type*} [MeasurableSpace W]

/-- Every part of the assertion on one original probability space.
The conditional matrix kernel is the actual disintegration of the old source. -/
def OnSource (C l b₀ Φ g Ω ε : ℝ) {δ : ℝ} (hδ : 0 < δ)
    {d : ℕ} (μ : Measure W) [IsProbabilityMeasure μ]
    (raw : W → ListOf (2^d)) (B : W → Coupling (2^d)) : Prop :=
  let D := 2^d
  let E := bohrNativeSoftEnergy μ raw l b₀ Φ
  let entries (w : W) : Entries D := fun i j => B w i j
  let K := condDistrib entries raw μ
  let T (w : W) := record (raw w,entries w)
  joint l K = μ.map T ∧
  (joint l K).prod softBohrUniform =
    (μ.prod softBohrUniform).map (Prod.map T id) ∧
  (∀ w, rawAt D (T w) = raw w ∧ pairAt D (T w) = B w ∧
    E w = bohrNativeSoftEnergy (joint l K) (rawAt D) l b₀ Φ (T w)) ∧
  (∀ᵐ w ∂μ, StrictAnti (E w)) ∧
  (∃ i : Fin D, ∀ᵐ p ∂(μ.prod softBohrUniform), ∀ j, j ≠ i →
    let O := selectedBohrCoupling (canonicalHeatQ l)
      (softBohrCoupling (B p.1) p.2)
    E p.1 i < E p.1 j ∧ 0 < bohrSimpleTransitionRate (E p.1) O g Ω j i) ∧
  Ready C l b₀ Φ g Ω ε hδ μ raw B

theorem on_source {l b₀ Φ g Ω δ ε : ℝ} (h : 0 < l) (hb : 0 < b₀)
    (hΦ : 0 < Φ) (hg : 0 < g) (hΩ : 0 < Ω) (hδ : 0 < δ)
    (hε : 0 < ε) (hε' : ε ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℕ in atTop,
      let D := 2 ^ d
      ∀ (μ : Measure W) [IsProbabilityMeasure μ] (raw : W → ListOf D),
      Measurable raw → μ.map raw = wallLaw l D →
      ∀ (B : W → Coupling D), (∀ i j, Measurable fun w => B w i j) →
      OnSource C l b₀ Φ g Ω ε hδ μ raw B := by
  obtain ⟨C,hC,hc⟩ := of_tail (W := W) h hb hΦ hg hΩ hδ hε hε'
  have hp : Tendsto (fun d : ℕ => 2^d) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b => ⟨b,fun d hd => hd.trans Nat.lt_two_pow_self.le⟩
  refine ⟨C,hC,?_⟩
  filter_upwards [hc,hp.eventually (eventually_ge_atTop 2),
    hp.eventually (bohr_native_soft_spectral_gap (W := W) h hb hΦ),
    hp.eventually (bohr_native_soft_ground_rates (W := W) h hb hΦ hg hΩ)]
    with d hc' hD hs hr
  intro D μ _ raw hm he B hB
  have hd : 2 ≤ D := hD
  let entries (w : W) : Entries D := fun i j => B w i j
  let K := condDistrib entries raw μ
  let T (w : W) := record (raw w,entries w)
  obtain ⟨hj,hu,ht⟩ := conditional_law l μ raw hm he B hB
  obtain ⟨M,hM,htail⟩ := quantile μ (show 0 < D by omega) B (measured_norm _ hB)
  refine ⟨hj,hu,?_,(hs μ raw hm he).1,hr μ raw hm he B hB,hc' μ raw hm he B hB M hM htail⟩
  intro w
  refine ⟨(ht w).1,(ht w).2,?_⟩
  exact (center l b₀ Φ μ raw hm he w).trans (by
    have hh := center l b₀ Φ (joint l K) (rawAt D) (raw_meas D) (original h hd K).2 (T w)
    rw [show rawAt D (T w) = raw w from (ht w).1] at hh
    exact hh.symm)

#print axioms OnSource
#print axioms on_source
end SixBirdsBH.Replica.Gravitational.SoftClock
