import SixBirdsBH.Replica.Gravitational.SoftClockAssembly
import SixBirdsBH.Replica.Gravitational.SoftClockWindSeries
import SixBirdsBH.Replica.Gravitational.SoftClockSource

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.SoftClock
open Matrix Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix BigOperators Matrix.Norms.L2Operator
set_option maxHeartbeats 1500000

open SixBirdsQGGR SixBirdsBH.Decoding SixBirdsBH.Evaporation SixBirdsBH.Recovery
open SixBirdsBH.Limits.NativeWordSource SixBirdsBH.Replica.Scrambling


open ProbabilityTheory

/-- The soft correction on the old variables, on both realizations of
the paired field. In the first, the kernel supplies all evaluations of
the same field jointly at the D² requested pairs, conditional on the
raw spectrum. In the second, the original independent draw supplies
the diagonal vector and the entire old array of Chebyshev coefficients. -/
theorem named {l b₀ Φ g Ω δ ε : ℝ} (h : 0 < l) (hb : 0 < b₀)
    (hΦ : 0 < Φ) (hg : 0 < g) (hΩ : 0 < Ω) (hδ : 0 < δ)
    (hε : 0 < ε) (hε' : ε ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℕ in atTop,
      let D := 2 ^ d
      ∀ s : ListOf D, (∀ i, |s i / bohrRawRadius l| ≤ 1) →
      ∀ A : Coupling D,
      (∀ (K : Kernel (ListOf D) Marks) [IsMarkovKernel K],
        let μ := oldLaw l K
        ∃ _hμ : IsProbabilityMeasure μ,
        (∀ w, Summable fun n => ‖windTerm l b₀
          (bohrNativeAnnularModes μ (readRaw D) l w) (frozen μ l b₀ D w)
          (originalBase μ s A l b₀ w) n‖) ∧
        OnSource C l b₀ Φ g Ω ε hδ μ (readRaw D) (byValues μ s A l b₀)) ∧
      (∀ (ν : Measure Marks) [IsProbabilityMeasure ν],
        let μ := ((wallLaw l D).prod ν).map pack
        ∃ _hμ : IsProbabilityMeasure μ,
        OnSource C l b₀ Φ g Ω ε hδ μ (readRaw D) (byModes μ s A l b₀)) := by
  obtain ⟨C,hC,hc⟩ := on_source (W := Sample) h hb hΦ hg hΩ hδ hε hε'
  have hp : Tendsto (fun d : ℕ => 2^d) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b => ⟨b,fun d hd => hd.trans Nat.lt_two_pow_self.le⟩
  refine ⟨C,hC,?_⟩
  filter_upwards [hc,hp.eventually (eventually_ge_atTop 2)] with d hc' hD
  intro D s hs A
  have hd : 2 ≤ D := hD
  constructor
  · intro K _ μ
    obtain ⟨hm,he⟩ := old_marginal h hd K
    haveI : IsProbabilityMeasure μ := hm
    exact ⟨hm, fun w => absolute h hb (show 0 < D by omega) _ _ (frozen_unit μ h w) _,
      hc' μ (readRaw D) (read_meas D) he _ (values_meas μ s A h hs)⟩
  · intro ν _ μ
    have hr : IsProbabilityMeasure μ ∧ μ.map (readRaw D) = wallLaw l D := by
      unfold μ
      rw [← independent h hd ν]
      exact old_marginal h hd _
    haveI := hr.1
    exact ⟨hr.1,hc' μ (readRaw D) (read_meas D) hr.2 _ (modes_meas μ s A h hs)⟩

#print axioms named
end SixBirdsBH.Replica.Gravitational.SoftClock
