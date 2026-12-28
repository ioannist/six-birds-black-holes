import SixBirdsBH.Replica.Gravitational.CenteredEditClass

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.CenteredEdit
open Matrix Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix BigOperators Matrix.Norms.L2Operator
set_option maxHeartbeats 960000
open SoftClock TwinRecord HardRecord BohrSpectralQuantiles BohrBeyEquilibrium BohrThermalEmissionContinuumReturn BohrBeyRigidity
variable {l a C β lo hi Φ M K L q g Ω T F S : ℝ} {D : ℕ}
variable {W : Type*} [MeasurableSpace W]

open SourceLimit
variable {n : ℕ → ℕ} {δ ε η r : ℝ} {k m : ℕ}

open MarkedLimit
variable {P Q G U V : ℝ} {X Y Z : Coupling D}


local instance seriesMeasurable : MeasurableSpace (Coupling D) := borel _
local instance seriesBorel : BorelSpace (Coupling D) := ⟨rfl⟩

/-- Countable sums on the whole sample space, including its null off-band
part. This is the natural-number version of the Cauchy test used in
BohrNativeCouplingMoment. -/
theorem measurable_expansion (f : ℕ → W → Coupling D) (hf : ∀ i, Measurable (f i)) :
    Measurable (fun x => ∑' i, f i x) := by
  classical
  have hS : MeasurableSet {x : W | Summable (fun i => f i x)} := by
    have hEq : {x : W | Summable (fun i => f i x)} =
        ⋂ k : ℕ, ⋃ s : Finset ℕ, ⋂ t : Finset ℕ, ⋂ (_ : Disjoint t s),
          {x : W | ‖∑ i ∈ t, f i x‖ < ((k : ℝ) + 1)⁻¹} := by
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_iInter, Set.mem_iUnion, summable_iff_vanishing_norm]
      constructor
      · intro h k
        exact h ((k : ℝ) + 1)⁻¹ (by positivity)
      · intro h ε hε
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
        obtain ⟨s, hs⟩ := h k
        exact ⟨s, fun t ht => (hs t ht).trans (by simpa only [one_div] using hk)⟩
    rw [hEq]
    refine MeasurableSet.iInter fun k => MeasurableSet.iUnion fun s =>
      MeasurableSet.iInter fun t => MeasurableSet.iInter fun _ => ?_
    exact measurableSet_Iio.preimage ((Finset.measurable_sum t fun i _ => hf i).norm)
  let g (n : ℕ) (x : W) := if Summable (fun i => f i x) then
    ∑ i ∈ Finset.range n, f i x else 0
  have hg (n : ℕ) : Measurable (g n) :=
    Measurable.ite hS (Finset.measurable_sum _ fun i _ => hf i) measurable_const
  refine measurable_of_tendsto_metrizable hg (tendsto_pi_nhds.mpr fun x => ?_)
  by_cases hx : Summable (fun i => f i x)
  · simp only [g, if_pos hx]
    exact hx.hasSum.tendsto_sum_nat
  · simp only [g, if_neg hx, tsum_eq_zero_of_not_summable hx]
    exact tendsto_const_nhds

def expansion (f : ℕ → Action) : Action := fun d E B => ∑' i, f i d E B

theorem expansion_meas {s : Setup} {f : ℕ → Action} {c : ℕ → Cost}
    (h : ∀ i, Paid s (f i) (c i)) (v : Edited.Side) (d : ℕ) :
    Measurable (eval s (expansion f) v d) :=
  measurable_expansion (fun i => eval s (f i) v d) (fun i => (h i).meas v d)

#print axioms measurable_expansion
#print axioms expansion
#print axioms expansion_meas
end SixBirdsBH.Replica.Gravitational.CenteredEdit
