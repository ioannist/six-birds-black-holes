import SixBirdsBH.Replica.Gravitational.MarkedReturn
import SixBirdsBH.Replica.Gravitational.BohrTaggedSmallTick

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
namespace Inner
open scoped ComplexOrder
variable (E : ListOf D) (B : Coupling D) (g Ω : ℝ)

/-- The value at zero is the continuous extension of the *scaled* kick. -/
def kick (t : ℝ) (ω : EmissionFrequency E) :=
  if 0 < t then bohrScaledTaggedOperation E B g Ω t ω else bohrEmissionOperator E B g Ω ω

theorem L_cont (ω : EmissionFrequency E) :
    Tendsto (fun t => kick E B g Ω t ω) (𝓝 0) (𝓝 (bohrEmissionOperator E B g Ω ω)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hh := Metric.tendsto_nhds.mp (bohr_scaled_tagged_operation_tendsto E B g Ω ω) ε hε
  rw [eventually_nhdsWithin_iff] at hh
  filter_upwards [hh] with t ht
  by_cases hp : 0 < t
  · rw [kick,if_pos hp]; exact ht hp
  · rwa [kick,if_neg hp,dist_self]

theorem scale (hδ : 0 ≤ δ) (ω : EmissionFrequency E) :
    finiteEmissionOperations E B g Ω δ (some ω) =
      (Real.sqrt δ : ℂ) • kick E B g Ω δ ω := by
  rcases hδ.eq_or_lt with h|h
  · subst δ
    let hR := (bohr_emission_rate_positive E B g Ω).isHermitian
    have hz : emissionKickWeight 0 = fun _ => 0 := by
      funext x
      simp [emissionKickWeight]
    unfold finiteEmissionOperations
    rw [hz,hR.cfc_eq]
    simp
  rw [kick,if_pos h,bohr_actual_tagged_operation_scale E B g Ω h]
end Inner

#print axioms Inner.L_cont
#print axioms Inner.scale
end SixBirdsBH.Replica.Gravitational.MarkedLimit
