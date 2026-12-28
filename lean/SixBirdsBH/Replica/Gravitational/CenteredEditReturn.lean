import SixBirdsBH.Replica.Gravitational.CenteredEditIntervals
import SixBirdsBH.Replica.Gravitational.CenteredEditReadouts
import SixBirdsBH.Replica.Gravitational.CenteredEditSpeed
import SixBirdsBH.Replica.Gravitational.CenteredEditExpansion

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


variable {U I : Type*}

def family (r : I → Readout U) (t : U) (i : I) := render (r i) t

/-- Both edits, the source's physical sequence, arbitrary families of
heat and primary words with real caps. All finite joint Hermitian and
bilinear covariance limits coincide in both directions. -/
theorem same_limits (s : Setup) (bey : BeyTheorem24) (r : I → Readout U)
    (t : U) (p : Bool) (C : I × Bool → I × Bool → ℂ) (hd : ∀ j, 2 ≤ s.n j) :
    (∀ i j, Tendsto (fun u =>
      exactCenteredCovC (s.μ (s.n u)) (old s (family r t) i (s.n u))
        (old s (family r t) j (s.n u))) atTop (𝓝 (C i j))) ↔
      Fingerprint s (joint s (family r t) (side p)) s.n C :=
  preserve (fun i => at_time s bey (r i) t) bey p C s.hn hd

theorem same_uniform (s : Setup) (bey : BeyTheorem24) (r : I → Readout U)
    (p : Bool) (C : U → I × Bool → I × Bool → ℂ) (hd : ∀ j, 2 ≤ s.n j) :
    CompactData s (fun t => joint s (family r t) .base) s.n C ↔
    CompactData s (fun t => joint s (family r t) (side p)) s.n C :=
  compact_preservation (f:=family r) (fun i => realize s bey (r i)) bey p C s.hn hd

theorem own_means (s : Setup) (bey : BeyTheorem24) (r : I → Readout U)
    (p : Bool) (i : I × Bool) :
    ∀ ε > 0, ∀ᶠ d in (atTop : Filter ℕ), ∀ t,
      (∫ w, ‖center (μ s d) (joint s (family r t) (side p) i d) w -
        center (μ s d) (joint s (family r t) .base i d) w‖^2 ∂μ s d) < ε :=
  compact_centered (f:=family r) (fun j => realize s bey (r j)) bey p i

theorem leading_and_bias (s : Setup) (bey : BeyTheorem24) (r : Readout U)
    (t : U) (p : Bool) (hk : 0 < k) :
    let f := render r t
    (∃ B : ℝ, 0 ≤ B ∧ ∀ d, 2 ≤ d → ‖bias s f d‖ ≤ B) ∧
    Tendsto (fun d => ∫ w, ‖rest s f p d w‖^k ∂μ s d) atTop (𝓝 0) ∧
    Tendsto (fun d => ∫ w,
      ‖leading s f (side p) d w - leading s f .base d w‖^k ∂μ s d) atTop (𝓝 0) ∧
    ∃ B : ℝ, 0 ≤ B ∧ ∀ d, 2 ≤ d →
      (∫ w, ‖value s f .plus d w - value s f .dark d w‖^k ∂μ s d)
        ≤ B * (d*plusBohrEpsilon d)^k := by
  have h := at_time s bey r t
  exact ⟨h.fixed,h.zero bey p hk,h.leading_zero p hk,h.speed k⟩

#print axioms family
#print axioms same_limits
#print axioms same_uniform
#print axioms own_means
#print axioms leading_and_bias
end SixBirdsBH.Replica.Gravitational.CenteredEdit
