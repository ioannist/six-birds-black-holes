import SixBirdsBH.Replica.Gravitational.CenteredEditSeries
import SixBirdsBH.Replica.Gravitational.CenteredEditSummable
import SixBirdsBH.Replica.Gravitational.CenteredEditWords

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


variable {s : Setup} {c : Cost} {f : ℕ → Action}

theorem expansion_covered {v : ℕ → Cost} (h : ∀ i, Paid s (f i) (v i))
    (p : Price (μ s) c) (hs : ∀ d, 2 ≤ d → ∀ w, HasSum (fun i => v i d w) (c d w)) :
    Covered s (expansion f) := by
  have hr (d : ℕ) (hd : 2 ≤ d) (w : World) (hw : w.2 ∈ Icc 1 2) :
      ‖eval s (expansion f) .plus d w - eval s (expansion f) .dark d w‖ ≤
        c d w * plusBohrEpsilon d := by
    have hu := hs d hd w
    rw [←hu.tsum_eq]
    exact (near_series hu.summable (eps_nonneg d) (fun i => (h i).sides d hd w hw)).change
  refine ⟨c,expansion_meas h,p,?_,hr⟩
  intro d hd w hw j
  have ht := hs d hd w
  rw [←ht.tsum_eq]
  exact stable_series ht.summable (width_nn s d w)
    (fun i => (h i).estimate d hd w hw j)

/-- Each coefficient pays its own majorant against the same source
envelope. Unweighted summability of the traces alone would not suffice. -/
theorem projective {z : ℕ → ℕ → ℂ} {α : ℕ → ℝ}
    (h : ∀ i, Paid s (f i) c) (hz : ∀ i d, ‖z i d‖ ≤ α i)
    (hs : Summable α) : Covered s (expansion fun i => scale (z i) (f i)) := by
  let v (i : ℕ) := 4*(66*α i + α i*(1/(2*s.Φ)))
  have ht : Summable v := ((hs.mul_left 66).add (hs.mul_right _)).mul_left _
  have hn : ∀ i, 0 ≤ v i := by
    intro i
    have hu := s.hΦ
    have hr := (norm_nonneg _).trans (hz i 0)
    unfold v
    positivity
  have hp := (Price.const (show 0 ≤ ∑' i, v i from tsum_nonneg hn)).mul (h 0).price
  refine expansion_covered (v:=fun i d w => v i * c d w) ?_ hp
    (fun d hd w => ht.hasSum.mul_right _)
  intro i
  have he : scale (z i) (f i) = times (multiplier (fun d _ => z i d)) (f i) := by
    funext d E B
    simp [scale,times,multiplier,diagOf,←smul_one_eq_diagonal]
  rw [he]
  exact (scalar_paid s (hz i)).times (h i)

#print axioms expansion_covered
#print axioms projective
end SixBirdsBH.Replica.Gravitational.CenteredEdit
