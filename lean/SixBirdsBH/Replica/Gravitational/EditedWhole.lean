import SixBirdsBH.Replica.Gravitational.EditedNoLoss

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.MarkedLimit.Edited
open Matrix Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix BigOperators Matrix.Norms.L2Operator
set_option maxHeartbeats 960000
open SoftClock TwinRecord HardRecord BohrSpectralQuantiles BohrBeyEquilibrium BohrThermalEmissionContinuumReturn BohrBeyRigidity
variable {l a C β lo hi Φ M K L q g Ω T F S : ℝ} {D : ℕ}
variable {W : Type*} [MeasurableSpace W]

open SourceLimit
variable {n : ℕ → ℕ} {δ ε η r : ℝ} {k m : ℕ}
variable {H : Type*} [MetricSpace H] [CompactSpace H]
open RecordKernel
variable {R : ℝ} {j : ℕ}


variable (s : Setup) (v : Side) (c : Mesh s.T)

variable (f : Payoffs)

/-- One budget for both discarded tails. The signed test is bounded
also at d=0. No independence of marks or tightness premise is used. -/
theorem whole_zero (bey : BeyTheorem24)
    (hr : DeterministicRows s.h s.R s.n) (hF : 0 ≤ F) (hf : ∀ k x, |f k x| ≤ F) :
    Tendsto (s.onSizes fun d j => entire s v c f d j - entire s .base c f d j)
      ordered (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hu : Tendsto (fun K => F - F * mass s K) atTop (𝓝 0) := by
    simpa only [mul_one,sub_self] using
      (tendsto_const_nhds (x:=F)).sub ((s.no_loss c bey hr).const_mul F)
  obtain ⟨K,hK⟩ := (hu.eventually_lt_const (show 0 < ε/3 by positivity)).exists
  have he (v : Side) : ∀ᶠ p in ordered,
      |entire s v c f (s.n p.1) p.2 - cut s v c f K (s.n p.1) p.2| < ε/3 := by
    have hc := (tendsto_const_nhds (x:=F)).sub ((mass_limit s v c bey hr K).const_mul F)
    filter_upwards [hc.eventually_lt_const hK] with p hp
    exact (toll s v c f _ _ _ hF hf).trans_lt hp
  filter_upwards [he v, he .base,Metric.tendsto_nhds.mp (cut_zero s v c f bey K)
    (ε/3) (by positivity)] with p hv ho ht
  simp only [Setup.onSizes, Real.dist_eq,sub_zero] at ht ⊢
  let d := s.n p.1
  let j := p.2
  have h₁ := abs_sub_le (entire s v c f d j) (cut s v c f K d j) (entire s .base c f d j)
  have h₂ := abs_sub_le (cut s v c f K d j) (cut s .base c f K d j) (entire s .base c f d j)
  rw [abs_sub_comm (entire s .base c f _ _)] at ho
  exact lt_of_le_of_lt (h₁.trans (add_le_add le_rfl h₂))
    ((add_lt_add hv (add_lt_add ht ho)).trans_eq (by ring))

#print axioms whole_zero
end SixBirdsBH.Replica.Gravitational.MarkedLimit.Edited
