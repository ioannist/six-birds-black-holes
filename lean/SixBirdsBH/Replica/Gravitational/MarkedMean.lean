import SixBirdsBH.Replica.Gravitational.MarkedTail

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
open RecordKernel
namespace Setup
variable (s : Setup) (c : Mesh s.T)

theorem second (d : ℕ) :
    Integrable (fun w => ‖s.B d w‖^2) (s.μ d) ∧
      (∫ w, ‖s.B d w‖^2 ∂s.μ d) ≤ HardRecord.M₂ s.l s.a := by
  obtain ⟨hb,he⟩ := HardRecord.joint_price s.h s.ha (s.R d).r (s.R d).e (s.R d).W
  have hm : AEStronglyMeasurable (fun w => ‖s.B d w‖^2) (s.μ d) :=
    (hb.pow_const 2).aestronglyMeasurable
  have hn : 0 ≤ᵐ[s.μ d] (fun w => ‖s.B d w‖^2) := .of_forall fun _ => sq_nonneg _
  refine ⟨⟨hm,(hasFiniteIntegral_iff_ofReal hn).mpr (he.trans_lt ENNReal.ofReal_lt_top)⟩,?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hn hm]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top he).trans_eq
    (ENNReal.toReal_ofReal (sq_nonneg _))

def tailBudget := s.T * s.g^2 * HardRecord.M₂ s.l s.a

theorem toll (hL : 0 ≤ L) (d : ℕ) (hδ : 0 ≤ δ) (ht : m*δ = s.T)
    {u v : ℝ → Tape m → ℝ} (hu : JointBorel u) (hv : JointBorel v)
    (huv : ∀ e r, |u e r - v e r| ≤ L * (events r : ℝ)) :
    (∫ w, |s.P δ u d w - s.P δ v d w| ∂s.μ d) ≤ L * s.tailBudget := by
  have hx := (s.second d).1.const_mul (L * (s.T * s.g^2))
  have hc : ∀ w, |s.P δ u d w - s.P δ v d w| ≤ L * (s.T * s.g^2) * ‖s.B d w‖^2 := by
    intro w
    refine (path_change (s.E d w) (s.B d w) s.g s.hΩ hδ hL s.β s.J huv).trans_eq ?_
    rw [ht]
    ring
  have hm := (((s.data hu δ d).2.sub (s.data hv δ d).2).abs)
  have hi := under hm (fun _ => abs_nonneg _) hc hx
  refine (integral_mono hi hx hc).trans ?_
  rw [integral_const_mul,tailBudget,← mul_assoc L (s.T * s.g^2)]
  exact mul_le_mul_of_nonneg_left (s.second d).2
    (mul_nonneg hL (mul_nonneg s.hT (sq_nonneg _)))

theorem int {f : ℝ → Tape m → ℝ} (hF : 0 ≤ F) (hf : ∀ e r, |f e r| ≤ F)
    (hb : JointBorel f) (hδ : 0 ≤ δ) (d : ℕ) :
    Integrable (s.Q δ f d) (s.μ d) ∧ Integrable (s.P δ f d) (s.μ d) :=
  ⟨integrable_of_bound _ (s.data hb δ d).1 (fun w => (s.bounded hF hf hδ d w).1),
    integrable_of_bound _ (s.data hb δ d).2 (fun w => (s.bounded hF hf hδ d w).2)⟩
end Setup

#print axioms Setup.second
#print axioms Setup.toll
#print axioms Setup.int
end SixBirdsBH.Replica.Gravitational.MarkedLimit
