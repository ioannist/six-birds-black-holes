import SixBirdsBH.Replica.Gravitational.MarkedMean
import SixBirdsBH.Replica.Gravitational.MarkedAll
import SixBirdsBH.Replica.Gravitational.MarkedApproximation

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

variable {Z : ℕ → Type*} [∀ k, MetricSpace (Z k)] [∀ k, CompactSpace (Z k)]
  (b : ∀ k, Meter (Z k))


def partialLaw (K : ℕ) :=
  s.onSizes fun d j => ∫ w, s.P (c.δ j) (s.part c b K j) d w ∂s.μ d

def classicalLaw := s.onSizes fun d j => ∫ w, s.P (c.δ j) (s.full c b j) d w ∂s.μ d
def quantumLaw := s.onSizes fun d j => ∫ w, s.Q (c.δ j) (s.full c b j) d w ∂s.μ d

theorem finite_limit (bey : BeyTheorem24)
    (hr : DeterministicRows s.h s.R s.n) (K : ℕ) :
    Tendsto (s.partialLaw c b K) ordered (𝓝 (s.prediction b K)) := by
  let v (k : ℕ) := s.onSizes fun d j => ∫ w, s.P (c.δ j) (s.one c (b k) k j) d w ∂s.μ d
  have hi (k j d) := (s.int (norm_nonneg _) (s.one_bound c (b k) k j)
    (s.one_borel c (b k) k j) (c.pos j) d).2
  have he (k : ℕ) : Tendsto (v k) ordered (𝓝 (s.nativeValue (b k) k)) := by
    refine tendsto_const_nhds.congr_dist ?_
    refine squeeze_zero (fun p => dist_nonneg) (fun p => ?_) (s.single_order c (b k) bey hr k)
    rw [dist_comm,Real.dist_eq]
    have hu := mean_dist _ (hi k p.2 (s.n p.1)) (integrable_const (s.nativeValue (b k) k))
    rw [integral_const,probReal_univ,one_smul] at hu
    exact hu
  refine (tendsto_finset_sum (Finset.range K) (fun k _ => he k)).congr ?_
  intro p
  let d := s.n p.1
  let j := p.2
  change (∑ k ∈ Finset.range K, ∫ w, s.P (c.δ j) (s.one c (b k) k j) d w ∂s.μ d) =
    ∫ w, s.P (c.δ j) (s.part c b K j) d w ∂s.μ d
  rw [← integral_finset_sum _ (fun k _ => hi k j d)]
  refine integral_congr_ae (.of_forall fun w => ?_)
  exact (path_sum (s.E d w) (s.B d w) s.g s.Ω (c.δ j) (s.π d w)
    (fun k => s.one c (b k) k j) K).symm

theorem all_price (hF : 0 ≤ F) (hb : ∀ k, ‖(b k).score‖ ≤ F) {K : ℕ}
    (hK : 0 < K) (p : ℕ × ℕ) :
    |s.classicalLaw c b p - s.partialLaw c b K p| ≤ (F/(K:ℝ))*s.tailBudget := by
  let j := p.2
  let d := s.n p.1
  have hi (k : ℕ) := (s.int hF (s.all_bound c b hF hb k j)
    (s.part_borel c b k j) (c.pos j) d).2
  exact (mean_dist _ (hi (c.N j+1)) (hi K)).trans
    (s.toll (by positivity) d (c.pos j) (c.time j) (s.part_borel c b (c.N j+1) j)
      (s.part_borel c b K j) (s.full_change c b hF hb hK j))

theorem all_laws (bey : BeyTheorem24) (hr : DeterministicRows s.h s.R s.n)
    (hF : 0 ≤ F) (hb : ∀ k, ‖(b k).score‖ ≤ F) :
    ∃ B, Tendsto (s.prediction b) atTop (𝓝 B) ∧
      Tendsto (s.classicalLaw c b) ordered (𝓝 B) ∧ Tendsto (s.quantumLaw c b) ordered (𝓝 B) := by
  have he : Tendsto (fun k : ℕ => F / (k:ℝ) * s.tailBudget) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      ((tendsto_const_nhds (x := F)).div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))).mul_const s.tailBudget
  obtain ⟨B,hB,hp⟩ := approximate (s.finite_limit c b bey hr) he (fun _ => s.all_price c b hF hb)
  refine ⟨B,hB,hp,hp.congr_dist ?_⟩
  have hbo (j) : JointBorel (s.full c b j) := s.part_borel c b _ _
  have hbd (j) : ∀ e r, |s.full c b j e r| ≤ F := s.all_bound c b hF hb _ _
  refine squeeze_zero (fun _ => dist_nonneg) (fun p => ?_)
    (s.clipping c bey _ hF hbd hbo)
  rw [dist_comm,Real.dist_eq]
  have hi := s.int hF (hbd p.2) (hbo p.2) (c.pos p.2) (s.n p.1)
  exact mean_dist _ hi.1 hi.2

end Setup

#print axioms Setup.finite_limit
#print axioms Setup.all_price
#print axioms Setup.all_laws
end SixBirdsBH.Replica.Gravitational.MarkedLimit
