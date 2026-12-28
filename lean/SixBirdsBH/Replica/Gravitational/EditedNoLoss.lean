import SixBirdsBH.Replica.Gravitational.EditedMass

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

def mass (K : ℕ) := s.prediction (s.books Setup.total) K

theorem at_size : ∀ᶠ p in ordered, 2 ≤ s.n p.1 := by
  rw [ordered,eventually_curry_iff]
  exact (s.hn.eventually (eventually_ge_atTop 2)).mono fun _ h => .of_forall fun _ => h

theorem mass_limit (bey : BeyTheorem24)
    (hr : DeterministicRows s.h s.R s.n) (K : ℕ) :
    Tendsto (s.onSizes (cut s v c one K)) ordered (𝓝 (mass s K)) := by
  let b := s.books Setup.total
  have he (j) : s.part c (bookOf s one) K j = s.part c b K j := by
    funext e z
    rw [indicator,Setup.part_eq]
    split
    · exact (by have hu := s.ones c j e z;rw [Setup.full_eq] at hu;exact hu.symm)
    rfl
  have hF := s.all_bound c b zero_le_one (s.book_bound _ zero_le_one one_le) K
  have hm := s.part_borel c b K
  have hu : Tendsto (s.onSizes (cut s .base c one K)) ordered (𝓝 (mass s K)) := by
    refine (s.finite_limit c b bey hr K).congr_dist ?_
    refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_
      (s.clipping c bey _ zero_le_one hF hm)
    filter_upwards [at_size s] with p hp
    have hi := s.int zero_le_one (hF p.2) (hm p.2) (c.pos p.2) (s.n p.1)
    rw [dist_comm,Real.dist_eq]
    unfold Setup.partialLaw Setup.onSizes cut
    rw [he,base s _ _ _ hp]
    exact mean_dist _ hi.1 hi.2
  have ht := (cut_zero s v c one bey K).add hu
  rw [zero_add] at ht
  exact ht.congr (fun _ => sub_add_cancel _ _)

#print axioms mass
#print axioms at_size
#print axioms mass_limit
end SixBirdsBH.Replica.Gravitational.MarkedLimit.Edited
