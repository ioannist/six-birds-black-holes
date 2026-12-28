import SixBirdsBH.Replica.Gravitational.EditedCut
import SixBirdsBH.Replica.Gravitational.EditedTail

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

abbrev one : Payoffs := Setup.total
theorem one_le : ∀ k x, |one k x| ≤ 1 := by intros;simp [one,Setup.total]

theorem indicator (K j : ℕ) (e : ℝ) (z : Tape (c.N j)) :
    s.part c (bookOf s one) K j e z = if events z < K then 1 else 0 := by
  rw [Setup.part_eq]
  have h := decoded_at s c ((one (events z)).comp (boundedView (width s) (events z))) j e z
  rw [if_pos rfl] at h
  split
  · exact h
  rfl

theorem toll (K d j : ℕ) (hF : 0 ≤ F) (hf : ∀ k x, |f k x| ≤ F) :
    |entire s v c f d j - cut s v c f K d j| ≤ F - F * cut s v c one K d j := by
  have hh := cut_int s v c one zero_le_one one_le K d j
  have hi := cut_int s v c f hF hf K d j
  have hu := cut_int s v c f hF hf (c.N j+1) d j
  refine (mean_dist _ hu hi).trans ?_
  refine (integral_mono (hu.sub hi).abs ((integrable_const F).sub (hh.const_mul F))
    (fun w => ?_)).trans_eq ?_
  · refine residual s v c d j w (s.full c (bookOf s f) j)
      (s.part c (bookOf s f) K j) (s.part c (bookOf s one) K j) hF (fun e z => ?_)
    rw [Setup.full_eq,Setup.part_eq,indicator]
    split
    · exact .inl ⟨rfl,rfl⟩
    exact .inr ⟨(s.one_bound c _ _ _ _ _).trans (book_norm s f hF hf _),rfl,rfl⟩
  simp only [Pi.sub_apply]
  rw [integral_sub (integrable_const F) (hh.const_mul F),integral_const,
    probReal_univ,one_smul,integral_const_mul]
  rfl

#print axioms one_le
#print axioms indicator
#print axioms toll
end SixBirdsBH.Replica.Gravitational.MarkedLimit.Edited
