import SixBirdsBH.Replica.Gravitational.EditedUniform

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

def bookOf (k : ℕ) := book (wide s) ((f k).comp (boundedView (width s) k))
theorem book_norm (hF : 0 ≤ F) (hf : ∀ k x, |f k x| ≤ F) (k : ℕ) :
    ‖(bookOf s f k).score‖ ≤ F :=
  (ContinuousMap.norm_le _ hF).mpr fun _ => hf _ _

def cut (K d j : ℕ) :=
  ∫ w, readout s v (c.δ j) (s.part c (bookOf s f) K j) d w ∂μ s d

def entire (d j : ℕ) := cut s v c f (c.N j+1) d j

theorem finite_sum (K d j : ℕ) :
    cut s v c f K d j =
      ∑ k ∈ Finset.range K, expected s v c ((f k).comp (boundedView (width s) k)) d j := by
  unfold cut expected
  rw [←integral_finset_sum _ (fun k _ => observe_int s v c _ d j)]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  exact Inner.born_sum (level s v d w) (link s v d w) s.g s.Ω (c.δ j) (prior s v d w)
    (fun k => observe s c ((f k).comp (boundedView (width s) k)) j) K

theorem cut_zero (bey : BeyTheorem24) (K : ℕ) :
    Tendsto (s.onSizes fun d j => cut s v c f K d j - cut s .base c f K d j)
      ordered (𝓝 0) := by
  have he := tendsto_finset_sum (Finset.range K) (fun k _ =>
    ordered_zero s v c bey ((f k).comp (boundedView (width s) k)))
  simp only [Finset.sum_const_zero] at he
  refine he.congr fun p => ?_
  dsimp only [Setup.onSizes]
  rw [finite_sum,finite_sum,Finset.sum_sub_distrib]

theorem cut_int (hF : 0 ≤ F) (hf : ∀ k x, |f k x| ≤ F) (K d j : ℕ) :
    Integrable (readout s v (c.δ j) (s.part c (bookOf s f) K j) d) (μ s d) :=
  integrable s v hF (s.all_bound c _ hF (book_norm s f hF hf) K j)
    (s.part_borel c _ K j) (c.pos j) d

#print axioms bookOf
#print axioms book_norm
#print axioms cut
#print axioms entire
#print axioms finite_sum
#print axioms cut_zero
#print axioms cut_int
end SixBirdsBH.Replica.Gravitational.MarkedLimit.Edited
