import SixBirdsBH.Replica.Gravitational.TimedObservations
import SixBirdsBH.Replica.Gravitational.TimedQuadratic

noncomputable section
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology
namespace SixBirdsBH.Replica.Gravitational.TimedDrops
set_option maxHeartbeats 1300000

theorem ticks (n : ℕ) {t : ℝ} (ht : 0 ≤ t) (w : World) :
    (∑ i ∈ Finset.range n, W i t w) = min t (time n w) := by
  induction n with
  | zero => simp [time,min_eq_right ht]
  | succ n ih =>
    rw [Finset.sum_range_succ,ih,time_succ]
    unfold W elapsed left
    have := le_max_right (w.2 n) 0
    grind

theorem test_sum {μ : Measure World} (n : ℕ) {f : ℕ → World → ℝ}
    (h : ∀ i, Test μ (f i)) : Test μ (fun w => ∑ i ∈ Finset.range n, f i w) := by
  induction n with
  | zero => simpa using Test.const μ 0
  | succ n ih =>
    simp_rw [Finset.sum_range_succ]
    exact ih.add (h n)

namespace Run

variable (A : Run)

def upto (n : ℕ) (t : ℝ) (w : World) := ∑ i ∈ Finset.range n, A.piece i t w

theorem upto_succ (n : ℕ) (t : ℝ) (w : World) :
    A.upto (n+1) t w = A.upto n t w + A.piece n t w :=
  Finset.sum_range_succ _ _

theorem upto_test (n : ℕ) (t : ℝ) : Test A.law (A.upto n t) :=
  test_sum n (f := fun i => A.piece i t) (fun i => A.piece_test i t)

theorem upto_seen (n : ℕ) (t : ℝ) : Measurable[known n] (A.upto n t) := by
  apply Finset.measurable_fun_sum
  intro i hi
  exact (A.piece_seen i t).mono (known_mono (Finset.mem_range.1 hi)) le_rfl

theorem upto_visible (n : ℕ) (t : ℝ) : Measurable[sight t] (A.upto n t) :=
  Finset.measurable_fun_sum _ (fun i _ => A.piece_visible i t)

theorem upto_fair (n : ℕ) {s t : ℝ} (hst : s ≤ t) (S : Set World)
    (hs : MeasurableSet[sight s] S) :
    (∫ w in S, A.upto n t w ∂A.law) = ∫ w in S, A.upto n s w ∂A.law := by
  unfold upto
  rw [integral_finset_sum _ (fun i _ => (A.piece_test i t).integrable.integrableOn),
    integral_finset_sum _ (fun i _ => (A.piece_test i s).integrable.integrableOn)]
  exact Finset.sum_congr rfl fun i _ => A.increment i hst S hs

theorem upto_sq (n : ℕ) (t : ℝ) :
    (∫ w, (A.upto n t w)^2 ∂A.law) =
      ∑ i ∈ Finset.range n, ∫ w, (A.piece i t w)^2 ∂A.law := by
  induction n with
  | zero => simp [upto]
  | succ n ih =>
    have hu := A.upto_test n t
    have hp := A.piece_test n t
    simp_rw [upto_succ, add_sq, mul_assoc (2:ℝ)]
    rw [integral_add (hu.sq.add ((hu.mul hp).cmul 2)).integrable hp.sq.integrable,
      integral_add hu.sq.integrable ((hu.mul hp).cmul 2).integrable,integral_const_mul,
      A.fair t (A.upto_seen n t) hu,mul_zero,add_zero,ih,Finset.sum_range_succ]

theorem upto_price (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (∫ w, (A.upto n t w)^2 ∂A.law) ≤ A.scale*(V/A.U)*t := by
  rw [A.upto_sq]
  have hv : 0 ≤ A.scale*(V/A.U) := by
    have := A.scale_pos
    have := A.hU
    unfold V
    positivity
  calc
    _ ≤ ∑ i ∈ Finset.range n, ∫ w, A.scale*(V/A.U)*W i t w ∂A.law :=
      Finset.sum_le_sum (fun i _ => A.square_le i t)
    _ = ∫ w, A.scale*(V/A.U)*min t (time n w) ∂A.law := by
      rw [← integral_finset_sum _ (fun i _ => ((W_test A.law i t).cmul (A.scale*(V/A.U))).integrable)]
      simp_rw [← Finset.mul_sum,ticks n ht]
    _ ≤ ∫ _ : World, A.scale*(V/A.U)*t ∂A.law := by
      have hi := test_sum n (f := fun i => W i t) (fun i => W_test A.law i t)
      simp_rw [ticks n ht] at hi
      exact integral_mono (hi.cmul _).integrable (integrable_const _)
        (fun _ => mul_le_mul_of_nonneg_left (min_le_left _ _) hv)
    _ = _ := by simp

end Run

#print axioms ticks
#print axioms test_sum
#print axioms Run.upto_succ
#print axioms Run.upto_test
#print axioms Run.upto_seen
#print axioms Run.upto_visible
#print axioms Run.upto_fair
#print axioms Run.upto_sq
#print axioms Run.upto_price
end SixBirdsBH.Replica.Gravitational.TimedDrops
