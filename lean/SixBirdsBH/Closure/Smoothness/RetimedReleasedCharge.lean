import SixBirdsBH.Closure.Smoothness.RetimedLoadedAge

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.NarrowStation
set_option maxHeartbeats 1050000
open scoped Matrix Kronecker Topology
open Filter
namespace Source
variable {A : Type*} [Ring A] [Algebra ℂ A]
variable {P F G Z : A}

open SixBirdsBH.Singularity.MatchedSource SixBirdsBH.Singularity.MatchedSource.Sphere
open SixBirdsBH.Singularity.MatchedHistory SixBirdsBH.Singularity.MatchedHistoryCoframeAndStock
open Retimed SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Replica.Scrambling
variable {I J R : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype R] [DecidableEq R]
namespace Scale
variable {W D M a c γ C r k z H ℓ : ℝ} {T : Form} {N : ℕ}

namespace Late
variable {u v w d Y B : ℝ} (t : Loaded u v w d a k)

theorem normalized (hm : 0 < M) (hb : 0 < B) (hy : 1 ≤ Y) :
    M^2/B^4 * weight (M/B) d t.σ t.p Y ≤
      (M/B)^(loadedList t 1).power k/M^2 := by
  have hp := (le_max_left _ _).trans_lt t.band.1
  have hp' : t.σ < t.p := by linarith
  have hr := all_ages (div_pos hm hb) (show 0 < Y by linarith) t.s hp' d
  rw [(compact_power hb hm k).1,(correct t).1]
  refine (mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤
    (M/B)^Piece.active.power k/M^2)).trans_eq ?_
  rw [div_mul_eq_mul_div,← Real.rpow_add (div_pos hm hb)]
  rfl

/-- The factor U comes from q⁻¹ ≤ U Y^σ. The term in (3084)
is already trace reversed. Return it to the common *raw* input
once, using the same four-dimensional inverse coframe. -/
theorem entry {G K U q A : ℝ} {g j : Form} (suffix : Constants)
    (hi : j*g = 1) (hg : ∀ i w, |g i w| ≤ |G|) (hj : ∀ i w, |j i w| ≤ |K|)
    (hm : 0 < M) (hb : 0 < B) (hc : 0 < c) (hy : 1 ≤ Y)
    (ha : 0 ≤ A) (hu : 0 < U) (hq : 0 < q) (prior : 1 ≤ q * U * Y^t.σ)
    (hwidth : (1+8*|K| * |G|)*U*A ≤ |suffix.width 1|)
    (hs : ∀ i w, |rev g j T i w| ≤
      A*L ℓ M^suffix.logs 1*(M^2/B^4) * min 1 ((M/B)^d*Y^(-t.p))) (i w : Fin 4) :
    |T i w| ≤ q*(share 7 c/amplify G K+(suffix.use (loadedList t) 1).raw k ℓ M B) := by
  have hd : 0 < Y := by linarith
  have hL : 0 ≤ L ℓ M^suffix.logs 1 := by unfold L; positivity
  let m := min 1 ((M/B)^d*Y^(-t.p))
  have hm' : 0 ≤ m := by unfold m; positivity
  let a' := 1+8*|K| * |G|
  have hp : 0 ≤ a' := by unfold a'; positivity
  let r := A*L ℓ M^suffix.logs 1*(M^2/B^4)*m
  have hr : 0 ≤ r := by unfold r; positivity
  have hz : 0 ≤ share 7 c / amplify G K := by
    have := amplify_pos G K
    unfold share
    positivity
  rw [Constants.entry]
  have hw := normalized t hm hb hy
  let s := (M/B)^(loadedList t 1).power k
  have hsn : 0 ≤ s := by unfold s; positivity
  calc
    |T i w| ≤ a'*r := raw_from_reversed hi hs hg hj i w
    _ ≤ a'*r*(q*U*Y^t.σ) := le_mul_of_one_le_right (mul_nonneg hp hr) prior
    _ = q * ((a'*U*A) * L ℓ M^suffix.logs 1 * (M^2/B^4 * weight (M/B) d t.σ t.p Y)) := by
      unfold r m weight; ring
    _ ≤ q * ((a'*U*A) * L ℓ M^suffix.logs 1 * (s/M^2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw (by positivity)) hq.le
    _ = q * ((a'*U*A*s) * L ℓ M^suffix.logs 1/M^2) := by ring
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left (le_add_of_nonneg_of_le hz
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hL) (sq_nonneg _))) hq.le
      exact le_add_of_nonneg_of_le (abs_nonneg _) (mul_le_mul_of_nonneg_right hwidth hsn)
end Late
end Scale
end Source

#print axioms Source.Scale.Late.normalized
#print axioms Source.Scale.Late.entry
end SixBirdsBH.Closure.Smoothness.NarrowStation
