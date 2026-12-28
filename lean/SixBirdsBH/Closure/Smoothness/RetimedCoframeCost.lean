import SixBirdsBH.Closure.Smoothness.RetimedSourcePieces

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

/-- A local coframe bound is used before trace reversal. The
    off-diagonal entries enter the actual j T trace. -/
theorem coframe {g j : Form} (h : ∀ i w, |T i w| ≤ a)
    (hu : 0 ≤ a) (hg : ∀ x y, |g x y| ≤ C) (hj : ∀ x y, |j x y| ≤ H) (i w : Fin 4) :
    |rev g j T i w| ≤ (1+8*H*C)*a := by
  have hh : 0 ≤ H := (abs_nonneg _).trans (hj 0 0)
  have he : |(j*T).trace| ≤ 16*(H*a) := by
    simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply]
    calc
      _ ≤ ∑ _ : Fin 4, ∑ _ : Fin 4, H*a := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
        rw [abs_mul]
        exact mul_le_mul (hj x y) (h y x) (abs_nonneg _) hh
      _ = _ := by
        simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
        norm_num <;> ring
  simp only [rev,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  refine (abs_sub _ _).trans ((add_le_add (h i w) (show |(j*T).trace/2*g i w| ≤ 16*(H*a)/2*C from ?_)).trans_eq ?_)
  · rw [abs_mul,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact mul_le_mul (div_le_div_of_nonneg_right he (by norm_num : (0:ℝ) ≤ 2))
      (hg i w) (abs_nonneg _) (by positivity)
  · ring

def amplify (G J : ℝ) := 4*(1+8 * |J| * |G|)

theorem amplify_pos (G J : ℝ) : 0 < amplify G J := by unfold amplify; positivity

def Envelope.boost (e : Envelope) (G J : ℝ) : Envelope :=
  ⟨e.term,e.logpower,amplify G J * e.longScale,amplify G J * e.high,
    mul_nonneg (amplify_pos _ _).le e.hm,mul_nonneg (amplify_pos _ _).le e.hh⟩

theorem Envelope.scaled (e : Envelope) (N : ℕ) (c k ℓ m B G J : ℝ) :
    (e.boost G J).cost N c k ℓ m B =
    amplify G J * (share N c / amplify G J + e.raw k ℓ m B) := by
  have hn := (amplify_pos G J).ne'
  simp only [cost,boost,raw]
  field_simp
  <;> ring

theorem Envelope.coframe_entry (e : Envelope) (N : ℕ) (c k ℓ m B G J : ℝ)
    {q : ℝ} {g j : Form} (hg : ∀ x y, |g x y| ≤ |G|) (hj : ∀ x y, |j x y| ≤ |J|)
    (h : ∀ i w, |T i w| ≤ q*(share N c/amplify G J+e.raw k ℓ m B)) (i w : Fin 4) :
    |rev g j T i w| ≤ q*((e.boost G J).cost N c k ℓ m B/4) := by
  rw [scaled]
  refine (coframe h ((abs_nonneg _).trans (h 0 0)) hg hj i w).trans_eq ?_
  unfold amplify
  ring
end Scale
end Source

#print axioms Source.Scale.coframe
#print axioms Source.Scale.amplify
#print axioms Source.Scale.amplify_pos
#print axioms Source.Scale.Envelope.boost
#print axioms Source.Scale.Envelope.scaled
#print axioms Source.Scale.Envelope.coframe_entry
end SixBirdsBH.Closure.Smoothness.NarrowStation
