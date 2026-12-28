import SixBirdsBH.Closure.Smoothness.RetimedScaleExterior
import SixBirdsBH.Closure.Smoothness.RetimedScaleBill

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

/-- Use b = 0 for (1431), b = K for (4). The factor K is
    C times the coupling and hbar after the chart normalization. -/
def smooth (p b K : ℝ) (hb : 0 ≤ b) (hk : 0 ≤ K) : Charge :=
  ⟨p,b,K,0,1,by norm_num,hb,hk,le_rfl⟩

theorem allowance (p b K : ℝ) (hb : 0 ≤ b) (hk : 0 ≤ K) (h : ℝ → ℝ)
    {t : ℝ} (ht : t ≤ share N c) :
    t + (b+K*h M^(9/2:ℝ)) * L ℓ M ^ p / M^2 ≤
      (smooth p b K hb hk).price N c ℓ h M := by
  rw [Charge.unfold_price]
  simp only [smooth,zero_mul,zero_div,add_zero]
  exact add_le_add_left ht _

theorem apply_absolute {j J α : ℝ} (hr : 0 < r)
    (hα : 0 < α) (hj : 0 < j) (hj' : j ≤ J) (hw : α * r ^ (-3-k) ≤ W)
    (hc : 0 < c) (hC : 0 ≤ C) (p : ℝ) (h : ℝ → ℝ) (N : ℕ)
    (hk : |T 0 0| ≤ (C*L ℓ M ^ p / M^2)*r ^ (-3-k))
    (hn : |T 1 1| ≤ (C*L ℓ M ^ p / M^2)*r ^ (-2:ℝ))
    (hp : |Sphere.joint T| ≤ (C*L ℓ M ^ p / M^2)*(r ^ (-3-k) + r ^ (-(5+k)/2))) :
    Base W (J/r^2)
      ((smooth p (C/min α j) 0 (div_nonneg hC (lt_min hα hj).le)
        le_rfl).price N c ℓ h M) T 1 := by
  obtain ⟨h0,w,d⟩ := far hr hα hj hj' hw
  have hn' : 0 ≤ C*L ℓ M ^ p / M^2 := by unfold L; positivity
  refine absolute hr h0 w d hn' ?_ hk hn hp
  rw [Charge.unfold_price]
  simp only [smooth,zero_mul,zero_div,add_zero]
  refine le_trans (le_of_eq ?_) (le_add_of_nonneg_left (by unfold share; positivity))
  ring

theorem compact_sum (hu : 0 ≤ a)
    (he : ∀ i j, |T i j| ≤ a/4) :
    ∑ i, ∑ j, T i j ^ 2 ≤ a ^ 2 := by
  calc
    _ ≤ ∑ _ : Fin 4, ∑ _ : Fin 4, (a/4)^2 := by
      exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (he i j) 2
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      norm_num
      <;> ring
end Scale
end Source

#print axioms Source.Scale.allowance
#print axioms Source.Scale.apply_absolute
#print axioms Source.Scale.compact_sum
end SixBirdsBH.Closure.Smoothness.NarrowStation
