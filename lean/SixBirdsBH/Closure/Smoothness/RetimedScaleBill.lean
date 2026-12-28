import SixBirdsBH.Closure.Smoothness.RetimedScalePower
import SixBirdsBH.Closure.Smoothness.RetimedCompact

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

/-- The nonnegative constants already contain the physical coupling,
    the fixed normalization and any losses on the chosen finite band. -/
structure Charge where
  p : ℝ
  base : ℝ
  change : ℝ
  other : ℝ
  exponent : ℝ
  pos : 0 < exponent
  hb : 0 ≤ base
  hc : 0 ≤ change
  ho : 0 ≤ other

def share (N : ℕ) (c : ℝ) := c/128 / (N+1 : ℝ)

def Charge.price (q : Charge) (N : ℕ) (c ℓ : ℝ) (h : ℝ → ℝ) (m : ℝ) :=
  share N c + q.base * (L ℓ m ^ q.p / m ^ (2:ℝ)) +
     q.change * switched ℓ q.p h m + q.other * (L ℓ m ^ q.p / m ^ q.exponent)

theorem shares (hc : 0 < c) (N : ℕ) :
    (∑ _ : Fin (N+1), share N c) < c/64 := by
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,
    Nat.cast_one,share]
  rw [mul_div_cancel₀ _ (by positivity)]
  linarith

theorem Charge.limit (q : Charge) (hc : ℝ) (N : ℕ) (hl : 0 < ℓ) (hh : 0 < H)
    (h : ℝ → ℝ) (ha : ∀ᶠ m in atTop, 0 ≤ h m ∧ h m ≤ H*m^(1/3:ℝ)) :
    Tendsto (q.price N hc ℓ h) atTop (𝓝 (share N hc)) := by
  have hb := (absorb q.p (by norm_num : (0:ℝ) < 2) hl).const_mul q.base
  have hf := (vanishing q.p hl hh h ha).const_mul q.change
  have ht := (absorb q.p q.pos hl).const_mul q.other
  simpa only [Charge.price,mul_zero,add_zero] using
    (((tendsto_const_nhds (x:=share N hc)).add hb).add hf).add ht

theorem Charge.positive (q : Charge) (N : ℕ) (ℓ : ℝ) (hc : 0 < c)
    (h : ℝ → ℝ) (hm : 0 < M) (ha : 0 ≤ h M) :
    0 ≤ q.price N c ℓ h M := by
  have := q.hb
  have := q.hc
  have := q.ho
  unfold price share switched L
  positivity

theorem width (hl : 0 < ℓ) (hh : 0 < H) (B : ℝ → ℝ)
    (ha : ∀ᶠ m in atTop, 0 < B m ∧ m/B m ≤ H*(m/ℓ)^(1/3:ℝ)) :
    0 < H/ℓ^(1/3:ℝ) ∧
    ∀ᶠ m in atTop, 0 ≤ m/B m ∧ m/B m ≤ H/ℓ^(1/3:ℝ)*m^(1/3:ℝ) := by
  refine ⟨by positivity,?_⟩
  filter_upwards [ha,eventually_gt_atTop 0] with m h hm
  obtain ⟨hb,hh'⟩ := h
  rw [Real.div_rpow hm.le hl.le] at hh'
  exact ⟨by positivity,hh'.trans_eq (by ring)⟩

theorem smooth_loss (ha : 0 < a) :
    a⁻¹ * a^(11/2:ℝ) = a^(9/2:ℝ) := by
  rw [← Real.rpow_neg_one,← Real.rpow_add ha]
  norm_num

theorem Charge.unfold_price (q : Charge) (N : ℕ) (c ℓ : ℝ) (h : ℝ → ℝ) (m : ℝ) :
    q.price N c ℓ h m = share N c +
      (q.base+q.change*h m^(9/2:ℝ)) * L ℓ m ^ q.p / m^2 +
      q.other * L ℓ m ^ q.p / m ^ q.exponent := by
  rw [price,switched,Real.rpow_two]
  ring

end Scale
end Source

#print axioms Source.Scale.shares
#print axioms Source.Scale.Charge.limit
#print axioms Source.Scale.Charge.positive
#print axioms Source.Scale.width
#print axioms Source.Scale.smooth_loss
#print axioms Source.Scale.Charge.unfold_price
end SixBirdsBH.Closure.Smoothness.NarrowStation
