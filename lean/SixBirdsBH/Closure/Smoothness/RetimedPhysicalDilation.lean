import SixBirdsBH.Closure.Smoothness.RetimedFourRegions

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

/-- Convert the two-sided B comparison in fixed units, retaining
    its two constants. Neither a charge nor its decay is an input. -/
theorem physical_width {b d : ℝ} (hb : 0 < b) (hd : 0 < d) (hl : 0 < ℓ) (B : ℝ → ℝ)
    (h : ∀ᶠ m in atTop, b*m^(2/3:ℝ) ≤ B m ∧ B m ≤ d*m^(2/3:ℝ)) :
    ∀ᶠ m in atTop, 0 < B m ∧ 1 ≤ m/B m ∧
      m/B m ≤ (ℓ^(1/3:ℝ)/b)*(m/ℓ)^(1/3:ℝ) := by
  filter_upwards [h,eventually_gt_atTop 0,eventually_ge_atTop (d^3)] with m hm hp hd'
  have eh : 0 < B m := lt_of_lt_of_le (by positivity) hm.1
  have hw : m^(1/3:ℝ)*m^(2/3:ℝ) = m := by
    rw [← Real.rpow_add hp,show (1:ℝ)/3+2/3=1 by norm_num,Real.rpow_one]
  have hl' : d ≤ m^(1/3:ℝ) := by
    have hu := Real.rpow_le_rpow (by positivity : 0 ≤ d^3) hd' (by norm_num : (0:ℝ) ≤ 1/3)
    rwa [← Real.rpow_natCast d 3,← Real.rpow_mul hd.le,show (↑(3:ℕ):ℝ)*(1/3)=1 by norm_num,Real.rpow_one] at hu
  refine ⟨eh,(one_le_div eh).mpr (hm.2.trans ((mul_le_mul_of_nonneg_right hl'
    (by positivity : 0 ≤ m^(2/3:ℝ))).trans_eq hw)),?_⟩
  rw [Real.div_rpow hp.le hl.le,show ℓ^(1/3:ℝ)/b*(m^(1/3:ℝ)/ℓ^(1/3:ℝ)) =
    m^(1/3:ℝ)/b by field_simp,div_le_div_iff₀ eh hb]
  calc
    m*b = m^(1/3:ℝ)*(b*m^(2/3:ℝ)) := by rw [← mul_assoc,mul_right_comm,hw]
    _ ≤ _ := mul_le_mul_of_nonneg_left hm.1 (by positivity)

theorem private_clock {σ t : ℝ} (hs : σ < 1/2) (ht : 1 ≤ t) :
    t^(-8:ℝ) / t^(-4-σ) ≤ 1 := by
  rw [← Real.rpow_sub (by linarith : 0 < t)]
  exact Real.rpow_le_one_of_one_le_of_nonpos ht (by linarith)

theorem sound_cost {σ t B : ℝ} (hs : σ < 1/2) (ht : 1 ≤ t)
    (hm : 0 < M) (hb : 0 < B) (hh : 1 ≤ M/B) (k : ℝ) :
    M^2/B^4 * Real.sqrt (B/M) * (t^(-8:ℝ) / t^(-4-σ)) ≤
      (M/B)^Piece.active.power k/M^2 := by
  rw [(compact_power hb hm k).2]
  refine (mul_le_of_le_one_right (by positivity) (private_clock hs ht)).trans ?_
  exact div_le_div_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le hh (by norm_num [Piece.power])) (by positivity)

theorem raw_from_reversed {g j : Form} (hi : j*g = 1)
    (h : ∀ i w, |rev g j T i w| ≤ a)
    (hg : ∀ x y, |g x y| ≤ C) (hj : ∀ x y, |j x y| ≤ H) (i w : Fin 4) :
    |T i w| ≤ (1+8*H*C)*a := by
  have hx := coframe h ((abs_nonneg _).trans (h 0 0)) hg hj i w
  rwa [rev_rev hi] at hx
end Scale
end Source

#print axioms Source.Scale.physical_width
#print axioms Source.Scale.private_clock
#print axioms Source.Scale.sound_cost
#print axioms Source.Scale.raw_from_reversed
end SixBirdsBH.Closure.Smoothness.NarrowStation
