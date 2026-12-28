import SixBirdsBH.Replica.Gravitational.WallFeatureLaw

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.WallInverse
open Filter MeasureTheory MeasureTheory.Measure Set Real
open scoped ENNReal Topology Interval
set_option maxHeartbeats 650000

variable {lam b₀ B b x y t K M : ℝ} {n : ℕ}
variable {W : Type*} [MeasurableSpace W]
variable (hl : 0 < lam) (h₀ : 0 < b₀) (hB : 0 < B) (hb : b ∈ Icc b₀ B)

open SoftClock

open ProbabilityTheory
open scoped NNReal
variable {I : Type*} [Fintype I] [DecidableEq I]

def pairHead (d : ℕ) := ⌊√(log ((d:ℝ)+exp 1))⌋₊

def PairGrowth (b : ℝ) (P : ℕ → ℝ → ℝ → ℝ) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ (j : ℕ) x, |x| ≤ b → ∀ y, |y| ≤ b →
    |P j x y| ≤ exp (K*(j+1:ℝ))

theorem pairHead_scale (hK : 0 ≤ K) :
    ∀ᶠ d : ℕ in atTop, exp (K*(pairHead d+1:ℝ)) ≤ (d:ℝ)^(1/4:ℝ) := by
  have ht := tendsto_log_atTop.comp
    (tendsto_atTop_add_const_right atTop (exp 1) tendsto_natCast_atTop_atTop)
  filter_upwards [ht.eventually (eventually_ge_atTop ((16*K+1)^2)),
    headLog_small,eventually_ge_atTop (1:ℕ)] with d h h₁ h₂
  have hd : (0:ℝ) < d := by exact_mod_cast h₂
  let L := log ((d:ℝ)+exp 1)
  have he : L ≤ 2*log (d:ℝ) :=
    (log_le_log (by positivity) (add_le_add_right
      (exp_le_exp.mpr (one_le_exp_iff.mpr zero_le_one)) _)).trans h₁
  have ha : 16*K+1 ≤ √L := Real.le_sqrt_of_sq_le h
  have hf : (pairHead d:ℝ) ≤ √L := Nat.floor_le (Real.sqrt_nonneg _)
  have hc : 16*K * √L ≤ L :=
    (mul_le_mul_of_nonneg_right (by linarith : 16*K ≤ √L) (sqrt_nonneg L)).trans_eq
      (mul_self_sqrt ((sq_nonneg _).trans h))
  rw [rpow_def_of_pos hd,exp_le_exp]
  nlinarith only [mul_le_mul_of_nonneg_left
    (show (pairHead d:ℝ)+1 ≤ 2*√L by linarith only [hf,ha,hK]) hK,hc,he]

theorem PairGrowth.at_head {P : ℕ → ℝ → ℝ → ℝ} (h : PairGrowth b P) :
    ∀ᶠ d : ℕ in atTop, ∀ x, |x| ≤ b → ∀ y, |y| ≤ b →
      |P (pairHead d) x y| ≤ (d:ℝ)^(1/4:ℝ) := by
  obtain ⟨K,hK,he⟩ := h
  exact (pairHead_scale hK).mono fun d hd x hx y hy => (he _ x hx y hy).trans hd

#print axioms pairHead
#print axioms PairGrowth
#print axioms pairHead_scale
#print axioms PairGrowth.at_head
end SixBirdsBH.Replica.Gravitational.WallInverse
