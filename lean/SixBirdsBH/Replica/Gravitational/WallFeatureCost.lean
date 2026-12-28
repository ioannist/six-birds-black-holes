import SixBirdsBH.Replica.Gravitational.WallFeatureProbe

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.WallInverse
open Filter MeasureTheory MeasureTheory.Measure Set Real
open scoped ENNReal Topology Interval
set_option maxHeartbeats 650000

variable {lam b₀ B b x y t K M : ℝ} {n : ℕ}
variable {W : Type*} [MeasurableSpace W]
variable (hl : 0 < lam) (h₀ : 0 < b₀) (hB : 0 < B) (hb : b ∈ Icc b₀ B)

open SoftClock
variable {a : ℝ}

def reciprocalBound (hl : 0 < lam) := Classical.choose (inverse_bound hl)

def probeCost (hl : 0 < lam) (a : ℝ) :=
  let B := lengthCap lam a
  exp (B/2)^2 * (partitionCost a * alphaCost a B) / (2*diskScale lam)^2 * (B*radialPrice lam)^2 * reciprocalBound hl ^ 2

theorem probe_nn (hl : 0 < lam) (ha : 0 < a) : 0 ≤ probeCost hl a := by
  have := ha.trans_le (cap_ge lam a)
  have := partition_nn a
  unfold probeCost alphaCost
  dsimp only
  positivity

theorem probe_sq (h : 0 < lam) (ha : 0 < a) {p : Channel}
    (hb : p.1 ∈ Icc a (lengthCap lam a)) (x y : ℝ) :
    probe lam a x y p ^ 2 ≤ probeCost h a / (p.2+1:ℝ)^4 := by
  let B := lengthCap lam a
  let b := p.1
  let n := p.2
  have hp : 0 < b := ha.trans_le hb.1
  have hs : b ≤ B := hb.2
  have hm := (SoftClock.neck_bound hp).trans (exp_le_exp.mpr (div_le_div_of_nonneg_right hs (by norm_num : (0:ℝ) ≤ 2)))
  by_cases hsquare : |x| ≤ chamber lam ∧ |y| ≤ chamber lam
  case neg =>
    rw [probe,if_neg hsquare,zero_pow (by decide : 2 ≠ 0)]
    exact div_nonneg (probe_nn h ha) (by positivity)
  have hr := (waveKernel_bound h hp n).size x hsquare.1 y hsquare.2
  have hi := (Classical.choose_spec (inverse_bound h)).size x hsquare.1 y hsquare.2
  have he := alpha_price ha hb.1 hb.2 n
  have hd : 0 ≤ bohrEmptyScalarPartition b :=
    zero_le_one.trans (bohr_empty_scalar_partition_bound ha hb.1).1
  have ht := mul_le_mul (partition_le ha hb.1) he.2 he.1 (partition_nn a)
  have H {u v : ℝ} (hh : |u| ≤ v) : u^2 ≤ v^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hh 2
  have hf := mul_le_mul (H hm) ht (mul_nonneg hd he.1) (sq_nonneg _)
  have hg := div_le_div_of_nonneg_right hf (sq_nonneg (2*diskScale lam))
  have hk := mul_le_mul hg (H (hr.trans (mul_le_mul_of_nonneg_right hs (radialPrice_pos h).le))) (sq_nonneg _)
    (div_nonneg (mul_nonneg (sq_nonneg _) ((mul_nonneg hd he.1).trans ht)) (sq_nonneg _))
  have hv := mul_le_mul hk (H hi) (sq_nonneg _)
    (mul_nonneg (div_nonneg (mul_nonneg (sq_nonneg _) ((mul_nonneg hd he.1).trans ht))
      (sq_nonneg _)) (sq_nonneg _))
  simp only [probe,if_pos hsquare,max_eq_right hb.1,transfer_eq]
  rw [mul_pow,mul_pow,div_pow,mul_pow,sq_sqrt (mul_nonneg hd he.1)]
  refine hv.trans_eq ?_
  unfold probeCost reciprocalBound
  dsimp only [n,b,B]
  ring

#print axioms reciprocalBound
#print axioms probeCost
#print axioms probe_nn
#print axioms probe_sq
end SixBirdsBH.Replica.Gravitational.WallInverse
