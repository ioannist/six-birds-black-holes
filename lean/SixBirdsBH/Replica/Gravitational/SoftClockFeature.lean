import SixBirdsBH.Replica.Gravitational.SoftClockFourierWeight
import SixBirdsBH.Replica.Gravitational.SoftClockDeterminant

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.SoftClock
open Matrix Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix BigOperators Matrix.Norms.L2Operator
set_option maxHeartbeats 250000

open Real

abbrev Channel := ℝ × ℕ
def channelLaw (l a : ℝ) : Measure Channel :=
  (volume.restrict (Icc a (lengthCap l a))).prod Measure.count

/-- The window belongs to channelLaw. Extending the b-dependent determinant
by its value at a below the window leaves the L² function unchanged. -/
def feature (l a x y : ℝ) (p : Channel) :=
  let b := p.1
  let n := p.2
  neck b * √(bohrEmptyScalarPartition (max a b) * alpha b n) / (2 * scale l) *
    fourier b n (effective l x) (effective l y) * reciprocal l (clipAt l x) (clipAt l y)

def featureCost (l a : ℝ) :=
  let B := lengthCap l a
  exp (B/2)^2 * (partitionCost a * alphaCost a B) / (2*scale l)^2 * B^2 * inverseCost l^2

variable {l a x y : ℝ}

theorem feature_meas {W : Type*} [MeasurableSpace W] {u v : W → ℝ}
    (h : 0 < l) (ha : 0 < a) (hu : Measurable u) (hv : Measurable v) :
    Measurable fun p : W × Channel => feature l a (u p.1) (v p.1) p.2 := by
  let b := fun p : W × Channel => p.2.1
  let n := fun p : W × Channel => p.2.2
  have hb : Measurable b := measurable_fst.comp measurable_snd
  have hn : Measurable n := measurable_snd.comp measurable_snd
  have hd : Measurable fun p => bohrEmptyScalarPartition (max a (b p)) := (det_meas ha).comp hb
  have he : Measurable fun p => neck (b p) := by unfold neck; fun_prop
  have hf : Measurable fun p => fourier (b p) (n p) (effective l (u p.1)) (effective l (v p.1)) :=
    fourier_meas hb hn (by unfold effective; fun_prop) (by unfold effective; fun_prop)
  have ht := ((he.mul (hd.mul (alpha_meas hb hn)).sqrt).div_const (2*scale l)).mul hf
  let t (p : W × Channel) := (u p.1,v p.1)
  have hp : Measurable t := (hu.comp measurable_fst).prodMk (hv.comp measurable_fst)
  let r := fun q : ℝ × ℝ => reciprocal l (clipAt l q.1) (clipAt l q.2)
  have hr : Measurable r := reciprocal_meas h
  simp only [feature]
  refine Measurable.mul ht ?_
  change Measurable (r ∘ t)
  exact hr.comp hp

theorem feature_nn {l : ℝ} (ha : 0 < a) : 0 ≤ featureCost l a := by
  have := ha.trans_le (cap_ge l a)
  have := partition_nn a
  unfold featureCost alphaCost
  dsimp only
  positivity

theorem feature_sq (h : 0 < l) (ha : 0 < a) {p : Channel}
    (hb : p.1 ∈ Icc a (lengthCap l a)) (x y : ℝ) :
    feature l a x y p ^ 2 ≤ featureCost l a / (p.2+1:ℝ)^4 := by
  let B := lengthCap l a
  let b := p.1
  let n := p.2
  have hp : 0 < b := ha.trans_le hb.1
  have hs : b ≤ B := hb.2
  have hm := (neck_bound hp).trans (exp_le_exp.mpr (div_le_div_of_nonneg_right hs (by norm_num : (0:ℝ) ≤ 2)))
  have hr := fourier_le hp.le n (effective l x) (effective l y)
  have hi := inverse_point h (clip_unit h x) (clip_unit h y)
  have he := alpha_price ha hb.1 hb.2 n
  have hd : 0 ≤ bohrEmptyScalarPartition b :=
    zero_le_one.trans (bohr_empty_scalar_partition_bound ha hb.1).1
  have ht := mul_le_mul (partition_le ha hb.1) he.2 he.1 (partition_nn a)
  have H {u v : ℝ} (hh : |u| ≤ v) : u^2 ≤ v^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hh 2
  have hf := mul_le_mul (H hm) ht (mul_nonneg hd he.1) (sq_nonneg _)
  have hg := div_le_div_of_nonneg_right hf (sq_nonneg (2*scale l))
  have hk := mul_le_mul hg (H (hr.trans hs)) (sq_nonneg _)
    (div_nonneg (mul_nonneg (sq_nonneg _) ((mul_nonneg hd he.1).trans ht)) (sq_nonneg _))
  have hv := mul_le_mul hk (H hi) (sq_nonneg _)
    (mul_nonneg (div_nonneg (mul_nonneg (sq_nonneg _) ((mul_nonneg hd he.1).trans ht))
      (sq_nonneg _)) (sq_nonneg _))
  simp only [feature,max_eq_right hb.1]
  rw [mul_pow,mul_pow,div_pow,mul_pow,sq_sqrt (mul_nonneg hd he.1)]
  refine hv.trans_eq ?_
  unfold featureCost
  dsimp only [n,b,B]
  ring

#print axioms feature_meas
#print axioms feature_nn
#print axioms feature_sq
end SixBirdsBH.Replica.Gravitational.SoftClock
