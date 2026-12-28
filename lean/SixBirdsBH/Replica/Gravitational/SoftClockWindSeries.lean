import SixBirdsBH.Replica.Gravitational.SoftClockWindingBound
import SixBirdsBH.Replica.Gravitational.BohrNativeCouplingMoment
import SixBirdsBH.Replica.Gravitational.SoftClockJoint

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.SoftClock
open Matrix Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix BigOperators Matrix.Norms.L2Operator
set_option maxHeartbeats 1500000

variable {l b₀ : ℝ} {D : ℕ}

def weight (l b₀ : ℝ) (n : ℕ) :=
  (n+1 : ℝ)^2*bohrWardModeClipPrice l n*rate l b₀ n

def windSum (l b₀ : ℝ) := ∑' n, weight l b₀ n

theorem clip_price (h : 0 < l) (n : ℕ) : 0 ≤ bohrWardModeClipPrice l n := by
  obtain ⟨_,_,_,_,_,_,_,_,hL,_⟩ := bohr_ward_native_envelopes h
  exact (hL n).1

theorem weight_nn (h : 0 < l) (hb : 0 < b₀) (n : ℕ) : 0 ≤ weight l b₀ n :=
  mul_nonneg (mul_nonneg (sq_nonneg _) (clip_price h n)) (prices h hb n).1

theorem weight_sum (h : 0 < l) (hb : 0 < b₀) : Summable (weight l b₀) := by
  obtain ⟨_,_,_,CL,_,_,_,hCL,hL,_⟩ := bohr_ward_native_envelopes h
  exact bohr_winding_mode_price_summable (bohrWardModeClipPrice l) (rate l b₀)
    (clip_price h) (fun n => (prices h hb n).1) (envelope l b₀) CL (l/2) l hCL h
    (by linarith) (fun n => (hL n).2.trans (by linarith)) (fun n => (prices h hb n).2)

def windTerm (l b₀ : ℝ) (X : ℕ → ℝ) (z : ListOf D) (A : Coupling D) (n : ℕ) :=
  Complex.ofReal (bohrScalarModeClip ((D : ℝ)^(1/8 : ℝ)*(n+1 : ℝ)^2*
    bohrWardModeClipPrice l n) (X n)/D) • bohrWindingSchur (winding l b₀ n z) A

theorem absolute (h : 0 < l) (hb : 0 < b₀) (hD : 0 < D)
    (X : ℕ → ℝ) (z : ListOf D) (hz : ∀ i, |z i / bohrRawRadius l| ≤ 1) (A : Coupling D) :
    Summable fun n => ‖windTerm l b₀ X z A n‖ := by
  refine ((weight_sum h hb).mul_left (bohrLatentScale D * ‖A‖)).of_nonneg_of_le
    (fun n => norm_nonneg _) (fun n => ?_)
  let c := (D : ℝ)^(1/8 : ℝ)*(n+1 : ℝ)^2*bohrWardModeClipPrice l n
  have hc : 0 ≤ c := mul_nonneg (by positivity) (clip_price h n)
  have he : |bohrScalarModeClip c (X n)| ≤ c :=
    abs_le.mpr ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩
  have hd : (0 : ℝ) < D := by exact_mod_cast hD
  rw [windTerm,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_div,abs_of_pos hd]
  exact (mul_le_mul (div_le_div_of_nonneg_right he hd.le) (winding_price h hb n z hz A)
    (norm_nonneg _) (div_nonneg hc hd.le)).trans_eq (by
      unfold weight bohrLatentScale c
      ring)

theorem uniform (h : 0 < l) (hb : 0 < b₀) (hD : 0 < D)
    (X : ℕ → ℝ) (z : ListOf D) (hz : ∀ i, |z i / bohrRawRadius l| ≤ 1) (A : Coupling D) :
    ‖bohrWindingIncrement X (bohrWardModeClipPrice l) (fun n => winding l b₀ n z) A‖ ≤
      ‖A‖ * windSum l b₀ := by
  have hu := bohr_winding_matrix_norm hD X (bohrWardModeClipPrice l) (rate l b₀)
    (fun n => winding l b₀ n z) A (clip_price h)
    (fun n => winding_price h hb n z hz A) (weight_sum h hb)
  have hd : (1:ℝ) ≤ D := by exact_mod_cast hD
  have hh : bohrLatentScale D ≤ 1 := by
    rw [bohr_latent_scale_exact hD]
    exact Real.rpow_le_one_of_one_le_of_nonpos hd (by norm_num)
  exact hu.trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg _) hh)
    (tsum_nonneg (weight_nn h hb)))

#print axioms clip_price
#print axioms weight_nn
#print axioms weight_sum
#print axioms absolute
#print axioms uniform
end SixBirdsBH.Replica.Gravitational.SoftClock
