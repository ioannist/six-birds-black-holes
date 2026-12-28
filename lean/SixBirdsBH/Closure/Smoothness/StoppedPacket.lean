import SixBirdsBH.Closure.Smoothness.StoppedSpectrum
import SixBirdsBH.Closure.Smoothness.FieldPortCalibration

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.StoppedSource
open Real MeasureTheory FieldPortCalibration
set_option maxHeartbeats 920000
abbrev Form := Matrix (Fin 4) (Fin 4) ℝ

/-- The probability law here is the pushforward by ν ↦ πν
of the squared packet transform, with its Parseval normalization.
Only the field identity, mean and variance enter. -/
theorem flat (μ : Measure ℝ) (W : Form)
    (x : Integrable (fun t : ℝ => t) μ)
    (y : Integrable (fun t => (t-log 3)^2) μ)
    (z : Integrable occupation μ)
    (hx : ∫ t : ℝ, t ∂μ = log 3)
    (hy : ∫ t, (t-log 3)^2 ∂μ = π^2 * (840/151) / 128^2)
    (hz : energy W = (∫ t, occupation t ∂μ) / log 3 - 1) :
    energy W < 5/2048 := by
  have he := integral_mono z (x.add (y.const_mul (5/8))) every_frequency
  simp only [Pi.add_apply] at he
  rw [integral_add x (y.const_mul _),integral_const_mul,hx,hy] at he
  have hp : π^2 < 10 := by nlinarith [pi_lt_d4,pi_pos]
  have hc := centre.1
  rw [hz,sub_lt_iff_lt_add, div_lt_iff₀ (by linarith : 0 < log 3)]
  linarith

/-- The actual field covariance includes both the collapse
kernel correction and the signed, CCR-corrected grid. -/
theorem grid (W B V : Form) (hw : energy W < 5/2048)
    (hb : ∀ i j, |B i j - W i j| ≤ 1/500000)
    (hv : ∀ i j, |V i j - B i j| ≤ 72/10^8+324/(10^8)^2) :
    energy V < 1961861/800000000 ∧
      ∀ i j, |V i j - W i j| < (1/400-energy W)/4 := by
  have e (i j : Fin 4) : |V i j - W i j| < 1/500000 + 73/10^8 := by
    exact (abs_sub_le _ (B i j) _).trans_lt (by linarith only [hv i j,hb i j])
  refine ⟨?_,fun i j => by linarith [e i j]⟩
  simp only [abs_lt] at e
  unfold energy at *
  linarith [(e 0 0).2,(e 1 1).2,(e 2 2).2,(e 3 3).2,(e 0 2).2,(e 1 3).1]

theorem local_scale (μ : Measure ℝ) (W B V : Form)
    (x : Integrable (fun t : ℝ => t) μ)
    (y : Integrable (fun t => (t-log 3)^2) μ)
    (z : Integrable occupation μ)
    (hx : ∫ t : ℝ, t ∂μ = log 3)
    (hy : ∫ t, (t-log 3)^2 ∂μ = π^2 * (840/151) / 128^2)
    (hz : energy W = (∫ t, occupation t ∂μ) / log 3 - 1)
    (hb : ∀ i j, |B i j - W i j| ≤ 1/500000)
    (hv : ∀ i j, |V i j - B i j| ≤ 72/10^8+324/(10^8)^2) :
    ∀ i j, |V i j - W i j| < (1/400-energy W)/4 :=
  (grid W B V (flat μ W x y z hx hy hz) hb hv).2

#print axioms flat
#print axioms grid
#print axioms local_scale
end SixBirdsBH.Closure.Smoothness.StoppedSource
