import SixBirdsBH.Replica.CanonicalQBankSpectral
import Mathlib.MeasureTheory.Integral.Prod

/-! The Mehler spectral representation of the finite-q bank transfer
with the marked chord at the original separation. -/
noncomputable section
open Finset MeasureTheory AddCircle
open scoped BigOperators

namespace SixBirdsBH.Replica

theorem canonical_q_circle_mehler_symm {T : ℝ} (lam r : ℝ) (x y : AddCircle T) :
    canonicalQCircleMehler lam r x y = canonicalQCircleMehler lam r y x := by
  have hs (i j : ℤ) : (r : ℂ)*fourier i x*fourier j y = (r : ℂ)*fourier j y*fourier i x := by
    ac_rfl
  unfold canonicalQCircleMehler canonicalQCircleGenerator
  rw [hs (-1) (-1),hs (-1) 1,hs 1 (-1),hs 1 1]
  ac_rfl

theorem canonical_q_circle_mehler_continuous {T : ℝ} (lam r : ℝ)
    (hlam : 0 < lam) (hr₀ : 0 ≤ r) (hr₁ : r < 1) :
    Continuous (Function.uncurry (canonicalQCircleMehler (T := T) lam r)) := by
  have h (i j : ℤ) : Continuous (fun p : AddCircle T × AddCircle T =>
      (canonicalComplexQPochhammer (canonicalHeatQ lam) ((r : ℂ)*fourier i p.1*fourier j p.2))⁻¹) := by
    let f (p : AddCircle T × AddCircle T) := (r : ℂ)*fourier i p.1*fourier j p.2
    have hf : Continuous f :=
      (continuous_const.mul ((fourier i).continuous.comp continuous_fst)).mul
        ((fourier j).continuous.comp continuous_snd)
    apply canonical_q_reciprocal_continuous_comp lam hlam f hf r hr₀ hr₁
    intro p
    have hn (k : ℤ) (x : AddCircle T) : ‖fourier k x‖ = 1 := Circle.norm_coe _
    simp only [f,norm_mul,hn,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr₀,mul_one,le_refl]
  exact (continuous_const.mul ((h (-1) (-1)).mul (h (-1) 1))).mul ((h 1 (-1)).mul (h 1 1))

private theorem q_scaled_mehler_eigen {T : ℝ} [Fact (0 < T)] (lam r : ℝ)
    (hlam : 0 < lam) (hr₀ : 0 ≤ r) (hr₁ : r < 1) (x : AddCircle T) (h : ℕ) :
    (∫ y : AddCircle T, canonicalQCircleWeight lam y * canonicalQScaledHermite lam h y *
      canonicalQCircleMehler lam r x y ∂haarAddCircle) =
        (r : ℂ)^h * canonicalQScaledHermite lam h x := by
  let D := (Real.sqrt (1-canonicalHeatQ lam) : ℂ)
  let P := (canonicalQPochhammerPrefix (canonicalHeatQ lam) h : ℂ)
  have hP : P ≠ 0 := by
    change (canonicalQPochhammerPrefix (canonicalHeatQ lam) h : ℂ) ≠ 0
    exact_mod_cast (canonical_q_pochhammer_prefix_pos (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (by linarith : -lam < 0)) h).ne'
  have hscale (y : AddCircle T) : canonicalQScaledHermite lam h y =
      (P/D^h)*canonicalQNormalizedHermite lam (h : ℤ) y := by
    unfold canonicalQScaledHermite canonicalQNormalizedHermite canonicalQInversePrefix
    simp only [Int.natCast_nonneg,if_true,Int.toNat_natCast]
    change canonicalCircleQHermite lam h y/D^h = (P/D^h)*(P⁻¹*canonicalCircleQHermite lam h y)
    field_simp [hP]
  simp_rw [hscale,mul_left_comm (canonicalQCircleWeight lam _), mul_assoc (P/D^h)]
  rw [integral_const_mul,canonical_q_circle_mehler_eigen lam r hlam hr₀ hr₁ x h]
  ring

private def qBankMehlerMoment {T : ℝ} [Fact (0 < T)] (lam r : ℝ) (left right h : ℕ) : ℂ :=
  ∫ p : AddCircle T × AddCircle T,
    canonicalQCircleWeight lam p.1 * canonicalQCircleWeight lam p.2 *
      canonicalQScaledHermite lam h p.1 * (canonicalQBankCoordinate lam p.1)^left *
      (canonicalQBankCoordinate lam p.2)^right * canonicalQCircleMehler lam r p.1 p.2
      ∂((haarAddCircle : Measure (AddCircle T)).prod haarAddCircle)

private theorem qBankMehler_integrable {T : ℝ} [Fact (0 < T)] (lam r : ℝ)
    (hlam : 0 < lam) (hr₀ : 0 ≤ r) (hr₁ : r < 1) (left right h : ℕ) :
    Integrable (fun p : AddCircle T × AddCircle T =>
      canonicalQCircleWeight lam p.1 * canonicalQCircleWeight lam p.2 *
        canonicalQScaledHermite lam h p.1 * (canonicalQBankCoordinate lam p.1)^left *
        (canonicalQBankCoordinate lam p.2)^right * canonicalQCircleMehler lam r p.1 p.2)
      ((haarAddCircle : Measure (AddCircle T)).prod haarAddCircle) := by
  have hW := canonical_q_circle_weight_continuous (T := T) lam hlam
  have hK := canonical_q_circle_mehler_continuous (T := T) lam r hlam hr₀ hr₁
  have hA := canonical_q_bank_coordinate_continuous (T := T) lam
  have hH := canonical_q_scaled_hermite_continuous (T := T) lam h
  have hc := (((((hW.comp continuous_fst).mul (hW.comp continuous_snd)).mul
    (hH.comp continuous_fst)).mul ((hA.comp continuous_fst).pow left)).mul
      ((hA.comp continuous_snd).pow right)).mul hK
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem qBankMehler_left_zero {T : ℝ} [Fact (0 < T)] (lam r : ℝ)
    (hlam : 0 < lam) (hr₀ : 0 ≤ r) (hr₁ : r < 1) (right h : ℕ) :
    qBankMehlerMoment (T := T) lam r 0 right h =
      (r : ℂ)^h*canonicalQBankTail (canonicalHeatQ lam : ℂ) right h := by
  unfold qBankMehlerMoment
  rw [integral_prod_symm _ (qBankMehler_integrable lam r hlam hr₀ hr₁ 0 right h)]
  simp only [pow_zero,mul_one]
  let W := canonicalQCircleWeight (T := T) lam
  let A := canonicalQBankCoordinate (T := T) lam
  let H := canonicalQScaledHermite (T := T) lam h
  let K := canonicalQCircleMehler (T := T) lam r
  have hperm (x y : AddCircle T) : W x*W y*H x*A y^right*K x y = W y*A y^right*(W x*H x*K y x) := by
    rw [show K x y = K y x from canonical_q_circle_mehler_symm lam r x y]
    ring
  change (∫ y : AddCircle T, ∫ x : AddCircle T, W x*W y*H x*A y^right*K x y ∂haarAddCircle ∂haarAddCircle) = _
  simp_rw [hperm,integral_const_mul]
  have hE (y : AddCircle T) : (∫ x, W x*H x*K y x ∂haarAddCircle) = (r : ℂ)^h*H y :=
    q_scaled_mehler_eigen lam r hlam hr₀ hr₁ y h
  simp_rw [hE]
  have he (y : AddCircle T) : W y*A y^right*((r : ℂ)^h*H y) = (r : ℂ)^h*(W y*H y*A y^right) := by ring
  simp_rw [he]
  rw [integral_const_mul]
  exact congrArg ((r : ℂ)^h*·) (canonical_q_bank_tail_spectral lam hlam right h)

private theorem qBankMehler_step {T : ℝ} [Fact (0 < T)] (lam r : ℝ)
    (hlam : 0 < lam) (hr₀ : 0 ≤ r) (hr₁ : r < 1) (left right h : ℕ) :
    qBankMehlerMoment (T := T) lam r (left+1) right h =
      canonicalQBankStep (canonicalHeatQ lam : ℂ) (qBankMehlerMoment (T := T) lam r left right) h := by
  unfold canonicalQBankStep qBankMehlerMoment
  rw [← integral_const_mul,← integral_add (qBankMehler_integrable lam r hlam hr₀ hr₁ left right (h+1))
    ((qBankMehler_integrable lam r hlam hr₀ hr₁ left right (h-1)).const_mul _)]
  apply integral_congr_ae
  filter_upwards [] with p
  let W := canonicalQCircleWeight lam p.1*canonicalQCircleWeight lam p.2
  let H (h : ℕ) := canonicalQScaledHermite lam h p.1
  let A := canonicalQBankCoordinate lam p.1
  let B := (canonicalQBankCoordinate lam p.2)^right*canonicalQCircleMehler lam r p.1 p.2
  let C := ∑ j ∈ range h, (canonicalHeatQ lam : ℂ)^j
  have he : A*H h = H (h+1)+C*H (h-1) := canonical_q_scaled_hermite_recurrence lam hlam p.1 h
  simp only [pow_succ']
  have he' : W*H h*(A*A^left)*B = W*(A*H h)*A^left*B := by ring
  calc
    _ = W*H h*(A*A^left)*B := by unfold W H A B; ring
    _ = W*(A*H h)*A^left*B := he'
    _ = _ := by rw [he]; unfold W H A B C; ring

/-- The Mehler moments are exactly the two-insertion finite-q transfer
moments, with every power on the stated coordinate and the original
one chord multiplier. -/
theorem canonical_q_bank_two_point_spectral {T : ℝ} [Fact (0 < T)] (lam r : ℝ)
    (hlam : 0 < lam) (hr₀ : 0 ≤ r) (hr₁ : r < 1) (left right : ℕ) :
    canonicalQBankTwoPoint (canonicalHeatQ lam : ℂ) (r : ℂ) left right =
      ∫ p : AddCircle T × AddCircle T, canonicalQCircleWeight lam p.1*canonicalQCircleWeight lam p.2 *
        (canonicalQBankCoordinate lam p.1)^left * (canonicalQBankCoordinate lam p.2)^right *
          canonicalQCircleMehler lam r p.1 p.2 ∂((haarAddCircle : Measure (AddCircle T)).prod haarAddCircle) := by
  have h (left h : ℕ) : qBankMehlerMoment (T := T) lam r left right h =
      ((canonicalQBankStep (canonicalHeatQ lam : ℂ))^[left]
        (fun j => (r : ℂ)^j * canonicalQBankTail (canonicalHeatQ lam : ℂ) right j)) h := by
    induction left generalizing h with
    | zero => exact qBankMehler_left_zero lam r hlam hr₀ hr₁ right h
    | succ left ih =>
      rw [qBankMehler_step lam r hlam hr₀ hr₁,Function.iterate_succ_apply',funext ih]
  have hzero := (h left 0).symm
  unfold qBankMehlerMoment at hzero
  simpa only [canonicalQBankTwoPoint,canonical_q_scaled_hermite_zero,mul_one] using hzero

#print axioms canonical_q_bank_two_point_spectral

end SixBirdsBH.Replica
