import SixBirdsBH.Decoding.Noisy.NoisySource

/-! Exact trigonometric operator return for the actual noisy gate word, with norm-one global phase and its cancellation on arbitrary finite reference-bearing matrices. Authored by Tightness; independently reviewed as part of the noisy original-source packet. No matrix-exponential formalization is claimed.
Working source SHA256 b5965670f38645a59e5a0bd0351d20f7ef929a95564ddb913b04db86fdb61af9. -/
noncomputable section
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Research.WeakNoisyOriginal.NoisyRotation
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Decoding

/-- The one global scalar phase of the literal chronological gate word. -/
def noisyPhase : ℂ :=
  (Real.cos (Real.pi/8) : ℂ)+Complex.I*(Real.sin (Real.pi/8) : ℂ)

/-- Explicit spectral/trigonometric ZX operator. No exponential claim. -/
def noisyThetaOperator : CMatrix (Qubit × Qubit) (Qubit × Qubit) :=
  (Real.cos (Real.pi/8) : ℂ) • (1 : CMatrix (Qubit × Qubit) (Qubit × Qubit)) +
    (-Complex.I*(Real.sin (Real.pi/8) : ℂ)) • (zMatrix ⊗ₖ xMatrix)

private theorem rotation_hadamard : hadamardCoefficient=(Real.sqrt 2 : ℂ)/2 := by
  have hs : (Real.sqrt 2 : ℂ)^2=2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ)≤2)
  have hn : (Real.sqrt 2 : ℂ)≠0 := by
    exact_mod_cast (ne_of_gt (Real.sqrt_pos.2 (by norm_num : (0 : ℝ)<2)))
  unfold hadamardCoefficient
  field_simp [hn]
  linear_combination -hs

private theorem rotation_coefficients :
    noisyAlpha=(1/2+(Real.sqrt 2 : ℂ)/4)+Complex.I*(Real.sqrt 2 : ℂ)/4 ∧
    noisyBeta=(1/2-(Real.sqrt 2 : ℂ)/4)-Complex.I*(Real.sqrt 2 : ℂ)/4 := by
  constructor <;>
    simp only [noisyAlpha,noisyBeta,noisyZeta,rotation_hadamard] <;> ring

private theorem rotation_cos_square :
    Real.cos (Real.pi/8)^2=(2+Real.sqrt 2)/4 := by
  simpa only [noisyQ] using noisy_weight_cos_square.symm

private theorem rotation_cos_sin :
    Real.cos (Real.pi/8)*Real.sin (Real.pi/8)=Real.sqrt 2/4 := by
  have h := Real.sin_two_mul (Real.pi/8)
  have he : 2*(Real.pi/8)=Real.pi/4 := by ring
  rw [he,Real.sin_pi_div_four] at h
  nlinarith

/-- Alpha is derived from the actual T amplitude, not supplied as a phase. -/
theorem noisy_alpha_phased_cos :
    noisyAlpha=noisyPhase*(Real.cos (Real.pi/8) : ℂ) := by
  rw [rotation_coefficients.1]
  apply Complex.ext <;> simp only [noisyPhase,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,
    Complex.mul_re,Complex.mul_im,Complex.neg_re,Complex.neg_im,
    Complex.div_ofNat_re,Complex.div_ofNat_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.re_ofNat,Complex.im_ofNat,Complex.one_re,Complex.one_im,
    Complex.I_re,Complex.I_im,zero_mul,mul_zero,one_mul,mul_one,
    add_zero,zero_add,sub_zero,zero_sub,neg_zero,zero_div]
  · nlinarith [rotation_cos_square]
  · nlinarith [rotation_cos_sin]

/-- The chronological sign is minus i times sin(theta), for theta=pi/8. -/
theorem noisy_beta_phased_minus_i_sin :
    noisyBeta=noisyPhase*(-Complex.I*(Real.sin (Real.pi/8) : ℂ)) := by
  rw [rotation_coefficients.2]
  have h := Real.sin_sq_add_cos_sq (Real.pi/8)
  apply Complex.ext <;> simp only [noisyPhase,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,
    Complex.mul_re,Complex.mul_im,Complex.neg_re,Complex.neg_im,
    Complex.div_ofNat_re,Complex.div_ofNat_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.re_ofNat,Complex.im_ofNat,Complex.one_re,Complex.one_im,
    Complex.I_re,Complex.I_im,zero_mul,mul_zero,one_mul,mul_one,
    add_zero,zero_add,sub_zero,zero_sub,neg_zero,zero_div]
  · nlinarith [rotation_cos_square]
  · nlinarith [rotation_cos_sin]

/-- The phase can be discarded by conjugation on EVERY input matrix. -/
theorem noisy_phase_norm : noisyPhase*star noisyPhase=1 := by
  have h := Real.sin_sq_add_cos_sq (Real.pi/8)
  apply Complex.ext <;>
    simp only [noisyPhase,Complex.star_def,Complex.conj_re,Complex.conj_im,
      Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
      Complex.ofReal_re,Complex.ofReal_im,Complex.one_re,Complex.one_im,
      Complex.I_re,Complex.I_im,zero_mul,mul_zero,one_mul,mul_one,
      add_zero,zero_add,sub_zero,zero_sub,neg_zero] <;> nlinarith

/-- Full operator return from the actual five gates, through the explicit
physical two-wire chart; this is not just a reached-state identity. -/
theorem noisy_rotation_operator_return :
    relocate noisyPhysicalChart (placedWordMatrix noisyWord) =
      noisyPhase • noisyThetaOperator := by
  rw [noisy_word_rotation,noisy_alpha_phased_cos,noisy_beta_phased_minus_i_sin]
  simp only [noisyThetaOperator,smul_add,smul_smul]

private theorem rotation_phase_cancel {T : Type*} [Fintype T]
    (U P : CMatrix T T) :
    (noisyPhase • U)*P*(noisyPhase • U)ᴴ=U*P*Uᴴ := by
  have hrev : star noisyPhase*noisyPhase=1 := by
    rw [mul_comm,noisy_phase_norm]
  simp only [Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    noisy_phase_norm,hrev,one_smul]

/-- Exact phase cancellation for arbitrary complex matrices, hence for every
physical density on D and Z, without a special source or positivity premise. -/
theorem noisy_rotation_conjugation (P : CMatrix (Qubit × Qubit) (Qubit × Qubit)) :
    (relocate noisyPhysicalChart (placedWordMatrix noisyWord))*P*
      (relocate noisyPhysicalChart (placedWordMatrix noisyWord))ᴴ =
        noisyThetaOperator*P*noisyThetaOperatorᴴ := by
  simp only [noisy_rotation_operator_return]
  exact rotation_phase_cancel _ _

/-- The same actual conjugation return retains ANY finite external reference,
including arbitrary correlations and off-diagonal reference entries. -/
theorem noisy_rotation_reference_conjugation {R : Type*} [Fintype R] [DecidableEq R]
    (P : CMatrix (R × (Qubit × Qubit)) (R × (Qubit × Qubit))) :
    ((1 : CMatrix R R) ⊗ₖ (relocate noisyPhysicalChart (placedWordMatrix noisyWord)))*P*
      ((1 : CMatrix R R) ⊗ₖ (relocate noisyPhysicalChart (placedWordMatrix noisyWord)))ᴴ =
        ((1 : CMatrix R R) ⊗ₖ noisyThetaOperator)*P*
          ((1 : CMatrix R R) ⊗ₖ noisyThetaOperator)ᴴ := by
  simp only [noisy_rotation_operator_return,Matrix.kronecker_smul]
  exact rotation_phase_cancel _ _

end SixBirdsBH.Research.WeakNoisyOriginal.NoisyRotation
