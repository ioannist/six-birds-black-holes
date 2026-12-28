import SixBirdsBH.Closure.Smoothness.RetimedRotating

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.NarrowStation
set_option maxHeartbeats 1050000
open scoped Matrix Kronecker Topology
open Filter
namespace Source
variable {A : Type*} [Ring A] [Algebra ℂ A]
variable {P F G Z : A}

open SixBirdsQGGR SixBirdsBH.Evaporation WholeRadiationChart
open TaggedRadiationContact OccupiedContact
open scoped Matrix.Norms.Operator
set_option synthInstance.maxSize 1500
variable {R I J : Type} [Fintype R] [DecidableEq R] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J]

variable (L B : Frame I J)

theorem rotated_block (h : L.Vᴴ * B.V = 0) (θ : ℝ) (O : Square J)
    (h₁ : L.Vᴴ * O * B.V = 0) (h₂ : B.Vᴴ * O * L.V = 0) :
    (moving L B θ).Vᴴ * O * (moving L B θ).V =
      ((Real.cos θ : ℂ)^2) • (L.Vᴴ * O * L.V) +
      ((Real.sin θ : ℂ)^2) • (B.Vᴴ * O * B.V) := by
  rw [rotate _ _ h,Matrix.conjTranspose_add]
  simp only [Matrix.conjTranspose_smul,Matrix.add_mul,Matrix.mul_add,
    Matrix.smul_mul,Matrix.mul_smul,smul_smul,h₁,h₂,smul_zero,zero_add,add_zero]
  have hw (s : ℝ) : star (-(s:ℂ)*Complex.I)* (-(s:ℂ)*Complex.I) = (s:ℂ)^2 := by
    simp only [star_mul,star_neg,Complex.star_def,Complex.conj_ofReal,Complex.conj_I]
    ring_nf
    simp [Complex.I_sq]
  have hw' (s : ℝ) : (-(s:ℂ)*Complex.I)*star (-(s:ℂ)*Complex.I) = (s:ℂ)^2 :=
    (mul_comm _ _).trans (hw s)
  rw [hw']
  simp only [Complex.star_def,Complex.conj_ofReal,pow_two]

theorem rotated_equal (h : L.Vᴴ * B.V = 0) (θ : ℝ) (O : Square J)
    (h₁ : L.Vᴴ * O * B.V = 0) (h₂ : B.Vᴴ * O * L.V = 0)
    (k : ℂ) (hl : L.Vᴴ * O * L.V = k • (1 : Square I))
    (hb : B.Vᴴ * O * B.V = k • (1 : Square I)) :
    (moving L B θ).Vᴴ * O * (moving L B θ).V = k • (1 : Square I) := by
  have ha : (Real.cos θ : ℂ)^2+(Real.sin θ : ℂ)^2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq θ
  rw [rotated_block _ _ h _ _ h₁ h₂,hl,hb,← add_smul,ha,one_smul]

theorem tag_test (h : L.Vᴴ * B.V = 0) (θ : ℝ) :
    (moving L B θ).Vᴴ * (B.V * B.Vᴴ) * (moving L B θ).V =
      ((Real.sin θ : ℂ)^2) • (1 : Square I) := by
  have he : B.Vᴴ * B.V = 1 := B.iso
  have h₁ : L.Vᴴ * (B.V * B.Vᴴ) = 0 := by
    rw [← Matrix.mul_assoc,h,Matrix.zero_mul]
  have h₂ : B.Vᴴ * (B.V * B.Vᴴ) = B.Vᴴ := by
    rw [← Matrix.mul_assoc,he,Matrix.one_mul]
  rw [rotated_block _ _ h θ _ (by rw [h₁,Matrix.zero_mul])
    (by rw [h₂,backwards L B h]),h₁,Matrix.zero_mul,smul_zero,zero_add,h₂,he]

theorem half_pulse (h : L.Vᴴ * B.V = 0) :
    (moving L B (Real.pi/4)).Vᴴ * (B.V * B.Vᴴ) * (moving L B (Real.pi/4)).V =
      ((1:ℂ)/2) • (1 : Square I) := by
  have hs : (Real.sin (Real.pi/4):ℂ)^2 = 1/2 := by
    rw [Real.sin_pi_div_four]
    have hq : (Real.sqrt 2 : ℂ)^2 = 2 := by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) < 2).le
    push_cast
    rw [div_pow,hq]
    norm_num
  rw [tag_test _ _ h,hs]
end Source

#print axioms Source.rotated_block
#print axioms Source.rotated_equal
#print axioms Source.tag_test
#print axioms Source.half_pulse
end SixBirdsBH.Closure.Smoothness.NarrowStation
