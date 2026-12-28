import SixBirdsBH.Closure.Smoothness.Geometry

/-! Cancellation in the actual derivative-field two-point kernel.
The scalar data below are endpoint derivatives and their secant mean, not
an assumed detector success probability. A physical characteristic q must
earn the derivative/trapezoidal bounds before this estimate applies.
The physical factor 1/(4*pi), proper-time pullback and source recognition
are retained by their consuming collapse-field construction.
-/
noncomputable section
set_option autoImplicit false

namespace SixBirdsBH.Closure.Smoothness.KernelBounds

def remainderConstant (m c1 c2 c3 : ℝ) : ℝ :=
  (c1*c3/6+c2^2/4)/m^2

def subtractedKernel (a d mean h : ℝ) : ℝ :=
  a*d/(mean*h)^2-1/h^2

/-- The diagonal singularity cancels BEFORE any absolute-value bound.
Here mean=(q(t)-q(s))/(t-s), a=q'(s), d=q'(t), h=t-s. -/
theorem kernel_cancellation {a d mean h : ℝ} (hm : mean ≠ 0) (hh : h ≠ 0) :
    subtractedKernel a d mean h=(a*d-mean^2)/(mean^2*h^2) := by
  unfold subtractedKernel
  field_simp

/-- Exact midpoint identity behind the uniform remainder estimate. -/
theorem numerator_identity (a d mean : ℝ) :
    a*d-mean^2=((a+d)/2-mean)*((a+d)/2+mean)-(a-d)^2/4 := by ring

/-- Algebraic return from independently earned derivative/trapezoidal data.
For q in C3, c1,c2,c3 bound |q'|,|q''|,|q'''|, and m bounds q' below.
The source must prove |mean-(a+d)/2|<=c3*h^2/12 and |a-d|<=c2*|h|.
The returned bound has no inverse separation or regulator-count factor. -/
theorem kernel_remainder_bound {a d mean h m c1 c2 c3 : ℝ}
    (hm : 0 < m) (hmean : m ≤ mean) (hh : h ≠ 0)
    (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) (hc3 : 0 ≤ c3)
    (ha : |a| ≤ c1) (hd : |d| ≤ c1) (hupper : |mean| ≤ c1)
    (htrap : |mean-(a+d)/2| ≤ c3*h^2/12)
    (hdiff : |a-d| ≤ c2*|h|) :
    |subtractedKernel a d mean h| ≤ remainderConstant m c1 c2 c3 := by
  have hpos : 0 < mean := hm.trans_le hmean
  have hh2 : 0 < h^2 := sq_pos_of_ne_zero hh
  have hcent : |(a+d)/2| ≤ c1 := by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
      ((abs_add_le a d).trans (by linarith))
  have hsum : |(a+d)/2+mean| ≤ 2*c1 :=
    (abs_add_le _ _).trans (by linarith)
  have htrap' : |(a+d)/2-mean| ≤ c3*h^2/12 := by
    simpa only [abs_sub_comm] using htrap
  have hp : |((a+d)/2-mean)*((a+d)/2+mean)| ≤ c1*c3/6*h^2 := by
    rw [abs_mul]
    calc
      _ ≤ (c3*h^2/12)*(2*c1) :=
        mul_le_mul htrap' hsum (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have hsq : (a-d)^2 ≤ c2^2*h^2 := by
    have hs := sq_le_sq₀ (abs_nonneg (a-d)) (mul_nonneg hc2 (abs_nonneg h))
    have hh' := hs.mpr hdiff
    simpa only [sq_abs,mul_pow] using hh'
  have hnum : |a*d-mean^2| ≤ (c1*c3/6+c2^2/4)*h^2 := by
    rw [numerator_identity]
    calc
      _ ≤ |((a+d)/2-mean)*((a+d)/2+mean)|+|(a-d)^2/4| := abs_sub _ _
      _ = |((a+d)/2-mean)*((a+d)/2+mean)|+(a-d)^2/4 := by
        rw [abs_of_nonneg (by positivity : (0:ℝ)≤(a-d)^2/4)]
      _ ≤ c1*c3/6*h^2+(c2^2*h^2)/4 := by linarith
      _ = _ := by ring
  have hm2 : m^2 ≤ mean^2 := by nlinarith
  have hC : 0 ≤ c1*c3/6+c2^2/4 := by positivity
  rw [kernel_cancellation (ne_of_gt hpos) hh,abs_div,
    abs_of_pos (mul_pos (sq_pos_of_pos hpos) hh2)]
  calc
    _ ≤ ((c1*c3/6+c2^2/4)*h^2)/(mean^2*h^2) :=
      div_le_div_of_nonneg_right hnum (by positivity)
    _ = (c1*c3/6+c2^2/4)/mean^2 := by
      field_simp
    _ ≤ remainderConstant m c1 c2 c3 :=
      div_le_div_of_nonneg_left hC (sq_pos_of_pos hm) hm2

/-- A true affine characteristic gives the ordinary vacuum kernel exactly.
This checks the subtraction and its zero convention, including its scale. -/
theorem affine_zero {slope h : ℝ} (ha : slope ≠ 0) (hh : h ≠ 0) :
    subtractedKernel slope slope slope h=0 := by
  rw [kernel_cancellation ha hh]
  simp [pow_two]

/-- Independent characteristic derivatives of the actual collapsing source,
written in its shell parameter x. The inverse-coordinate derivative is not
silently assumed: its separate applicability proof uses x*exp(x). -/
def pastJacobian (x : ℝ) : ℝ := Real.exp (-x)/(1+x)

def pastSecond (M x : ℝ) : ℝ :=
  Real.exp (-2*x)*(x+2)/(4*M*(1+x)^3)

def pastThird (M x : ℝ) : ℝ :=
  Real.exp (-3*x)*(2*x^2+8*x+9)/(16*M^2*(1+x)^5)

theorem pastJacobian_pos {x : ℝ} (hx : -1 < x) : 0 < pastJacobian x := by
  unfold pastJacobian
  exact div_pos (Real.exp_pos _) (by linarith)

#print axioms remainderConstant
#print axioms subtractedKernel
#print axioms kernel_cancellation
#print axioms numerator_identity
#print axioms kernel_remainder_bound
#print axioms affine_zero
#print axioms pastJacobian
#print axioms pastSecond
#print axioms pastThird
#print axioms pastJacobian_pos

end SixBirdsBH.Closure.Smoothness.KernelBounds
