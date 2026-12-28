import SixBirdsBH.Closure.Smoothness.Geometry

/-! Actual collapsing-null-shell characteristic data for the source route.
The shell lies at advanced time vS: flat before the shell, Schwarzschild mass
M afterward. The areal radius is continuous across it. Past affine outgoing
coordinate vS-2r and future retarded coordinate are evaluated at the SAME
shell intersection. Their exponential relation and error are derived here.

This is characteristic geometry, not a supplied horizon-vacuum condition or
a field/detector theorem. The past coordinate and future retarded time are
not an infalling person's proper time. Field propagation, localized packet
readout and physical evaporation/pre-Page matching remain separate inputs.
-/
noncomputable section
set_option autoImplicit false

namespace SixBirdsBH.Closure.Smoothness.CollapseRays

open Geometry

def shellRadius (M x : ℝ) : ℝ := 2*M*(1+x)
def pastNull (M vS x : ℝ) : ℝ := vS-2*shellRadius M x
def horizonPast (M vS : ℝ) : ℝ := vS-4*M

/-- Static outgoing null coordinate at an actual shell intersection. -/
def retarded (M v r : ℝ) : ℝ :=
  v-2*r-4*M*Real.log ((r-2*M)/(2*M))

theorem shell_exterior {M x : ℝ} (hM : 0 < M) (hx : 0 < x) :
    2*M < shellRadius M x := by
  unfold shellRadius
  nlinarith

theorem past_gap (M vS x : ℝ) :
    horizonPast M vS-pastNull M vS x=4*M*x := by
  unfold horizonPast pastNull shellRadius
  ring

/-- The retarded formula is identified with the earned horizon-regular
outgoing coordinate. No desired exponential ray law is assumed. -/
theorem retarded_coordinate_return {M r : ℝ} (hM : 0 < M) (hr : 2*M < r) (v : ℝ) :
    outgoingCoordinate M v r= -2*M*Real.exp (-surfaceGravity M*retarded M v r) := by
  have hd : 0 < (r-2*M)/(2*M) := div_pos (sub_pos.mpr hr) (by positivity)
  have he : -surfaceGravity M*retarded M v r=
      Real.log ((r-2*M)/(2*M))+(2*r-v)/(4*M) := by
    unfold surfaceGravity retarded
    field_simp [ne_of_gt hM]
    <;> ring
  rw [he,Real.exp_add,Real.exp_log hd]
  unfold outgoingCoordinate
  field_simp [ne_of_gt hM]
  <;> ring

/-- Actual flat-to-Schwarzschild matching at the SAME shell radius. -/
theorem retarded_shell {M : ℝ} (hM : 0 < M) (vS x : ℝ) :
    retarded M vS (shellRadius M x)=horizonPast M vS-4*M*(x+Real.log x) := by
  have hratio : (shellRadius M x-2*M)/(2*M)=x := by
    unfold shellRadius
    field_simp [ne_of_gt hM]
    <;> ring
  rw [retarded,hratio]
  unfold shellRadius horizonPast
  ring

/-- The usual exponential comparison evaluated at the actual future time. -/
def exponentialRay (M vS u : ℝ) : ℝ := Real.exp ((horizonPast M vS-u)/(4*M))

/-- The exact shell law is z=x exp x. An exponential approximation x=z
would omit a definite source-dependent correction. -/
theorem exponential_shell_return {M x : ℝ} (hM : 0 < M) (hx : 0 < x) (vS : ℝ) :
    exponentialRay M vS (retarded M vS (shellRadius M x))=x*Real.exp x := by
  rw [exponentialRay,retarded_shell hM]
  have he : (horizonPast M vS-(horizonPast M vS-4*M*(x+Real.log x)))/(4*M)=
      Real.log x+x := by
    field_simp [ne_of_gt hM]
    <;> ring
  rw [he,Real.exp_add,Real.exp_log hx]

/-- A quantitative bound, not merely a late-time asymptotic symbol. -/
theorem exponential_error {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ x*Real.exp x-x ∧ x*Real.exp x-x ≤ (x*Real.exp x)^2 := by
  have he1 : 1 ≤ Real.exp x := Real.one_le_exp_iff.mpr hx
  have hz : 0 ≤ x*Real.exp x := mul_nonneg hx (Real.exp_pos x).le
  have hxz : x ≤ x*Real.exp x := by nlinarith
  have hsmall : 1-Real.exp (-x) ≤ x := by
    have h := Real.add_one_le_exp (-x)
    linarith
  have hinv : Real.exp x*Real.exp (-x)=1 := by
    rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]
  have hrewrite : x*Real.exp x-x=(x*Real.exp x)*(1-Real.exp (-x)) := by
    calc
      _ = x*Real.exp x-x*(Real.exp x*Real.exp (-x)) := by rw [hinv,mul_one]
      _ = _ := by ring
  refine ⟨sub_nonneg.mpr hxz,?_⟩
  calc
    _ = (x*Real.exp x)*(1-Real.exp (-x)) := hrewrite
    _ ≤ (x*Real.exp x)*x := mul_le_mul_of_nonneg_left hsmall hz
    _ ≤ (x*Real.exp x)*(x*Real.exp x) := mul_le_mul_of_nonneg_left hxz hz
    _ = _ := (pow_two _).symm

/-- Error in the physical PAST affine coordinate, at the actual retarded
time of that ray. Its normalization and sign are retained. -/
theorem actual_past_ray_error {M x : ℝ} (hM : 0 < M) (hx : 0 < x) (vS : ℝ) :
    let u := retarded M vS (shellRadius M x)
    0 ≤ pastNull M vS x-(horizonPast M vS-4*M*exponentialRay M vS u) ∧
      pastNull M vS x-(horizonPast M vS-4*M*exponentialRay M vS u) ≤
        4*M*(exponentialRay M vS u)^2 := by
  dsimp only
  rw [exponential_shell_return hM hx]
  have hgap := past_gap M vS x
  have herr := exponential_error hx.le
  constructor <;> nlinarith

#print axioms shellRadius
#print axioms pastNull
#print axioms horizonPast
#print axioms retarded
#print axioms shell_exterior
#print axioms past_gap
#print axioms retarded_coordinate_return
#print axioms retarded_shell
#print axioms exponentialRay
#print axioms exponential_shell_return
#print axioms exponential_error
#print axioms actual_past_ray_error

end SixBirdsBH.Closure.Smoothness.CollapseRays
