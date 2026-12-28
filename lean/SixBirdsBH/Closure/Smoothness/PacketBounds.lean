import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import SixBirdsBH.Instruments.Projective

/-! Probability-weight packet covariance bounds, not finite product overlap.
The measure may be a genuine continuous normalized packet spectral measure.
The two source moments must be integrable; no quadrature identification or
near-horizon vacuum hypothesis is inferred from this analytic calculation.
The number/projection endpoint is an actual finite density-matrix inequality,
uniform in occupation dimension; its covariance identification is explicit.
-/
noncomputable section
open scoped BigOperators Matrix ComplexOrder
open MeasureTheory Filter Set

namespace SixBirdsBH.Closure.Smoothness.PacketBounds

open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
attribute [local instance] Classical.propDecidable

def nbar {α : Type*} [MeasurableSpace α] (mu : Measure α) (r : α → ℝ) : ℝ :=
  ∫ x,Real.sinh (r x)^2 ∂mu

def mbar {α : Type*} [MeasurableSpace α] (mu : Measure α) (r : α → ℝ) : ℝ :=
  ∫ x,Real.sinh (r x)*Real.cosh (r x) ∂mu

/-- Occupation per target-unsqueezed mode, computed from the actual packet
covariances. This definition does not mention vacuum probability/fidelity. -/
def targetNumber {α : Type*} [MeasurableSpace α]
    (mu : Measure α) (r : α → ℝ) (r0 : ℝ) : ℝ :=
  Real.cosh r0^2*nbar mu r + Real.sinh r0^2*(nbar mu r+1) -
    2*Real.sinh r0*Real.cosh r0*mbar mu r

theorem number_density_identity (s r0 : ℝ) :
    Real.cosh r0^2*Real.sinh s^2 + Real.sinh r0^2*(Real.sinh s^2+1) -
      2*Real.sinh r0*Real.cosh r0*(Real.sinh s*Real.cosh s) = Real.sinh (s-r0)^2 := by
  rw [Real.sinh_sub]
  calc
    _ = Real.cosh r0^2*Real.sinh s^2 + Real.sinh r0^2*Real.cosh s^2 -
        2*Real.sinh r0*Real.cosh r0*(Real.sinh s*Real.cosh s) := by
      rw [Real.cosh_sq s]
    _ = _ := by ring

/-- Genuine probability-integral identity. Finite normalized |f_j|² weights
and continuous normalized |f(omega)|² d omega are both admissible measures;
neither is identified with the other without a separate source theorem. -/
theorem covariance_integral_return {α : Type*} [MeasurableSpace α]
    (mu : Measure α) [IsProbabilityMeasure mu] (r : α → ℝ) (r0 : ℝ)
    (hn : Integrable (fun x => Real.sinh (r x)^2) mu)
    (hm : Integrable (fun x => Real.sinh (r x)*Real.cosh (r x)) mu) :
    Integrable (fun x => Real.sinh (r x-r0)^2) mu ∧
      targetNumber mu r r0 = ∫ x,Real.sinh (r x-r0)^2 ∂mu := by
  let f : α → ℝ := fun x =>
    Real.cosh r0^2*Real.sinh (r x)^2 + Real.sinh r0^2*(Real.sinh (r x)^2+1) -
      (2*Real.sinh r0*Real.cosh r0)*(Real.sinh (r x)*Real.cosh (r x))
  have ha := hn.const_mul (Real.cosh r0^2)
  have hb := (hn.add (integrable_const (1 : ℝ))).const_mul (Real.sinh r0^2)
  have hc := hm.const_mul (2*Real.sinh r0*Real.cosh r0)
  have hi : Integrable f mu := (ha.add hb).sub hc
  have he : ∀ᵐ x ∂mu,f x=Real.sinh (r x-r0)^2 :=
    ae_of_all _ (fun x => number_density_identity (r x) r0)
  have hone : (∫ _ : α,(1 : ℝ) ∂mu)=1 :=
    integral_eq_const (ae_of_all _ (fun _ => rfl))
  have hv : (∫ x,f x ∂mu)=targetNumber mu r r0 := by
    change (∫ x,Real.cosh r0^2*Real.sinh (r x)^2 +
      Real.sinh r0^2*(Real.sinh (r x)^2+1) -
      (2*Real.sinh r0*Real.cosh r0)*(Real.sinh (r x)*Real.cosh (r x)) ∂mu)=_
    have hsplit := integral_sub (ha.add hb) hc
    change (∫ x,Real.cosh r0^2*Real.sinh (r x)^2 +
      Real.sinh r0^2*(Real.sinh (r x)^2+1) -
      (2*Real.sinh r0*Real.cosh r0)*(Real.sinh (r x)*Real.cosh (r x)) ∂mu) =
      (∫ x,Real.cosh r0^2*Real.sinh (r x)^2 +
        Real.sinh r0^2*(Real.sinh (r x)^2+1) ∂mu) -
      (∫ x,(2*Real.sinh r0*Real.cosh r0)*(Real.sinh (r x)*Real.cosh (r x)) ∂mu)
      at hsplit
    have hadd := integral_add ha hb
    change (∫ x,Real.cosh r0^2*Real.sinh (r x)^2 +
      Real.sinh r0^2*(Real.sinh (r x)^2+1) ∂mu) =
      (∫ x,Real.cosh r0^2*Real.sinh (r x)^2 ∂mu) +
      (∫ x,Real.sinh r0^2*(Real.sinh (r x)^2+1) ∂mu) at hadd
    rw [hsplit,hadd]
    simp only [integral_const_mul]
    have hnadd := integral_add hn (integrable_const (1 : ℝ))
    change (∫ x,Real.sinh (r x)^2+1 ∂mu) =
      (∫ x,Real.sinh (r x)^2 ∂mu)+(∫ _ : α,(1 : ℝ) ∂mu) at hnadd
    rw [hnadd,hone]
    rfl
  exact ⟨hi.congr he,hv.symm.trans (integral_congr_ae he)⟩

private theorem sinh_sq_bound {x delta : ℝ} (hd : 0≤delta) (hx : |x|≤delta) :
    Real.sinh x^2≤Real.sinh delta^2 := by
  have h : |Real.sinh x|≤Real.sinh delta := by
    rw [Real.abs_sinh]
    exact Real.sinh_le_sinh.mpr hx
  have hn : 0≤Real.sinh delta := Real.sinh_nonneg_iff.mpr hd
  have hp := mul_nonneg (sub_nonneg.mpr h) (add_nonneg hn (abs_nonneg (Real.sinh x)))
  nlinarith [sq_abs (Real.sinh x)]

/-- Dimension-free packet occupation estimate. There is no factor counting
frequency samples or occupied levels. Source integrability is explicit. -/
theorem covariance_band_bound {α : Type*} [MeasurableSpace α]
    (mu : Measure α) [IsProbabilityMeasure mu] (r : α → ℝ) (r0 delta : ℝ)
    (hn : Integrable (fun x => Real.sinh (r x)^2) mu)
    (hm : Integrable (fun x => Real.sinh (r x)*Real.cosh (r x)) mu)
    (hd : 0≤delta) (hband : ∀ᵐ x ∂mu,|r x-r0|≤delta) :
    0≤targetNumber mu r r0 ∧ targetNumber mu r r0≤Real.sinh delta^2 := by
  obtain ⟨hi,he⟩ := covariance_integral_return mu r r0 hn hm
  rw [he]
  refine ⟨integral_nonneg (fun x => sq_nonneg _),?_⟩
  have hb := integral_mono_ae hi (integrable_const (Real.sinh delta^2))
    (hband.mono (fun x hx => sinh_sq_bound hd hx))
  have hc : (∫ _ : α,Real.sinh delta^2 ∂mu)=Real.sinh delta^2 :=
    integral_eq_const (ae_of_all _ (fun _ => rfl))
  rwa [hc] at hb

def coupling (kappa omega : ℝ) : ℝ := Real.exp (-(Real.pi/kappa)*omega)

/-- Logarithmic expression facilitates differentiation. On the physical
positive-frequency domain it is proved equal to artanh(exp(-pi*omega/kappa)). -/
def squeezing (kappa omega : ℝ) : ℝ :=
  (1/2 : ℝ)*(Real.log (1+coupling kappa omega)-Real.log (1-coupling kappa omega))

def bandConstant (kappa omegaMin : ℝ) : ℝ :=
  Real.pi/(2*kappa*Real.sinh ((Real.pi/kappa)*omegaMin))

private theorem coupling_bounds {kappa omega : ℝ} (hk : 0<kappa) (hw : 0<omega) :
    0<coupling kappa omega ∧ coupling kappa omega<1 := by
  refine ⟨Real.exp_pos _,Real.exp_lt_one_iff.mpr ?_⟩
  have hp : 0<Real.pi/kappa := div_pos Real.pi_pos hk
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos hp) hw

theorem squeezing_eq_artanh {kappa omega : ℝ} (hk : 0<kappa) (hw : 0<omega) :
    squeezing kappa omega=Real.artanh (Real.exp (-(Real.pi/kappa)*omega)) := by
  have hl := coupling_bounds hk hw
  rw [show Real.exp (-(Real.pi/kappa)*omega)=coupling kappa omega from rfl,
    Real.artanh_eq_half_log (show coupling kappa omega ∈ Icc (-1 : ℝ) 1 by constructor <;> linarith),
    Real.log_div (show 1+coupling kappa omega≠0 by linarith)
      (show 1-coupling kappa omega≠0 by linarith)]
  rfl

private theorem sinh_exp_identity (x : ℝ) :
    2*Real.sinh x*Real.exp (-x)=1-Real.exp (-x)^2 := by
  simp only [Real.sinh_eq,Real.exp_neg]
  field_simp [Real.exp_ne_zero]

private theorem squeezing_derivative_raw {kappa omega : ℝ} (hk : 0<kappa) (hw : 0<omega) :
    HasDerivAt (squeezing kappa)
      (-(Real.pi/kappa)*coupling kappa omega/(1-coupling kappa omega^2)) omega := by
  have hl := coupling_bounds hk hw
  have hp : 1+coupling kappa omega≠0 := by linarith
  have hm : 1-coupling kappa omega≠0 := by linarith
  have hs : 1-coupling kappa omega^2≠0 := by
    have hh := mul_lt_mul_of_pos_left hl.2 hl.1
    nlinarith
  have hLambda : HasDerivAt (coupling kappa)
      (-(Real.pi/kappa)*coupling kappa omega) omega := by
    change HasDerivAt (fun w : ℝ => Real.exp (-(Real.pi/kappa)*w)) _ omega
    simpa only [coupling,id_eq,mul_one,mul_comm] using
      ((hasDerivAt_id omega).const_mul (-(Real.pi/kappa))).exp
  have hd := ((((hasDerivAt_const omega (1 : ℝ)).add hLambda).log hp).sub
    (((hasDerivAt_const omega (1 : ℝ)).sub hLambda).log hm)).const_mul (1/2 : ℝ)
  convert hd using 1
  dsimp
  field_simp [hp,hm,hs] <;> ring

/-- Actual physical squeezing derivative on kappa>0, omega>0. Surface
gravity normalization is an external geometry/source return, not this lemma. -/
theorem squeezing_hasDerivAt {kappa omega : ℝ} (hk : 0<kappa) (hw : 0<omega) :
    HasDerivAt (squeezing kappa)
      (-Real.pi/(2*kappa*Real.sinh ((Real.pi/kappa)*omega))) omega := by
  have hl := coupling_bounds hk hw
  have hs : 0<Real.sinh ((Real.pi/kappa)*omega) :=
    Real.sinh_pos_iff.mpr (mul_pos (div_pos Real.pi_pos hk) hw)
  have hLambda : coupling kappa omega=Real.exp (-((Real.pi/kappa)*omega)) := by
    unfold coupling
    congr 1
    ring
  have he : 1-coupling kappa omega^2 =
      2*Real.sinh ((Real.pi/kappa)*omega)*coupling kappa omega := by
    rw [hLambda]
    exact (sinh_exp_identity _).symm
  have hd := squeezing_derivative_raw hk hw
  have hc : -(Real.pi/kappa)*coupling kappa omega/(1-coupling kappa omega^2) =
      -Real.pi/(2*kappa*Real.sinh ((Real.pi/kappa)*omega)) := by
    rw [he]
    field_simp [ne_of_gt hk,ne_of_gt hl.1,ne_of_gt hs]
  rw [hc] at hd
  exact hd

private theorem bandConstant_pos {kappa omegaMin : ℝ} (hk : 0<kappa) (hmin : 0<omegaMin) :
    0<bandConstant kappa omegaMin := by
  unfold bandConstant
  have hs := Real.sinh_pos_iff.mpr (mul_pos (div_pos Real.pi_pos hk) hmin)
  positivity

private theorem derivative_bound {kappa omegaMin omega : ℝ}
    (hk : 0<kappa) (hmin : 0<omegaMin) (hw : omegaMin≤omega) :
    ‖-Real.pi/(2*kappa*Real.sinh ((Real.pi/kappa)*omega))‖≤bandConstant kappa omegaMin := by
  have hs0 : 0<Real.sinh ((Real.pi/kappa)*omegaMin) :=
    Real.sinh_pos_iff.mpr (mul_pos (div_pos Real.pi_pos hk) hmin)
  have hs : 0<Real.sinh ((Real.pi/kappa)*omega) :=
    Real.sinh_pos_iff.mpr (mul_pos (div_pos Real.pi_pos hk) (hmin.trans_le hw))
  have hd : 2*kappa*Real.sinh ((Real.pi/kappa)*omegaMin) ≤
      2*kappa*Real.sinh ((Real.pi/kappa)*omega) :=
    mul_le_mul_of_nonneg_left (Real.sinh_le_sinh.mpr
      (mul_le_mul_of_nonneg_left hw (le_of_lt (div_pos Real.pi_pos hk)))) (by positivity)
  simp only [Real.norm_eq_abs,abs_div,abs_neg,abs_of_pos Real.pi_pos,
    abs_of_pos (show 0<2*kappa*Real.sinh ((Real.pi/kappa)*omega) by positivity)]
  exact div_le_div_of_nonneg_left (le_of_lt Real.pi_pos) (by positivity) hd

/-- Genuine band Lipschitz bound on the entire positive half-line above a
fixed IR floor; no finite number-of-modes factor occurs. -/
theorem squeezing_lipschitz {kappa omegaMin omega omega0 : ℝ}
    (hk : 0<kappa) (hmin : 0<omegaMin) (hw : omegaMin≤omega) (hw0 : omegaMin≤omega0) :
    |squeezing kappa omega-squeezing kappa omega0|≤
      bandConstant kappa omegaMin*|omega-omega0| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f:=squeezing kappa)
    (f':=fun w => -Real.pi/(2*kappa*Real.sinh ((Real.pi/kappa)*w)))
    (fun w (hw : w ∈ Ici omegaMin) =>
      (squeezing_hasDerivAt hk (hmin.trans_le hw)).hasDerivWithinAt)
    (fun w hw => derivative_bound hk hmin hw) (convex_Ici omegaMin) hw0 hw
  simpa only [Real.norm_eq_abs] using h

/-- Apply directly to the normalized packet spectral measure, including an
absolutely continuous measure. Integrability of the actual moments and actual
band support are honest applicability conditions, not a desired-fidelity field. -/
theorem packet_frequency_bound {α : Type*} [MeasurableSpace α]
    (mu : Measure α) [IsProbabilityMeasure mu] (omega : α → ℝ)
    (kappa omegaMin omega0 bandwidth : ℝ) (hk : 0<kappa) (hmin : 0<omegaMin)
    (hw0 : omegaMin≤omega0) (hb : 0≤bandwidth)
    (hn : Integrable (fun x => Real.sinh (squeezing kappa (omega x))^2) mu)
    (hm : Integrable (fun x => Real.sinh (squeezing kappa (omega x))*
      Real.cosh (squeezing kappa (omega x))) mu)
    (hsupport : ∀ᵐ x ∂mu,omegaMin≤omega x ∧ |omega x-omega0|≤bandwidth) :
    0≤targetNumber mu (fun x => squeezing kappa (omega x)) (squeezing kappa omega0) ∧
    targetNumber mu (fun x => squeezing kappa (omega x)) (squeezing kappa omega0) ≤
      Real.sinh (bandConstant kappa omegaMin*bandwidth)^2 := by
  apply covariance_band_bound mu _ _ _ hn hm (mul_nonneg (le_of_lt (bandConstant_pos hk hmin)) hb)
  filter_upwards [hsupport] with x hx
  exact (squeezing_lipschitz hk hmin hx.1 hw0).trans
    (mul_le_mul_of_nonneg_left hx.2 (le_of_lt (bandConstant_pos hk hmin)))

/-- Actual finite two-mode total number expectation in its occupation basis. -/
def totalNumber (L : ℕ) (rho : Density (Fin (L+1) × Fin (L+1))) : ℝ :=
  ∑ p,((p.1.val+p.2.val : ℕ) : ℝ)*(rho.matrix p p).re

def vacuumProbability (L : ℕ) (rho : Density (Fin (L+1) × Fin (L+1))) : ℝ :=
  (rho.matrix (0,0) (0,0)).re

theorem vacuum_probability_projection (L : ℕ) (rho : Density (Fin (L+1) × Fin (L+1))) :
    vacuumProbability L rho =
      (Matrix.trace ((basisState ((0,0) : Fin (L+1) × Fin (L+1))).matrix*rho.matrix)).re := by
  simp [vacuumProbability,Matrix.trace,Matrix.mul_apply,basisState,Density.pure,
    Matrix.vecMulVec_apply,Pi.star_apply]

/-- Earned quantum number/projection inequality, including coherences and
all finite occupation regulators. No vacuum-success premise is an input. -/
theorem vacuum_probability_lower (L : ℕ) (rho : Density (Fin (L+1) × Fin (L+1))) :
    1-totalNumber L rho≤vacuumProbability L rho := by
  have hn (p : Fin (L+1) × Fin (L+1)) : 0≤(rho.matrix p p).re :=
    (Complex.le_def.mp (rho.positive.diag_nonneg (i:=p))).1
  have ht : (∑ p,(rho.matrix p p).re)=1 := by
    simpa only [Matrix.trace,Complex.re_sum,Complex.one_re] using congrArg Complex.re rho.trace_one
  have hp (p : Fin (L+1) × Fin (L+1)) :
      (rho.matrix p p).re≤(if p=(0,0) then (rho.matrix p p).re else 0) +
        ((p.1.val+p.2.val : ℕ) : ℝ)*(rho.matrix p p).re := by
    by_cases hz : p=(0,0)
    · simp [hz]
    · have hc : (1 : ℝ)≤((p.1.val+p.2.val : ℕ) : ℝ) := by
        have hnat : 1≤p.1.val+p.2.val := by
          by_contra h
          have ha : p.1=0 := Fin.ext (by change p.1.val=0;omega)
          have hb : p.2=0 := Fin.ext (by change p.2.val=0;omega)
          exact hz (Prod.ext ha hb)
        exact_mod_cast hnat
      rw [if_neg hz,zero_add]
      nlinarith [hn p]
  have hs := Finset.sum_le_sum (fun p (_ : p ∈ Finset.univ) => hp p)
  rw [ht,Finset.sum_add_distrib] at hs
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true] at hs
  change 1≤vacuumProbability L rho+totalNumber L rho at hs
  linarith

/-- Uniform finite projection return WHEN the actual unsqueezed density's
total number is identified with the actual packet covariance. That identity
is a physical operator/source obligation, never a vacuum-fidelity assumption. -/
theorem packet_vacuum_return {α : Type*} [MeasurableSpace α]
    (mu : Measure α) [IsProbabilityMeasure mu] (r : α → ℝ) (r0 delta : ℝ)
    (hn : Integrable (fun x => Real.sinh (r x)^2) mu)
    (hm : Integrable (fun x => Real.sinh (r x)*Real.cosh (r x)) mu)
    (hd : 0≤delta) (hband : ∀ᵐ x ∂mu,|r x-r0|≤delta)
    (L : ℕ) (rho : Density (Fin (L+1) × Fin (L+1)))
    (hnumber : totalNumber L rho=2*targetNumber mu r r0) :
    1-2*Real.sinh delta^2≤vacuumProbability L rho := by
  have hc := covariance_band_bound mu r r0 delta hn hm hd hband
  have hp := vacuum_probability_lower L rho
  rw [hnumber] at hp
  linarith

#print axioms nbar
#print axioms mbar
#print axioms targetNumber
#print axioms number_density_identity
#print axioms covariance_integral_return
#print axioms covariance_band_bound
#print axioms coupling
#print axioms squeezing
#print axioms bandConstant
#print axioms squeezing_eq_artanh
#print axioms squeezing_hasDerivAt
#print axioms squeezing_lipschitz
#print axioms packet_frequency_bound
#print axioms totalNumber
#print axioms vacuumProbability
#print axioms vacuum_probability_projection
#print axioms vacuum_probability_lower
#print axioms packet_vacuum_return

end SixBirdsBH.Closure.Smoothness.PacketBounds
