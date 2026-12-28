import SixBirdsBH.Replica.Gravitational.BohrAiryGrid
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Topology.Piecewise

/-! The two original sine trials give a two-dimensional Dirichlet trial
space. Its uniform Rayleigh bound uses the whole span on one path. -/
noncomputable section
open Real MeasureTheory Set
open scoped ENNReal

namespace SixBirdsBH.Replica.Gravitational

private def airyPiece (a : ℝ) (f : ℝ → ℝ) : ℝ → ℝ := (Ioc a (a+1)).indicator f

private def airySpan (f : ℝ → ℝ → ℝ) (r s : ℝ) (x : ℝ) : ℝ :=
  airyPiece 0 (fun x => r*f 0 x) x + airyPiece 1 (fun x => s*f 1 x) x

def bohrAiryTrialValue (r s : ℝ) : ℝ → ℝ := airySpan bohrAiryBump r s

def bohrAiryTrialGradient (r s : ℝ) : ℝ → ℝ := airySpan bohrAiryBumpDerivative r s

def bohrAiryDirichletForm (b f g : ℝ → ℝ) : ℝ :=
  ∫ x in Ioi (0 : ℝ), g x^2 + x*(f x)^2 - 2*√2*b x*(f x)*(g x)

/-- A compact Dirichlet form vector on the original half line, with its
square-integrable weak derivative. -/
structure BohrAiryCompactTrial (f g : ℝ → ℝ) : Prop where
  continuous : Continuous f
  dirichlet : f 0 = 0
  supported : ∀ x ∉ Ioc (0 : ℝ) 2, f x = 0 ∧ g x = 0
  measurableGradient : Measurable g
  square : IntegrableOn (fun x => (f x)^2) (Ioi (0 : ℝ))
  gradientSquare : IntegrableOn (fun x => (g x)^2) (Ioi (0 : ℝ))
  weakGradient : ∀ ψ : ℝ → ℝ, ContDiff ℝ 1 ψ →
    (∫ x in Ioi (0 : ℝ), f x*deriv ψ x + g x*ψ x) = 0

private theorem airy_bump_continuous (a : ℝ) : Continuous (bohrAiryBump a) := by
  unfold bohrAiryBump
  fun_prop

private theorem airy_gradient_continuous (a : ℝ) : Continuous (bohrAiryBumpDerivative a) := by
  unfold bohrAiryBumpDerivative
  fun_prop

private theorem airy_piece_continuous (a c : ℝ) :
    Continuous (airyPiece a (fun x => c*bohrAiryBump a x)) := by
  classical
  rw [airyPiece, ← Set.piecewise_eq_indicator]
  refine (continuous_const.mul (airy_bump_continuous a)).piecewise ?_ continuous_const
  intro x hx
  rw [frontier_Ioc (by linarith : a < a+1), mem_insert_iff, mem_singleton_iff] at hx
  rcases hx with rfl | rfl <;> simp [bohrAiryBump]

private theorem airy_piece_integrable {a : ℝ} (ha : 0 ≤ a) {f : ℝ → ℝ} (hf : Continuous f) :
    IntegrableOn (airyPiece a f) (Ioi (0 : ℝ)) := by
  have hsub : Ioc a (a+1) ⊆ Ioi (0 : ℝ) := fun _ hx => ha.trans_lt hx.1
  rw [IntegrableOn, airyPiece, integrable_indicator_iff measurableSet_Ioc, IntegrableOn,
    Measure.restrict_restrict measurableSet_Ioc, inter_eq_left.mpr hsub]
  exact hf.integrableOn_Icc.mono_set Ioc_subset_Icc_self

private theorem airy_piece_integral {a : ℝ} (ha : 0 ≤ a) (f : ℝ → ℝ) :
    (∫ x in Ioi (0 : ℝ), airyPiece a f x) = ∫ x in a..a+1, f x := by
  have hsub : Ioc a (a+1) ⊆ Ioi (0 : ℝ) := fun _ hx => ha.trans_lt hx.1
  rw [airyPiece, integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_left.mpr hsub, intervalIntegral.integral_of_le (by linarith : a ≤ a+1)]

private theorem airy_span_split (F : ℝ → ℝ → ℝ → ℝ) (hF : ∀ x, F x 0 0 = 0)
    (r s x : ℝ) :
    F x (bohrAiryTrialValue r s x) (bohrAiryTrialGradient r s x) =
      airyPiece 0 (fun x => F x (r*bohrAiryBump 0 x) (r*bohrAiryBumpDerivative 0 x)) x +
      airyPiece 1 (fun x => F x (s*bohrAiryBump 1 x) (s*bohrAiryBumpDerivative 1 x)) x := by
  by_cases hx : x ∈ Ioc (0 : ℝ) 1
  · have hy : x ∉ Ioc (1 : ℝ) (1+1) := fun hy => (not_lt_of_ge hx.2) hy.1
    simp [bohrAiryTrialValue, bohrAiryTrialGradient, airySpan, airyPiece, hx, hy]
  · by_cases hy : x ∈ Ioc (1 : ℝ) (1+1) <;>
      simp [bohrAiryTrialValue, bohrAiryTrialGradient, airySpan, airyPiece, hx, hy, hF]

private theorem airy_span_integral (F : ℝ → ℝ → ℝ → ℝ) (hF : ∀ x, F x 0 0 = 0)
    (r s : ℝ)
    (h₀ : Continuous (fun x => F x (r*bohrAiryBump 0 x) (r*bohrAiryBumpDerivative 0 x)))
    (h₁ : Continuous (fun x => F x (s*bohrAiryBump 1 x) (s*bohrAiryBumpDerivative 1 x))) :
    (∫ x in Ioi (0 : ℝ), F x (bohrAiryTrialValue r s x) (bohrAiryTrialGradient r s x)) =
      (∫ x in (0 : ℝ)..0+1, F x (r*bohrAiryBump 0 x) (r*bohrAiryBumpDerivative 0 x)) +
      (∫ x in (1 : ℝ)..1+1, F x (s*bohrAiryBump 1 x) (s*bohrAiryBumpDerivative 1 x)) := by
  simp_rw [airy_span_split F hF r s]
  rw [integral_add (airy_piece_integrable (by norm_num) h₀)
    (airy_piece_integrable (by norm_num) h₁), airy_piece_integral (by norm_num),
      airy_piece_integral (by norm_num)]

private theorem airy_trial_sine_mass (a r : ℝ) :
    (∫ x in a..a+1, (r*bohrAiryBump a x)^2) = r^2 := by
  have hsin : (∫ x in a..a+1, sin (π*(x-a))^2) = (1/2 : ℝ) := by
    simp_rw [mul_sub]
    rw [intervalIntegral.integral_comp_mul_sub (fun x : ℝ => sin x^2) pi_pos.ne',
      sub_self, show π*(a+1)-π*a = π by ring, integral_sin_sq]
    simp [pi_pos.ne', smul_eq_mul, div_eq_mul_inv]
  simp_rw [bohrAiryBump, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hsin]
  ring

theorem bohr_airy_trial_span_mass (r s : ℝ) :
    (∫ x in Ioi (0 : ℝ), (bohrAiryTrialValue r s x)^2) = r^2+s^2 := by
  rw [airy_span_integral (fun _ v _ => v^2) (by simp) r s
    ((continuous_const.mul (airy_bump_continuous 0)).pow 2)
    ((continuous_const.mul (airy_bump_continuous 1)).pow 2),
    airy_trial_sine_mass, airy_trial_sine_mass]

private theorem airy_bump_deriv (a r x : ℝ) :
    HasDerivAt (fun x => r*bohrAiryBump a x) (r*bohrAiryBumpDerivative a x) x := by
  have h := (((hasDerivAt_id x).sub_const a).const_mul π).sin.const_mul (r*√2)
  convert h using 1
  · ext y
    simp only [bohrAiryBump, id_eq]
    ring
  · simp only [bohrAiryBumpDerivative, id_eq, mul_one]
    ring

private theorem airy_trial_weak_on_cell (a r : ℝ) (ψ : ℝ → ℝ) (hψ : ContDiff ℝ 1 ψ) :
    (∫ x in a..a+1, r*bohrAiryBump a x*deriv ψ x + r*bohrAiryBumpDerivative a x*ψ x) = 0 := by
  have hz (x : ℝ) : HasDerivAt ψ (deriv ψ x) x :=
    (hψ.differentiable (by norm_num) x).hasDerivAt
  have hparts := intervalIntegral.integral_deriv_mul_eq_sub_of_hasDerivAt
    (a := a) (b := a+1) (u := fun x => r*bohrAiryBump a x)
    (continuous_const.mul (airy_bump_continuous a)).continuousOn
    hψ.continuous.continuousOn (fun x _ => airy_bump_deriv a r x) (fun x _ => hz x)
    ((continuous_const.mul (airy_gradient_continuous a)).intervalIntegrable _ _)
    (hψ.continuous_deriv_one.intervalIntegrable _ _)
  simpa only [add_comm, bohrAiryBump, add_sub_cancel_left, sub_self, mul_zero,
    mul_one, Real.sin_zero, Real.sin_pi, zero_mul] using hparts

theorem bohr_airy_trial_span_compact (r s : ℝ) :
    BohrAiryCompactTrial (bohrAiryTrialValue r s) (bohrAiryTrialGradient r s) where
  continuous := (airy_piece_continuous 0 r).add (airy_piece_continuous 1 s)
  dirichlet := by
    norm_num [bohrAiryTrialValue, airySpan, airyPiece, indicator_of_notMem, mem_Ioc]
  supported x hx := by
    have hx₀ : x ∉ Ioc (0 : ℝ) 1 := fun hh => hx ⟨hh.1, hh.2.trans (by norm_num)⟩
    have hx₁ : x ∉ Ioc (1 : ℝ) (1+1) := fun hh => hx ⟨by linarith [hh.1], by linarith [hh.2]⟩
    simp [bohrAiryTrialValue, bohrAiryTrialGradient, airySpan, airyPiece, hx₀, hx₁]
  measurableGradient := by
    unfold bohrAiryTrialGradient airySpan airyPiece
    exact ((measurable_const.mul (airy_gradient_continuous 0).measurable).indicator
      measurableSet_Ioc).add
      ((measurable_const.mul (airy_gradient_continuous 1).measurable).indicator measurableSet_Ioc)
  square := by
    simp_rw [airy_span_split (fun _ v _ => v^2) (by simp) r s]
    exact (airy_piece_integrable (by norm_num) ((continuous_const.mul (airy_bump_continuous 0)).pow 2)).add
      (airy_piece_integrable (by norm_num) ((continuous_const.mul (airy_bump_continuous 1)).pow 2))
  gradientSquare := by
    simp_rw [airy_span_split (fun _ _ g => g^2) (by simp) r s]
    exact (airy_piece_integrable (by norm_num) ((continuous_const.mul (airy_gradient_continuous 0)).pow 2)).add
      (airy_piece_integrable (by norm_num) ((continuous_const.mul (airy_gradient_continuous 1)).pow 2))
  weakGradient ψ hψ := by
    have hc (a c : ℝ) : Continuous (fun x =>
        c*bohrAiryBump a x*deriv ψ x + c*bohrAiryBumpDerivative a x*ψ x) :=
      (((continuous_const.mul (airy_bump_continuous a)).mul hψ.continuous_deriv_one).add
        ((continuous_const.mul (airy_gradient_continuous a)).mul hψ.continuous))
    rw [airy_span_integral (fun x v g => v*deriv ψ x + g*ψ x) (by simp) r s (hc 0 r) (hc 1 s),
      airy_trial_weak_on_cell _ _ _ hψ, airy_trial_weak_on_cell _ _ _ hψ, zero_add]

private theorem airy_trial_form_on_cell (b : ℝ → ℝ) (hb : Continuous b) (a c : ℝ) :
    (∫ x in a..a+1, (c*bohrAiryBumpDerivative a x)^2 + x*(c*bohrAiryBump a x)^2 -
      2*√2*b x*(c*bohrAiryBump a x)*(c*bohrAiryBumpDerivative a x)) =
      c^2*bohrAiryBumpForm b a := by
  have he (x : ℝ) :
      (c*bohrAiryBumpDerivative a x)^2 + x*(c*bohrAiryBump a x)^2 -
        2*√2*b x*(c*bohrAiryBump a x)*(c*bohrAiryBumpDerivative a x) =
      c^2*((bohrAiryBumpDerivative a x)^2 + x*(bohrAiryBump a x)^2 -
        2*√2*(b x*bohrAiryBump a x*bohrAiryBumpDerivative a x)) := by ring
  have hg := ((airy_gradient_continuous a).pow 2).intervalIntegrable (μ := volume) a (a+1)
  have hf : IntervalIntegrable (fun x => x*bohrAiryBump a x^2) volume a (a+1) :=
    (continuous_id.mul ((airy_bump_continuous a).pow 2)).intervalIntegrable _ _
  have hnoise : IntervalIntegrable (fun x => 2*√2*(b x*bohrAiryBump a x*
      bohrAiryBumpDerivative a x)) volume a (a+1) :=
    (continuous_const.mul ((hb.mul (airy_bump_continuous a)).mul
      (airy_gradient_continuous a))).intervalIntegrable _ _
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub (hg.add hf)
    hnoise, intervalIntegral.integral_add hg hf,
    intervalIntegral.integral_const_mul, bohrAiryBumpForm]

theorem bohr_airy_trial_span_form (b : ℝ → ℝ) (hb : Continuous b) (r s : ℝ) :
    bohrAiryDirichletForm b (bohrAiryTrialValue r s) (bohrAiryTrialGradient r s) =
      r^2*bohrAiryBumpForm b 0+s^2*bohrAiryBumpForm b 1 := by
  have hc (a c : ℝ) : Continuous (fun x =>
      (c*bohrAiryBumpDerivative a x)^2 + x*(c*bohrAiryBump a x)^2 -
      2*√2*b x*(c*bohrAiryBump a x)*(c*bohrAiryBumpDerivative a x)) := by
    have hf := airy_bump_continuous a
    have hg := airy_gradient_continuous a
    fun_prop
  rw [bohrAiryDirichletForm, airy_span_integral (fun x v g => g^2+x*v^2-2*√2*b x*v*g)
    (by simp) r s (hc 0 r) (hc 1 s), airy_trial_form_on_cell _ hb, airy_trial_form_on_cell _ hb]

private theorem airy_unit_orthogonal (A B : ℝ) : ∃ r s : ℝ, r^2+s^2=1 ∧ r*A+s*B=0 := by
  by_cases h : A^2+B^2=0
  · exact ⟨1, 0, by norm_num, by nlinarith⟩
  have hp : 0 < A^2+B^2 := lt_of_le_of_ne (by positivity) (Ne.symm h)
  refine ⟨B/√(A^2+B^2), -A/√(A^2+B^2), ?_, ?_⟩
  · rw [div_pow, div_pow, neg_sq, ← add_div, Real.sq_sqrt hp.le, add_comm (B^2) (A^2), div_self h]
  · ring

/-- The orthogonal Rayleigh bound is needed only on the two original sine trials and their span. -/
theorem bohr_airy_second_rayleigh_of_span (b ψ : ℝ → ℝ) (hb : Continuous b) (hψ : Continuous ψ)
    (Λ₂ : ℝ)
    (hminmax : ∀ r s : ℝ,
      (∫ x in Ioi (0 : ℝ), (bohrAiryTrialValue r s x)^2) = 1 →
      (∫ x in Ioi (0 : ℝ), bohrAiryTrialValue r s x*ψ x) = 0 →
      Λ₂ ≤ bohrAiryDirichletForm b (bohrAiryTrialValue r s) (bohrAiryTrialGradient r s))
    (h₀ : bohrAiryBumpForm b 0 < -1) (h₁ : bohrAiryBumpForm b 1 < -1) :
    Λ₂ < -1 := by
  let A (a : ℝ) := ∫ x in a..a+1, bohrAiryBump a x*ψ x
  obtain ⟨r,s,hn,ho⟩ := airy_unit_orthogonal (A 0) (A 1)
  have hc (a c : ℝ) : Continuous (fun x => c*bohrAiryBump a x*ψ x) :=
    (continuous_const.mul (airy_bump_continuous a)).mul hψ
  have ho' : (∫ x in Ioi (0 : ℝ), bohrAiryTrialValue r s x*ψ x) = 0 := by
    rw [airy_span_integral (fun x v _ => v*ψ x) (by simp) r s (hc 0 r) (hc 1 s)]
    simp_rw [mul_assoc, intervalIntegral.integral_const_mul]
    exact ho
  refine (hminmax r s ((bohr_airy_trial_span_mass r s).trans hn) ho').trans_lt ?_
  rw [bohr_airy_trial_span_form b hb]
  let M := max (bohrAiryBumpForm b 0) (bohrAiryBumpForm b 1)
  calc
    _ ≤ r^2*M + s^2*M := add_le_add
      (mul_le_mul_of_nonneg_left (le_max_left _ _) (sq_nonneg _))
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (sq_nonneg _))
    _ = M := by rw [← add_mul, hn, one_mul]
    _ < -1 := max_lt h₀ h₁

/-- The two original sine trials force the second spectral value below
minus one when the spectral operator supplies its orthogonal Rayleigh
characterization. The orthogonal unit vector is built on the same path. -/
theorem bohr_airy_second_rayleigh (b ψ : ℝ → ℝ) (hb : Continuous b) (hψ : Continuous ψ)
    (Λ₂ : ℝ)
    (hminmax : ∀ f g : ℝ → ℝ, BohrAiryCompactTrial f g →
      (∫ x in Ioi (0 : ℝ), (f x)^2) = 1 →
      (∫ x in Ioi (0 : ℝ), f x*ψ x) = 0 → Λ₂ ≤ bohrAiryDirichletForm b f g)
    (h₀ : bohrAiryBumpForm b 0 < -1) (h₁ : bohrAiryBumpForm b 1 < -1) :
    Λ₂ < -1 :=
  bohr_airy_second_rayleigh_of_span b ψ hb hψ Λ₂
    (fun r s => hminmax _ _ (bohr_airy_trial_span_compact r s)) h₀ h₁

theorem bohr_airy_second_spectrum_mass {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (B : ℝ → Ω → ℝ) (ψ : Ω → ℝ → ℝ) (Λ₂ : Ω → ℝ) (hΛ₂ : AEMeasurable Λ₂ μ)
    (hB : ∀ ω, Continuous (fun t => B t ω))
    (hSpectrum : ∀ᵐ ω ∂μ, Continuous (ψ ω) ∧
      ∀ f g, BohrAiryCompactTrial f g →
        (∫ x in Ioi (0 : ℝ), (f x)^2) = 1 →
        (∫ x in Ioi (0 : ℝ), f x*ψ ω x) = 0 →
        Λ₂ ω ≤ bohrAiryDirichletForm (fun t => B t ω) f g)
    (hTube : ENNReal.ofReal (Real.exp (-430))/9 ≤ μ {ω |
      ∀ t ∈ Icc (0 : ℝ) 2, |B t ω+20*t| ≤ 3/2}) :
    ENNReal.ofReal (Real.exp (-430)/9) ≤ Measure.map Λ₂ μ (Iio (-1)) := by
  rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 9),
    Measure.map_apply_of_aemeasurable hΛ₂ measurableSet_Iio]
  norm_num only [ENNReal.ofReal_ofNat]
  refine (bohr_airy_two_trial_probability hB hTube).trans (measure_mono_ae ?_)
  filter_upwards [hSpectrum] with ω hω hTrials
  exact bohr_airy_second_rayleigh _ _ (hB ω) hω.1 _ hω.2 hTrials.1 hTrials.2

def airyAverage (b : ℝ → ℝ) (x : ℝ) : ℝ := ∫ y in x..x+1, b y

/-- The averaged Brownian quadratic form in Ramírez–Rider–Virág, §2,
as displayed in the proof of Lemma 2.5. -/
def airyAveragedForm (β : ℝ) (b f g : ℝ → ℝ) : ℝ :=
  ∫ x in Ioi (0 : ℝ), g x^2+x*f x^2+(2/√β)*f x^2*(b (x+1)-b x)+
    (4/√β)*g x*f x*(airyAverage b x-b x)

private theorem airy_average_deriv (b : ℝ → ℝ) (hb : Continuous b) (x : ℝ) :
    HasDerivAt (airyAverage b) (b (x+1)-b x) x := by
  have h (t : ℝ) : HasDerivAt (fun u => ∫ y in (0:ℝ)..u, b y) (b t) t :=
    intervalIntegral.integral_hasDerivAt_right (hb.intervalIntegrable _ _)
      hb.aestronglyMeasurable.stronglyMeasurableAtFilter hb.continuousAt
  have hadd := ((h (x+1)).comp x ((hasDerivAt_id x).add_const 1)).sub (h x)
  convert hadd using 1
  · ext t
    dsimp [airyAverage]
    exact eq_sub_of_add_eq' (intervalIntegral.integral_add_adjacent_intervals
      (hb.intervalIntegrable 0 t) (hb.intervalIntegrable t (t+1)))
  · ring

private theorem airy_trial_average_on_cell (b : ℝ → ℝ) (hb : Continuous b) (a c : ℝ) :
    (∫ x in a..a+1, (c*bohrAiryBumpDerivative a x)^2+x*(c*bohrAiryBump a x)^2+
      (2/√2)*(c*bohrAiryBump a x)^2*(b (x+1)-b x)+
      (4/√2)*(c*bohrAiryBumpDerivative a x)*(c*bohrAiryBump a x)*(airyAverage b x-b x)) =
    ∫ x in a..a+1, (c*bohrAiryBumpDerivative a x)^2+x*(c*bohrAiryBump a x)^2-
      2*√2*b x*(c*bohrAiryBump a x)*(c*bohrAiryBumpDerivative a x) := by
  let F (x : ℝ) := c*bohrAiryBump a x
  let G (x : ℝ) := c*bohrAiryBumpDerivative a x
  have hF : Continuous F := continuous_const.mul (airy_bump_continuous a)
  have hG : Continuous G := continuous_const.mul (airy_gradient_continuous a)
  have hA : Continuous (airyAverage b) :=
    continuous_iff_continuousAt.mpr fun x => (airy_average_deriv b hb x).continuousAt
  have hd (x : ℝ) : HasDerivAt (fun x => F x^2) (2*F x*G x) x := by
    convert (airy_bump_deriv a c x).pow 2 using 1
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, F, G]
  have hParts := intervalIntegral.integral_deriv_mul_eq_sub_of_hasDerivAt
    (a := a) (b := a+1) (u := fun x => F x^2) (v := airyAverage b)
    (hF.pow 2).continuousOn hA.continuousOn (fun x _ => hd x)
    (fun x _ => airy_average_deriv b hb x)
    (((continuous_const.mul hF).mul hG).intervalIntegrable _ _)
    (((hb.comp (continuous_id.add continuous_const)).sub hb).intervalIntegrable _ _)
  have hBoundary : F (a+1)^2*airyAverage b (a+1)-F a^2*airyAverage b a = 0 := by
    simp [F, bohrAiryBump]
  rw [hBoundary] at hParts
  let base (x : ℝ) := G x^2+x*F x^2-2*√2*b x*F x*G x
  let extra (x : ℝ) := 2*F x*G x*airyAverage b x+F x^2*(b (x+1)-b x)
  have hbase : Continuous base := by unfold base; fun_prop
  have hextra : Continuous extra := by unfold extra; fun_prop
  change (∫ x in a..a+1, G x^2+x*F x^2+(2/√2)*F x^2*(b (x+1)-b x)+
    (4/√2)*G x*F x*(airyAverage b x-b x)) = ∫ x in a..a+1, base x
  have hcoeff : (4/√2:ℝ) = 2*√2 := by
    apply (div_eq_iff (Real.sqrt_ne_zero'.mpr (by norm_num))).mpr
    rw [mul_assoc, ← sq, Real.sq_sqrt (by norm_num)]
    norm_num
  have hrewrite (x : ℝ) : G x^2+x*F x^2+(2/√2)*F x^2*(b (x+1)-b x)+
      (4/√2)*G x*F x*(airyAverage b x-b x) = base x+(2/√2)*extra x := by
    have hdouble : (4/√2:ℝ) = 2*(2/√2) := by ring
    unfold base extra
    rw [← hcoeff, hdouble]
    ring
  simp_rw [hrewrite]
  rw [intervalIntegral.integral_add (g := fun x => (2/√2)*extra x) (hbase.intervalIntegrable _ _)
      ((continuous_const.mul hextra).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, show (∫ x in a..a+1, extra x) = 0 from hParts,
    mul_zero, add_zero]

/-- Expanding the published form on the two sine cells gives exactly the form
used to bound the second eigenvalue. The boundary terms vanish on both cells. -/
theorem bohr_airy_trial_span_averaged_form (b : ℝ → ℝ) (hb : Continuous b) (r s : ℝ) :
    airyAveragedForm 2 b (bohrAiryTrialValue r s) (bohrAiryTrialGradient r s) =
      bohrAiryDirichletForm b (bohrAiryTrialValue r s) (bohrAiryTrialGradient r s) := by
  let F (x v g : ℝ) := g^2+x*v^2+(2/√2)*v^2*(b (x+1)-b x)+(4/√2)*g*v*(airyAverage b x-b x)
  have hz (x : ℝ) : F x 0 0 = 0 := by simp [F]
  have hA : Continuous (airyAverage b) :=
    continuous_iff_continuousAt.mpr fun x => (airy_average_deriv b hb x).continuousAt
  have hCell (a c : ℝ) : Continuous (fun x => F x (c*bohrAiryBump a x) (c*bohrAiryBumpDerivative a x)) := by
    have hf := airy_bump_continuous a
    have hg := airy_gradient_continuous a
    unfold F
    fun_prop
  change (∫ x in Ioi (0:ℝ), F x (bohrAiryTrialValue r s x) (bohrAiryTrialGradient r s x)) = _
  rw [airy_span_integral F hz r s (hCell 0 r) (hCell 1 s)]
  unfold F
  rw [airy_trial_average_on_cell _ hb, airy_trial_average_on_cell _ hb,
    airy_trial_form_on_cell _ hb, airy_trial_form_on_cell _ hb, bohr_airy_trial_span_form _ hb]

#print axioms bohr_airy_trial_span_mass
#print axioms bohr_airy_trial_span_compact
#print axioms bohr_airy_trial_span_form
#print axioms bohr_airy_second_rayleigh
#print axioms bohr_airy_trial_span_averaged_form
#print axioms bohr_airy_second_spectrum_mass

end SixBirdsBH.Replica.Gravitational
