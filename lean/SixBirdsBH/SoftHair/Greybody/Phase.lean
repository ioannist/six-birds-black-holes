import SixBirdsBH.SoftHair.BMS.Approximation
import SixBirdsBH.SoftHair.Truncation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! The fixed-frequency phase of the SAME physical spherical BMS action.
Convention: a wave exp(i*nu*u) pulled back by the inverse nullShift(f)
acquires exp(-i*nu*f). A fixed frequency is periodic in f and is not claimed
faithful; the underlying real nullShift action is the accepted faithful one.
Kernel covariance here does not recognize any physical radial amplitude.
No scattering commutation, invariant fixed harmonic cutoff, or greybody
spectrum is inferred from these phase identities. -/
noncomputable section
open Filter Topology
open scoped ComplexConjugate

namespace SixBirdsBH.SoftHair.Greybody

open Complex
open SixBirdsBH.SoftHair.BMS

def phase (nu t : ℝ) : ℂ := Complex.exp (Complex.I * (-(nu*t) : ℝ))

theorem phase_norm (nu t : ℝ) : ‖phase nu t‖ = 1 :=
  Complex.norm_exp_I_mul_ofReal (-(nu*t))

theorem phase_zero (nu : ℝ) : phase nu 0 = 1 := by simp [phase]

theorem phase_add (nu a b : ℝ) : phase nu (a+b) = phase nu a * phase nu b := by
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem phase_neg (nu t : ℝ) : phase nu (-t) = conj (phase nu t) := by
  unfold phase
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul,Complex.conj_I,Complex.conj_ofReal]
  push_cast
  ring

theorem phase_mul_conj (nu t : ℝ) : phase nu t * conj (phase nu t) = 1 := by
  simp [Complex.mul_conj',phase_norm]

theorem phase_sub (nu a b : ℝ) : phase nu (a-b) = phase nu a * conj (phase nu b) := by
  rw [sub_eq_add_neg,phase_add,phase_neg]

theorem phase_frequency_swap (nu t : ℝ) : phase nu t = phase t nu := by
  unfold phase
  rw [mul_comm nu t]

def wave (nu u : ℝ) : ℂ := Complex.exp (Complex.I * (nu*u : ℝ))

/-- Actual passive pullback by inverse of the accepted real u↦u+f action.
The sign follows from substituting u-f into exp(i*nu*u). -/
theorem wave_inverse_nullShift (nu : ℝ) (f : Supertranslation) (u : ℝ) (x : Sphere) :
    wave nu (nullShift (-f) (u,x)).1 = phase nu (f x) * wave nu u := by
  unfold wave phase
  rw [← Complex.exp_add]
  congr 1
  simp only [nullShift,ContinuousMap.neg_apply]
  push_cast
  ring

def signalAction (nu : ℝ) (f : Sphere → ℝ) (a : Sphere → ℂ) : Sphere → ℂ :=
  fun x => phase nu (f x) * a x

def waveSignal (nu : ℝ) (a : Sphere → ℂ) (p : ℝ × Sphere) : ℂ := wave nu p.1 * a p.2

theorem waveSignal_inverse_nullShift (nu : ℝ) (f : Supertranslation)
    (a : Sphere → ℂ) (p : ℝ × Sphere) :
    waveSignal nu a (nullShift (-f) p) = waveSignal nu (signalAction nu f a) p := by
  rcases p with ⟨u,x⟩
  change wave nu (nullShift (-f) (u,x)).1 * a x =
    wave nu u * (phase nu (f x) * a x)
  rw [wave_inverse_nullShift]
  ring

theorem signalAction_zero (nu : ℝ) (a : Sphere → ℂ) : signalAction nu 0 a = a := by
  funext x
  simp [signalAction,phase_zero]

theorem signalAction_add (nu : ℝ) (f g : Sphere → ℝ) (a : Sphere → ℂ) :
    signalAction nu (f+g) a = signalAction nu f (signalAction nu g a) := by
  funext x
  simp only [signalAction,Pi.add_apply,phase_add]
  ring

theorem signalAction_inverse (nu : ℝ) (f : Sphere → ℝ) (a : Sphere → ℂ) :
    signalAction nu (-f) (signalAction nu f a) = a := by
  have h := signalAction_add nu (-f) f a
  simpa only [neg_add_cancel,signalAction_zero] using h.symm

theorem signalAction_norm (nu : ℝ) (f : Sphere → ℝ) (a : Sphere → ℂ) (x : Sphere) :
    ‖signalAction nu f a x‖ = ‖a x‖ := by
  simp [signalAction,norm_mul,phase_norm]

/-- Pointwise outgoing correlation covariance U_f K U_f^*. It is not a
claim that a fixed physical scattering operator commutes with U_f. -/
def phaseKernel (nu : ℝ) (f : Sphere → ℝ) (K : Sphere → Sphere → ℂ)
    (x y : Sphere) : ℂ := phase nu (f x) * K x y * conj (phase nu (f y))

theorem phaseKernel_difference (nu : ℝ) (f : Sphere → ℝ) (K : Sphere → Sphere → ℂ)
    (x y : Sphere) : phaseKernel nu f K x y = phase nu (f x-f y) * K x y := by
  rw [phase_sub]
  unfold phaseKernel
  ring

theorem phaseKernel_zero (nu : ℝ) (K : Sphere → Sphere → ℂ) : phaseKernel nu 0 K = K := by
  funext x y
  simp [phaseKernel,phase_zero]

theorem phaseKernel_add (nu : ℝ) (f g : Sphere → ℝ) (K : Sphere → Sphere → ℂ) :
    phaseKernel nu (f+g) K = phaseKernel nu f (phaseKernel nu g K) := by
  funext x y
  simp only [phaseKernel,Pi.add_apply,phase_add,map_mul]
  ring

theorem phaseKernel_inverse (nu : ℝ) (f : Sphere → ℝ) (K : Sphere → Sphere → ℂ) :
    phaseKernel nu (-f) (phaseKernel nu f K) = K := by
  have h := phaseKernel_add nu (-f) f K
  simpa only [neg_add_cancel,phaseKernel_zero] using h.symm

theorem phaseKernel_diagonal (nu : ℝ) (f : Sphere → ℝ) (K : Sphere → Sphere → ℂ)
    (x : Sphere) : phaseKernel nu f K x x = K x x := by
  simp [phaseKernel_difference,phase_zero]

theorem phaseKernel_norm (nu : ℝ) (f : Sphere → ℝ) (K : Sphere → Sphere → ℂ)
    (x y : Sphere) : ‖phaseKernel nu f K x y‖ = ‖K x y‖ := by
  simp [phaseKernel,norm_mul,Complex.norm_conj,phase_norm]

theorem phaseKernel_hermitian (nu : ℝ) (f : Sphere → ℝ) (K : Sphere → Sphere → ℂ)
    (hK : ∀ x y, K y x = conj (K x y)) :
    ∀ x y, phaseKernel nu f K y x = conj (phaseKernel nu f K x y) := by
  intro x y
  simp [phaseKernel,hK x y,map_mul]
  ring

/-- Exact half-turn covariance uses the SAME physical angular rotation. -/
theorem phaseKernel_rotation (nu : ℝ) (f : Supertranslation) (K : Sphere → Sphere → ℂ)
    (x y : Sphere) :
    phaseKernel nu (rotateParameter f)
      (fun a b => K (sphereHalfTurn a) (sphereHalfTurn b)) x y =
      phaseKernel nu f K (sphereHalfTurn x) (sphereHalfTurn y) := rfl

theorem phase_eq_neg_one_of_mul_eq_pi {nu t : ℝ} (h : nu*t = Real.pi) :
    phase nu t = -1 := by
  unfold phase
  rw [h]
  have he : Complex.I * (-(Real.pi) : ℝ) = -(Real.pi * Complex.I) := by
    push_cast
    ring
  rw [he,Complex.exp_neg,Complex.exp_pi_mul_I]
  norm_num

/-- The actual accepted smooth first-coordinate parameter separates the
two explicit physical equatorial angles in an off-diagonal correlation. -/
theorem actual_smooth_kernel_flip (c : ℂ) :
    phaseKernel (Real.pi/2) nonrigidParameter.val (fun _ _ => c)
      equatorEast equatorWest = -c := by
  rw [phaseKernel_difference,nonrigidParameter_east,nonrigidParameter_west]
  have h : (Real.pi/2) * (1-(-1)) = Real.pi := by ring
  rw [phase_eq_neg_one_of_mul_eq_pi h]
  ring

theorem actual_smooth_kernel_split (c : ℂ) (hc : c ≠ 0) :
    phaseKernel (Real.pi/2) nonrigidParameter.val (fun _ _ => c)
      equatorEast equatorEast = c ∧
    phaseKernel (Real.pi/2) nonrigidParameter.val (fun _ _ => c)
      equatorWest equatorWest = c ∧
    phaseKernel (Real.pi/2) nonrigidParameter.val (fun _ _ => c)
      equatorEast equatorWest ≠ c := by
  refine ⟨phaseKernel_diagonal _ _ _ _,phaseKernel_diagonal _ _ _ _,?_⟩
  rw [actual_smooth_kernel_flip]
  intro h
  apply hc
  linear_combination -(1/2 : ℂ) * h

/-- Global scalar Lipschitz bound, not a small-angle approximation. -/
theorem phase_lipschitz (nu a b : ℝ) :
    ‖phase nu a-phase nu b‖ ≤ |nu| * |a-b| := by
  have hp : phase nu a = phase nu (a-b) * phase nu b := by
    rw [← phase_add]
    congr 1
    ring
  calc
    _ = ‖(phase nu (a-b)-1)*phase nu b‖ := by rw [hp]; congr 1; ring
    _ = ‖phase nu (a-b)-1‖ := by rw [norm_mul,phase_norm,mul_one]
    _ ≤ ‖-(nu*(a-b))‖ := Real.norm_exp_I_mul_ofReal_sub_one_le
    _ = |nu| * |a-b| := by simp [Real.norm_eq_abs,abs_mul]

theorem phase_frequency_parameter_error (nu mu a b : ℝ) :
    ‖phase nu a-phase mu b‖ ≤ |nu| * |a-b| + |nu-mu| * |b| := by
  calc
    _ ≤ ‖phase nu a-phase nu b‖ + ‖phase nu b-phase mu b‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ |nu| * |a-b| + |nu-mu| * |b| := by
      apply add_le_add (phase_lipschitz nu a b)
      calc
        _ = ‖phase b nu-phase b mu‖ := by
          rw [phase_frequency_swap nu b,phase_frequency_swap mu b]
        _ ≤ |b| * |nu-mu| := phase_lipschitz b nu mu
        _ = |nu-mu| * |b| := mul_comm _ _

/-- Uniform convergence with varying frequencies. The genuine continuous
target on the compact sphere supplies its actual uniform amplitude bound. -/
theorem phase_uniform_return (F : ℕ → Sphere → ℝ) (f : Supertranslation)
    (nuSeq : ℕ → ℝ) (nu : ℝ)
    (hF : TendstoUniformly F f atTop) (hnu : Tendsto nuSeq atTop (𝓝 nu)) :
    TendstoUniformly (fun j x => phase (nuSeq j) (F j x)) (fun x => phase nu (f x)) atTop := by
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  let C : ℝ := |nu|+‖f‖+2
  let δ : ℝ := ε/(2*C)
  have hC : 0 < C := by dsimp [C]; positivity
  have hδ : 0 < δ := div_pos hε (mul_pos (by norm_num) hC)
  have hFδ := Metric.tendstoUniformly_iff.mp hF δ hδ
  have hnδ := Metric.tendsto_nhds.mp hnu δ hδ
  have hn1 := Metric.tendsto_nhds.mp hnu 1 (by norm_num)
  filter_upwards [hFδ,hnδ,hn1] with j hj hnjδ hnj1
  intro x
  have hfx : |F j x-f x| < δ := by
    simpa only [Real.dist_eq,abs_sub_comm] using hj x
  have hnerr : |nuSeq j-nu| < δ := by simpa only [Real.dist_eq] using hnjδ
  have hnsmall : |nuSeq j-nu| < 1 := by simpa only [Real.dist_eq] using hnj1
  have hntri : |nuSeq j| ≤ |nuSeq j-nu|+|nu| := by
    calc
      _ = |(nuSeq j-nu)+nu| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
  have hnC : |nuSeq j| ≤ C := by dsimp [C]; linarith [norm_nonneg f]
  have hfC : |f x| ≤ C := by
    have h := f.norm_coe_le_norm x
    rw [Real.norm_eq_abs] at h
    dsimp [C]
    linarith [abs_nonneg nu]
  have hfirst : |nuSeq j| * |F j x-f x| < C*δ :=
    (mul_le_mul_of_nonneg_right hnC (abs_nonneg _)).trans_lt
      (mul_lt_mul_of_pos_left hfx hC)
  have hsecond : |nuSeq j-nu| * |f x| < C*δ := by
    calc
      _ ≤ C*|nuSeq j-nu| := by
        simpa only [mul_comm] using mul_le_mul_of_nonneg_left hfC (abs_nonneg (nuSeq j-nu))
      _ < C*δ := mul_lt_mul_of_pos_left hnerr hC
  have hbudget : C*δ+C*δ = ε := by dsimp [δ]; field_simp [ne_of_gt hC]; ring
  have he : ‖phase (nuSeq j) (F j x)-phase nu (f x)‖ < ε := by
    have hbound := phase_frequency_parameter_error (nuSeq j) nu (F j x) (f x)
    rw [← hbudget]
    exact hbound.trans_lt (add_lt_add hfirst hsecond)
  simpa only [dist_eq_norm,norm_sub_rev] using he

/-- SAME accepted spherical finite decoder, with the frequency convergence
needed by the exact finite-character consumer. -/
theorem quantized_phase_uniform_return (f : Supertranslation) (nuSeq : ℕ → ℝ) (nu : ℝ)
    (hnu : Tendsto nuSeq atTop (𝓝 nu)) :
    TendstoUniformly (fun j x => phase (nuSeq j) (quantizedParameter j f x))
      (fun x => phase nu (f x)) atTop :=
  phase_uniform_return _ f nuSeq nu (quantized_uniform_return f) hnu

theorem fixed_frequency_quantized_return (f : Supertranslation) (nu : ℝ) :
    TendstoUniformly (fun j x => phase nu (quantizedParameter j f x))
      (fun x => phase nu (f x)) atTop :=
  quantized_phase_uniform_return f (fun _ => nu) nu tendsto_const_nhds

/-- Exact stability bill for the conjugated angular kernel. -/
theorem phaseKernel_error (nu mu : ℝ) (f g : Sphere → ℝ) (K : Sphere → Sphere → ℂ)
    (x y : Sphere) :
    ‖phaseKernel nu f K x y-phaseKernel mu g K x y‖ ≤
      ‖K x y‖ * (‖phase nu (f x)-phase mu (g x)‖ +
        ‖phase nu (f y)-phase mu (g y)‖) := by
  have he : phaseKernel nu f K x y-phaseKernel mu g K x y =
      (phase nu (f x)-phase mu (g x))*K x y*conj (phase nu (f y)) +
      phase mu (g x)*K x y*conj (phase nu (f y)-phase mu (g y)) := by
    simp only [phaseKernel,map_sub]
    ring
  rw [he]
  calc
    _ ≤ ‖(phase nu (f x)-phase mu (g x))*K x y*conj (phase nu (f y))‖ +
        ‖phase mu (g x)*K x y*conj (phase nu (f y)-phase mu (g y))‖ := norm_add_le _ _
    _ = _ := by simp only [norm_mul,Complex.norm_conj,phase_norm,mul_one,one_mul]; ring

/-- Uniform bounded-kernel return. A physical finite Gram kernel supplies
its own bound; no physical amplitude is inferred from this estimate. -/
theorem quantized_kernel_uniform_return (f : Supertranslation) (nuSeq : ℕ → ℝ) (nu : ℝ)
    (hnu : Tendsto nuSeq atTop (𝓝 nu)) (K : Sphere → Sphere → ℂ) (B : ℝ)
    (hB : 0 ≤ B) (hK : ∀ x y, ‖K x y‖ ≤ B) :
    TendstoUniformly
      (fun (j : ℕ) (p : Sphere × Sphere) => phaseKernel (nuSeq j) (quantizedParameter j f) K p.1 p.2)
      (fun p => phaseKernel nu f K p.1 p.2) atTop := by
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  let C : ℝ := B+1
  let δ : ℝ := ε/(2*C)
  have hC : 0 < C := by dsimp [C]; linarith
  have hδ : 0 < δ := div_pos hε (mul_pos (by norm_num) hC)
  filter_upwards [Metric.tendstoUniformly_iff.mp
    (quantized_phase_uniform_return f nuSeq nu hnu) δ hδ] with j hj
  intro p
  have hx : ‖phase (nuSeq j) (quantizedParameter j f p.1)-phase nu (f p.1)‖ < δ := by
    simpa only [dist_eq_norm,norm_sub_rev] using hj p.1
  have hy : ‖phase (nuSeq j) (quantizedParameter j f p.2)-phase nu (f p.2)‖ < δ := by
    simpa only [dist_eq_norm,norm_sub_rev] using hj p.2
  have hKC : ‖K p.1 p.2‖ ≤ C := (hK p.1 p.2).trans (by dsimp [C]; linarith)
  have hbudget : C*(δ+δ) = ε := by dsimp [δ]; field_simp [ne_of_gt hC]; ring
  have he : ‖phaseKernel (nuSeq j) (quantizedParameter j f) K p.1 p.2-
      phaseKernel nu f K p.1 p.2‖ < ε := by
    have hbound := phaseKernel_error (nuSeq j) nu (quantizedParameter j f) f K p.1 p.2
    apply hbound.trans_lt
    calc
      _ ≤ C * (‖phase (nuSeq j) (quantizedParameter j f p.1)-phase nu (f p.1)‖ +
          ‖phase (nuSeq j) (quantizedParameter j f p.2)-phase nu (f p.2)‖) :=
        mul_le_mul_of_nonneg_right hKC (add_nonneg (norm_nonneg _) (norm_nonneg _))
      _ < C*(δ+δ) := mul_lt_mul_of_pos_left (add_lt_add hx hy) hC
      _ = ε := hbudget
  simpa only [dist_eq_norm,norm_sub_rev] using he

#print axioms phase
#print axioms phase_norm
#print axioms phase_zero
#print axioms phase_add
#print axioms phase_neg
#print axioms phase_mul_conj
#print axioms phase_sub
#print axioms phase_frequency_swap
#print axioms wave
#print axioms wave_inverse_nullShift
#print axioms signalAction
#print axioms waveSignal
#print axioms waveSignal_inverse_nullShift
#print axioms signalAction_zero
#print axioms signalAction_add
#print axioms signalAction_inverse
#print axioms signalAction_norm
#print axioms phaseKernel
#print axioms phaseKernel_difference
#print axioms phaseKernel_zero
#print axioms phaseKernel_add
#print axioms phaseKernel_inverse
#print axioms phaseKernel_diagonal
#print axioms phaseKernel_norm
#print axioms phaseKernel_hermitian
#print axioms phaseKernel_rotation
#print axioms phase_eq_neg_one_of_mul_eq_pi
#print axioms actual_smooth_kernel_flip
#print axioms actual_smooth_kernel_split
#print axioms phase_lipschitz
#print axioms phase_frequency_parameter_error
#print axioms phase_uniform_return
#print axioms quantized_phase_uniform_return
#print axioms fixed_frequency_quantized_return
#print axioms phaseKernel_error
#print axioms quantized_kernel_uniform_return

end SixBirdsBH.SoftHair.Greybody
