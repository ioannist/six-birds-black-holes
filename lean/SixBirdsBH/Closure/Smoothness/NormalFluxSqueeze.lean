import SixBirdsBH.Closure.Smoothness.NormalFluxThermalMixture
import Mathlib.Probability.Distributions.Gaussian.Real

/-! Appendix J.2(iv). The last receiver uses independent, isotropic parents.
The same area both squeezes the acquired quadrature and enlarges the
conjugate displacement. All dimensions below count the entire native output.
The input KG normalization and the CCR/Weyl realization on the complete
field remain statements about the continuum theory. -/

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.NormalFluxSqueeze
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal InnerProductSpace

/-- The area is fixed before the input. The implementation error is signed. -/
def area (v ν t : ℝ) : ℝ := Real.log (v/ν) / 2 + t
def qVar (v ν t : ℝ) : ℝ := v * Real.exp (2 * area v ν t)
def pVar (v ν t : ℝ) : ℝ := v * Real.exp (-(2 * area v ν t))

theorem quadrature_bounds {v ν t : ℝ} (hv : 1/2 ≤ v) (hν : 0 < ν)
    (ht : |t| ≤ Real.log 2 / 2) :
    (8*ν)⁻¹ ≤ qVar v ν t ∧ pVar v ν t ≤ 2*ν ∧
      qVar v ν t * pVar v ν t = v^2 := by
  have hv0 : 0 < v := by linarith
  have ht' : 1/2 ≤ Real.exp (2*t) := by
    calc
      (1/2 : ℝ) = Real.exp (-(Real.log 2)) := by
        rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith [(abs_le.mp ht).1])
  have he : Real.exp (2 * area v ν t) = v/ν * Real.exp (2*t) := by
    rw [area, mul_add, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0),
        Real.exp_add, Real.exp_log (by positivity)]
  have he0 := Real.exp_pos (2 * area v ν t)
  constructor
  · rw [qVar, he]
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left ht' (sq_nonneg v)]
  constructor
  · rw [pVar, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ he0, he]
    field_simp
    linarith
  · rw [qVar, pVar, Real.exp_neg]
    field_simp

/-- For a fixed finite catalogue, choose d as the largest whole output
dimension, including the readout flags, private registers and ancillas. -/
def noise (d : ℕ) (η : ℝ) : ℝ := min (η/2) (1 / (16 * ((d:ℝ) + 16)))

theorem noise_budget (d : ℕ) {η : ℝ} (hη : 0 < η) :
    0 < noise d η ∧ 2 * noise d η ≤ η ∧
      (d:ℝ) + 16 ≤ (16 * noise d η)⁻¹ := by
  have hn : 0 < noise d η := by unfold noise; positivity
  refine ⟨hn, ?_, ?_⟩
  · have := min_le_left (η/2) (1 / (16 * ((d:ℝ) + 16)))
    unfold noise
    linarith
  · rw [← one_div, le_div_iff₀ (by positivity)]
    have hb : noise d η ≤ 1 / (16 * ((d:ℝ) + 16)) := min_le_right _ _
    nlinarith [(le_div_iff₀ (by positivity)).mp hb]

section Profiles
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def ccr (x y : E) : ℝ := 2 * (⟪x,y⟫_ℂ).im

/-- Apply the continuity estimate to the *actual* integrated labels. -/
theorem ccr_error (x y u v : E) (hn : ccr x y = 1) :
    |ccr u v - 1| ≤
      2 * (‖u-x‖ * ‖y‖ + ‖x‖ * ‖v-y‖ + ‖u-x‖ * ‖v-y‖) := by
  have hi : ccr u v - 1 =
      2 * ((⟪u-x,y⟫_ℂ).im + (⟪x,v-y⟫_ℂ).im + (⟪u-x,v-y⟫_ℂ).im) := by
    rw [← hn]
    simp only [ccr, inner_sub_left, inner_sub_right, Complex.sub_im]
    ring
  have bound (a b : E) : |(⟪a,b⟫_ℂ).im| ≤ ‖a‖ * ‖b‖ :=
    (Complex.abs_im_le_norm _).trans (norm_inner_le_norm _ _)
  rw [hi, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact mul_le_mul_of_nonneg_left
    ((abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add (bound _ _) (bound _ _))) (bound _ _))) (by norm_num)

/-- A positive tolerance exists for both actual profile errors, with no
unit-norm assumption on the two one-particle vectors. -/
def allowance (x y : E) : ℝ := 1 / (4 * (‖x‖ + ‖y‖ + 1))

theorem calibrated_profiles {x y u v : E} (hn : ccr x y = 1)
    (hu : ‖u-x‖ ≤ allowance x y) (hv : ‖v-y‖ ≤ allowance x y) :
    0 < allowance x y ∧
    2 * (‖u-x‖ * ‖y‖ + ‖x‖ * ‖v-y‖ + ‖u-x‖ * ‖v-y‖) ≤ 1/2 ∧
    1/2 ≤ ccr u v := by
  have hd : 0 < allowance x y := by unfold allowance; positivity
  have h1 : allowance x y ≤ 1 := by
    rw [allowance, div_le_iff₀ (by positivity)]
    linarith [norm_nonneg x, norm_nonneg y]
  have h2 : 2 * (‖u-x‖ * ‖y‖ + ‖x‖ * ‖v-y‖ + ‖u-x‖ * ‖v-y‖) ≤ 1/2 := by
    calc
      _ ≤ 2 * (allowance x y * ‖y‖ + ‖x‖ * allowance x y + allowance x y * 1) := by
        gcongr
        exact hv.trans h1
      _ = 1/2 := by
        unfold allowance
        field_simp
        ring
  exact ⟨hd,h2,by linarith [(abs_le.mp ((ccr_error x y u v hn).trans h2)).1]⟩

/-- Include both the actual gains and actual labels. -/
def bank {A : Type*} [Fintype A] (g : A → ℝ) (a : A → E) : E :=
  ∑ i, g i • a i

theorem finite_bank_tolerance {A : Type*} [Fintype A]
    (g : A → ℝ) (a : A → E) {δ : ℝ} (hd : 0 < δ) :
    ∃ r : ℝ, 0 < r ∧ ∀ g' a', dist (g', a') (g,a) < r →
      ‖bank g' a' - bank g a‖ ≤ δ := by
  have h : Continuous (fun p : (A → ℝ) × (A → E) => bank p.1 p.2) := by
    unfold bank
    fun_prop
  obtain ⟨r, hr, hg⟩ := Metric.continuousAt_iff.mp (h.continuousAt (x := (g,a))) δ hd
  refine ⟨r,hr,fun g' a' h' => ?_⟩
  simpa only [dist_eq_norm] using (hg h').le

end Profiles

/-- The quarter turn comes from the signed canonical displacement.
The two actual pulse errors need not agree. -/
def displacement (c : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (Real.sqrt c * z.2, -Real.sqrt c * z.1)

def pairLaw (a b : ℝ) : Measure (ℝ × ℝ) :=
  (gaussianReal 0 a.toNNReal).prod (gaussianReal 0 b.toNNReal)

def splitLaw (N a b : ℝ) : Measure (ℝ × ℝ) :=
  ((gaussianReal 0 N.toNNReal) ∗ (gaussianReal 0 (a-N).toNNReal)).prod
    ((gaussianReal 0 N.toNNReal) ∗ (gaussianReal 0 (b-N).toNNReal))

private theorem scalar_split {N a : ℝ} (hn : 0 ≤ N) (ha : N ≤ a) :
    gaussianReal 0 a.toNNReal =
      gaussianReal 0 N.toNNReal ∗ gaussianReal 0 (a-N).toNNReal := by
  rw [gaussianReal_conv_gaussianReal, add_zero]
  congr 1
  apply NNReal.eq
  simp only [NNReal.coe_add, Real.coe_toNNReal _ hn, Real.coe_toNNReal _ (hn.trans ha),
    Real.coe_toNNReal _ (sub_nonneg.mpr ha)]
  ring

theorem displacement_split {a b c N : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hn : 0 ≤ N) (ha' : N ≤ c*a) (hb' : N ≤ c*b) :
    (pairLaw a b).map (displacement c) = splitLaw N (c*b) (c*a) := by
  let f := fun t => Real.sqrt c * t
  let g := fun t => -Real.sqrt c * t
  have hf : Measurable f := by unfold f; fun_prop
  have hg : Measurable g := by unfold g; fun_prop
  have hmap : displacement c = Prod.map f g ∘ Prod.swap := rfl
  rw [hmap, pairLaw, ← Measure.map_map (hf.prodMap hg) measurable_swap, Measure.prod_swap,
    ← Measure.map_prod_map _ _ hf hg]
  have hmul {x y : ℝ} (hx : x^2 = c) (hy : 0 ≤ y) :
      (gaussianReal 0 y.toNNReal).map (fun t => x*t) = gaussianReal 0 (c*y).toNNReal := by
    rw [gaussianReal_map_const_mul, mul_zero]
    congr 1
    apply NNReal.eq
    simp [Real.toNNReal_of_nonneg hy, Real.toNNReal_of_nonneg (mul_nonneg hc hy), hx]
  rw [show f = (fun t => Real.sqrt c * t) by rfl, show g = (fun t => -Real.sqrt c * t) by rfl,
    hmul (Real.sq_sqrt hc) hb, hmul (by rw [neg_sq, Real.sq_sqrt hc]) ha,
    splitLaw, ← scalar_split hn hb', ← scalar_split hn ha']

def stretch (s : ℝ) (x : ℝ) : ℝ := Real.exp s * x

theorem squeeze_coordinate {v : ℝ} (hv : 0 ≤ v) (s : ℝ) :
    (gaussianReal 0 v.toNNReal).map (stretch s) =
      gaussianReal 0 (v * Real.exp (2*s)).toNNReal := by
  unfold stretch
  rw [gaussianReal_map_const_mul, mul_zero]
  congr 1
  apply NNReal.eq
  rw [NNReal.coe_mul, Real.coe_toNNReal _ hv,
    Real.coe_toNNReal _ (mul_nonneg hv (Real.exp_pos _).le), two_mul, Real.exp_add]
  simp only [NNReal.coe_mk]
  ring

def centralLaw (v₁ v₂ ν t₁ t₂ c : ℝ) : Measure (ℝ × ℝ) :=
  (pairLaw v₁ v₂).map (displacement c ∘
    Prod.map (stretch (area v₁ ν t₁)) (stretch (area v₂ ν t₂)))

theorem parent_pushforward {v₁ v₂ : ℝ} (hv₁ : 0 ≤ v₁) (hv₂ : 0 ≤ v₂)
    (ν t₁ t₂ c : ℝ) :
    centralLaw v₁ v₂ ν t₁ t₂ c =
      (pairLaw (qVar v₁ ν t₁) (qVar v₂ ν t₂)).map (displacement c) := by
  have hm (s : ℝ) : Measurable (stretch s) := by unfold stretch; fun_prop
  have hd : Measurable (displacement c) := by unfold displacement; fun_prop
  rw [centralLaw, ← Measure.map_map hd ((hm _).prodMap (hm _)), pairLaw,
    ← Measure.map_prod_map _ _ (hm _) (hm _), squeeze_coordinate hv₁, squeeze_coordinate hv₂]
  rfl

/-- One calibration meets both the acquisition error and output-size demands.
The dimension is fixed first. The minimum uses the actual, possibly unequal,
central coordinate variances. -/
theorem last_receiver {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {x y u w : E} (hn : ccr x y = 1)
    (hu : ‖u-x‖ ≤ allowance x y) (hw : ‖w-y‖ ≤ allowance x y)
    (d : ℕ) {η v₁ v₂ t₁ t₂ : ℝ} (hη : 0 < η) (h₁ : 1/2 ≤ v₁) (h₂ : 1/2 ≤ v₂)
    (ht₁ : |t₁| ≤ Real.log 2 / 2) (ht₂ : |t₂| ≤ Real.log 2 / 2) :
    let ν := noise d η
    let a := qVar v₁ ν t₁
    let b := qVar v₂ ν t₂
    let c := ccr u w
    let N := c * min a b
    pVar v₁ ν t₁ ≤ η ∧ pVar v₂ ν t₂ ≤ η ∧
    (d:ℝ) + 16 ≤ N ∧ N ≤ c*b ∧ N ≤ c*a ∧
    (pairLaw a b).map (displacement c) = splitLaw N (c*b) (c*a) := by
  intro ν a b c N
  obtain ⟨hν, hp, hnq⟩ := noise_budget d hη
  obtain ⟨ha, hp₁, _⟩ := quadrature_bounds h₁ hν ht₁
  obtain ⟨hb, hp₂, _⟩ := quadrature_bounds h₂ hν ht₂
  have hc : 1/2 ≤ c := (calibrated_profiles hn hu hw).2.2
  have hc0 : 0 ≤ c := by linarith
  have hq : 0 ≤ (8 * noise d η)⁻¹ := by positivity
  have hN : (d:ℝ) + 16 ≤ N := calc
    _ ≤ (16 * noise d η)⁻¹ := hnq
    _ = (1/2) * (8 * noise d η)⁻¹ := by field_simp; norm_num
    _ ≤ _ := mul_le_mul hc (le_min ha hb) hq hc0
  have ha' : N ≤ c*a := mul_le_mul_of_nonneg_left (min_le_left _ _) hc0
  have hb' : N ≤ c*b := mul_le_mul_of_nonneg_left (min_le_right _ _) hc0
  exact ⟨hp₁.trans hp, hp₂.trans hp, hN, hb', ha',
    displacement_split (hq.trans ha) (hq.trans hb) hc0 (le_trans (by positivity) hN) ha' hb'⟩

open SixBirdsQGGR NormalFlux NormalFluxThermalMixture

/-- All flags and ancillas belong to J. -/
theorem native_entropy_cap {J : Type*} [Fintype J] [DecidableEq J] [Nonempty J]
    (ρ : Density J) : vnEntropyBits ρ ≤ Real.log (Fintype.card J : ℝ) / Real.log 2 := by
  let d : ℝ := Fintype.card J
  let p := ρ.positive.1.eigenvalues
  have hd : 0 < d := Nat.cast_pos.mpr Fintype.card_pos
  have hsum : ∑ i, p i = 1 := by
    have ht := congrArg Complex.re ρ.positive.1.trace_eq_sum_eigenvalues
    rw [ρ.trace_one, Complex.one_re] at ht
    simpa only [Complex.re_sum, Complex.ofReal_re] using ht.symm
  have hterm (i : J) : Real.negMulLog (p i) - p i * Real.log d ≤ d⁻¹ - p i := by
    rcases (ρ.positive.eigenvalues_nonneg i).eq_or_lt with h | h
    · change 0 = p i at h
      simpa [← h] using inv_nonneg.mpr hd.le
    · change 0 < p i at h
      have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr (mul_pos hd h))
      rw [Real.log_inv, Real.log_mul hd.ne' h.ne'] at hl
      calc
        _ = p i * (-(Real.log d + Real.log (p i))) := by unfold Real.negMulLog; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hl h.le
        _ = d⁻¹ - p i := by field_simp
  have hh := Finset.sum_le_sum (s := Finset.univ) fun i _ => hterm i
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hh
  change _ ≤ d * d⁻¹ - 1 at hh
  rw [mul_inv_cancel₀ hd.ne', sub_self, sub_nonpos] at hh
  exact div_le_div_of_nonneg_right hh (Real.log_nonneg (by norm_num))

/-- Conditional number weight before evaluating the radial integral. -/
def radial (N : ℝ) (k : ℕ) : ℝ :=
  ∫ x in Set.Ioi (0 : ℝ), ((N-1)⁻¹ * Real.exp (-x/(N-1))) *
    (Real.exp (-x) * x^k / (k.factorial : ℝ))

theorem radial_eval {N : ℝ} (hn : 1 < N) (k : ℕ) :
    radial N k = N⁻¹ * ((N-1)/N)^k := by
  simpa only [radial, sub_add_cancel] using thermal_radial_weight (sub_pos.mpr hn) k

/-- The continuum datum is the normal Weyl disintegration, evaluated on
the actual output eigenvectors for any independent isotropic component.
The pair law is the unsplit pushforward of the physical central controls.
All residual displacements, correlations and other modes stay in the
conditional spectrum and coordinates. There is no operator-norm input. -/
def WeylDisintegration {I : Type*} (law : Measure (ℝ × ℝ)) (p : I → ℝ) : Prop :=
  ∀ N a b : ℝ, 1 < N → N ≤ a → N ≤ b → law = splitLaw N a b →
    ∃ (Z J : Type) (_ : MeasurableSpace Z) (μ : Measure Z)
      (rest : Z → J → ℝ≥0∞) (coord : I → Z → ℕ × J → ℝ≥0∞),
      (∫⁻ z, ∑' j, rest z j ∂μ) = 1 ∧ (∀ i z, ∑' j, coord i z j = 1) ∧
      ∀ i, ENNReal.ofReal (p i) = ∫⁻ z, ∑' j : ℕ × J,
        ENNReal.ofReal (radial N j.1) * rest z j.2 * coord i z j ∂μ

/-- Joint return at the terminal field-OFF cut, with entropy in bits.
It also yields a bound on every eigenvalue of the whole correlated field. -/
theorem terminal_entropy {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {x y u w : E} (hn : ccr x y = 1)
    (hu : ‖u-x‖ ≤ allowance x y) (hw : ‖w-y‖ ≤ allowance x y)
    {J : Type*} [Fintype J] [DecidableEq J] [Nonempty J] (ρ : Density J)
    {d : ℕ} (hd : Fintype.card J ≤ d)
    {η v₁ v₂ t₁ t₂ : ℝ} (hη : 0 < η) (h₁ : 1/2 ≤ v₁) (h₂ : 1/2 ≤ v₂)
    (ht₁ : |t₁| ≤ Real.log 2 / 2) (ht₂ : |t₂| ≤ Real.log 2 / 2)
    {I : Type*} (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) (hprob : HasSum p 1)
    (hfield : WeylDisintegration
      (centralLaw v₁ v₂ (noise d η) t₁ t₂ (ccr u w)) p) :
    let ν := noise d η
    let N := ccr u w * min (qVar v₁ ν t₁) (qVar v₂ ν t₂)
    pVar v₁ ν t₁ ≤ η ∧ pVar v₂ ν t₂ ≤ η ∧
    (∀ i, p i ≤ N⁻¹) ∧
    vnEntropyBits ρ ≤ Real.log (Fintype.card J : ℝ) / Real.log 2 ∧
    Real.log (Fintype.card J : ℝ) / Real.log 2 < Real.log N / Real.log 2 ∧
    ENNReal.ofReal (Real.log N / Real.log 2) ≤
      (∑' i, ENNReal.ofReal (Real.negMulLog (p i))) / ENNReal.ofReal (Real.log 2) := by
  intro ν N
  rw [parent_pushforward (by linarith : 0 ≤ v₁) (by linarith : 0 ≤ v₂)] at hfield
  obtain ⟨hp₁,hp₂,hN,hb,ha,hlaw⟩ := last_receiver hn hu hw d hη h₁ h₂ ht₁ ht₂
  have hc : (Fintype.card J : ℝ) ≤ d := by exact_mod_cast hd
  have hcard : (0:ℝ) < Fintype.card J := Nat.cast_pos.mpr Fintype.card_pos
  have hN' : 1 < N := by change (d:ℝ) + 16 ≤ N at hN; linarith
  have hN1 := hN'.le
  have hlt : (Fintype.card J : ℝ) < N := by change (d:ℝ) + 16 ≤ N at hN; linarith
  obtain ⟨Z,K,m,μ,rest,coord,htr,hunit,hs⟩ := hfield N _ _ hN' hb ha hlaw
  simp only [radial_eval hN'] at hs
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨hp₁,hp₂,?_,native_entropy_cap ρ,
    div_lt_div_of_pos_right (Real.log_lt_log hcard hlt) hlog,?_⟩
  · intro i
    have h := displaced_mixture_ceiling μ hN1 rest (coord i) htr (hunit i)
    rw [← hs i] at h
    exact (ENNReal.ofReal_le_ofReal_iff (inv_nonneg.mpr (by linarith))).mp h
  · rw [ENNReal.ofReal_div_of_pos hlog]
    exact ENNReal.div_le_div_right (field_off_mixture_entropy μ hN1 p hp hprob
      rest coord htr hunit hs) _

/-- A common open accuracy window for both installed banks. The centre
itself and every sufficiently accurate finite implementation qualify. -/
theorem joint_bank_window {E A B : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [Fintype A] [Fintype B] (g : A → ℝ) (a : A → E) (h : B → ℝ) (b : B → E)
    (hn : ccr (bank g a) (bank h b) = 1) :
    let δ := allowance (bank g a) (bank h b)
    ∃ r : ℝ, 0 < r ∧ ∀ g' a' h' b',
      dist (g', a') (g,a) < r → dist (h', b') (h,b) < r →
      ‖bank g' a' - bank g a‖ ≤ δ ∧ ‖bank h' b' - bank h b‖ ≤ δ ∧
      1/2 ≤ ccr (bank g' a') (bank h' b') := by
  intro δ
  have hd : 0 < δ := by unfold δ allowance; positivity
  obtain ⟨r, hr, hp⟩ := finite_bank_tolerance g a hd
  obtain ⟨s, hs, hq⟩ := finite_bank_tolerance h b hd
  refine ⟨min r s, lt_min hr hs, fun g' a' h' b' hu hw => ?_⟩
  have hx := hp g' a' (lt_of_lt_of_le hu (min_le_left _ _))
  have hy := hq h' b' (lt_of_lt_of_le hw (min_le_right _ _))
  exact ⟨hx,hy,(calibrated_profiles hn hx hy).2.2⟩

/-- In a finite menu the dimension cap is computed on the complete basis
of each possible output, independently of the input and setting drawn. -/
theorem menu_capacity {M : Type*} [Fintype M] (J : M → Type*)
    [∀ m, Fintype (J m)] (m : M) :
    Fintype.card (J m) ≤ Finset.univ.sup (fun i => Fintype.card (J i)) :=
  Finset.le_sup (f := fun i => Fintype.card (J i)) (Finset.mem_univ m)

#print axioms joint_bank_window
#print axioms menu_capacity
#print axioms squeeze_coordinate
#print axioms parent_pushforward
#print axioms last_receiver
#print axioms native_entropy_cap
#print axioms radial_eval
#print axioms terminal_entropy

#print axioms quadrature_bounds
#print axioms noise_budget
#print axioms ccr_error
#print axioms calibrated_profiles
#print axioms finite_bank_tolerance
#print axioms displacement_split

end SixBirdsBH.Closure.Smoothness.NormalFluxSqueeze
