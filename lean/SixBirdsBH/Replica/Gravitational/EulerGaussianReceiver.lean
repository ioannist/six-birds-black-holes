import SixBirdsBH.Replica.Gravitational.CanonicalFormationBall
import SixBirdsBH.Replica.Gravitational.JtEowEulerQuotient

/-! The fixed eight-packet Euler receiver. Its formed expectation uses one
physical 8×10 weighted Gaussian matrix and the before-input Gram cuts.
All bounds below are uniform over bounded measured receiving tests. -/
noncomputable section
namespace SixBirdsBH.Replica.Gravitational.EulerGaussianReceiver
open MeasureTheory Set Matrix CanonicalFormationBall JtDysonAndEnsembleReturn
open JtEowEulerQuotient
open scoped ENNReal

abbrev Rows := Fin 8
abbrev Cols := Fin 8 ⊕ Fin 2
abbrev Draw := Coeff (Rows × Cols)
abbrev Physical := Matrix Rows Cols ℂ
local instance : MeasurableSpace Physical := borel _
local instance : BorelSpace Physical := ⟨rfl⟩
local instance : IsProbabilityMeasure (vecGaussian (Rows × Cols)) := isProbabilityMeasure_vecGaussian _

def numerator (g T : ℝ) (Φ : Physical → ℝ) (r : Rows → ℝ) :=
  ∫ x in formation r g T, Φ (weighted r x) ∂vecGaussian (Rows × Cols)

def denominator (g T : ℝ) (r : Rows → ℝ) :=
  cutProbability (J:=Rows) (K:=Fin 2) r g T

private theorem weighted_meas : Measurable (fun p : (Rows → ℝ) × Draw => weighted p.1 p.2) := by
  apply Continuous.measurable
  apply continuous_matrix
  intro i j
  exact (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp
    ((continuous_apply i).comp continuous_fst))).mul ((PiLp.continuous_apply 2 _ (i,j)).comp continuous_snd)

theorem measured_receiver (g T : ℝ) (Φ : Physical → ℝ) (hm : Measurable Φ)
    (hΦ : ∀ X, |Φ X| ≤ 1) :
    Measurable (numerator g T Φ) ∧ Measurable (denominator g T) ∧ ∀ r,
      |numerator g T Φ r| ≤ denominator g T r ∧ 0 ≤ denominator g T r ∧ denominator g T r ≤ 1 := by
  let γ := vecGaussian (Rows × Cols)
  have he := (formation_closed (I:=Rows) (J:=Rows) (K:=Fin 2) g T).measurableSet
  have hn := ((hm.comp weighted_meas).indicator he).stronglyMeasurable.integral_prod_right' (ν:=γ)
  refine ⟨?_, measurable_cutProbability _ _, ?_⟩
  · have eqn : numerator g T Φ = fun r => ∫ x : Draw,
        ({p : (Rows → ℝ) × Draw | p.2 ∈ formation p.1 g T}.indicator
        (fun p => Φ (weighted p.1 p.2))) (r,x) ∂γ := by
      funext r
      change ∫ x in formation r g T, Φ (weighted r x) ∂γ =
        ∫ x, (formation r g T).indicator (fun z => Φ (weighted r z)) x ∂γ
      exact (integral_indicator ((measurable_const (a:=r)).prodMk measurable_id he) (f:=_)).symm
    rw [eqn]
    exact hn.measurable
  · intro r
    have hu : denominator g T r ≤ 1 := by
      change (γ _).toReal ≤ 1
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ:=γ) (s:=formation r g T))
    refine ⟨?_, ENNReal.toReal_nonneg, hu⟩
    change |∫ x in formation r g T, Φ (weighted r x) ∂γ| ≤ (γ _).toReal
    have h := norm_setIntegral_le_of_norm_le_const (μ:=γ) (s:=formation r g T) (C:=1) (f:=fun z : Draw => Φ (weighted r z))
      (measure_ne_top _ _).lt_top (fun x _ => by simpa [Real.norm_eq_abs] using hΦ (weighted r x))
    simpa [Real.norm_eq_abs, Measure.real] using h

/-- The nominal and entire Taylor-ball denominator floors are proved for
this apparatus, before the choice of spectral source or κ. -/
theorem uniform_taylor_ball_floor {g T : ℝ} (hg : 0 < g) (hT : 20*g < T) :
    ∃ d : ℝ, 0 < d ∧ d ≤ denominator g T (fun _ => 1) ∧
      ∀ r, (∑ i : Rows, |r i - 1|) ≤ 1/2 → (3/4:ℝ)*d ≤ denominator g T r := by
  let δ := min (Real.sqrt (2*g)-Real.sqrt g) (Real.sqrt T-Real.sqrt (2*g*10)) /
    (2*Real.sqrt (3/2))
  let d := Real.exp (-(Real.sqrt ((2*g*10)/(1/2))+δ)^2) * δ^160 / (Nat.factorial 80 : ℕ)
  let e : Fin 2 ↪ Rows := Fin.castLEEmb (by decide)
  have hf (r : Rows → ℝ) (hr : ∀ i, 1/2 ≤ r i ∧ r i ≤ 3/2) :
      0 < d ∧ d ≤ denominator g T r := by
    have h := conditional_formation_mass e (l:=1/2) (u:=3/2) (by norm_num) (by norm_num) hg hr
      (show 2*g*Fintype.card (Rows ⊕ Fin 2) < T by simpa [Rows] using (show 2*g*10<T by linarith))
    change 0 < d ∧ ENNReal.ofReal d ≤ vecGaussian (Rows × Cols) (formation r g T) at h
    refine ⟨h.1, ?_⟩
    simpa [denominator,cutProbability,ENNReal.toReal_ofReal h.1.le] using
      ENNReal.toReal_mono (measure_ne_top _ _) h.2
  obtain ⟨hp, hl⟩ := hf (fun _ => 1) (fun _ => by norm_num)
  refine ⟨d,hp,hl,fun r h => ?_⟩
  have box (i : Rows) : 1/2 ≤ r i ∧ r i ≤ 3/2 := by
    have := (Finset.single_le_sum (f:=fun i => |r i - 1|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)).trans h
    have hh := abs_le.mp this
    constructor <;> linarith
  linarith [(hf r box).2]

/-- The probability and receiver integral in the Euler quotient are both
integrable on *any* of its spectral laws, including at a singular draw. -/
theorem source_integrals {W : Type*} [MeasurableSpace W] (μ : Measure W) [IsProbabilityMeasure μ]
    (r : W → Rows → ℝ) (hr : Measurable r) (g T : ℝ) (Φ : Physical → ℝ)
    (hm : Measurable Φ) (hb : ∀ X, |Φ X| ≤ 1) :
    Integrable (fun w => numerator g T Φ (r w)) μ ∧ Integrable (fun w => denominator g T (r w)) μ ∧
      ∀ w, |numerator g T Φ (r w)| ≤ denominator g T (r w) := by
  obtain ⟨hn,hd,h⟩ := measured_receiver g T Φ hm hb
  refine ⟨Integrable.of_bound (hn.comp hr).aestronglyMeasurable 1 ?_,
    Integrable.of_bound (hd.comp hr).aestronglyMeasurable 1 ?_, fun w => (h (r w)).1⟩
  · exact ae_of_all _ fun w => (Real.norm_eq_abs _).trans_le ((h _).1.trans (h _).2.2)
  · exact ae_of_all _ fun w => by simpa [Real.norm_eq_abs,abs_of_nonneg (h _).2.1] using (h (r w)).2.2

section Tail
variable {I : Type*} [Fintype I]

/-- The eighth moment of the original packet deviation norm pays integrability
of every mixed monomial of order at most eight, including repeated indices. -/
theorem packet_moment_integrability {W : Type*} [MeasurableSpace W]
    (μ : Measure W) [IsProbabilityMeasure μ] (Δ : W → I → ℝ)
    (hx : ∀ i, Measurable (fun w => Δ w i))
    (hi : Integrable (fun w => (∑ i, |Δ w i|)^8) μ) :
    Integrable (fun w => (∑ i, |Δ w i|)^4) μ ∧ ∀ (n : ℕ), n ≤ 8 → ∀ indices : Fin n → I,
      Integrable (fun w => ∏ j, Δ w (indices j)) μ := by
  let ρ := fun w => ∑ i, |Δ w i|
  have hnon (w) : 0 ≤ ρ w := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have bound (w) (n : ℕ) (hn : n ≤ 8) : ρ w ^ n ≤ 1 + ρ w ^ 8 := by
    rcases le_total (ρ w) 1 with h|h
    · exact (pow_le_one₀ (hnon w) h).trans (le_add_of_nonneg_right (pow_nonneg (hnon _) _))
    · exact (pow_le_pow_right₀ h hn).trans (le_add_of_nonneg_left zero_le_one)
  have hj : Integrable (fun w => 1 + ρ w ^ 8) μ := (integrable_const 1).add hi
  constructor
  · apply hj.mono' (by fun_prop)
    refine ae_of_all _ fun w => ?_
    change ‖ρ w ^ 4‖ ≤ 1 + ρ w ^ 8
    rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (hnon w) 4)]
    exact bound w 4 (by decide)
  · intro n hn indices
    apply hj.mono' (by fun_prop)
    refine ae_of_all _ fun w => ?_
    rw [Real.norm_eq_abs,Finset.abs_prod]
    refine le_trans (Finset.prod_le_prod (fun _ _ => abs_nonneg _) (fun j _ =>
      Finset.single_le_sum (f:=fun i => |Δ w i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ (indices j)))) ?_
    simpa [ρ] using bound w n hn

private theorem sum_bound (f c : I → ℝ) (Q : ℝ) (h : ∀ i, |f i| ≤ c i * Q) :
    |∑ i, f i| ≤ (∑ i, c i) * Q := by
  rw [Finset.sum_mul]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun i _ => h i))

def jetBill (v : ℝ) (g : I → ℝ) (H : I → I → ℝ) (T : I → I → I → ℝ) :=
  1 + |v| + (∑ i, |g i|) + (∑ i, ∑ j, |H i j|) + (∑ i, ∑ j, ∑ k, |T i j k|)

private theorem cubic_error (f v : ℝ) (g : I → ℝ) (H : I → I → ℝ) (T : I → I → I → ℝ)
    (x : I → ℝ) {ρ : ℝ} (hf : |f| ≤ 1) (hx : ∀ i, |x i| ≤ ρ) :
    (f-cubicTaylorPoly v g H T x)^2 ≤ (jetBill v g H T)^2 * (1 + ρ^8) := by
  let Q := max 1 ρ
  have hq : 1 ≤ Q := le_max_left _ _
  have hxq (i : I) := (hx i).trans (le_max_right 1 ρ)
  have h1 : 1 ≤ Q^3 := one_le_pow₀ hq
  have h13 : Q ≤ Q^3 := by simpa using pow_le_pow_right₀ hq (show 1 ≤ 3 by decide)
  have h23 : Q^2 ≤ Q^3 := pow_le_pow_right₀ hq (by decide)
  have hlin := sum_bound (fun i => g i * x i) (fun i => |g i|) (Q^3)
    (fun i => (abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left ((hxq i).trans h13) (abs_nonneg _)))
  have hp (i j : I) : |x i*x j| ≤ Q^2 := by
    rw [abs_mul, sq]; exact mul_le_mul (hxq i) (hxq j) (abs_nonneg _) (by linarith)
  have hquad := sum_bound _ _ (Q^3) (fun i => sum_bound (fun j => H i j * (x i * x j))
    (fun j => |H i j|) _ (fun j => (abs_mul _ _).trans_le
      (mul_le_mul_of_nonneg_left ((hp i j).trans h23) (abs_nonneg _))))
  have hcube := sum_bound _ _ (Q^3) (fun i => sum_bound _ _ _ (fun j => sum_bound
    (fun k => T i j k * (x i * x j * x k)) (fun k => |T i j k|) _ (fun k => by
      rw [abs_mul]; apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      rw [abs_mul,pow_succ]; exact mul_le_mul (hp _ _) (hxq _) (abs_nonneg _) (sq_nonneg _))))
  have hab : |f-cubicTaylorPoly v g H T x| ≤ jetBill v g H T * Q^3 := by
    unfold cubicTaylorPoly jetBill

    have hh' : ∀ a b c d : ℝ, |a+b+c+d| ≤ |a|+|b|+|c|+|d| := fun a b c d => by
      linarith [abs_add_le a b, abs_add_le (a+b) c, abs_add_le (a+b+c) d]
    specialize hh' v (∑ i, g i*x i) (1/2 * (∑ i, ∑ j, H i j*(x i*x j)))
      (1/6 * (∑ i, ∑ j, ∑ k, T i j k*(x i*x j*x k)))
    rw [abs_mul,abs_mul] at hh'
    norm_num at hh'
    have hv : |v| ≤ |v| * Q^3 := le_mul_of_one_le_right (abs_nonneg _) h1
    have h2 := abs_nonneg (∑ i, ∑ j, H i j*(x i*x j))
    have h3 := abs_nonneg (∑ i, ∑ j, ∑ k, T i j k*(x i*x j*x k))
    linarith [show |f - (v + (∑ i, g i*x i) + 1/2 * (∑ i, ∑ j, H i j*(x i*x j)) +
      1/6 * (∑ i, ∑ j, ∑ k, T i j k*(x i*x j*x k)))| ≤ |f| + _ from (by simpa only [Real.norm_eq_abs] using norm_sub_le f _)]
  have hqq : Q^6 ≤ 1+ρ^8 := by
    rcases le_total ρ 1 with h|h
    · simp [Q,max_eq_left h]; positivity
    · have h68 := pow_le_pow_right₀ h (show 6 ≤ 8 by decide)
      rw [show Q=ρ from max_eq_right h]; linarith
  calc (f-cubicTaylorPoly v g H T x)^2 ≤ (jetBill v g H T * Q^3)^2 := by
         simpa using pow_le_pow_left₀ (abs_nonneg _) hab 2
       _ = (jetBill v g H T)^2 * Q^6 := by ring
       _ ≤ _ := mul_le_mul_of_nonneg_left hqq (sq_nonneg _)

/-- Both actual Euler tail and error-integrability obligations follow from
the one eighth moment on the old source, for fixed numerator or denominator
jet coefficients. This does not differentiate the receiving instrument. -/
theorem original_taylor_tail {W : Type*} [MeasurableSpace W] (μ : Measure W) [IsProbabilityMeasure μ]
    (f : W → ℝ) (Δ : W → I → ℝ) (u : ℝ) (g : I → ℝ) (H : I → I → ℝ) (T : I → I → I → ℝ)
    (hm : Measurable f) (hf : ∀ w, |f w| ≤ 1) (hx : ∀ i, Measurable (fun w => Δ w i))
    {C : ℝ} (hC : 0 ≤ C)
    (hi : Integrable (fun w => (∑ i, |Δ w i|)^8) μ)
    (h8 : ∫ w, (∑ i, |Δ w i|)^8 ∂μ ≤ C) :
    let err := fun w => (f w-cubicTaylorPoly u g H T (Δ w))^2
    Integrable err μ ∧ ∫ w, err w ∂μ ≤ (jetBill u g H T * Real.sqrt (1+C))^2 := by
  intro err
  let B := jetBill u g H T
  have h (w : W) : err w ≤ B^2 * (1+(∑ i, |Δ w i|)^8) :=
    cubic_error _ _ _ _ _ _ (hf w) (fun i => Finset.single_le_sum (fun j _ => abs_nonneg (Δ w j))
      (Finset.mem_univ i))
  have herr (w : W) : 0 ≤ err w := sq_nonneg _
  have hj : Integrable (fun w => B^2 * (1+(∑ i, |Δ w i|)^8)) μ := (integrable_const 1 |>.add hi).const_mul _
  have he : Measurable err := by dsimp [err,cubicTaylorPoly]; fun_prop
  have hI : Integrable err μ := hj.mono' he.aestronglyMeasurable (ae_of_all _ fun w => by
    rw [Real.norm_eq_abs,abs_of_nonneg (herr w)]
    exact h w)
  refine ⟨hI,(integral_mono hI hj h).trans ?_⟩
  rw [integral_const_mul, integral_add (integrable_const _) hi, integral_const, probReal_univ,
    one_smul, mul_pow,Real.sq_sqrt (by linarith)]
  exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)

end Tail
#print axioms source_integrals
#print axioms packet_moment_integrability
#print axioms original_taylor_tail
#print axioms measured_receiver
#print axioms uniform_taylor_ball_floor
end SixBirdsBH.Replica.Gravitational.EulerGaussianReceiver
