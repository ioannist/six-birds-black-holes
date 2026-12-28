import SixBirdsBH.Replica.Gravitational.BohrRawPotential
import SixBirdsBH.Replica.Gravitational.BohrRawQEdge
import SixBirdsBH.Replica.Gravitational.BohrAnnularAmplitude
import SixBirdsBH.Replica.Gravitational.BohrLatentModePrice

/-! Spatial prices for the literal Ward modes of the original wall.
The Chebyshev recurrence is used in its cancellation-preserving form. -/
noncomputable section
open Polynomial Polynomial.Chebyshev Set Real

namespace SixBirdsBH.Replica.Gravitational

private theorem cheb_T_exp {θ x : ℝ} (hθ : 0 ≤ θ) (hx : |x| ≤ cosh θ) (n : ℕ) :
    |(T ℝ (n : ℤ)).eval x| ≤ exp (n*θ) := by
  by_cases hs : |x| ≤ 1
  · exact (abs_eval_T_real_le_one _ hs).trans (one_le_exp (by positivity))
  have h₁ : 1 ≤ |x| := (lt_of_not_ge hs).le
  have hAbs : |(T ℝ (n : ℤ)).eval x| = |(T ℝ (n : ℤ)).eval (|x|)| := by
    rcases le_or_gt 0 x with hp | hn
    · rw [abs_of_nonneg hp]
    · rw [abs_of_neg hn, T_eval_neg, abs_mul, abs_unit_intCast, one_mul]
  have hArc : arcosh |x| ≤ θ := by
    have hmono := strictMonoOn_arcosh.monotoneOn
      (zero_lt_one.trans_le h₁) (zero_lt_one.trans_le (one_le_cosh θ)) hx
    rwa [arcosh_cosh hθ] at hmono
  have hArc₀ : 0 ≤ arcosh |x| := arcosh_nonneg h₁
  rw [hAbs, ← cosh_arcosh h₁, T_real_cosh, Int.cast_natCast,
    abs_of_nonneg (zero_le_one.trans (one_le_cosh _))]
  calc
    _ ≤ cosh (n*θ) := by
      apply cosh_le_cosh.mpr
      rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hArc₀),
        abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hθ)]
      exact mul_le_mul_of_nonneg_left hArc (Nat.cast_nonneg _)
    _ ≤ _ := by
      rw [cosh_eq]
      have hneg : -(n*θ) ≤ n*θ := by linarith [mul_nonneg (Nat.cast_nonneg n) hθ]
      linarith [exp_le_exp.mpr hneg]

private theorem cheb_U_add_two (n : ℕ) :
    U ℝ ((n : ℤ)+2) = 2*T ℝ ((n : ℤ)+2) + U ℝ (n : ℤ) := by
  rw [U_add_two, T_eq_X_mul_U_sub_U]
  ring

private theorem cheb_U_exp {θ x : ℝ} (hθ : 0 ≤ θ) (hx : |x| ≤ cosh θ) (n : ℕ) :
    |(U ℝ (n : ℤ)).eval x| ≤ (n+1 : ℝ)*exp (n*θ) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one =>
    have hU : U ℝ (1 : ℤ) = 2*T ℝ (1 : ℤ) := by simp
    rw [show (↑(1 : ℕ) : ℤ) = 1 by norm_num, hU, eval_mul, show (2 : ℝ[X]).eval x = 2 by simp,
      abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    convert mul_le_mul_of_nonneg_left (cheb_T_exp hθ hx 1) (by norm_num : (0 : ℝ) ≤ 2)
      using 1
    norm_num
  | more n hn _ =>
    have he : exp ((n : ℝ)*θ) ≤ exp ((n+2 : ℝ)*θ) :=
      exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) hθ)
    rw [Nat.cast_add, Nat.cast_ofNat, cheb_U_add_two, eval_add, eval_mul,
      show (2 : ℝ[X]).eval x = 2 by simp]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have hT := cheb_T_exp hθ hx (n+2)
    push_cast at hT ⊢
    linarith [mul_le_mul_of_nonneg_left hT (by norm_num : (0:ℝ) ≤ 2),
      hn.trans (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (n+1 : ℝ)))]

private theorem cheb_derivative_U_exp {θ x : ℝ} (hθ : 0 ≤ θ) (hx : |x| ≤ cosh θ) (n : ℕ) :
    |((U ℝ (n : ℤ)).derivative).eval x| ≤ 2*(n+1 : ℝ)^3*exp (n*θ) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one =>
    have hpos : 1 ≤ exp θ := one_le_exp hθ
    norm_num [U_one]
    linarith
  | more n hn _ =>
    have he : exp ((n : ℝ)*θ) ≤ exp ((n+2 : ℝ)*θ) :=
      exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) hθ)
    have he₁ : exp ((n+1 : ℝ)*θ) ≤ exp ((n+2 : ℝ)*θ) :=
      exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) hθ)
    have hu := cheb_U_exp hθ hx (n+1)
    push_cast at hu
    have hn' := hn.trans (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 2*(n+1 : ℝ)^3))
    have hu' := hu.trans (mul_le_mul_of_nonneg_left he₁
      (by positivity : 0 ≤ (n+1+1 : ℝ)))
    rw [Nat.cast_add, Nat.cast_ofNat, cheb_U_add_two, derivative_add, derivative_mul,
      derivative_ofNat, zero_mul, zero_add, T_derivative_eq_U, eval_add, eval_mul, eval_mul,
      show (2 : ℝ[X]).eval x = 2 by simp, eval_intCast,
      show (n : ℤ)+2-1 = ↑(n+1) by push_cast; ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
      abs_of_nonneg (by push_cast; positivity : (0 : ℝ) ≤ ↑((n : ℤ)+2))]
    push_cast at hu' ⊢
    have hu'' : |(U ℝ ((n : ℤ)+1)).eval x| ≤ (n+2 : ℝ)*exp ((n+2 : ℝ)*θ) := by
      simpa only [show (n:ℝ)+1+1 = n+2 by ring] using hu'
    have h₀ : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
    have h₁ : 2*((n+2 : ℝ)*(n+2)+(n+1)^3) ≤ 2*(n+2+1 : ℝ)^3 := by
      nlinarith [sq_nonneg (n:ℝ)]
    calc
      2*((n+2 : ℝ)*|(U ℝ ((n : ℤ)+1)).eval x|) + |((U ℝ (n : ℤ)).derivative).eval x|
        ≤ 2*((n+2 : ℝ)*((n+2)*exp ((n+2 : ℝ)*θ))) +
          2*(n+1 : ℝ)^3*exp ((n+2 : ℝ)*θ) :=
        add_le_add (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hu'' (by positivity)) (by norm_num)) hn'
      _ = 2*((n+2 : ℝ)*(n+2)+(n+1)^3)*exp ((n+2 : ℝ)*θ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h₁ (exp_pos _).le

def bohrWardTraceMode (lam : ℝ) (m : ℕ) (x : ℝ) : ℝ :=
  (T ℝ ((m : ℤ)+1)).eval (x/bohrRawRadius lam)

def bohrWardMode (lam : ℝ) (m : ℕ) (x : ℝ) : ℝ :=
  (4/((m+1 : ℝ)*bohrRawRadius lam)) *
    ((U ℝ (m : ℤ)).eval (x/bohrRawRadius lam) * (bohrRawQProfile lam x)⁻¹)

private def oldWardRadius (lam : ℝ) : ℝ :=
  bohrRawWallScale (canonicalHeatQ lam)*bohrRawWallFactor (canonicalHeatQ lam)

/-- The clipping level uses the supremum of the actual trace-mode
derivative on the old wall. -/
def bohrWardModeClipPrice (lam : ℝ) (m : ℕ) : ℝ :=
  1 + sSup ((fun x => |deriv (bohrWardTraceMode lam m) x|) ''
    Icc (-oldWardRadius lam) (oldWardRadius lam))

set_option maxHeartbeats 1500000 in
/-- The trace price and both Ward envelopes hold on a common enlarged
interval. Its radius remains strictly below the first exterior zero. -/
theorem bohr_ward_native_envelopes {lam : ℝ} (h : 0 < lam) :
    ∃ R C₀ C₁ CL : ℝ, oldWardRadius lam < R ∧ 0 ≤ C₀ ∧ 0 ≤ C₁ ∧ 0 ≤ CL ∧
      (∀ m, 0 ≤ bohrWardModeClipPrice lam m ∧ bohrWardModeClipPrice lam m ≤
        CL*(m+1 : ℝ)^2*exp (lam/2*(m+1 : ℝ))) ∧
      (∀ m x, x ∈ Ioo (-R) R →
        HasDerivAt (bohrWardMode lam m) (deriv (bohrWardMode lam m) x) x ∧
          |bohrWardMode lam m x| ≤ C₀*exp (lam/2*(m+1 : ℝ)) ∧
          |deriv (bohrWardMode lam m) x| ≤ C₁*(m+1 : ℝ)^2*exp (lam/2*(m+1 : ℝ))) := by
  let a := bohrRawRadius lam
  let d := a⁻¹
  let θ := lam/2
  let b := oldWardRadius lam
  let R := (b + a*cosh θ)/2
  let K := Icc (-R) R
  have hθ : 0 < θ := div_pos h two_pos
  have ha : 0 < a := div_pos (by norm_num)
    (Real.sqrt_pos.2 (sub_pos.2 (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr h))))
  have hd : 0 < d := inv_pos.2 ha
  have hb : 0 < b := mul_pos ha (zero_lt_one.trans_le (bohr_raw_wall_factor_ge_one _))
  have hbRoot : b < a*cosh θ := by
    change a*bohrRawWallFactor (canonicalHeatQ lam) < a*cosh θ
    apply mul_lt_mul_of_pos_left _ ha
    rw [bohrRawWallFactor, canonicalHeatQ, log_exp, neg_neg]
    have hc := one_lt_cosh.mpr hθ.ne'
    exact (add_le_add (le_refl 1) (min_le_left ((cosh θ-1)/4) (lam^2/32))).trans_lt
      (by linarith)
  have hbR : b < R := by unfold R; linarith
  have hR : 0 < R := hb.trans hbR
  have hRoot : R < a*cosh θ := by unfold R; linarith
  have hKx {x : ℝ} (hx : x ∈ K) : |x/a| ≤ cosh θ := by
    rw [abs_div, abs_of_pos ha, div_le_iff₀ ha, mul_comm]
    exact ((abs_le.mpr hx).trans_lt hRoot).le
  have hK₀ : (0 : ℝ) ∈ K := ⟨by linarith, hR.le⟩
  have hP (x : ℝ) (hx : x ∈ K) : 0 < bohrRawQProfile lam x :=
    bohr_raw_q_profile_positive_before_root h ((abs_le.mpr hx).trans_lt hRoot)
  let w (x : ℝ) := (bohrRawQProfile lam x)⁻¹
  let w' (x : ℝ) := -deriv (bohrRawQProfile lam) x / (bohrRawQProfile lam x)^2
  have hSmooth := bohr_raw_q_profile_smooth h
  have hw : ContinuousOn w K := hSmooth.continuous.continuousOn.inv₀ (fun x hx => (hP x hx).ne')
  have hw' : ContinuousOn w' K :=
    (hSmooth.continuous_deriv (by simp)).neg.continuousOn.div
      (hSmooth.continuous.continuousOn.pow 2) (fun x hx => pow_ne_zero _ (hP x hx).ne')
  have hDw (x : ℝ) (hx : x ∈ K) : HasDerivAt w (w' x) x :=
    ((bohr_raw_q_profile_differentiable h x).hasDerivAt.inv (hP x hx).ne')
  obtain ⟨x₀, hx₀, hM₀⟩ := isCompact_Icc.exists_isMaxOn ⟨0,hK₀⟩ hw.abs
  obtain ⟨x₁, hx₁, hM₁⟩ := isCompact_Icc.exists_isMaxOn ⟨0,hK₀⟩ hw'.abs
  let M₀ := |w x₀|
  let M₁ := |w' x₁|
  have hT (m : ℕ) (x : ℝ) (hx : x ∈ K) :
      |deriv (bohrWardTraceMode lam m) x| ≤ d*(m+1 : ℝ)^2*exp (θ*(m+1 : ℝ)) := by
    have ht : HasDerivAt (fun z => (T ℝ ((m : ℤ)+1)).eval (z/a))
        (((T ℝ ((m : ℤ)+1)).derivative).eval (x/a)*(1/a)) x := by
      simpa only [Function.comp_def, id_eq] using
        (((T ℝ ((m : ℤ)+1)).hasDerivAt (x/a)).comp x ((hasDerivAt_id x).div_const a))
    change |deriv (fun z => (T ℝ ((m : ℤ)+1)).eval (z/a)) x| ≤ _
    rw [ht.deriv, T_derivative_eq_U, eval_mul, eval_intCast, add_sub_cancel_right,
      abs_mul, abs_mul]
    simp only [Int.cast_add, Int.cast_natCast, Int.cast_one, abs_div, abs_one, abs_of_pos ha]
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ m+1)]
    have hExp : exp ((m : ℝ)*θ) ≤ exp (θ*(m+1 : ℝ)) :=
      exp_le_exp.mpr (by nlinarith)
    calc
      _ ≤ (m+1 : ℝ)*((m+1 : ℝ)*exp (θ*(m+1 : ℝ)))*(1/a) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          ((cheb_U_exp hθ.le (hKx hx) m).trans
            (mul_le_mul_of_nonneg_left hExp (by positivity))) (by positivity)) (by positivity)
      _ = _ := by unfold d; rw [one_div]; ring
  refine ⟨R, 4*d*M₀, 4*d*(2*d*M₀+M₁), 1+d, hbR,
    by unfold M₀; positivity, by unfold M₀ M₁; positivity, by positivity, ?_, ?_⟩
  · intro m
    let F (x : ℝ) := |deriv (bohrWardTraceMode lam m) x|
    let B := d*(m+1 : ℝ)^2*exp (θ*(m+1 : ℝ))
    have hI : Icc (-b) b ⊆ K := Icc_subset_Icc (by linarith) hbR.le
    have hBound : ∀ y ∈ F '' Icc (-b) b, y ≤ B := by
      rintro _ ⟨x,hx,rfl⟩
      exact hT m x (hI hx)
    have hbdd : BddAbove (F '' Icc (-b) b) := ⟨B,hBound⟩
    have hm : F 0 ∈ F '' Icc (-b) b := ⟨0, ⟨by linarith, hb.le⟩, rfl⟩
    change 0 ≤ 1+sSup (F '' Icc (-b) b) ∧
      1+sSup (F '' Icc (-b) b) ≤ (1+d)*(m+1 : ℝ)^2*exp (θ*(m+1 : ℝ))
    have hs : sSup (F '' Icc (-b) b) ≤ B := csSup_le ⟨_,hm⟩ hBound
    have h₀ : 0 ≤ sSup (F '' Icc (-b) b) := (abs_nonneg _).trans (le_csSup hbdd hm)
    refine ⟨by linarith, (add_le_add (le_refl 1) hs).trans ?_⟩
    have hOne : 1 ≤ (m+1 : ℝ)^2*exp (θ*(m+1 : ℝ)) :=
      one_le_mul_of_one_le_of_one_le (by nlinarith [Nat.cast_nonneg (α := ℝ) m])
        (one_le_exp (by positivity))
    unfold B
    nlinarith only [hOne]
  · intro m x hx
    have hxK := Ioo_subset_Icc_self hx
    let n : ℝ := m+1
    let E := exp (θ*n)
    let Ux (z : ℝ) := (U ℝ (m : ℤ)).eval (z/a)
    let U' := ((U ℝ (m : ℤ)).derivative).eval (x/a)*d
    let c := 4/(n*a)
    have hn : 0 < n := by unfold n; positivity
    have hc : 0 ≤ c := by unfold c; positivity
    have hDU : HasDerivAt Ux U' x := by
      simpa only [Ux, U', d, id_eq, one_div] using
        (((U ℝ (m : ℤ)).hasDerivAt (x/a)).comp x ((hasDerivAt_id x).div_const a))
    have hD : HasDerivAt (bohrWardMode lam m) (c*(U'*w x+Ux x*w' x)) x :=
      (hDU.mul (hDw x hxK)).const_mul c
    have hr : exp ((m : ℝ)*θ) ≤ E := exp_le_exp.mpr (by unfold n; nlinarith)
    have hU : |Ux x| ≤ n*E := (cheb_U_exp hθ.le (hKx hxK) m).trans
      (mul_le_mul_of_nonneg_left hr hn.le)
    have hU' : |U'| ≤ 2*d*n^3*E := by
      dsimp only [U']
      rw [abs_mul, abs_of_pos hd]
      exact (mul_le_mul_of_nonneg_right ((cheb_derivative_U_exp hθ.le (hKx hxK) m).trans
        (mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ 2*n^3))) hd.le).trans_eq (by ring)
    refine ⟨hD.differentiableAt.hasDerivAt, ?_, ?_⟩
    · change |c*(Ux x*w x)| ≤ 4*d*M₀*E
      rw [abs_mul, abs_mul, abs_of_nonneg hc]
      refine (mul_le_mul_of_nonneg_left
        (mul_le_mul hU (hM₀ hxK) (abs_nonneg _) (by positivity)) hc).trans_eq ?_
      unfold c d
      field_simp [hn.ne',ha.ne']
      ring
    · rw [hD.deriv, abs_mul, abs_of_nonneg hc]
      refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) hc).trans ?_
      rw [abs_mul U' (w x), abs_mul (Ux x) (w' x)]
      refine (mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul hU' (hM₀ hxK) (abs_nonneg _) (by positivity))
        (mul_le_mul hU (hM₁ hxK) (abs_nonneg _) (by positivity))) hc).trans ?_
      have hN₁ : 1 ≤ n := by
        unfold n
        linarith [Nat.cast_nonneg (α := ℝ) m]
      have hN : n ≤ n^3 := by
        calc
          _ = n*1 := by rw [mul_one]
          _ ≤ n*n^2 := mul_le_mul_of_nonneg_left (one_le_pow₀ hN₁) hn.le
          _ = _ := by ring
      have hM : 0 ≤ M₁ := abs_nonneg _
      have hE : 0 ≤ E := (exp_pos _).le
      refine (mul_le_mul_of_nonneg_left (add_le_add (le_refl _)
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hN hE) hM)) hc).trans_eq ?_
      change c*(2*d*n^3*E*M₀ + n^3*E*M₁) = 4*d*(2*d*M₀+M₁)*n^2*E
      unfold c d
      field_simp [hn.ne',ha.ne']

theorem bohr_actual_annular_clipped_series_prices {lam b₀ : ℝ} (h : 0 < lam) (hb₀ : 0 < b₀) :
    ∃ R S₀ S₁ : ℝ, oldWardRadius lam < R ∧
      ∀ D : ℕ, 0 < D → ∀ X : ℕ → ℝ, ∀ x ∈ Ioo (-R) R,
        let Δ := bohrLatentCorrection D (bohrAnnularModeAmplitude lam b₀)
          (bohrWardModeClipPrice lam) X (bohrWardMode lam)
        |Δ x| ≤ bohrLatentScale D*S₀ ∧ DifferentiableAt ℝ Δ x ∧
          |deriv Δ x| ≤ bohrLatentScale D*S₁ := by
  obtain ⟨R,C₀,C₁,CL,hr,hC₀,hC₁,hCL,hL,hφ⟩ := bohr_ward_native_envelopes h
  let B₀ (m : ℕ) := C₀*exp (lam/2*(m+1 : ℝ))
  let B₁ (m : ℕ) := C₁*(m+1 : ℝ)^2*exp (lam/2*(m+1 : ℝ))
  let L := bohrWardModeClipPrice lam
  let A := bohrAnnularModeAmplitude lam b₀
  have h₀ : Summable (fun m => |A m| * (m+1 : ℝ)^2*L m*B₀ m) :=
    bohr_annular_spatial_price_summable h hb₀ L B₀ 2 0 hCL hL (fun m =>
      ⟨by unfold B₀; positivity, by simp only [pow_zero,mul_one]; exact le_rfl⟩)
  have h₁ : Summable (fun m => |A m| * (m+1 : ℝ)^2*L m*B₁ m) :=
    bohr_annular_spatial_price_summable h hb₀ L B₁ 2 2 hCL hL (fun m =>
      ⟨by unfold B₁; positivity, le_rfl⟩)
  refine ⟨R, ∑' m, |A m| * (m+1 : ℝ)^2*L m*B₀ m,
    ∑' m, |A m| * (m+1 : ℝ)^2*L m*B₁ m, hr, ?_⟩
  intro D hD X x hx
  exact bohr_clipped_latent_series_prices hD A L X B₀ B₁ (bohrWardMode lam)
    (fun m => deriv (bohrWardMode lam m)) (fun m => (hL m).1) (-R) R
    (fun m z hz => (hφ m z hz).1) (fun m z hz => (hφ m z hz).2.1)
    (fun m z hz => (hφ m z hz).2.2) h₀ h₁ x hx

#print axioms bohr_ward_native_envelopes
#print axioms bohr_actual_annular_clipped_series_prices

end SixBirdsBH.Replica.Gravitational
