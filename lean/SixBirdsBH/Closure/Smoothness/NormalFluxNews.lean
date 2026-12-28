import Mathlib

/-! Appendix J.2(iii): close the range with the integrated NEWS energy
identity. A decaying cone charge need not satisfy a two-sided Grönwall
bound. No comparison map close to a static isometry is needed.
The flux identity, smooth shell limits and smooth density facts live
on the underlying spacetime and remain explicit PDE inputs. -/
noncomputable section
namespace SixBirdsBH.Closure.Smoothness.NormalFluxNews
open Filter MeasureTheory Set Topology
open scoped InnerProductSpace NNReal

/-- Only the *work* is bounded by the relative cone energy.
The null flux stays in the integrated energy identity. -/
theorem total_work {δ E : ℝ} (hE : 0 ≤ E) (γ H work : ℝ → ℝ)
    (hg : Integrable γ) (hw : Integrable work) (hg0 : ∀ t, 0 ≤ γ t)
    (hδ : (∫ t, γ t) ≤ δ) (hH : ∀ t, H t ≤ Real.exp δ * E)
    (hwork : ∀ t, |work t| ≤ γ t * H t) :
    |∫ t, work t| ≤ δ * Real.exp δ * E := by
  calc
    _ ≤ ∫ t, |work t| := abs_integral_le_integral_abs
    _ ≤ ∫ t, γ t * (Real.exp δ * E) := integral_mono hw.abs
      (hg.mul_const _) (fun t => (hwork t).trans
        (mul_le_mul_of_nonneg_left (hH t) (hg0 t)))
    _ ≤ _ := by
      rw [integral_mul_const, mul_assoc δ]
      exact mul_le_mul_of_nonneg_right hδ (mul_nonneg (Real.exp_pos _).le hE)

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The initial complete energy and integrated news norm use the same
compact data. The early static part is included in the balance. -/
theorem news_bounds {δ : ℝ} (hs : δ * Real.exp δ < 1/2)
    {A : Type*} (q : A → E) (hq : DenseRange q) (R : E →L[ℝ] H)
    (γ : ℝ → ℝ) (hg : Integrable γ) (hg0 : ∀ t, 0 ≤ γ t) (hδ : (∫ t, γ t) ≤ δ)
    (cone work : A → ℝ → ℝ) (hw : ∀ a, Integrable (work a))
    (hH : ∀ a t, cone a t ≤ Real.exp δ * ‖q a‖^2)
    (hwork : ∀ a t, |work a t| ≤ γ t * cone a t)
    (hbal : ∀ a, ‖R (q a)‖^2 = ‖q a‖^2 + ∫ t, work a t) :
    (∀ x, (1 - δ * Real.exp δ) * ‖x‖^2 ≤ ‖R x‖^2 ∧
        ‖R x‖^2 ≤ (1 + δ * Real.exp δ) * ‖x‖^2) ∧
    Function.Injective R ∧ IsClosed (range R) := by
  have hb (x : E) : (1 - δ * Real.exp δ) * ‖x‖^2 ≤ ‖R x‖^2 ∧
      ‖R x‖^2 ≤ (1 + δ * Real.exp δ) * ‖x‖^2 := by
    refine hq.induction_on x ?_ ?_
    · have h₁ : Continuous (fun x : E => (1 - δ * Real.exp δ) * ‖x‖^2) := by fun_prop
      have h₂ : Continuous (fun x : E => ‖R x‖^2) := by fun_prop
      have h₃ : Continuous (fun x : E => (1 + δ * Real.exp δ) * ‖x‖^2) := by fun_prop
      exact (isClosed_le h₁ h₂).inter (isClosed_le h₂ h₃)
    intro a
    obtain ⟨hl,hu⟩ := abs_le.mp (total_work (sq_nonneg ‖q a‖) γ (cone a) (work a)
      hg (hw a) hg0 hδ (hH a) (hwork a))
    rw [hbal]
    constructor <;> linarith
  have ha : AntilipschitzWith 2 R := by
    apply AntilipschitzWith.of_le_mul_dist
    intro x y
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, NNReal.coe_ofNat]
    have h := (hb (x-y)).1
    nlinarith [mul_le_mul_of_nonneg_right hs.le (sq_nonneg ‖x-y‖), norm_nonneg (R (x-y))]
  exact ⟨hb, ha.injective, ha.isClosed_range R.uniformContinuous⟩

/-- The backward shell converges in energy, and its symplectic partner
converges in the energy dual. On compact data the shell current gives
the trace pairing. On two shells it gives the compact derivative pairing.
The resulting inverse is therefore for the genuine news map. -/
theorem cook_return {A F : Type*} (q : A → E) (hq : DenseRange q)
    (R : E →L[ℝ] H) (hi : Function.Injective R) (hc : IsClosed (range R))
    (test deriv : F → H) (ht : DenseRange test) (hd : DenseRange deriv)
    (z : F → ℕ → E) (dual : F → ℕ → (E →L[ℝ] ℝ))
    (hz : ∀ f, CauchySeq (z f)) (hdual : ∀ f, CauchySeq (dual f))
    (htrace : ∀ f a, Tendsto (fun n => dual f n (q a)) atTop
      (𝓝 (-2 * ⟪test f, R (q a)⟫_ℝ)))
    (hshell : ∀ f g, Tendsto (fun n => dual f n (z g n)) atTop
      (𝓝 (-2 * ⟪test f, deriv g⟫_ℝ))) :
    Function.Bijective R ∧
    ∃ Q : F → E, ∀ f, Tendsto (z f) atTop (𝓝 (Q f)) ∧ R (Q f) = deriv f := by
  choose Q hQ using fun f => cauchySeq_tendsto_of_complete (hz f)
  choose L hL using fun f => cauchySeq_tendsto_of_complete (hdual f)
  have ev : Continuous (fun p : (E →L[ℝ] ℝ) × E => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  have lim (f : F) (x : ℕ → E) (u : E) (hx : Tendsto x atTop (𝓝 u)) :
      Tendsto (fun n => dual f n (x n)) atTop (𝓝 (L f u)) :=
    (ev.tendsto (L f, u)).comp ((hL f).prodMk_nhds hx)
  have he (f : F) (x : E) : L f x = -2 * ⟪test f, R x⟫_ℝ := by
    refine hq.induction_on x (isClosed_eq (L f).continuous (by fun_prop)) ?_
    intro a
    exact tendsto_nhds_unique (lim f _ (q a) tendsto_const_nhds) (htrace f a)
  have hr (g : F) : R (Q g) = deriv g := by
    apply ext_inner_left ℝ
    intro w
    refine ht.induction_on w (isClosed_eq (by fun_prop) (by fun_prop)) ?_
    intro f
    have h := tendsto_nhds_unique (lim f _ _ (hQ g)) (hshell f g)
    rw [he] at h
    linarith
  refine ⟨⟨hi, fun y => ?_⟩, Q, fun f => ⟨hQ f, hr f⟩⟩
  exact hd.induction_on (p := fun y => y ∈ range R) y hc (fun f => ⟨Q f, hr f⟩)

#print axioms total_work
#print axioms news_bounds
#print axioms cook_return

end SixBirdsBH.Closure.Smoothness.NormalFluxNews
