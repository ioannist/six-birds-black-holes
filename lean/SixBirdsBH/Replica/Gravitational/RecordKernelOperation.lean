import SixBirdsBH.Replica.Gravitational.BohrTaggedMeasurable

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.RecordKernel
open Matrix Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix BigOperators Matrix.Norms.L2Operator
set_option maxHeartbeats 320000
open scoped ComplexOrder MatrixOrder
variable {W I : Type*} [MeasurableSpace W] [Fintype I] [DecidableEq I]
variable {n : ℕ}

/- The entry and continuity arguments here generalize the local
ones in BohrTaggedMeasurable to both operations. -/
local instance : MeasurableSpace (Matrix I I ℂ) := borel _
local instance : BorelSpace (Matrix I I ℂ) := ⟨rfl⟩

omit [DecidableEq I] in
theorem entries {M : W → Matrix I I ℂ}
    (h : ∀ i j, Measurable (fun s => M s i j)) : Measurable M := by
  have hcast : Continuous (fun f : I → I → ℂ => (of f : Matrix I I ℂ)) :=
    continuous_matrix (fun i j => (continuous_apply j).comp (continuous_apply i))
  exact hcast.measurable.comp (measurable_pi_lambda _ fun i => measurable_pi_lambda _ (h i))

omit [Fintype I] [DecidableEq I] in
theorem entry (i j : I) : Measurable (fun M : Matrix I I ℂ => M i j) :=
  ((continuous_id : Continuous (id : Matrix I I ℂ → Matrix I I ℂ)).matrix_elem i j).measurable

theorem kick_continuous (δ : ℝ) : Continuous (emissionKickWeight δ) := by
  apply continuous_iff_continuousAt.mpr
  intro r
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · have he : emissionKickWeight δ =ᶠ[𝓝 r] fun _ => Real.sqrt δ := by
      filter_upwards [gt_mem_nhds hr] with x hx
      simp [emissionKickWeight, not_lt.mpr hx.le]
    exact continuousAt_const.congr_of_eventuallyEq he
  · have hExp : HasDerivAt (fun x : ℝ => Real.exp (-δ * x)) (-δ) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).const_mul (-δ)).exp)
    have hderiv : HasDerivAt (fun x : ℝ => 1 - Real.exp (-δ * x)) δ 0 := by
      simpa only [neg_neg] using hExp.const_sub 1
    have hright : Tendsto (fun x : ℝ => (1 - Real.exp (-δ * x)) / x)
        (𝓝[>] (0 : ℝ)) (𝓝 δ) := by
      simpa [div_eq_mul_inv, mul_comm, smul_eq_mul] using hderiv.tendsto_slope_zero_right
    apply continuousAt_iff_continuous_left'_right'.mpr
    have hzero : emissionKickWeight δ 0 = Real.sqrt δ := by simp [emissionKickWeight]
    constructor
    · rw [ContinuousWithinAt, hzero]
      apply Tendsto.congr' _ tendsto_const_nhds
      filter_upwards [eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Iio 0)] with x hx
      exact (if_neg (not_lt.mpr hx.le)).symm
    · rw [ContinuousWithinAt, hzero]
      apply Tendsto.congr' _ (Real.continuous_sqrt.continuousAt.tendsto.comp hright)
      filter_upwards [eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with x hx
      exact (if_pos hx).symm
  · have he : emissionKickWeight δ =ᶠ[𝓝 r] fun x => Real.sqrt ((1 - Real.exp (-δ * x)) / x) := by
      filter_upwards [lt_mem_nhds hr] with x hx
      exact if_pos hx
    have hnum : Continuous (fun x : ℝ => 1 - Real.exp (-δ * x)) := by fun_prop
    have hc : ContinuousAt (fun x : ℝ => Real.sqrt ((1 - Real.exp (-δ * x)) / x)) r :=
      Real.continuous_sqrt.continuousAt.comp (hnum.continuousAt.div continuousAt_id hr.ne')
    exact hc.congr_of_eventuallyEq he

theorem calc_meas {R : W → Matrix I I ℂ} (hR : Measurable R)
    (hherm : ∀ s, IsSelfAdjoint (R s)) (f : ℝ → ℝ) (hf : Continuous f) :
    Measurable (fun s => cfc f (R s)) := by
  letI : CStarAlgebra (Matrix I I ℂ) := {}
  let H := {A : Matrix I I ℂ | IsSelfAdjoint A}
  have hc : ContinuousOn (cfc f) H := by
    intro A hA
    let b := (‖A‖ + 1) * ‖(1 : Matrix I I ℂ)‖
    refine ContinuousWithinAt.cfc (p := IsSelfAdjoint) (isCompact_closedBall (0 : ℝ) b)
      f hA continuousWithinAt_id ?_ ?_ hf.continuousOn
    · have hnear : ∀ᶠ B : Matrix I I ℂ in 𝓝[H] A, ‖B‖ < ‖A‖ + 1 :=
        mem_nhdsWithin_of_mem_nhds (continuous_norm.continuousAt.eventually_lt continuousAt_const
          (lt_add_one _))
      filter_upwards [hnear] with B hB
      exact (spectrum.subset_closedBall_norm_mul B).trans
        (Metric.closedBall_subset_closedBall (mul_le_mul_of_nonneg_right hB.le (norm_nonneg _)))
    · exact eventually_mem_nhdsWithin
  exact (continuousOn_iff_continuous_restrict.mp hc).measurable.comp
    (hR.subtype_mk (p := IsSelfAdjoint) (h := hherm))


def op (E : I → ℝ) (O : Matrix I I ℂ) (g Ω δ : ℝ) :
    Option ℝ → Matrix I I ℂ
  | none => emissionFreePhase E δ * cfc (emissionSurvivalWeight δ) (bohrEmissionRate E O g Ω)
  | some y =>
    let J : Matrix I I ℂ := fun j i => if E i - E j = y then
      (g * Real.sqrt (emissionBath Ω y) : ℝ) * O j i else 0
    emissionFreePhase E δ * J * cfc (emissionKickWeight δ) (bohrEmissionRate E O g Ω)

theorem op_eq (E : I → ℝ) (O : Matrix I I ℂ) (g Ω δ : ℝ)
    (k : Option (EmissionFrequency E)) :
    op E O g Ω δ (k.map Subtype.val) = finiteEmissionOperations E O g Ω δ k := by
  cases k <;> rfl

theorem op_meas {E : W → I → ℝ} {O : W → Matrix I I ℂ} (hE : Measurable E)
    (hO : Measurable O) (g Ω δ : ℝ) (b : Bool) {y : W → ℝ} (hy : Measurable y) :
    Measurable (fun w => op (E w) (O w) g Ω δ (if b then some (y w) else none)) := by
  have hU : Measurable (fun w => emissionFreePhase (E w) δ) := by
    refine (show Continuous (fun x : I → ℝ => emissionFreePhase x δ) from ?_).measurable.comp hE
    unfold emissionFreePhase
    apply Continuous.matrix_diagonal
    apply continuous_pi
    intro i
    fun_prop
  have hc := calc_meas (bohr_rate_measurable E O g Ω hE hO)
    (fun s => (bohr_emission_rate_positive (E s) (O s) g Ω).isHermitian)
  cases b
  · exact hU.mul (hc (emissionSurvivalWeight δ) (by unfold emissionSurvivalWeight; fun_prop))
  · let J (w : W) : Matrix I I ℂ := fun j i => if E w i - E w j = y w then
      (g * Real.sqrt (emissionBath Ω (y w)) : ℝ) * O w j i else 0
    have hJ : Measurable J := by
      apply entries
      intro j i
      have hcoord (k : I) := (measurable_pi_apply k).comp hE
      have hm := hy.max (measurable_const (a := (0 : ℝ)))
      have hb : Measurable (fun w => emissionBath Ω (y w)) := hm.div (measurable_const.add hm)
      have hd : Measurable (fun w => (↑(g * Real.sqrt (emissionBath Ω (y w))) : ℂ)) :=
        Complex.measurable_ofReal.comp (measurable_const.mul (Real.continuous_sqrt.measurable.comp hb))
      exact Measurable.ite (measurableSet_eq_fun ((hcoord i).sub (hcoord j)) hy)
        (hd.mul ((entry j i).comp hO)) measurable_const
    exact (hU.mul hJ).mul (hc _ (kick_continuous δ))

#print axioms calc_meas
#print axioms op_eq
#print axioms op_meas
end SixBirdsBH.Replica.Gravitational.RecordKernel
