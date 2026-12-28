import SixBirdsBH.Singularity.Calibration.Base

/-! Local Lorentzian and Levi-Civita certificates for the actual ingoing EF
metric. Nothing in this file assumes that the lapse is nonzero: the certificates
therefore include the horizon. These are coordinate statements on the regular
chart, not a construction of a global spacetime or an Einstein-equation proof. -/
noncomputable section
open scoped BigOperators

namespace SixBirdsBH.Singularity.Calibration

theorem metric_symm (M : ℝ) (x : Coord) (a b : Fin 4) :
    metric M x a b = metric M x b a := by
  fin_cases a <;> fin_cases b <;> rfl

theorem inverseMetric_symm (M : ℝ) (x : Coord) (a b : Fin 4) :
    inverseMetric M x a b = inverseMetric M x b a := by
  fin_cases a <;> fin_cases b <;> rfl

/-- The coefficients are jointly smooth wherever the radial denominator is
nonzero. The angular-pole restriction is needed for the inverse, not this claim. -/
theorem metric_component_contDiffAt (M : ℝ) (x : Coord) (hr : x 1 ≠ 0)
    (a b : Fin 4) :
    ContDiffAt ℝ ⊤ (fun y : Coord => metric M y a b) x := by
  fin_cases a <;> fin_cases b <;> simp [metric, lapse] <;>
    fun_prop (disch := assumption)

/-- Actual coordinate-line differentiability, rather than a table of formal
symbols called derivatives. -/
theorem metric_coordinate_differentiableAt (M : ℝ) (x : Coord)
    (hr : x 1 ≠ 0) (k a b : Fin 4) :
    DifferentiableAt ℝ
      (fun z => metric M (Function.update x k z) a b) (x k) := by
  have hm : ContDiffAt ℝ ⊤ (fun y : Coord => metric M y a b)
      (Function.update x k (x k)) := by
    simpa only [Function.update_eq_self] using
      metric_component_contDiffAt M x hr a b
  exact (hm.comp (x k) (contDiff_update ⊤ x k).contDiffAt).differentiableAt (by simp)

/-- The `deriv` in `metricPartial` is the derivative of a differentiable
coordinate restriction; it is not the default value at a nondifferentiable point. -/
theorem metricPartial_hasDerivAt (M : ℝ) (x : Coord) (hr : x 1 ≠ 0)
    (k a b : Fin 4) :
    HasDerivAt (fun z => metric M (Function.update x k z) a b)
      (metricPartial M x k a b) (x k) :=
  (metric_coordinate_differentiableAt M x hr k a b).hasDerivAt

theorem metric_mul_inverseMetric (M : ℝ) (x : Coord) (hx : regular x) :
    metric M x * inverseMetric M x = 1 := by
  have hr : x 1 ≠ 0 := ne_of_gt hx.1
  have hs : Real.sin (x 2) ≠ 0 := hx.2
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succ, metric, inverseMetric,
      Matrix.one_apply] <;> field_simp [hr, hs] <;> ring

theorem inverseMetric_mul_metric (M : ℝ) (x : Coord) (hx : regular x) :
    inverseMetric M x * metric M x = 1 := by
  have hr : x 1 ≠ 0 := ne_of_gt hx.1
  have hs : Real.sin (x 2) ≠ 0 := hx.2
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succ, metric, inverseMetric,
      Matrix.one_apply] <;> field_simp [hr, hs] <;> ring

/-- Explicit coordinate nondegeneracy. -/
theorem metric_mulVec_injective (M : ℝ) (x : Coord) (hx : regular x) :
    Function.Injective (metric M x).mulVec := by
  intro u v huv
  have h := congrArg (fun w : Coord => (inverseMetric M x).mulVec w) huv
  simpa only [Matrix.mulVec_mulVec, inverseMetric_mul_metric M x hx,
    Matrix.one_mulVec] using h

theorem frame_mul_inverseFrame (M : ℝ) (x : Coord) (hx : regular x) :
    frame M x * inverseFrame M x = 1 := by
  have hr : x 1 ≠ 0 := ne_of_gt hx.1
  have hs : Real.sin (x 2) ≠ 0 := hx.2
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succ, frame, inverseFrame,
      Matrix.one_apply] <;> field_simp [hr, hs] <;> ring

theorem inverseFrame_mul_frame (M : ℝ) (x : Coord) (hx : regular x) :
    inverseFrame M x * frame M x = 1 := by
  have hr : x 1 ≠ 0 := ne_of_gt hx.1
  have hs : Real.sin (x 2) ≠ 0 := hx.2
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succ, frame, inverseFrame,
      Matrix.one_apply] <;> field_simp [hr, hs] <;> ring

/-- Congruence with one negative and three positive squares. Together with
the two frame inverse identities this is an explicit Lorentz-signature proof. -/
theorem frame_metric_minkowski (M : ℝ) (x : Coord) (hx : regular x) :
    (frame M x).transpose * metric M x * frame M x = minkowski := by
  have hr : x 1 ≠ 0 := ne_of_gt hx.1
  have hs : Real.sin (x 2) ≠ 0 := hx.2
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_succ,
      frame, metric, minkowski, Matrix.diagonal] <;> field_simp [hr, hs] <;> ring

/-- The witnesses are actual coordinate matrices, with an actual inverse.
This is the local Lorentzian bridge, including regular horizon points. -/
theorem metric_has_lorentz_frame (M : ℝ) (x : Coord) (hx : regular x) :
    ∃ E F : Tensor, E * F = 1 ∧ F * E = 1 ∧
      E.transpose * metric M x * E = minkowski :=
  ⟨frame M x, inverseFrame M x, frame_mul_inverseFrame M x hx,
    inverseFrame_mul_frame M x hx, frame_metric_minkowski M x hx⟩

theorem metricPartial_symm (M : ℝ) (x : Coord) (k a b : Fin 4) :
    metricPartial M x k a b = metricPartial M x k b a := by
  exact congrArg (fun f : ℝ → ℝ => deriv f (x k))
    (funext fun z => metric_symm M (Function.update x k z) a b)

/-- Symmetry of the lower connection indices is the coordinate torsion-free
identity in this coordinate basis. -/
theorem christoffel_torsion_free (M : ℝ) (x : Coord) (a b c : Fin 4) :
    christoffel M x a b c = christoffel M x a c b := by
  unfold christoffel
  congr 1
  apply Finset.sum_congr rfl
  intro d hd
  rw [metricPartial_symm M x d b c]
  ring

/-- The inverse contraction used immediately in the actual EF connection. -/
theorem inverse_metric_contract (M : ℝ) (x : Coord) (hx : regular x)
    (a c : Fin 4) :
    (∑ d, inverseMetric M x a d * metric M x d c) =
      if a = c then 1 else 0 := by
  have h := congrArg (fun A : Tensor => A a c) (inverseMetric_mul_metric M x hx)
  simpa only [Matrix.mul_apply, Matrix.one_apply] using h

/-- Lowering the output index of the actual derivative-defined connection.
No independent table of connection coefficients is introduced. -/
theorem christoffel_lower (M : ℝ) (x : Coord) (hx : regular x)
    (b a c : Fin 4) :
    (∑ d, christoffel M x d b a * metric M x d c) =
      (1 / 2 : ℝ) * (metricPartial M x b c a +
        metricPartial M x a c b - metricPartial M x c b a) := by
  let C : Fin 4 → ℝ := fun e => metricPartial M x b e a +
    metricPartial M x a e b - metricPartial M x e b a
  calc
    (∑ d, christoffel M x d b a * metric M x d c) =
        ∑ d, ∑ e, (1 / 2 : ℝ) *
          (inverseMetric M x e d * metric M x d c) * C e := by
      apply Finset.sum_congr rfl
      intro d hd
      simp only [christoffel, Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro e he
      rw [inverseMetric_symm M x d e]
      dsimp [C]
      ring
    _ = ∑ e, ∑ d, (1 / 2 : ℝ) *
          (inverseMetric M x e d * metric M x d c) * C e := by
      rw [Finset.sum_comm]
    _ = (1 / 2 : ℝ) * ∑ e,
          (∑ d, inverseMetric M x e d * metric M x d c) * C e := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro e he
      apply Finset.sum_congr rfl
      intro d hd
      ring
    _ = (1 / 2 : ℝ) * C c := by
      simp_rw [inverse_metric_contract M x hx]
      simp
    _ = _ := rfl

/-- Actual coordinate metric compatibility of the derivative-defined
connection on the regular EF patch. Combined with coefficient smoothness and
torsion-freeness, this is the local Levi-Civita bridge. -/
theorem christoffel_metric_compatible (M : ℝ) (x : Coord) (hx : regular x)
    (b a c : Fin 4) :
    metricPartial M x b a c =
      ∑ d, (christoffel M x d b a * metric M x d c +
        christoffel M x d b c * metric M x a d) := by
  rw [Finset.sum_add_distrib]
  have hsecond : (∑ d, christoffel M x d b c * metric M x a d) =
      ∑ d, christoffel M x d b c * metric M x d a := by
    apply Finset.sum_congr rfl
    intro d hd
    rw [metric_symm M x a d]
  rw [hsecond, christoffel_lower M x hx b a c,
    christoffel_lower M x hx b c a]
  rw [metricPartial_symm M x b c a, metricPartial_symm M x a c b,
    metricPartial_symm M x c b a]
  ring

#print axioms metric_symm
#print axioms inverseMetric_symm
#print axioms metric_component_contDiffAt
#print axioms metric_coordinate_differentiableAt
#print axioms metricPartial_hasDerivAt
#print axioms metric_mul_inverseMetric
#print axioms inverseMetric_mul_metric
#print axioms metric_mulVec_injective
#print axioms frame_mul_inverseFrame
#print axioms inverseFrame_mul_frame
#print axioms frame_metric_minkowski
#print axioms metric_has_lorentz_frame
#print axioms metricPartial_symm
#print axioms christoffel_torsion_free
#print axioms inverse_metric_contract
#print axioms christoffel_lower
#print axioms christoffel_metric_compatible

end SixBirdsBH.Singularity.Calibration
