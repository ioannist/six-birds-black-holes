import SixBirdsBH.Replica.Gravitational.BohrMehlerSchur
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.SoftClock
open Matrix Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix BigOperators Matrix.Norms.L2Operator
set_option maxHeartbeats 1500000

variable {D : ℕ}

theorem diagonal_cost {a : Fin D → ℝ} (ha : ∀ i, |a i| ≤ 1) :
    ‖Matrix.diagonal (fun i => (a i : ℂ))‖ ≤ 1 := by
  rw [Matrix.l2_opNorm_diagonal,pi_norm_le_iff_of_nonneg zero_le_one]
  simpa only [Complex.norm_real,Real.norm_eq_abs] using ha

theorem separate (a b : Fin D → ℝ) (t : ℝ) (ha : ∀ i, |a i| ≤ 1) (hb : ∀ i, |b i| ≤ 1)
    (A : Matrix (Fin D) (Fin D) ℂ) :
    ‖bohrWindingSchur (fun i j => t*a i*b j) A‖ ≤ |t| * ‖A‖ := by
  let L := diagonal (fun i => (a i : ℂ))
  let R := diagonal (fun i => (b i : ℂ))
  have he : bohrWindingSchur (fun i j => t*a i*b j) A = (t:ℂ) • ((L * A) * R) := by
    ext i j
    simp [bohrWindingSchur,L,R,Matrix.mul_diagonal,Matrix.diagonal_mul]
    ring
  rw [he,norm_smul,Complex.norm_real,Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply (norm_mul_le _ _).trans
  exact (mul_le_of_le_one_right (norm_nonneg _) (diagonal_cost hb)).trans
    ((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (diagonal_cost ha)))

theorem average {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (f : X → Fin D → Fin D → ℝ) (h : ∀ i j, Measurable fun x => f x i j)
    (A : Matrix (Fin D) (Fin D) ℂ) {g : X → ℝ} (hg : Integrable g μ)
    (hb : ∀ᵐ x ∂μ, ‖bohrWindingSchur (f x) A‖ ≤ g x) :
    ‖bohrWindingSchur (fun i j => ∫ x, f x i j ∂μ) A‖ ≤ ∫ x, g x ∂μ := by
  let transform : (Fin D → Fin D → ℂ) →ₗ[ℂ] Matrix (Fin D) (Fin D) ℂ :=
    { toFun := fun M => M
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let F (x : X) := bohrWindingSchur (f x) A
  have hh : Measurable fun x : X => (fun i j => F x i j) :=
    measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j =>
      (Complex.measurable_ofReal.comp (h i j)).mul_const (A i j)
  have hi : Integrable F μ := hg.mono'
    (transform.continuous_of_finiteDimensional.comp_stronglyMeasurable
      hh.stronglyMeasurable).aestronglyMeasurable hb
  have he : bohrWindingSchur (fun i j => ∫ x, f x i j ∂μ) A = ∫ x, F x ∂μ := by
    ext i j
    let P : Matrix (Fin D) (Fin D) ℂ →ₗ[ℂ] ℂ :=
      { toFun := fun C => C i j
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hp := P.toContinuousLinearMap.integral_comp_comm hi
    refine Eq.trans ?_ hp
    change (↑(∫ x, f x i j ∂μ) : ℂ) * A i j = ∫ x, (f x i j : ℂ)*A i j ∂μ
    rw [integral_mul_const,integral_complex_ofReal]
  rw [he]
  exact norm_integral_le_of_norm_le hg hb

#print axioms diagonal_cost
#print axioms separate
#print axioms average
end SixBirdsBH.Replica.Gravitational.SoftClock
