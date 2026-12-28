import SixBirdsBH.Replica.Gravitational.SoftClockRadialKernel
import SixBirdsBH.Replica.Gravitational.SoftClockAverage

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.SoftClock
open Matrix Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix BigOperators Matrix.Norms.L2Operator
set_option maxHeartbeats 1500000

open Real

theorem integrand_meas {b : ℝ} {F : ℝ → ℝ} (hf : Measurable F) (k l : ℝ) :
    Measurable fun p : Cell =>
      F p.1 * radial b p * leg (leftX p) k * leg (rightX b p) l := by
  have ha : Measurable leftX := by unfold leftX; fun_prop
  have hd : Measurable (rightX b) := by unfold rightX; fun_prop
  exact (((hf.comp measurable_fst).mul (radial_meas _)).mul
    (leg_meas.comp (ha.prodMk measurable_const))).mul
      (leg_meas.comp (hd.prodMk measurable_const))

theorem integrand_int {b C : ℝ} {F : ℝ → ℝ} (hm : Measurable F)
    (hf : ∀ d ∈ Ioo 0 b, |F d| ≤ C) (k l : ℝ) :
    Integrable (fun p : Cell =>
      F p.1 * radial b p * leg (leftX p) k * leg (rightX b p) l) (cells b) := by
  refine ((major_int b).1.const_mul C).mono' (integrand_meas hm k l).aestronglyMeasurable ?_
  filter_upwards [legal b] with p hp
  obtain ⟨hx,hy,hr⟩ := price_cell hp
  have hh : 0 < radial b p := exp_pos _
  simp only [norm_eq_abs,abs_mul,abs_of_pos hh]
  refine (mul_le_of_le_one_right (by positivity) (leg_bound hy l)).trans ?_
  refine (mul_le_of_le_one_right (by positivity) (leg_bound hx k)).trans ?_
  exact mul_le_mul (hf _ hp.1) hr hh.le ((abs_nonneg _).trans (hf _ hp.1))

theorem kernel_schur {b C : ℝ} (hb : 0 ≤ b) {F : ℝ → ℝ} (hm : Measurable F)
    (hf : ∀ d ∈ Ioo 0 b, |F d| ≤ C) {D : ℕ} (k : Fin D → ℝ)
    (A : Matrix (Fin D) (Fin D) ℂ) :
    ‖bohrWindingSchur (fun i j => kernel b F (k i) (k j)) A‖ ≤ (C*b)*‖A‖ := by
  let f (p : Cell) (i j : Fin D) :=
    F p.1 * radial b p * leg (leftX p) (k i) * leg (rightX b p) (k j)
  obtain ⟨hi,he⟩ := major_int b
  rw [max_eq_left hb] at he
  refine (average f (fun i j => integrand_meas hm _ _) A
    ((hi.const_mul C).mul_const ‖A‖) ?_).trans_eq ?_
  · filter_upwards [legal b] with p hp
    obtain ⟨hx,hy,hr⟩ := price_cell hp
    refine (separate (fun i => leg (leftX p) (k i)) (fun j => leg (rightX b p) (k j))
      (F p.1*radial b p) (fun _ => leg_bound hx _) (fun _ => leg_bound hy _) A).trans ?_
    rw [abs_mul,abs_of_pos (show 0 < radial b p from exp_pos _)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (hf _ hp.1) hr (exp_pos _).le ((abs_nonneg _).trans (hf _ hp.1)))
      (norm_nonneg _)
  · rw [integral_mul_const,integral_const_mul,he]

#print axioms integrand_meas
#print axioms integrand_int
#print axioms kernel_schur
end SixBirdsBH.Replica.Gravitational.SoftClock
