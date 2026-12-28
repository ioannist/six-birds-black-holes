import SixBirdsBH.Replica.Gravitational.RecordKernelFullBand

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.SourceLimit
open Matrix Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix BigOperators Matrix.Norms.L2Operator
set_option maxHeartbeats 480000
open SoftClock TwinRecord HardRecord BohrSpectralQuantiles BohrBeyEquilibrium BohrThermalEmissionContinuumReturn BohrBeyRigidity
variable {l a C β lo hi Φ M K L q g Ω T F S : ℝ} {D : ℕ}
variable {W : Type*} [MeasurableSpace W]

open ProbabilityTheory

def price (v : ℝ) (p : ℕ) :=
  Real.sqrt v ^ p * ∫ z : ℝ, ‖z‖^p ∂gaussianReal 0 1

theorem scalar_moment {v : ℝ≥0} {b : ℝ} (hb : (v : ℝ) ≤ b) (p : ℕ) :
    Integrable (fun z : ℝ => ‖z‖^p) (gaussianReal 0 v) ∧
    (∫ z : ℝ, ‖z‖^p ∂gaussianReal 0 v) ≤ price b p := by
  have hi := (memLp_id_gaussianReal' (μ := 0) (v := v) (p : ℝ≥0∞)
    (ENNReal.natCast_ne_top _)).integrable_norm_pow'
  refine ⟨hi,?_⟩
  let c := Real.sqrt v
  have he : (gaussianReal 0 1).map (fun z => c * z) = gaussianReal 0 v := by
    rw [gaussianReal_map_const_mul,mul_zero,mul_one]
    exact congrArg (gaussianReal 0) (NNReal.eq (Real.sq_sqrt v.coe_nonneg))
  rw [← he,integral_map (by fun_prop) (by fun_prop)]
  simp only [c,norm_mul,Real.norm_of_nonneg (Real.sqrt_nonneg (v:ℝ)),mul_pow]
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt hb) p)
    (integral_nonneg (fun _ => by positivity))

theorem marginal (μ : Measure W) (u : W → ℝ) (hu : Measurable u) {v : ℝ≥0} {b : ℝ}
    (h : μ.map u = gaussianReal 0 v) (hb : (v : ℝ) ≤ b) (p : ℕ) :
    Integrable (fun w => ‖u w‖^p) μ ∧ (∫ w, ‖u w‖^p ∂μ) ≤ price b p := by
  have ht := scalar_moment hb p
  rw [← h] at ht
  exact ⟨ht.1.comp_measurable hu,(integral_map hu.aemeasurable
    (f := fun z : ℝ => ‖z‖^p) (by fun_prop)).symm.trans_le ht.2⟩

theorem diagonal_moment (h : 0 < l) (ha : 0 < a) (hd : 2 ≤ D) (i : Fin D) (p : ℕ) :
    Integrable (fun w => ‖ηAt i w‖^p) (law h ha D) ∧
      (∫ w, ‖ηAt i w‖^p ∂law h ha D) ≤ price (diagCap l a) p := by
  rw [law,dif_pos hd]
  exact marginal _ _ (η_meas i) (diag_law h ha hd _ i)
    (diagonal_le h ha (Nat.zero_lt_two.trans_le hd) i) p

#print axioms scalar_moment
#print axioms marginal
#print axioms diagonal_moment
end SixBirdsBH.Replica.Gravitational.SourceLimit
