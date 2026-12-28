import SixBirdsBH.Replica.Gravitational.SoftClockAssembly
import SixBirdsBH.Replica.Gravitational.SoftClockSource

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.SoftClock
open Matrix Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix BigOperators Matrix.Norms.L2Operator
set_option maxHeartbeats 1500000

open SixBirdsQGGR SixBirdsBH.Decoding SixBirdsBH.Evaporation SixBirdsBH.Recovery
open SixBirdsBH.Limits.NativeWordSource SixBirdsBH.Replica.Scrambling

open scoped ComplexOrder

-- Local versions of the private positive trace and entry inequalities
-- from PolarReceiverMetric and BohrDarkPlusPreservation.
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem positive_trace (A : CMatrix I I) (hA : A.PosSemidef) :
    ‖A‖ ≤ (Matrix.trace A).re := by
  let U := hA.isHermitian.eigenvectorUnitary
  let eval : I → ℝ := hA.isHermitian.eigenvalues
  let D := Matrix.diagonal (fun i => (eval i : ℂ))
  have hspec : A = U.val * D * U.valᴴ := hA.isHermitian.spectral_theorem
  have htrace : (Matrix.trace A).re = ∑ i, eval i := by
    simpa only [eval,Complex.re_sum,Complex.ofReal_re] using
      congrArg Complex.re hA.isHermitian.trace_eq_sum_eigenvalues
  have hD : ‖D‖ ≤ ∑ i, eval i := by
    unfold D
    rw [Matrix.l2_opNorm_diagonal]
    apply (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun i _ => hA.eigenvalues_nonneg i)).mpr
    intro i
    rw [Complex.norm_real,Real.norm_of_nonneg (hA.eigenvalues_nonneg i)]
    exact Finset.single_le_sum (fun j _ => hA.eigenvalues_nonneg j) (Finset.mem_univ i)
  have hU : ‖U.val‖ ≤ 1 := matrix_unitary_norm_le_one U
  rw [htrace]
  calc
    _ = ‖U.val * D * U.valᴴ‖ := congrArg norm hspec
    _ ≤ ‖U.val * D‖ := by
      rw [← Matrix.l2_opNorm_conjTranspose] at hU
      exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hU)
    _ ≤ ‖D‖ := (Matrix.l2_opNorm_mul _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hU)
    _ ≤ _ := hD

theorem entry_le {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℂ) (i j : I) : ‖A i j‖ ≤ ‖A‖ := by
  let e : EuclideanSpace ℂ I := EuclideanSpace.basisFun I ℂ j
  have he : ‖e‖ = 1 := (EuclideanSpace.basisFun I ℂ).orthonormal.norm_eq_one j
  have hmul := Matrix.l2_opNorm_mulVec A e
  rw [he, mul_one] at hmul
  have hfun : (e : I → ℂ) = Pi.single j 1 := by
    ext k; simp [e, EuclideanSpace.basisFun_apply, EuclideanSpace.single_apply, Pi.single_apply]
  have hcoord : ‖(WithLp.toLp 2 (A *ᵥ e.ofLp)).ofLp i‖ ≤ ‖WithLp.toLp 2 (A *ᵥ e.ofLp)‖ :=
    PiLp.norm_apply_le _ i
  have hval : (WithLp.toLp 2 (A *ᵥ e.ofLp)).ofLp i = A i j := by
    simp [hfun]
  rw [hval] at hcoord
  exact hcoord.trans hmul

theorem by_squares (A : Matrix I I ℂ) : ‖A‖^2 ≤ ∑ j, ∑ i, ‖A i j‖^2 := by
  rw [sq,← Matrix.l2_opNorm_conjTranspose_mul_self]
  refine (positive_trace _ (Matrix.posSemidef_conjTranspose_mul_self A)).trans_eq ?_
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
    Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.star_def,mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_re]

variable {D : ℕ}

theorem extra_le (B : Coupling D) (w : Sample) {b : ℝ} (hb : ‖B‖ ≤ b) :
    ‖extra B w‖^2 ≤ (b / (D:ℝ))^2 *
      (∑ j : Fin D, ∑ i : Fin D, field w i j ^ 2) := by
  refine (by_squares _).trans ?_
  simp only [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => ?_
  rw [extra,Matrix.smul_apply,smul_eq_mul,bohrWindingSchur,norm_mul,norm_mul,
    Complex.norm_real,Real.norm_of_nonneg (by positivity : 0 ≤ (D:ℝ)⁻¹),
    Complex.norm_real,Real.norm_eq_abs]
  have hi := pow_le_pow_left₀ (norm_nonneg _) ((entry_le B i j).trans hb) 2
  rw [mul_pow,mul_pow,sq_abs]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hi (sq_nonneg _))
    (sq_nonneg _)).trans_eq (by simp only [div_eq_mul_inv]; ring)

#print axioms positive_trace
#print axioms entry_le
#print axioms by_squares
#print axioms extra_le
end SixBirdsBH.Replica.Gravitational.SoftClock
