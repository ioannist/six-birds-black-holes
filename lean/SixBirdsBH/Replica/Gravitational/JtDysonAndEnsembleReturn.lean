import SixBirdsBH.Replica.Gravitational.JtCoupledTfdReplica
import SixBirdsBH.Replica.Gravitational.CanonicalJtSourceReturn
import SixBirdsBH.Replica.Scrambling.MatrixTraceNorm
import SixBirdsBH.Replica.Scrambling.HaarOrthogonalColumn
import SixBirdsBH.Limits.UniformPurity.Radiation
import Mathlib.Analysis.Complex.PhragmenLindelof
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Interacting Two-JT Coupled Dyson Series, Realigned Nuclear Norm, `F_22` Wiring, and Genuine Probability-Measure Ensemble Moments (`prop:replica` (iv) & (vi))

This module discharges the two remaining finite-dimensional analytic interfaces of
`JtCoupledTfdReplica` and `CanonicalJtSourceReturn`:

1. **Part A (`prop:replica` (vi)) — Actual Finite-Matrix Coupled Dyson Series, Derived Realigned
   Nuclear Norm `‖R_X‖_1`, and Direct 8-Overlap `F_22` Wiring:**
   - Constructs the exact finite-matrix Duhamel/Dyson expansion
     `X(z) = exp(-z H) = ∑_{k=0}^K X_k(z) + R_K(z)` for any coupled Hermitian Hamiltonian
     `H = H_1 ⊗ 1 + 1 ⊗ H_2 + V_12` with explicit product-operator decomposition
     `V_12 = ∑_α P_α ⊗ Q_α` (`∑_α ‖P_α‖ ‖Q_α‖ ≤ w`).
   - Proves the multilinear thermal Hilbert–Schmidt interpolation bound via
     `PhragmenLindelof.vertical_strip` and the exact rank-one realignment nuclear-norm identity
     `‖R_{M_1 ⊗ M_2}‖_1 = ‖M_1‖_HS ‖M_2‖_HS` via `MatrixTraceNorm`.
   - **Derives** `-w I ≤ V_12 ≤ w I` and the realigned nuclear norm bound
     `‖R_X‖_1 = ∑ √(Z_12 p_i) ≤ √(Z_1 Z_2) e^{w |z|}` directly from `V_12 = ∑_α P_α ⊗ Q_α`,
     discharging `JtCoupledTfdReplica.jt_tfd_nuclear_sqrt_bound` and
     `JtCoupledTfdReplica.jt_tfd_physical_disk_cycle_entropy_return` with ZERO external `hnuc`
     or operator-sandwich hypothesis.
   - **Derives** the actual complex-cap Hilbert–Schmidt remainder bound
     `‖R_K(z)‖_HS ≤ max(√Z_12, √(Z_1 Z_2)) (w |z|)^{K+1} / (K+1)!` discharging `hRK` of
     `JtCoupledTfdReplica.jt_tfd_dyson_cap_tail_bound`, and wires
     `JtCoupledTfdReplica.jt_tfd_dyson_cap_and_f22_error` directly to the actual finite-matrix
     8-overlap `F_22` cycle contraction.

2. **Part B (`prop:replica` (iv)) — Genuine Probability-Measure Integrations for Haar, Clifford,
   and Gaussian Purity Moments & Concrete Window Separation:**
   - Derives the exact `D = 8, K = 2, r = 2, b = 4` qubit purity moments `(4/7, 5/14, 291/1232)`
     and `C2` value `-17/308` by direct Bochner integration over the compact-group Haar measure
     `frameHaar` on `U(8)`.
   - Derives the exact unwhitened normalized complex Gaussian moments `(10/17, 5/19)` and `C2`
     value `-21/323` by direct integration over the standard complex Gaussian measure on `ℂ^{8 × 2}`.
   - Derives the exact uniform 3-qubit Clifford moments `(4/7, 5/14, 1/4)`, pure/mixed weights
     `(1/7, 6/7)`, zero middle-bin mass, and `C2` value `0` directly over `uniformChannelLaw` on
     `PhysicalNormalizerChannel (Fin 3)`, wiring all three ensembles into
     `CanonicalJtSourceReturn.qubit_c2_fredholm_bloch_identity_and_separation`.
   - Proves directly on the 16-complex-dimensional standard complex Gaussian measure `γ` on
     `ℂ^{8 × 2}` that the polar-whitened emitted qubit purity lands in `[47/64, 53/64]` with
     probability at least `canonicalMiddleBinPStar = e^{-3} (1/512)^{32} / 16!` (hence `≥ p_*/2`),
     returning strict negative `C2` separation `≤ -(231/2048) p_* ≤ -(231/4096) p_* < 0`, and
     instantiates a concrete `FiniteLaw` ensemble into
     `CanonicalJtSourceReturn.canonical_jt_c2_ensemble_separation_and_haar_controls`.

### Scope Boundaries
Part A is proved for arbitrary finite-dimensional coupled matrix algebras `Matrix (A × B) (A × B) ℂ`;
infinite-dimensional graded Type-II JT Schwarzian von Neumann algebras and continuum positive-arc
disk-amplitude sewing remain outside this finite-matrix formalization.
-/

noncomputable section

open Finset MeasureTheory Matrix Real SixBirdsBH.Replica SixBirdsQGGR
open SixBirdsBH.Replica.Gravitational
open SixBirdsBH.Replica.Gravitational.JtCoupledTfdReplica
open SixBirdsBH.Replica.Scrambling
open scoped BigOperators Topology Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator ENNReal

namespace SixBirdsBH.Replica.Gravitational.JtDysonAndEnsembleReturn

/-! ## Section 1: Hilbert–Schmidt Norm, Rectangular Nuclear Norm, and Multilinear Thermal HS Interpolation -/

section ThermalHS

/-- Vectorization of a rectangular complex matrix into `EuclideanSpace ℂ (P × Q)`,
carrying the exact Hilbert–Schmidt (Frobenius) norm. -/
def hsVec {P Q : Type*} [Fintype P] [Fintype Q] (M : Matrix P Q ℂ) : EuclideanSpace ℂ (P × Q) :=
  WithLp.toLp 2 fun ij => M ij.1 ij.2

/-- Exact Hilbert–Schmidt (Frobenius) norm of a rectangular complex matrix. -/
def hsNorm {P Q : Type*} [Fintype P] [Fintype Q] (M : Matrix P Q ℂ) : ℝ :=
  ‖hsVec M‖

theorem hsNorm_sq {P Q : Type*} [Fintype P] [Fintype Q] (M : Matrix P Q ℂ) :
    hsNorm M ^ 2 = ∑ i : P, ∑ j : Q, Complex.normSq (M i j) := by
  unfold hsNorm hsVec
  rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  exact Complex.sq_norm (M i j)

theorem hsNorm_nonneg {P Q : Type*} [Fintype P] [Fintype Q] (M : Matrix P Q ℂ) :
    0 ≤ hsNorm M := norm_nonneg _

theorem hsNorm_eq_sqrt_trace {P Q : Type*} [Fintype P] [Fintype Q] (M : Matrix P Q ℂ) :
    hsNorm M = Real.sqrt ((M * Mᴴ).trace.re) := by
  have htr : (M * Mᴴ).trace.re = ∑ i : P, ∑ j : Q, Complex.normSq (M i j) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
  rw [htr, ← hsNorm_sq, Real.sqrt_sq (hsNorm_nonneg M)]

theorem hsNorm_eq_sqrt_physicalTFDNormSq {A B : Type*} [Fintype A] [Fintype B]
    (K : Matrix (A × B) (A × B) ℂ) :
    hsNorm K = Real.sqrt (physicalTFDNormSq K) := by
  rw [← Real.sqrt_sq (hsNorm_nonneg K), hsNorm_sq]
  rfl

theorem hsNorm_conjTranspose {P Q : Type*} [Fintype P] [Fintype Q] (M : Matrix P Q ℂ) :
    hsNorm Mᴴ = hsNorm M := by
  apply (sq_eq_sq₀ (hsNorm_nonneg _) (hsNorm_nonneg _)).mp
  rw [hsNorm_sq, hsNorm_sq, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp [Matrix.conjTranspose_apply, Complex.normSq_conj]

theorem hsNorm_smul {P Q : Type*} [Fintype P] [Fintype Q] (c : ℂ) (M : Matrix P Q ℂ) :
    hsNorm (c • M) = ‖c‖ * hsNorm M := by
  unfold hsNorm
  have h : hsVec (c • M) = c • hsVec M := rfl
  rw [h, norm_smul]

theorem hsNorm_add_le {P Q : Type*} [Fintype P] [Fintype Q] (M N : Matrix P Q ℂ) :
    hsNorm (M + N) ≤ hsNorm M + hsNorm N := by
  unfold hsNorm
  have h : hsVec (M + N) = hsVec M + hsVec N := rfl
  rw [h]
  exact norm_add_le _ _

/-- `hsVec` as a continuous `ℂ`-linear equivalence. -/
def hsVecCLM (P Q : Type*) [Fintype P] [Fintype Q] : Matrix P Q ℂ →L[ℂ] EuclideanSpace ℂ (P × Q) :=
  { toLinearMap :=
      { toFun := hsVec
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    cont := by
      unfold hsVec
      exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun ij => continuous_apply_apply ij.1 ij.2) }

theorem hsNorm_mul_left_le {P Q R : Type*} [Fintype P] [Fintype Q] [Fintype R]
    [DecidableEq P] [DecidableEq Q] (A : Matrix P Q ℂ) (X : Matrix Q R ℂ) :
    hsNorm (A * X) ≤ ‖A‖ * hsNorm X := by
  have hsq : hsNorm (A * X) ^ 2 ≤ (‖A‖ * hsNorm X) ^ 2 := by
    rw [hsNorm_sq, mul_pow, hsNorm_sq]
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ => ?_
    let v : EuclideanSpace ℂ Q := WithLp.toLp 2 fun q => X q r
    have hmul := A.l2_opNorm_mulVec v
    have hsq_v := pow_le_pow_left₀ (norm_nonneg _) hmul 2
    rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2] at hsq_v
    have hlhs : ∑ p : P, ‖((EuclideanSpace.equiv P ℂ).symm (A *ᵥ v.ofLp)).ofLp p‖ ^ 2 =
        ∑ p : P, Complex.normSq ((A * X) p r) := by
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Complex.sq_norm]
      rfl
    have hrhs : ∑ q : Q, ‖v.ofLp q‖ ^ 2 = ∑ q : Q, Complex.normSq (X q r) := by
      refine Finset.sum_congr rfl fun q _ => ?_
      exact Complex.sq_norm (X q r)
    rw [hlhs, hrhs] at hsq_v
    exact hsq_v
  nlinarith [hsNorm_nonneg (A * X), mul_nonneg (norm_nonneg A) (hsNorm_nonneg X)]

theorem hsNorm_mul_right_le {P Q R : Type*} [Fintype P] [Fintype Q] [Fintype R]
    [DecidableEq Q] [DecidableEq R] (X : Matrix P Q ℂ) (B : Matrix Q R ℂ) :
    hsNorm (X * B) ≤ hsNorm X * ‖B‖ := by
  rw [← hsNorm_conjTranspose (X * B), Matrix.conjTranspose_mul]
  calc hsNorm (Bᴴ * Xᴴ) ≤ ‖Bᴴ‖ * hsNorm Xᴴ := hsNorm_mul_left_le Bᴴ Xᴴ
    _ = ‖B‖ * hsNorm X := by rw [Matrix.l2_opNorm_conjTranspose, hsNorm_conjTranspose]
    _ = hsNorm X * ‖B‖ := mul_comm _ _

theorem hsNorm_mul_le_hsNorm {P Q R : Type*} [Fintype P] [Fintype Q] [Fintype R]
    (A : Matrix P Q ℂ) (B : Matrix Q R ℂ) :
    hsNorm (A * B) ≤ hsNorm A * hsNorm B := by
  have hsq : hsNorm (A * B) ^ 2 ≤ (hsNorm A * hsNorm B) ^ 2 := by
    rw [hsNorm_sq, mul_pow, hsNorm_sq, hsNorm_sq]
    have hpt (i : P) (k : R) :
        Complex.normSq ((A * B) i k) ≤
          (∑ j : Q, Complex.normSq (A i j)) * (∑ j : Q, Complex.normSq (B j k)) := by
      rw [← Complex.sq_norm, Matrix.mul_apply]
      calc ‖∑ j : Q, A i j * B j k‖ ^ 2
          ≤ (∑ j : Q, ‖A i j‖ * ‖B j k‖) ^ 2 := by
            refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
            exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => by rw [norm_mul])
        _ ≤ (∑ j : Q, ‖A i j‖ ^ 2) * (∑ j : Q, ‖B j k‖ ^ 2) :=
            Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => ‖A i j‖) (fun j => ‖B j k‖)
        _ = (∑ j : Q, Complex.normSq (A i j)) * (∑ j : Q, Complex.normSq (B j k)) := by
            simp_rw [Complex.sq_norm]
    calc ∑ i : P, ∑ k : R, Complex.normSq ((A * B) i k)
        ≤ ∑ i : P, ∑ k : R, (∑ j : Q, Complex.normSq (A i j)) * (∑ j : Q, Complex.normSq (B j k)) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => hpt i k
      _ = (∑ i : P, ∑ j : Q, Complex.normSq (A i j)) * (∑ k : R, ∑ j : Q, Complex.normSq (B j k)) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
      _ = (∑ i : P, ∑ j : Q, Complex.normSq (A i j)) * (∑ j : Q, ∑ k : R, Complex.normSq (B j k)) := by
          congr 1; exact Finset.sum_comm
  nlinarith [hsNorm_nonneg (A * B), mul_nonneg (hsNorm_nonneg A) (hsNorm_nonneg B)]

theorem norm_trace_mul_le_hsNorm {P Q : Type*} [Fintype P] [Fintype Q]
    (A : Matrix P Q ℂ) (B : Matrix Q P ℂ) :
    ‖(A * B).trace‖ ≤ hsNorm A * hsNorm B := by
  have hsq : ‖(A * B).trace‖ ^ 2 ≤ (hsNorm A * hsNorm B) ^ 2 := by
    rw [mul_pow, hsNorm_sq, hsNorm_sq]
    have h1 : ‖(A * B).trace‖ ≤ ∑ p : P × Q, ‖A p.1 p.2‖ * ‖B p.2 p.1‖ := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => by rw [norm_mul])
    calc ‖(A * B).trace‖ ^ 2
        ≤ (∑ p : P × Q, ‖A p.1 p.2‖ * ‖B p.2 p.1‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ ≤ (∑ p : P × Q, ‖A p.1 p.2‖ ^ 2) * (∑ p : P × Q, ‖B p.2 p.1‖ ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun p : P × Q => ‖A p.1 p.2‖)
            (fun p : P × Q => ‖B p.2 p.1‖)
      _ = (∑ i : P, ∑ j : Q, Complex.normSq (A i j)) * (∑ j : Q, ∑ i : P, Complex.normSq (B j i)) := by
          simp_rw [Complex.sq_norm, Fintype.sum_prod_type]
          congr 1; exact Finset.sum_comm
  nlinarith [norm_nonneg (A * B).trace, mul_nonneg (hsNorm_nonneg A) (hsNorm_nonneg B)]

/-- Operator norm bound for Kronecker products `P ⊗ₖ Q`: `‖P ⊗ₖ Q‖ ≤ ‖P‖ * ‖Q‖`. -/
theorem l2_opNorm_kronecker_le
    {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (P : Matrix A A ℂ) (Q : Matrix B B ℂ) :
    ‖Matrix.kroneckerMap (· * ·) P Q‖ ≤ ‖P‖ * ‖Q‖ := by
  have hleft : ‖Matrix.kroneckerMap (· * ·) P (1 : Matrix B B ℂ)‖ ≤ ‖P‖ := by
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg P) fun v => ?_
    set M := Matrix.kroneckerMap (· * ·) P (1 : Matrix B B ℂ)
    have hsq : ‖(EuclideanSpace.equiv (A × B) ℂ).symm (M *ᵥ v.ofLp)‖ ^ 2 ≤ (‖P‖ * ‖v‖) ^ 2 := by
      rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type,
        Fintype.sum_prod_type, Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun b _ => ?_
      let vb : EuclideanSpace ℂ A := WithLp.toLp 2 fun a => v.ofLp (a, b)
      have hP := pow_le_pow_left₀ (norm_nonneg _) (P.l2_opNorm_mulVec vb) 2
      rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2] at hP
      have hlhs : ∑ a : A, ‖((EuclideanSpace.equiv (A × B) ℂ).symm (M *ᵥ v.ofLp)).ofLp (a, b)‖ ^ 2 =
          ∑ a : A, ‖((EuclideanSpace.equiv A ℂ).symm (P *ᵥ vb.ofLp)).ofLp a‖ ^ 2 := by
        refine Finset.sum_congr rfl fun a _ => ?_
        congr 2
        change (M *ᵥ v.ofLp) (a, b) = (P *ᵥ vb.ofLp) a
        simp [M, Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Fintype.sum_prod_type,
          Matrix.one_apply, vb]
      rw [hlhs]
      exact hP
    exact le_of_sq_le_sq hsq (mul_nonneg (norm_nonneg P) (norm_nonneg v))
  have hright : ‖Matrix.kroneckerMap (· * ·) (1 : Matrix A A ℂ) Q‖ ≤ ‖Q‖ := by
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg Q) fun v => ?_
    set M := Matrix.kroneckerMap (· * ·) (1 : Matrix A A ℂ) Q
    have hsq : ‖(EuclideanSpace.equiv (A × B) ℂ).symm (M *ᵥ v.ofLp)‖ ^ 2 ≤ (‖Q‖ * ‖v‖) ^ 2 := by
      rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type,
        Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_le_sum fun a _ => ?_
      let va : EuclideanSpace ℂ B := WithLp.toLp 2 fun b => v.ofLp (a, b)
      have hQ := pow_le_pow_left₀ (norm_nonneg _) (Q.l2_opNorm_mulVec va) 2
      rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2] at hQ
      have hlhs : ∑ b : B, ‖((EuclideanSpace.equiv (A × B) ℂ).symm (M *ᵥ v.ofLp)).ofLp (a, b)‖ ^ 2 =
          ∑ b : B, ‖((EuclideanSpace.equiv B ℂ).symm (Q *ᵥ va.ofLp)).ofLp b‖ ^ 2 := by
        refine Finset.sum_congr rfl fun b _ => ?_
        congr 2
        change (M *ᵥ v.ofLp) (a, b) = (Q *ᵥ va.ofLp) b
        simp [M, Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Fintype.sum_prod_type,
          Matrix.one_apply, va]
      rw [hlhs]
      exact hQ
    exact le_of_sq_le_sq hsq (mul_nonneg (norm_nonneg Q) (norm_nonneg v))
  have hfac : Matrix.kroneckerMap (· * ·) P Q =
      Matrix.kroneckerMap (· * ·) P (1 : Matrix B B ℂ) *
      Matrix.kroneckerMap (· * ·) (1 : Matrix A A ℂ) Q := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  rw [hfac]
  exact (norm_mul_le _ _).trans (mul_le_mul hleft hright (norm_nonneg _) (norm_nonneg _))

/-- Any Hermitian matrix `V` with L2 operator norm `‖V‖ ≤ w` satisfies `-w I ≤ V ≤ w I`. -/
theorem hermitian_posSemidef_sandwich_of_opNorm_le
    {I : Type*} [Fintype I] [DecidableEq I]
    (V : Matrix I I ℂ) (hV : V.IsHermitian) (w : ℝ) (hw : ‖V‖ ≤ w) :
    ((w : ℂ) • (1 : Matrix I I ℂ) - V).PosSemidef ∧
    (V + (w : ℂ) • (1 : Matrix I I ℂ)).PosSemidef := by
  have heig : ∀ i : I, |hV.eigenvalues i| ≤ w := by
    intro i
    let v : EuclideanSpace ℂ I := hV.eigenvectorBasis i
    have hv_norm : ‖v‖ = 1 := hV.eigenvectorBasis.orthonormal.1 i
    have hv_eq : V *ᵥ v = (hV.eigenvalues i : ℂ) • (v : I → ℂ) := hV.mulVec_eigenvectorBasis i
    have hnorm_v : ‖(WithLp.toLp 2 (V *ᵥ v) : EuclideanSpace ℂ I)‖ = |hV.eigenvalues i| := by
      have h1 : (WithLp.toLp 2 (V *ᵥ v) : EuclideanSpace ℂ I) = (hV.eigenvalues i : ℂ) • v := by
        ext k; exact congrFun hv_eq k
      rw [h1, norm_smul, Complex.norm_real, Real.norm_eq_abs, hv_norm, mul_one]
    have hle := V.l2_opNorm_mulVec v
    have hle' : ‖(WithLp.toLp 2 (V *ᵥ v) : EuclideanSpace ℂ I)‖ ≤ ‖V‖ * ‖v‖ := hle
    rw [hnorm_v, hv_norm, mul_one] at hle'
    exact hle'.trans hw
  let U := (hV.eigenvectorUnitary : Matrix I I ℂ)
  have hUU : U * Uᴴ = 1 := Unitary.coe_mul_star_self hV.eigenvectorUnitary
  have hspec : V = U * Matrix.diagonal (fun i => (hV.eigenvalues i : ℂ)) * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply] using hV.spectral_theorem
  have hdiag_w : Matrix.diagonal (fun _ : I => (w : ℂ)) = (w : ℂ) • (1 : Matrix I I ℂ) := by
    ext i j; by_cases h : i = j <;> simp [h]
  constructor
  · have hrew : (w : ℂ) • (1 : Matrix I I ℂ) - V =
        U * Matrix.diagonal (fun i => ((w - hV.eigenvalues i : ℝ) : ℂ)) * Uᴴ := by
      conv_lhs => rw [hspec, ← hUU]
      have h1 : (w : ℂ) • (U * Uᴴ) = U * Matrix.diagonal (fun _ : I => (w : ℂ)) * Uᴴ := by
        rw [hdiag_w, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
      rw [h1, ← Matrix.sub_mul, ← Matrix.mul_sub]
      congr 2; ext i j; by_cases h : i = j <;> simp [h]
    rw [hrew]
    have hdiag : (Matrix.diagonal (fun i : I => ((w - hV.eigenvalues i : ℝ) : ℂ))).PosSemidef := by
      rw [Matrix.posSemidef_diagonal_iff]
      intro i
      rw [RCLike.nonneg_iff]
      exact ⟨by simpa using (sub_nonneg.mpr (abs_le.mp (heig i)).2), by simp⟩
    simpa [Matrix.conjTranspose_conjTranspose] using hdiag.conjTranspose_mul_mul_same Uᴴ
  · have hrew : V + (w : ℂ) • (1 : Matrix I I ℂ) =
        U * Matrix.diagonal (fun i => ((hV.eigenvalues i + w : ℝ) : ℂ)) * Uᴴ := by
      conv_lhs => rw [hspec, ← hUU]
      have h1 : (w : ℂ) • (U * Uᴴ) = U * Matrix.diagonal (fun _ : I => (w : ℂ)) * Uᴴ := by
        rw [hdiag_w, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
      rw [h1, ← Matrix.add_mul, ← Matrix.mul_add]
      congr 2; ext i j; by_cases h : i = j <;> simp [h]
    rw [hrew]
    have hdiag : (Matrix.diagonal (fun i : I => ((hV.eigenvalues i + w : ℝ) : ℂ))).PosSemidef := by
      rw [Matrix.posSemidef_diagonal_iff]
      intro i
      rw [RCLike.nonneg_iff]
      exact ⟨by simpa using (show 0 ≤ hV.eigenvalues i + w by linarith [(abs_le.mp (heig i)).1]), by simp⟩
    simpa [Matrix.conjTranspose_conjTranspose] using hdiag.conjTranspose_mul_mul_same Uᴴ

/-- Rectangular nuclear (Schatten-1) norm via square block embedding into `MatrixTraceNorm`:
`rectNuclearNorm M = traceNorm (fromBlocks 0 M 0 0) = Tr(√(M Mᴴ))`. -/
def rectNuclearNorm {P Q : Type*} [Fintype P] [Fintype Q] [DecidableEq P] [DecidableEq Q]
    (M : Matrix P Q ℂ) : ℝ :=
  traceNorm (Matrix.fromBlocks (0 : Matrix P P ℂ) M (0 : Matrix Q P ℂ) (0 : Matrix Q Q ℂ))

/-- Universe-polymorphic trace of `CFC.sqrt X` for any PSD matrix `X`. -/
private theorem sqrt_posSemidef_trace_re
    {I : Type*} [Fintype I] [DecidableEq I] (X : Matrix I I ℂ) (hX : X.PosSemidef) :
    (CFC.sqrt X).trace.re = ∑ i : I, Real.sqrt (hX.isHermitian.eigenvalues i) := by
  letI : CStarAlgebra (Matrix I I ℂ) := {}
  let U := (hX.isHermitian.eigenvectorUnitary : Matrix I I ℂ)
  let d : I → ℂ := fun i => (Real.sqrt (hX.isHermitian.eigenvalues i) : ℂ)
  let R : Matrix I I ℂ := U * Matrix.diagonal d * Uᴴ
  have hR_psd : R.PosSemidef := by
    have hd : (Matrix.diagonal d).PosSemidef := by
      rw [Matrix.posSemidef_diagonal_iff]
      intro i; rw [RCLike.nonneg_iff]; exact ⟨by simp [d, Real.sqrt_nonneg], by simp [d]⟩
    simpa [R, Matrix.conjTranspose_conjTranspose] using hd.conjTranspose_mul_mul_same Uᴴ
  have hR_sq : R * R = X := by
    have hUU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hX.isHermitian.eigenvectorUnitary
    calc R * R = U * Matrix.diagonal d * (Uᴴ * U) * Matrix.diagonal d * Uᴴ := by
          simp [R, Matrix.mul_assoc]
      _ = U * (Matrix.diagonal d * Matrix.diagonal d) * Uᴴ := by
          rw [hUU, Matrix.mul_one]; simp [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun i => (hX.isHermitian.eigenvalues i : ℂ)) * Uᴴ := by
          congr 2; rw [Matrix.diagonal_mul_diagonal]; congr 1; ext i
          simp only [d, ← Complex.ofReal_mul, Real.mul_self_sqrt (hX.eigenvalues_nonneg i)]
      _ = X := by simpa [U, Unitary.conjStarAlgAut_apply] using hX.isHermitian.spectral_theorem.symm
  have hEq : CFC.sqrt X = R :=
    (CFC.sqrt_eq_iff X R (Matrix.nonneg_iff_posSemidef.mpr hX)
      (Matrix.nonneg_iff_posSemidef.mpr hR_psd)).mpr hR_sq
  rw [hEq]
  have hUU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hX.isHermitian.eigenvectorUnitary
  rw [Matrix.trace_mul_cycle, hUU, Matrix.one_mul, Matrix.trace_diagonal, Complex.re_sum]
  simp [d]

/-- Exact equality `rectNuclearNorm M = (CFC.sqrt (M * Mᴴ)).trace.re` (and sum of singular values). -/
theorem rectNuclearNorm_eq_sqrt_trace {P Q : Type*} [Fintype P] [Fintype Q]
    [DecidableEq P] [DecidableEq Q] (M : Matrix P Q ℂ) :
    rectNuclearNorm M = (CFC.sqrt (M * Mᴴ)).trace.re := by
  letI : CStarAlgebra (Matrix P P ℂ) := {}
  letI : CStarAlgebra (Matrix Q Q ℂ) := {}
  letI : CStarAlgebra (Matrix (P ⊕ Q) (P ⊕ Q) ℂ) := {}
  set S : Matrix (P ⊕ Q) (P ⊕ Q) ℂ := Matrix.fromBlocks 0 M 0 0
  have hS_adj : Sᴴ = Matrix.fromBlocks 0 0 Mᴴ 0 := by
    simp [S, Matrix.fromBlocks_conjTranspose]
  have hSS : Sᴴ * S = Matrix.fromBlocks (0 : Matrix P P ℂ) 0 0 (Mᴴ * M) := by
    rw [hS_adj]; simp [S, Matrix.fromBlocks_multiply]
  have hfrom_psd : ∀ B : Matrix Q Q ℂ, B.PosSemidef →
      (Matrix.fromBlocks (0 : Matrix P P ℂ) 0 0 B).PosSemidef := by
    intro B hB
    set R := CFC.sqrt B
    have hR_herm : Rᴴ = R := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)).1.eq
    have hR_sq : Rᴴ * R = B := by rw [hR_herm]; exact CFC.sqrt_mul_sqrt_self B (Matrix.nonneg_iff_posSemidef.mpr hB)
    have hfac : Matrix.fromBlocks (0 : Matrix P P ℂ) 0 0 B =
        (Matrix.fromBlocks (0 : Matrix P P ℂ) 0 0 R)ᴴ * Matrix.fromBlocks (0 : Matrix P P ℂ) 0 0 R := by
      simp [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply, hR_sq]
    rw [hfac]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  have hsqrt_bot : ∀ B : Matrix Q Q ℂ, B.PosSemidef →
      CFC.sqrt (Matrix.fromBlocks (0 : Matrix P P ℂ) 0 0 B) =
        Matrix.fromBlocks (0 : Matrix P P ℂ) 0 0 (CFC.sqrt B) := by
    intro B hB
    have hR_nn : (0 : Matrix (P ⊕ Q) (P ⊕ Q) ℂ) ≤ Matrix.fromBlocks 0 0 0 (CFC.sqrt B) :=
      Matrix.nonneg_iff_posSemidef.mpr (hfrom_psd (CFC.sqrt B)
        (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)))
    have hR_sq : Matrix.fromBlocks (0 : Matrix P P ℂ) 0 0 (CFC.sqrt B) *
        Matrix.fromBlocks (0 : Matrix P P ℂ) 0 0 (CFC.sqrt B) =
        Matrix.fromBlocks (0 : Matrix P P ℂ) 0 0 B := by
      simp [Matrix.fromBlocks_multiply, CFC.sqrt_mul_sqrt_self B (Matrix.nonneg_iff_posSemidef.mpr hB)]
    exact (CFC.sqrt_eq_iff _ _ (Matrix.nonneg_iff_posSemidef.mpr (hfrom_psd B hB)) hR_nn).mpr hR_sq
  have htr_M : (CFC.sqrt (Mᴴ * M)).trace.re = (CFC.sqrt (M * Mᴴ)).trace.re := by
    have hA : (Mᴴ * M).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self M
    have hB : (M * Mᴴ).PosSemidef := Matrix.posSemidef_self_mul_conjTranspose M
    rw [sqrt_posSemidef_trace_re (Mᴴ * M) hA, sqrt_posSemidef_trace_re (M * Mᴴ) hB]
    have hchar : (Polynomial.X : Polynomial ℂ) ^ Fintype.card P * (Mᴴ * M).charpoly =
        (Polynomial.X : Polynomial ℂ) ^ Fintype.card Q * (M * Mᴴ).charpoly :=
      Matrix.charpoly_mul_comm' Mᴴ M
    have hroots := congrArg Polynomial.roots hchar
    rw [Polynomial.roots_mul (mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero)
          (Matrix.charpoly_monic _).ne_zero),
        Polynomial.roots_mul (mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero)
          (Matrix.charpoly_monic _).ne_zero),
        Polynomial.roots_X_pow, Polynomial.roots_X_pow] at hroots
    have hsum := congrArg (fun r : Multiset ℂ => (r.map (fun x => Real.sqrt x.re)).sum) hroots
    simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_nsmul, Multiset.map_singleton,
      Complex.zero_re, Real.sqrt_zero, Multiset.sum_nsmul, Multiset.sum_singleton, nsmul_zero,
      zero_add] at hsum
    rw [hA.isHermitian.roots_charpoly_eq_eigenvalues, hB.isHermitian.roots_charpoly_eq_eigenvalues] at hsum
    simpa [Multiset.map_map] using hsum
  change (CFC.sqrt (Sᴴ * S)).trace.re = _
  rw [hSS, hsqrt_bot (Mᴴ * M) (Matrix.posSemidef_conjTranspose_mul_self M)]
  have htr_fb : (Matrix.fromBlocks (0 : Matrix P P ℂ) 0 0 (CFC.sqrt (Mᴴ * M))).trace =
      (CFC.sqrt (Mᴴ * M)).trace := by
    simp [Matrix.trace, Matrix.diag, Fintype.sum_sum_type]
  rw [htr_fb, htr_M]

/-- Exact singular-value sum formula for `rectNuclearNorm` on `physicalVectorizedCut K`. -/
theorem rectNuclearNorm_physicalVectorizedCut_eq
    {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (K : Matrix (A × B) (A × B) ℂ) (hK : 0 < physicalTFDNormSq K) :
    rectNuclearNorm (physicalVectorizedCut K) =
      ∑ i : A × A, Real.sqrt (physicalTFDNormSq K *
        spectralDensityEigenvalues (physicalTFDReducedDensity K hK) i) := by
  letI : CStarAlgebra (Matrix (A × A) (A × A) ℂ) := {}
  rw [rectNuclearNorm_eq_sqrt_trace]
  set Z := physicalTFDNormSq K
  set ρ := physicalTFDReducedDensity K hK
  have hgram : physicalVectorizedCut K * (physicalVectorizedCut K)ᴴ = Z • ρ.matrix :=
    (jt_tfd_physical_gram_realignment K hK).symm
  rw [hgram]
  let U := (ρ.positive.isHermitian.eigenvectorUnitary : Matrix (A × A) (A × A) ℂ)
  let d : A × A → ℂ := fun i => (Real.sqrt (Z * spectralDensityEigenvalues ρ i) : ℂ)
  let R : Matrix (A × A) (A × A) ℂ := U * Matrix.diagonal d * Uᴴ
  have hR_psd : R.PosSemidef := by
    have hd : (Matrix.diagonal d).PosSemidef := by
      rw [Matrix.posSemidef_diagonal_iff]
      intro i; rw [RCLike.nonneg_iff]; exact ⟨by simp [d, Real.sqrt_nonneg], by simp [d]⟩
    simpa [R, Matrix.conjTranspose_conjTranspose] using hd.conjTranspose_mul_mul_same Uᴴ
  have hR_sq : R * R = Z • ρ.matrix := by
    have hUU : Uᴴ * U = 1 := Unitary.coe_star_mul_self ρ.positive.isHermitian.eigenvectorUnitary
    calc R * R = U * Matrix.diagonal d * (Uᴴ * U) * Matrix.diagonal d * Uᴴ := by
          simp [R, Matrix.mul_assoc]
      _ = U * (Matrix.diagonal d * Matrix.diagonal d) * Uᴴ := by
          rw [hUU, Matrix.mul_one]; simp [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun i => ((Z * spectralDensityEigenvalues ρ i : ℝ) : ℂ)) * Uᴴ := by
          congr 2; rw [Matrix.diagonal_mul_diagonal]; congr 1; ext i
          simp only [d, ← Complex.ofReal_mul]
          congr 1
          exact Real.mul_self_sqrt (mul_nonneg hK.le (ρ.positive.eigenvalues_nonneg i))
      _ = Z • (U * Matrix.diagonal (fun i => (spectralDensityEigenvalues ρ i : ℂ)) * Uᴴ) := by
          have hdiag : Matrix.diagonal (fun i => ((Z * spectralDensityEigenvalues ρ i : ℝ) : ℂ)) =
              Z • Matrix.diagonal (fun i => (spectralDensityEigenvalues ρ i : ℂ)) := by
            ext i j; by_cases h : i = j <;> simp [h, Complex.real_smul]
          rw [hdiag, Matrix.mul_smul, Matrix.smul_mul]
      _ = Z • ρ.matrix := by
          congr 1
          simpa [U, Unitary.conjStarAlgAut_apply, spectralDensityEigenvalues] using
            ρ.positive.isHermitian.spectral_theorem.symm
  have hEq : CFC.sqrt (Z • ρ.matrix) = R :=
    (CFC.sqrt_eq_iff _ R (Matrix.nonneg_iff_posSemidef.mpr (ρ.positive.smul hK.le))
      (Matrix.nonneg_iff_posSemidef.mpr hR_psd)).mpr hR_sq
  rw [hEq]
  have hUU : Uᴴ * U = 1 := Unitary.coe_star_mul_self ρ.positive.isHermitian.eigenvectorUnitary
  rw [Matrix.trace_mul_cycle, hUU, Matrix.one_mul, Matrix.trace_diagonal, Complex.re_sum]
  simp [d]

theorem rectNuclearNorm_nonneg {P Q : Type*} [Fintype P] [Fintype Q]
    [DecidableEq P] [DecidableEq Q] (M : Matrix P Q ℂ) :
    0 ≤ rectNuclearNorm M := traceNorm_nonneg_all _

theorem rectNuclearNorm_add_le {P Q : Type*} [Fintype P] [Fintype Q]
    [DecidableEq P] [DecidableEq Q] (M N : Matrix P Q ℂ) :
    rectNuclearNorm (M + N) ≤ rectNuclearNorm M + rectNuclearNorm N := by
  unfold rectNuclearNorm
  have h : Matrix.fromBlocks (0 : Matrix P P ℂ) (M + N) (0 : Matrix Q P ℂ) (0 : Matrix Q Q ℂ) =
      Matrix.fromBlocks 0 M 0 0 + Matrix.fromBlocks 0 N 0 0 := by
    rw [Matrix.fromBlocks_add]; simp
  rw [h]
  exact traceNorm_add_le _ _

theorem rectNuclearNorm_smul {P Q : Type*} [Fintype P] [Fintype Q]
    [DecidableEq P] [DecidableEq Q] (c : ℂ) (M : Matrix P Q ℂ) :
    rectNuclearNorm (c • M) = ‖c‖ * rectNuclearNorm M := by
  letI : CStarAlgebra (Matrix P P ℂ) := {}
  rw [rectNuclearNorm_eq_sqrt_trace, rectNuclearNorm_eq_sqrt_trace]
  have hmul : (c • M) * (c • M)ᴴ = ((‖c‖ ^ 2 : ℝ) • (M * Mᴴ)) := by
    ext i j
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.conjTranspose_smul,
      Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
    calc star c * (c * (M * Mᴴ) i j)
        = (c * (starRingEnd ℂ) c) * (M * Mᴴ) i j := by rw [Complex.star_def]; ring
      _ = ((‖c‖ ^ 2 : ℝ) : ℂ) * (M * Mᴴ) i j := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hmul]
  have hB : (M * Mᴴ).PosSemidef := Matrix.posSemidef_self_mul_conjTranspose M
  have hR_nn : (0 : Matrix P P ℂ) ≤ ‖c‖ • CFC.sqrt (M * Mᴴ) :=
    smul_nonneg (norm_nonneg c) (CFC.sqrt_nonneg _)
  have hR_sq : (‖c‖ • CFC.sqrt (M * Mᴴ)) * (‖c‖ • CFC.sqrt (M * Mᴴ)) = (‖c‖ ^ 2 : ℝ) • (M * Mᴴ) := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq,
      CFC.sqrt_mul_sqrt_self _ (Matrix.nonneg_iff_posSemidef.mpr hB)]
  have hEq : CFC.sqrt ((‖c‖ ^ 2 : ℝ) • (M * Mᴴ)) = ‖c‖ • CFC.sqrt (M * Mᴴ) :=
    (CFC.sqrt_eq_iff _ _ (Matrix.nonneg_iff_posSemidef.mpr (hB.smul (sq_nonneg _)))
      hR_nn).mpr hR_sq
  rw [hEq, Matrix.trace_smul, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]

theorem rectNuclearNorm_sum_le {ι P Q : Type*} [Fintype P] [Fintype Q]
    [DecidableEq P] [DecidableEq Q] (s : Finset ι) (f : ι → Matrix P Q ℂ) :
    rectNuclearNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, rectNuclearNorm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    rw [rectNuclearNorm_eq_sqrt_trace]
    simp [CFC.sqrt_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (rectNuclearNorm_add_le _ _).trans (add_le_add le_rfl ih)

theorem rectNuclearNorm_le_sqrt_card_mul_hsNorm {P Q : Type*} [Fintype P] [Fintype Q]
    [DecidableEq P] [DecidableEq Q] (M : Matrix P Q ℂ) :
    rectNuclearNorm M ≤ Real.sqrt (Fintype.card P : ℝ) * hsNorm M := by
  letI : CStarAlgebra (Matrix P P ℂ) := {}
  rw [rectNuclearNorm_eq_sqrt_trace]
  have hB : (M * Mᴴ).PosSemidef := Matrix.posSemidef_self_mul_conjTranspose M
  have htrR : (CFC.sqrt (M * Mᴴ)).trace.re = ∑ i : P, Real.sqrt (hB.isHermitian.eigenvalues i) :=
    sqrt_posSemidef_trace_re (M * Mᴴ) hB
  have htrB : (M * Mᴴ).trace.re = ∑ i : P, hB.isHermitian.eigenvalues i := by
    simpa [Complex.re_sum, Complex.ofReal_re] using congrArg Complex.re hB.isHermitian.trace_eq_sum_eigenvalues
  rw [htrR, hsNorm_eq_sqrt_trace, htrB]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset P)
    (fun _ => (1 : ℝ)) (fun i => Real.sqrt (hB.isHermitian.eigenvalues i))
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hcs
  have hsq_sum : (∑ i : P, Real.sqrt (hB.isHermitian.eigenvalues i) ^ 2) =
      ∑ i : P, hB.isHermitian.eigenvalues i :=
    Finset.sum_congr rfl fun i _ => Real.sq_sqrt (hB.eigenvalues_nonneg i)
  rw [hsq_sum] at hcs
  have hnn : 0 ≤ ∑ i : P, Real.sqrt (hB.isHermitian.eigenvalues i) :=
    Finset.sum_nonneg fun i _ => Real.sqrt_nonneg _
  rw [← Real.sqrt_mul (Nat.cast_nonneg _)]
  exact Real.le_sqrt_of_sq_le hcs

/-- Rank-one realignment nuclear norm identity: for ANY `M_1 : Matrix A A ℂ` and `M_2 : Matrix B B ℂ`,
`rectNuclearNorm (physicalVectorizedCut (M_1 ⊗ₖ M_2)) = hsNorm M_1 * hsNorm M_2`. -/
theorem rectNuclearNorm_physicalVectorizedCut_kronecker
    {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (M_1 : Matrix A A ℂ) (M_2 : Matrix B B ℂ) :
    rectNuclearNorm (physicalVectorizedCut (Matrix.kroneckerMap (· * ·) M_1 M_2)) =
      hsNorm M_1 * hsNorm M_2 := by
  letI : CStarAlgebra (Matrix (A × A) (A × A) ℂ) := {}
  rw [rectNuclearNorm_eq_sqrt_trace]
  set R := physicalVectorizedCut (Matrix.kroneckerMap (· * ·) M_1 M_2)
  let v : A × A → ℂ := fun u => M_1 u.1 u.2
  let P_rank1 : Matrix (A × A) (A × A) ℂ := fun u w => v u * star (v w)
  have hRR : R * Rᴴ = (hsNorm M_2 ^ 2 : ℝ) • P_rank1 := by
    ext u w
    simp only [R, physicalVectorizedCut, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.kroneckerMap_apply, Matrix.smul_apply, Complex.real_smul, P_rank1, v, hsNorm_sq,
      Fintype.sum_prod_type]
    have hfactor : ∀ b1 b2 : B,
        M_1 u.1 u.2 * M_2 b1 b2 * star (M_1 w.1 w.2 * M_2 b1 b2) =
        (Complex.normSq (M_2 b1 b2) : ℂ) * (M_1 u.1 u.2 * star (M_1 w.1 w.2)) := by
      intro b1 b2
      rw [star_mul', Complex.star_def, ← Complex.mul_conj]
      ring
    simp_rw [hfactor, ← Finset.sum_mul, Complex.ofReal_sum]
  by_cases h1 : hsNorm M_1 = 0
  · have hM1_zero : M_1 = 0 := by
      have h0 : hsVec M_1 = 0 := norm_eq_zero.mp h1
      ext i j; exact congrArg (fun x : EuclideanSpace ℂ (A × A) => x (i, j)) h0
    have hRR0 : R * Rᴴ = 0 := by rw [hRR]; ext u w; simp [P_rank1, v, hM1_zero]
    rw [hRR0, CFC.sqrt_zero, Matrix.trace_zero, Complex.zero_re, h1, zero_mul]
  · have h1_pos : 0 < hsNorm M_1 := lt_of_le_of_ne (hsNorm_nonneg M_1) (Ne.symm h1)
    let Q : Matrix (A × A) (A × A) ℂ := (hsNorm M_2 / hsNorm M_1) • P_rank1
    have hP_psd : P_rank1.PosSemidef := by
      let Cmat : Matrix (A × A) Unit ℂ := fun u _ => v u
      have hcol : P_rank1 = Cmat * Cmatᴴ := by
        ext u w; simp [P_rank1, Cmat, Matrix.mul_apply, Matrix.conjTranspose_apply]
      rw [hcol]
      exact Matrix.posSemidef_self_mul_conjTranspose _
    have hQ_nn : (0 : Matrix (A × A) (A × A) ℂ) ≤ Q :=
      Matrix.nonneg_iff_posSemidef.mpr (hP_psd.smul (div_nonneg (hsNorm_nonneg M_2) h1_pos.le))
    have hP_sq : P_rank1 * P_rank1 = (hsNorm M_1 ^ 2 : ℝ) • P_rank1 := by
      ext u w
      simp only [Matrix.mul_apply, P_rank1, v, Matrix.smul_apply, Complex.real_smul, hsNorm_sq,
        Fintype.sum_prod_type]
      have hf : ∀ x1 x2 : A, M_1 u.1 u.2 * star (M_1 x1 x2) * (M_1 x1 x2 * star (M_1 w.1 w.2)) =
          (Complex.normSq (M_1 x1 x2) : ℂ) * (M_1 u.1 u.2 * star (M_1 w.1 w.2)) := by
        intro x1 x2
        rw [Complex.star_def, ← Complex.mul_conj]
        ring
      simp_rw [hf, ← Finset.sum_mul, Complex.ofReal_sum]
    have hQ_sq : Q * Q = R * Rᴴ := by
      rw [hRR]
      dsimp only [Q]
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hP_sq, smul_smul]
      congr 1
      field_simp [h1_pos.ne']
    have hEq : CFC.sqrt (R * Rᴴ) = Q :=
      (CFC.sqrt_eq_iff _ Q (Matrix.nonneg_iff_posSemidef.mpr (Matrix.posSemidef_self_mul_conjTranspose R))
        hQ_nn).mpr hQ_sq
    rw [hEq]
    dsimp only [Q]
    rw [Matrix.trace_smul, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    have htrP : P_rank1.trace.re = hsNorm M_1 ^ 2 := by
      rw [hsNorm_sq]
      simp only [Matrix.trace, Matrix.diag_apply, P_rank1, v, Complex.re_sum, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a1 _ => Finset.sum_congr rfl fun a2 _ => ?_
      rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
    rw [htrP]
    field_simp [h1_pos.ne']

/-- Continuity of `rectNuclearNorm` (from subadditivity and `rectNuclearNorm M ≤ √(card P) * hsNorm M`). -/
theorem continuous_rectNuclearNorm {P Q : Type*} [Fintype P] [Fintype Q]
    [DecidableEq P] [DecidableEq Q] :
    Continuous (rectNuclearNorm (P := P) (Q := Q)) := by
  have hlip : ∀ M N : Matrix P Q ℂ,
      |rectNuclearNorm M - rectNuclearNorm N| ≤ Real.sqrt (Fintype.card P : ℝ) * hsNorm (M - N) := by
    intro M N
    have h1 : rectNuclearNorm M ≤ rectNuclearNorm N + rectNuclearNorm (M - N) := by
      simpa [add_sub_cancel] using rectNuclearNorm_add_le N (M - N)
    have h2 : rectNuclearNorm N ≤ rectNuclearNorm M + rectNuclearNorm (N - M) := by
      simpa [add_sub_cancel] using rectNuclearNorm_add_le M (N - M)
    have hneg : rectNuclearNorm (N - M) = rectNuclearNorm (M - N) := by
      have : N - M = (-1 : ℂ) • (M - N) := by ext i j; simp
      rw [this, rectNuclearNorm_smul]; simp
    rw [hneg] at h2
    have hsub := rectNuclearNorm_le_sqrt_card_mul_hsNorm (M - N)
    rw [abs_le]; constructor <;> linarith
  rw [Metric.continuous_iff]
  intro M ε hε
  set C := Real.sqrt (Fintype.card P : ℝ) + 1
  have hC : 0 < C := by positivity
  have hcont_hs : Continuous (fun N : Matrix P Q ℂ => hsNorm (N - M)) :=
    (hsVecCLM P Q).continuous.norm.comp (continuous_id.sub continuous_const)
  obtain ⟨δ, hδ, hball⟩ := Metric.continuous_iff.mp hcont_hs M (ε / C) (div_pos hε hC)
  refine ⟨δ, hδ, fun N hN => ?_⟩
  have hN' := hball N hN
  rw [Real.dist_eq, sub_self] at hN'
  have hhs0 : hsNorm (0 : Matrix P Q ℂ) = 0 := by
    unfold hsNorm hsVec
    exact norm_eq_zero.mpr (by ext ij; simp)
  rw [hhs0, sub_zero, abs_of_nonneg (hsNorm_nonneg _)] at hN'
  rw [Real.dist_eq]
  calc |rectNuclearNorm N - rectNuclearNorm M|
      ≤ Real.sqrt (Fintype.card P : ℝ) * hsNorm (N - M) := hlip N M
    _ ≤ C * hsNorm (N - M) := mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (hsNorm_nonneg _)
    _ < C * (ε / C) := mul_lt_mul_of_pos_left hN' hC
    _ = ε := mul_div_cancel₀ ε hC.ne'

/-- Interval integral inequality for `rectNuclearNorm` of continuous matrix-valued curves,
proved directly from Riemann sums / convexity of the sublinear continuous functional
`rectNuclearNorm` (using `traceNorm_attained` duality!). -/
theorem rectNuclearNorm_intervalIntegral_le
    {P Q : Type*} [Fintype P] [Fintype Q] [DecidableEq P] [DecidableEq Q]
    (f : ℝ → Matrix P Q ℂ) (a b : ℝ) (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b)) :
    rectNuclearNorm (∫ s in a..b, f s) ≤ ∫ s in a..b, rectNuclearNorm (f s) := by
  let embed : Matrix P Q ℂ →L[ℝ] Matrix (P ⊕ Q) (P ⊕ Q) ℂ :=
    { toLinearMap :=
        { toFun := fun M => Matrix.fromBlocks 0 M 0 0
          map_add' := fun M N => by rw [Matrix.fromBlocks_add]; simp
          map_smul' := fun r M => by
            ext i j; rcases i with i | i <;> rcases j with j | j <;> simp }
      cont := by
        apply continuous_matrix
        intro i j
        rcases i with i | i <;> rcases j with j | j <;>
          simp [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
            Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂]
        · exact continuous_const
        · exact continuous_apply_apply i j
        · exact continuous_const
        · exact continuous_const }
  have hint_f : IntervalIntegrable f volume a b := hf.intervalIntegrable_of_Icc hab
  obtain ⟨T, hT_norm, hT_att⟩ := traceNorm_attained (embed (∫ s in a..b, f s))
  change traceNorm (embed (∫ s in a..b, f s)) ≤ ∫ s in a..b, rectNuclearNorm (f s)
  rw [← hT_att]
  let pairCLM : Matrix P Q ℂ →L[ℝ] ℝ :=
    { toLinearMap :=
        { toFun := fun M => (Matrix.trace (T * embed M)).re
          map_add' := fun M N => by rw [map_add, Matrix.mul_add, Matrix.trace_add, Complex.add_re]
          map_smul' := fun r M => by
            rw [map_smul, Matrix.mul_smul, Matrix.trace_smul, Complex.real_smul,
              Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
            rfl }
      cont := by
        have h1 : Continuous (fun M : Matrix P Q ℂ => Matrix.trace (T * embed M)) := by
          change Continuous (fun M : Matrix P Q ℂ => ∑ i : P ⊕ Q, (T * embed M) i i)
          refine continuous_finset_sum _ fun i _ => ?_
          exact ((continuous_const.mul embed.continuous).matrix_elem i i)
        exact Complex.continuous_re.comp h1 }
  have heq_int : (Matrix.trace (T * embed (∫ s in a..b, f s))).re =
      ∫ s in a..b, (Matrix.trace (T * embed (f s))).re := by
    change pairCLM (∫ s in a..b, f s) = ∫ s in a..b, pairCLM (f s)
    exact (pairCLM.intervalIntegral_comp_comm hint_f).symm
  rw [heq_int]
  have hcont_left : ContinuousOn (fun s => (Matrix.trace (T * embed (f s))).re) (Set.Icc a b) :=
    pairCLM.continuous.comp_continuousOn hf
  have hcont_right : ContinuousOn (fun s => rectNuclearNorm (f s)) (Set.Icc a b) :=
    continuous_rectNuclearNorm.comp_continuousOn hf
  refine intervalIntegral.integral_mono_on hab (hcont_left.intervalIntegrable_of_Icc hab)
    (hcont_right.intervalIntegrable_of_Icc hab) fun s _ => ?_
  calc (Matrix.trace (T * embed (f s))).re
      ≤ ‖T‖ * traceNorm (embed (f s)) := trace_pair_le_traceNorm T (embed (f s))
    _ ≤ 1 * traceNorm (embed (f s)) := mul_le_mul_of_nonneg_right hT_norm (traceNorm_nonneg_all _)
    _ = rectNuclearNorm (f s) := by rw [one_mul]; rfl

/-! ### Multilinear Thermal Hilbert–Schmidt Interpolation via `PhragmenLindelof.vertical_strip` -/

/-- Spectral norm bound for `exp (c • H)` when `H` is Hermitian:
for any `c : ℂ` and Hermitian `H`, `‖exp (c • H)‖ ≤ exp (|c.re| * ‖H‖)` (in L2 operator norm),
and when `c.re = 0`, `exp (c • H)` is unitary (`‖exp (c • H)‖ ≤ 1`). -/
theorem hermitian_exp_unitary_of_re_zero
    {I : Type*} [Fintype I] [DecidableEq I]
    (H : Matrix I I ℂ) (hH : H.IsHermitian) (y : ℝ) :
    let U := NormedSpace.exp ((Complex.I * (y : ℂ)) • H)
    Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ ‖U‖ ≤ 1 := by
  letI : NormedAlgebra ℚ (Matrix I I ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  dsimp only
  set U := NormedSpace.exp ((Complex.I * (y : ℂ)) • H)
  have hstar : Uᴴ = NormedSpace.exp ((-(Complex.I * (y : ℂ))) • H) := by
    change star (NormedSpace.exp ((Complex.I * (y : ℂ)) • H)) = _
    rw [NormedSpace.star_exp, star_smul, (show star H = H from hH)]
    congr 1; simp
  have hcomm : Commute ((-(Complex.I * (y : ℂ))) • H) ((Complex.I * (y : ℂ)) • H) := by
    show ((-(Complex.I * (y : ℂ))) • H) * ((Complex.I * (y : ℂ)) • H) =
      ((Complex.I * (y : ℂ)) • H) * ((-(Complex.I * (y : ℂ))) • H)
    simp [smul_smul]
  have h1 : Uᴴ * U = 1 := by
    rw [hstar, ← NormedSpace.exp_add_of_commute hcomm, ← add_smul, neg_add_cancel, zero_smul,
      NormedSpace.exp_zero]
  have h2 : U * Uᴴ = 1 := by
    rw [hstar, ← NormedSpace.exp_add_of_commute hcomm.symm, ← add_smul, add_neg_cancel, zero_smul,
      NormedSpace.exp_zero]
  have h3 : ‖U‖ ≤ 1 := matrix_unitary_norm_le_one ⟨U, Matrix.mem_unitaryGroup_iff'.mpr h1⟩
  exact ⟨h1, h2, h3⟩

/-- For any Hermitian `H` and `z : ℂ`, `exp (z • H)` splits into `exp (z.re • H) * exp (i z.im • H)`
where the second factor is unitary, and `‖exp (z • H)‖ ≤ exp (|z.re| * ‖H‖)`. -/
theorem hermitian_exp_l2_opNorm_le
    {I : Type*} [Fintype I] [DecidableEq I]
    (H : Matrix I I ℂ) (hH : H.IsHermitian) (z : ℂ) :
    ‖NormedSpace.exp (z • H)‖ ≤ Real.exp (|z.re| * ‖H‖) := by
  letI : NormedAlgebra ℚ (Matrix I I ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  have hsplit : z • H = (z.re : ℂ) • H + (Complex.I * (z.im : ℂ)) • H := by
    rw [← add_smul]; congr 1
    apply Complex.ext <;> simp
  have hcomm : Commute ((z.re : ℂ) • H) ((Complex.I * (z.im : ℂ)) • H) := by
    show ((z.re : ℂ) • H) * ((Complex.I * (z.im : ℂ)) • H) =
      ((Complex.I * (z.im : ℂ)) • H) * ((z.re : ℂ) • H)
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm]
  rw [hsplit, NormedSpace.exp_add_of_commute hcomm]
  have hU : ‖NormedSpace.exp ((Complex.I * (z.im : ℂ)) • H)‖ ≤ 1 :=
    (hermitian_exp_unitary_of_re_zero H hH z.im).2.2
  have hre : ‖NormedSpace.exp ((z.re : ℂ) • H)‖ ≤ Real.exp (|z.re| * ‖H‖) := by
    set X : Matrix I I ℂ := (z.re : ℂ) • H
    have hnorm : ‖X‖ = |z.re| * ‖H‖ := by
      change ‖(z.re : ℂ) • H‖ = |z.re| * ‖H‖
      rw [Complex.coe_smul, norm_smul, Real.norm_eq_abs]
    rw [← hnorm]
    have hpow_le : ∀ k : ℕ, ‖X ^ k‖ ≤ ‖X‖ ^ k := by
      intro k
      cases k with
      | zero => simpa using matrix_unitary_norm_le_one (1 : Matrix.unitaryGroup I ℂ)
      | succ m => exact norm_pow_le' X (Nat.succ_pos m)
    have hterm_le : ∀ k : ℕ, ‖((k.factorial : ℂ)⁻¹ • X ^ k)‖ ≤ ‖X‖ ^ k / (k.factorial : ℝ) := by
      intro k
      rw [norm_smul, norm_inv, Complex.norm_natCast, inv_mul_eq_div]
      exact div_le_div_of_nonneg_right (hpow_le k) (Nat.cast_nonneg _)
    have hsum_norm : Summable (fun k : ℕ => ‖((k.factorial : ℂ)⁻¹ • X ^ k)‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le (Real.summable_pow_div_factorial ‖X‖)
    rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ), Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    exact (norm_tsum_le_tsum_norm hsum_norm).trans
      (hsum_norm.tsum_le_tsum hterm_le (Real.summable_pow_div_factorial ‖X‖))
  exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hU).trans hre)

/-- Exact thermal HS norm of `exp ((-z) • H)` for Hermitian `H` with `z.re = β / 2`:
`hsNorm (exp ((-z) • H)) = √((exp ((-β) • H)).trace.re)`. -/
theorem hsNorm_exp_hermitian_eq
    {I : Type*} [Fintype I] [DecidableEq I]
    (H : Matrix I I ℂ) (hH : H.IsHermitian) (z : ℂ) :
    hsNorm (NormedSpace.exp ((-z) • H)) =
      Real.sqrt ((NormedSpace.exp (Complex.ofReal (-2 * z.re) • H)).trace.re) := by
  letI : NormedAlgebra ℚ (Matrix I I ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  rw [hsNorm_eq_sqrt_trace]
  congr 1; congr 1; congr 1
  have hstar : (NormedSpace.exp ((-z) • H))ᴴ = NormedSpace.exp ((-star z) • H) := by
    change star (NormedSpace.exp ((-z) • H)) = _
    rw [NormedSpace.star_exp, star_smul, (show star H = H from hH), star_neg]
  have hcomm : Commute ((-z) • H) ((-star z) • H) := by
    show ((-z) • H) * ((-star z) • H) = ((-star z) • H) * ((-z) • H)
    simp [smul_smul, mul_comm]
  rw [hstar, ← NormedSpace.exp_add_of_commute hcomm, ← add_smul]
  congr 2
  apply Complex.ext
  · simp; ring
  · simp

/-- Helper: strict positivity of `(exp ((-β) • H)).trace.re` for Hermitian `H` on nonempty `I`. -/
theorem gibbs_trace_re_pos
    {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (H : Matrix I I ℂ) (hH : H.IsHermitian) (β : ℝ) :
    0 < (NormedSpace.exp (Complex.ofReal (-β) • H)).trace.re := by
  letI : NormedAlgebra ℚ (Matrix I I ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  let e := Unitary.conjStarAlgAut ℂ (Matrix I I ℂ) hH.eigenvectorUnitary
  have hc : Continuous e := by
    change Continuous (fun Y => e Y); unfold e; simp only [Unitary.conjStarAlgAut_apply]; fun_prop
  have htr : (NormedSpace.exp (Complex.ofReal (-β) • H)).trace =
      ∑ i : I, Complex.ofReal (Real.exp (-β * hH.eigenvalues i)) := by
    conv_lhs => rw [hH.spectral_theorem]
    rw [← map_smul e, ← NormedSpace.map_exp e hc, ← Matrix.diagonal_smul, Matrix.exp_diagonal]
    unfold e
    rw [Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle, Unitary.coe_star_mul_self,
      one_mul, Matrix.trace_diagonal]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Pi.coe_exp]
    change NormedSpace.exp (Complex.ofReal (-β) * Complex.ofReal (hH.eigenvalues i)) = _
    rw [← Complex.ofReal_mul, ← NormedSpace.ofReal_exp_ℝ_ℝ, ← Real.exp_eq_exp_ℝ]
  rw [htr, Complex.re_sum]
  simp only [Complex.ofReal_re]
  exact Finset.sum_pos (fun i _ => Real.exp_pos _) Finset.univ_nonempty

/-- Ordered thermal word: `e^{-τ_0 z H_0} B_1 e^{-τ_1 z H_1} ⋯ B_k e^{-τ_k z H_k}`. -/
def thermalWord {I : Type*} [Fintype I] [DecidableEq I] (z : ℂ) :
    (k : ℕ) → (Fin (k + 1) → ℝ) → (Fin (k + 1) → Matrix I I ℂ) → (Fin k → Matrix I I ℂ) →
      Matrix I I ℂ
  | 0, τ, H, _ => NormedSpace.exp (((-(τ 0 : ℂ)) * z) • H 0)
  | k + 1, τ, H, B =>
      NormedSpace.exp (((-(τ 0 : ℂ)) * z) • H 0) * B 0 *
        thermalWord z k (fun j => τ j.succ) (fun j => H j.succ) (fun j => B j.succ)

/-- Complex differentiability of `w ↦ NormedSpace.exp (((-w) * c) • M)`. -/
private theorem differentiable_exp_neg_mul_smul
    {I : Type*} [Fintype I] [DecidableEq I] (c : ℂ) (M : Matrix I I ℂ) :
    Differentiable ℂ (fun w : ℂ => NormedSpace.exp (((-w) * c) • M)) := by
  letI : NormedAlgebra ℚ (Matrix I I ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  have h1 : Differentiable ℂ (fun w : ℂ => NormedSpace.exp (w • ((-c) • M))) :=
    fun w => (hasDerivAt_exp_smul_const (𝕂 := ℂ) ((-c) • M) w).differentiableAt
  have heq : (fun w : ℂ => NormedSpace.exp (w • ((-c) • M))) =
      (fun w : ℂ => NormedSpace.exp (((-w) * c) • M)) := by
    funext w; rw [smul_smul]; congr 2; ring
  rwa [heq] at h1

/-- Auxiliary complex-interpolation tail matrix for `multilinear_thermal_hs_bound`. -/
private def thermalTailMat {I : Type*} [Fintype I] [DecidableEq I] (β : ℝ) :
    (m : ℕ) → (Fin (m + 1) → ℝ) → (Fin (m + 1) → Matrix I I ℂ) →
    (Fin m → Matrix I I ℂ) → (Fin (m + 1) → Matrix I I ℂ) → ℂ → Matrix I I ℂ
  | 0, σ', H', _, Up', w =>
      NormedSpace.exp (((-w) * ((σ' 0 * (β / 2) : ℝ) : ℂ)) • H' 0) * Up' 0
  | m + 1, σ', H', B', Up', w =>
      NormedSpace.exp (((-w) * ((σ' 0 * (β / 2) : ℝ) : ℂ)) • H' 0) * (Up' 0 * B' 0) *
        thermalTailMat β m (fun j => σ' j.succ) (fun j => H' j.succ) (fun j => B' j.succ)
          (fun j => Up' j.succ) w

/-- **Multilinear Thermal Hilbert–Schmidt Interpolation Bound** (proved by induction on `k` via
`PhragmenLindelof.vertical_strip`): for ANY `k : ℕ`, Hermitian `H_0, …, H_k` on nonempty `I`,
operators `B_1, …, B_k`, `z = β/2 + i t`, and nonnegative weights `τ_0, …, τ_k ≥ 0` summing to `1`:
`hsNorm (e^{-τ_0 z H_0} B_1 ⋯ B_k e^{-τ_k z H_k}) ≤ (∏ j, ‖B_j‖) * ∏ j, Z(H_j, β)^{τ_j / 2}`
where `Z(H_j, β) = (exp (-β • H_j)).trace.re`. -/
theorem multilinear_thermal_hs_bound
    {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (β t : ℝ) :
    ∀ (k : ℕ) (τ : Fin (k + 1) → ℝ) (H : Fin (k + 1) → Matrix I I ℂ)
      (B : Fin k → Matrix I I ℂ),
      (∀ j, 0 ≤ τ j) → (∑ j : Fin (k + 1), τ j = 1) →
      (∀ j, (H j).IsHermitian) →
      hsNorm (thermalWord (Complex.ofReal (β / 2) + Complex.I * (t : ℂ)) k τ H B) ≤
        (∏ j : Fin k, ‖B j‖) *
          ∏ j : Fin (k + 1), ((NormedSpace.exp (Complex.ofReal (-β) • H j)).trace.re) ^ (τ j / 2) := by
  letI : NormedAlgebra ℚ (Matrix I I ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  set z : ℂ := Complex.ofReal (β / 2) + Complex.I * (t : ℂ)
  have hz_re : -2 * z.re = -β := by dsimp [z]; simp; ring
  intro k
  induction k with
  | zero =>
    intro τ H B _ hsum hH
    have hτ0 : τ 0 = 1 := by simpa [Fin.sum_univ_one] using hsum
    simp only [thermalWord, hτ0, Complex.ofReal_one, neg_mul, one_mul,
      Fin.prod_univ_zero]
    rw [hsNorm_exp_hermitian_eq (H 0) (hH 0) z, hz_re, Real.sqrt_eq_rpow,
      Fin.prod_univ_one, hτ0]
  | succ k ih =>
    intro τ H B hτ_nn hτ_sum hH
    set Z : Fin (k + 2) → ℝ := fun j => (NormedSpace.exp (Complex.ofReal (-β) • H j)).trace.re
    have hZ_pos : ∀ j, 0 < Z j := fun j => gibbs_trace_re_pos (H j) (hH j) β
    set C_B : ℝ := ∏ j : Fin (k + 1), ‖B j‖
    have hCB_nn : 0 ≤ C_B := Finset.prod_nonneg fun j _ => norm_nonneg _
    have hτ0_le : τ 0 ≤ 1 := by
      rw [← hτ_sum]
      exact Finset.single_le_sum (fun j _ => hτ_nn j) (Finset.mem_univ 0)
    -- Helper: split `exp ((-τ * z) • M) = exp ((-τ * (β/2)) • M) * U` with `U` unitary
    have hexp_split : ∀ (M : Matrix I I ℂ) (hM : M.IsHermitian) (r : ℝ),
        ∃ U : Matrix I I ℂ, ‖U‖ ≤ 1 ∧
          NormedSpace.exp (((-(r : ℂ)) * z) • M) =
            NormedSpace.exp (((-(r : ℂ)) * (β / 2 : ℂ)) • M) * U := by
      intro M hM r
      refine ⟨NormedSpace.exp ((Complex.I * (-(r * t) : ℝ)) • M),
        (hermitian_exp_unitary_of_re_zero M hM (-(r * t))).2.2, ?_⟩
      have hcomm : Commute (((-(r : ℂ)) * (β / 2 : ℂ)) • M) ((Complex.I * (-(r * t) : ℝ)) • M) := by
        show (((-(r : ℂ)) * (β / 2 : ℂ)) • M) * ((Complex.I * (-(r * t) : ℝ)) • M) =
          ((Complex.I * (-(r * t) : ℝ)) • M) * (((-(r : ℂ)) * (β / 2 : ℂ)) • M)
        simp [smul_smul, mul_comm]
      rw [← NormedSpace.exp_add_of_commute hcomm, ← add_smul]
      congr 2; dsimp [z]; push_cast; ring
    by_cases hτ0_zero : τ 0 = 0
    · -- Case τ 0 = 0: first exponential is 1, pull out `‖B 0‖` and apply IH
      have hsum' : ∑ j : Fin (k + 1), τ j.succ = 1 := by
        rw [Fin.sum_univ_succ, hτ0_zero, zero_add] at hτ_sum; exact hτ_sum
      have h1 : thermalWord z (k + 1) τ H B =
          B 0 * thermalWord z k (fun j => τ j.succ) (fun j => H j.succ) (fun j => B j.succ) := by
        simp [thermalWord, hτ0_zero, NormedSpace.exp_zero]
      rw [h1]
      calc hsNorm (B 0 * thermalWord z k (fun j => τ j.succ) (fun j => H j.succ) (fun j => B j.succ))
          ≤ ‖B 0‖ * hsNorm (thermalWord z k (fun j => τ j.succ) (fun j => H j.succ) (fun j => B j.succ)) :=
            hsNorm_mul_left_le _ _
        _ ≤ ‖B 0‖ * ((∏ j : Fin k, ‖B j.succ‖) *
              ∏ j : Fin (k + 1), Z j.succ ^ (τ j.succ / 2)) :=
            mul_le_mul_of_nonneg_left (ih _ _ _ (fun j => hτ_nn j.succ) hsum' (fun j => hH j.succ))
              (norm_nonneg _)
        _ = C_B * ∏ j : Fin (k + 2), Z j ^ (τ j / 2) := by
            dsimp only [C_B]
            rw [Fin.prod_univ_succ (f := fun j : Fin (k + 1) => ‖B j‖),
              Fin.prod_univ_succ (f := fun j : Fin (k + 2) => Z j ^ (τ j / 2)),
              hτ0_zero, zero_div, Real.rpow_zero, one_mul, mul_assoc]
    · by_cases hτ0_one : τ 0 = 1
      · -- Case τ 0 = 1: all remaining τ j.succ = 0, so remaining exponentials are 1!
        have htail_zero : ∀ j : Fin (k + 1), τ j.succ = 0 := by
          have hsum' : ∑ j : Fin (k + 1), τ j.succ = 0 := by
            rw [Fin.sum_univ_succ, hτ0_one] at hτ_sum; linarith
          intro j
          exact (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hτ_nn i.succ)).mp hsum' j (Finset.mem_univ j)
        have htail_norm : ∀ (m : ℕ) (τ' : Fin (m + 1) → ℝ) (H' : Fin (m + 1) → Matrix I I ℂ)
            (B' : Fin m → Matrix I I ℂ), (∀ j, τ' j = 0) →
            ‖thermalWord z m τ' H' B'‖ ≤ ∏ j : Fin m, ‖B' j‖ := by
          intro m
          induction m with
          | zero =>
            intro τ' H' B' h0
            simp only [thermalWord, h0, Complex.ofReal_zero, neg_zero, zero_mul, zero_smul,
              NormedSpace.exp_zero, Finset.univ_eq_empty, Finset.prod_empty]
            exact matrix_unitary_norm_le_one (1 : Matrix.unitaryGroup I ℂ)
          | succ m ihm =>
            intro τ' H' B' h0
            simp only [thermalWord, h0 0, Complex.ofReal_zero, neg_zero, zero_mul, zero_smul,
              NormedSpace.exp_zero, Matrix.one_mul, Fin.prod_univ_succ]
            exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left
              (ihm _ _ _ (fun j => h0 j.succ)) (norm_nonneg _))
        have hprod_tail : ∏ j : Fin (k + 2), Z j ^ (τ j / 2) = Real.sqrt (Z 0) := by
          rw [Fin.prod_univ_succ, hτ0_one, Real.sqrt_eq_rpow]
          have hrest : ∏ j : Fin (k + 1), Z j.succ ^ (τ j.succ / 2) = 1 :=
            Finset.prod_eq_one fun j _ => by rw [htail_zero j, zero_div, Real.rpow_zero]
          rw [hrest, mul_one]
        rw [hprod_tail]
        simp only [thermalWord, hτ0_one, Complex.ofReal_one, neg_mul, one_mul]
        calc hsNorm (NormedSpace.exp ((-z) • H 0) * B 0 *
              thermalWord z k (fun j => τ j.succ) (fun j => H j.succ) (fun j => B j.succ))
            ≤ hsNorm (NormedSpace.exp ((-z) • H 0) * B 0) *
                ‖thermalWord z k (fun j => τ j.succ) (fun j => H j.succ) (fun j => B j.succ)‖ :=
              hsNorm_mul_right_le _ _
          _ ≤ (hsNorm (NormedSpace.exp ((-z) • H 0)) * ‖B 0‖) * (∏ j : Fin k, ‖B j.succ‖) := by
              refine mul_le_mul (hsNorm_mul_right_le _ _) (htail_norm k _ _ _ htail_zero)
                (norm_nonneg _) (mul_nonneg (hsNorm_nonneg _) (norm_nonneg _))
          _ = C_B * Real.sqrt (Z 0) := by
              dsimp only [C_B, Z]
              rw [hsNorm_exp_hermitian_eq (H 0) (hH 0) z, hz_re,
                Fin.prod_univ_succ (f := fun j : Fin (k + 1) => ‖B j‖)]
              ring
      · -- Generic case `0 < τ 0 < 1`: apply `PhragmenLindelof.vertical_strip` on `0 ≤ Re ζ ≤ 1`!
        have hτ0_pos : 0 < τ 0 := lt_of_le_of_ne (hτ_nn 0) (Ne.symm hτ0_zero)
        have hτ0_lt : τ 0 < 1 := lt_of_le_of_ne hτ0_le hτ0_one
        set s : ℝ := 1 - τ 0
        have hs_pos : 0 < s := by dsimp [s]; linarith
        set σ : Fin (k + 1) → ℝ := fun j => τ j.succ / s
        have hσ_nn : ∀ j, 0 ≤ σ j := fun j => div_nonneg (hτ_nn j.succ) hs_pos.le
        have hσ_sum : ∑ j : Fin (k + 1), σ j = 1 := by
          dsimp [σ]; rw [← Finset.sum_div]
          have h1 : ∑ j : Fin (k + 1), τ j.succ = s := by
            rw [Fin.sum_univ_succ] at hτ_sum; dsimp [s]; linarith
          rw [h1, div_self hs_pos.ne']
        -- Define holomorphic interpolation function `F : ℂ → EuclideanSpace ℂ (I × I)` on the strip
        -- We absorb the fixed imaginary-time unitaries `exp(-i τ_j t H_j)` directly via `z = β/2 + i t`:
        -- Even simpler: parameterize the complex exponent of `H_0` as `-ζ * (β/2)` and of `H_{j+1}` as
        -- `-(1 - ζ) * σ_j * (β/2)`, while keeping the fixed unitary phases `exp(-i τ_j t H_j)` attached!
        let Uphase : Fin (k + 2) → Matrix I I ℂ :=
          fun j => NormedSpace.exp ((Complex.I * (-(τ j * t) : ℝ)) • H j)
        have hUphase_norm : ∀ j, ‖Uphase j‖ ≤ 1 := fun j =>
          (hermitian_exp_unitary_of_re_zero (H j) (hH j) (-(τ j * t))).2.2
        have htailMat_diff : ∀ (m : ℕ) (σ' : Fin (m + 1) → ℝ) (H' : Fin (m + 1) → Matrix I I ℂ)
            (B' : Fin m → Matrix I I ℂ) (Up' : Fin (m + 1) → Matrix I I ℂ),
            Differentiable ℂ (thermalTailMat β m σ' H' B' Up') := by
          intro m
          induction m with
          | zero =>
            intro σ' H' B' Up'
            exact (differentiable_exp_neg_mul_smul ((σ' 0 * (β / 2) : ℝ) : ℂ) (H' 0)).mul_const _
          | succ m ihm =>
            intro σ' H' B' Up'
            exact (((differentiable_exp_neg_mul_smul ((σ' 0 * (β / 2) : ℝ) : ℂ) (H' 0)).mul_const _).mul
              (ihm _ _ _ _))
        -- Bound on `thermalTailMat` in L2 operator norm for `w` with bounded `|w.re|`
        have htailMat_opNorm : ∀ (m : ℕ) (σ' : Fin (m + 1) → ℝ) (H' : Fin (m + 1) → Matrix I I ℂ)
            (B' : Fin m → Matrix I I ℂ) (Up' : Fin (m + 1) → Matrix I I ℂ),
            (∀ j, (H' j).IsHermitian) → (∀ j, ‖Up' j‖ ≤ 1) →
            ∃ M : ℝ, 0 ≤ M ∧ ∀ w : ℂ, |w.re| ≤ 1 → ‖thermalTailMat β m σ' H' B' Up' w‖ ≤ M := by
          intro m
          induction m with
          | zero =>
            intro σ' H' B' Up' hH' hUp'
            refine ⟨Real.exp (|σ' 0 * (β / 2)| * ‖H' 0‖), (Real.exp_pos _).le, fun w hw => ?_⟩
            dsimp only [thermalTailMat]
            have hre : |((-w) * ((σ' 0 * (β / 2) : ℝ) : ℂ)).re| ≤ |σ' 0 * (β / 2)| := by
              rw [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im,
                mul_zero, sub_zero, abs_mul, abs_neg]
              exact mul_le_of_le_one_left (abs_nonneg _) hw
            calc ‖NormedSpace.exp (((-w) * ((σ' 0 * (β / 2) : ℝ) : ℂ)) • H' 0) * Up' 0‖
                ≤ ‖NormedSpace.exp (((-w) * ((σ' 0 * (β / 2) : ℝ) : ℂ)) • H' 0)‖ * ‖Up' 0‖ :=
                  norm_mul_le _ _
              _ ≤ Real.exp (|((-w) * ((σ' 0 * (β / 2) : ℝ) : ℂ)).re| * ‖H' 0‖) * 1 :=
                  mul_le_mul (hermitian_exp_l2_opNorm_le _ (hH' 0) _) (hUp' 0) (norm_nonneg _) (Real.exp_pos _).le
              _ ≤ Real.exp (|σ' 0 * (β / 2)| * ‖H' 0‖) := by
                  rw [mul_one]
                  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hre (norm_nonneg _))
          | succ m ihm =>
            intro σ' H' B' Up' hH' hUp'
            obtain ⟨M, hM, hMb⟩ := ihm (fun j => σ' j.succ) (fun j => H' j.succ)
              (fun j => B' j.succ) (fun j => Up' j.succ) (fun j => hH' j.succ) (fun j => hUp' j.succ)
            refine ⟨Real.exp (|σ' 0 * (β / 2)| * ‖H' 0‖) * ‖B' 0‖ * M, by positivity, fun w hw => ?_⟩
            dsimp only [thermalTailMat]
            have hre : |((-w) * ((σ' 0 * (β / 2) : ℝ) : ℂ)).re| ≤ |σ' 0 * (β / 2)| := by
              rw [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im,
                mul_zero, sub_zero, abs_mul, abs_neg]
              exact mul_le_of_le_one_left (abs_nonneg _) hw
            have h1 : ‖NormedSpace.exp (((-w) * ((σ' 0 * (β / 2) : ℝ) : ℂ)) • H' 0)‖ ≤
                Real.exp (|σ' 0 * (β / 2)| * ‖H' 0‖) :=
              (hermitian_exp_l2_opNorm_le _ (hH' 0) _).trans
                (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hre (norm_nonneg _)))
            have h2 : ‖Up' 0 * B' 0‖ ≤ ‖B' 0‖ :=
              (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (hUp' 0))
            calc ‖NormedSpace.exp (((-w) * ((σ' 0 * (β / 2) : ℝ) : ℂ)) • H' 0) * (Up' 0 * B' 0) *
                  thermalTailMat β m _ _ _ _ w‖
                ≤ ‖NormedSpace.exp (((-w) * ((σ' 0 * (β / 2) : ℝ) : ℂ)) • H' 0) * (Up' 0 * B' 0)‖ *
                  ‖thermalTailMat β m _ _ _ _ w‖ := norm_mul_le _ _
              _ ≤ (‖NormedSpace.exp (((-w) * ((σ' 0 * (β / 2) : ℝ) : ℂ)) • H' 0)‖ * ‖Up' 0 * B' 0‖) *
                  ‖thermalTailMat β m _ _ _ _ w‖ :=
                  mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
              _ ≤ (Real.exp (|σ' 0 * (β / 2)| * ‖H' 0‖) * ‖B' 0‖) * M :=
                  mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) (Real.exp_pos _).le) (hMb w hw)
                    (norm_nonneg _) (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
        -- Bound on `thermalTailMat` at `Re w = 0` (`w = i y`) in L2 operator norm: `≤ ∏ ‖B'‖`!
        have htailMat_re0 : ∀ (m : ℕ) (σ' : Fin (m + 1) → ℝ) (H' : Fin (m + 1) → Matrix I I ℂ)
            (B' : Fin m → Matrix I I ℂ) (Up' : Fin (m + 1) → Matrix I I ℂ),
            (∀ j, (H' j).IsHermitian) → (∀ j, ‖Up' j‖ ≤ 1) →
            ∀ w : ℂ, w.re = 0 → ‖thermalTailMat β m σ' H' B' Up' w‖ ≤ ∏ j : Fin m, ‖B' j‖ := by
          intro m
          induction m with
          | zero =>
            intro σ' H' B' Up' hH' hUp' w hw
            dsimp only [thermalTailMat]
            simp only [Finset.univ_eq_empty, Finset.prod_empty]
            have hw_eq : (-w) * ((σ' 0 * (β / 2) : ℝ) : ℂ) = Complex.I * (-(w.im * (σ' 0 * (β / 2))) : ℝ) := by
              apply Complex.ext <;> simp [hw]
            rw [hw_eq]
            exact (norm_mul_le _ _).trans (mul_le_one₀
              (hermitian_exp_unitary_of_re_zero (H' 0) (hH' 0) _).2.2 (norm_nonneg _) (hUp' 0))
          | succ m ihm =>
            intro σ' H' B' Up' hH' hUp' w hw
            dsimp only [thermalTailMat]
            rw [Fin.prod_univ_succ]
            have hw_eq : (-w) * ((σ' 0 * (β / 2) : ℝ) : ℂ) = Complex.I * (-(w.im * (σ' 0 * (β / 2))) : ℝ) := by
              apply Complex.ext <;> simp [hw]
            rw [hw_eq]
            have h1 : ‖NormedSpace.exp ((Complex.I * (-(w.im * (σ' 0 * (β / 2))) : ℝ)) • H' 0)‖ ≤ 1 :=
              (hermitian_exp_unitary_of_re_zero (H' 0) (hH' 0) _).2.2
            have h2 : ‖Up' 0 * B' 0‖ ≤ ‖B' 0‖ :=
              (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (hUp' 0))
            calc ‖NormedSpace.exp _ * (Up' 0 * B' 0) * thermalTailMat β m _ _ _ _ w‖
                ≤ ‖NormedSpace.exp _ * (Up' 0 * B' 0)‖ * ‖thermalTailMat β m _ _ _ _ w‖ := norm_mul_le _ _
              _ ≤ (1 * ‖B' 0‖) * ∏ j : Fin m, ‖B' j.succ‖ :=
                  mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul h1 h2 (norm_nonneg _) zero_le_one))
                    (ihm _ _ _ _ (fun j => hH' j.succ) (fun j => hUp' j.succ) w hw)
                    (norm_nonneg _) (by positivity)
              _ = ‖B' 0‖ * ∏ j : Fin m, ‖B' j.succ‖ := by rw [one_mul]
        -- Relate `thermalTailMat` at `Re w = 1` to `thermalWord z` up to unitary factors!
        have htailMat_re1_z : ∀ (m : ℕ) (σ' : Fin (m + 1) → ℝ) (H' : Fin (m + 1) → Matrix I I ℂ)
            (B' : Fin m → Matrix I I ℂ) (Up' : Fin (m + 1) → Matrix I I ℂ),
            (∀ j, (H' j).IsHermitian) → (∀ j, ‖Up' j‖ ≤ 1) →
            ∀ w : ℂ, w.re = 1 →
            ∃ (B'' : Fin m → Matrix I I ℂ) (V_right : Matrix I I ℂ),
              (∀ j, ‖B'' j‖ ≤ ‖B' j‖) ∧ ‖V_right‖ ≤ 1 ∧
              thermalTailMat β m σ' H' B' Up' w = thermalWord z m σ' H' B'' * V_right := by
          intro m
          induction m with
          | zero =>
            intro σ' H' B' Up' hH' hUp' w hw
            let U0 := NormedSpace.exp ((Complex.I * (σ' 0 * t - w.im * (σ' 0 * (β / 2)) : ℝ)) • H' 0)
            have hU0 : ‖U0‖ ≤ 1 := (hermitian_exp_unitary_of_re_zero (H' 0) (hH' 0) _).2.2
            refine ⟨B', U0 * Up' 0, fun j => Fin.elim0 j,
              (norm_mul_le _ _).trans (mul_le_one₀ hU0 (norm_nonneg _) (hUp' 0)), ?_⟩
            dsimp only [thermalTailMat, thermalWord]
            have hcomm : Commute (((-(σ' 0 : ℂ)) * z) • H' 0)
                ((Complex.I * (σ' 0 * t - w.im * (σ' 0 * (β / 2)) : ℝ)) • H' 0) := by
              show _ * _ = _ * _
              simp [smul_smul, mul_comm]
            rw [← Matrix.mul_assoc, ← NormedSpace.exp_add_of_commute hcomm, ← add_smul]
            congr 3; apply Complex.ext
            · simp [z, hw]
            · simp [z]; ring
          | succ m ihm =>
            intro σ' H' B' Up' hH' hUp' w hw
            obtain ⟨B''_tail, V_r, hB''_norm, hVr, htail_eq⟩ :=
              ihm (fun j => σ' j.succ) (fun j => H' j.succ) (fun j => B' j.succ)
                (fun j => Up' j.succ) (fun j => hH' j.succ) (fun j => hUp' j.succ) w hw
            let U0 := NormedSpace.exp ((Complex.I * (σ' 0 * t - w.im * (σ' 0 * (β / 2)) : ℝ)) • H' 0)
            have hU0 : ‖U0‖ ≤ 1 := (hermitian_exp_unitary_of_re_zero (H' 0) (hH' 0) _).2.2
            let B'' : Fin (m + 1) → Matrix I I ℂ := Fin.cons (U0 * (Up' 0 * B' 0)) B''_tail
            refine ⟨B'', V_r, ?_, hVr, ?_⟩
            · intro j
              refine Fin.cases ?_ ?_ j
              · simp only [B'', Fin.cons_zero]
                exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hU0).trans
                  ((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (hUp' 0))))
              · intro j'; simp only [B'', Fin.cons_succ]; exact hB''_norm j'
            · dsimp only [thermalTailMat, thermalWord]
              have hcomm : Commute (((-(σ' 0 : ℂ)) * z) • H' 0)
                  ((Complex.I * (σ' 0 * t - w.im * (σ' 0 * (β / 2)) : ℝ)) • H' 0) := by
                show _ * _ = _ * _
                simp [smul_smul, mul_comm]
              have hexp0 : NormedSpace.exp (((-w) * ((σ' 0 * (β / 2) : ℝ) : ℂ)) • H' 0) =
                  NormedSpace.exp (((-(σ' 0 : ℂ)) * z) • H' 0) * U0 := by
                rw [← NormedSpace.exp_add_of_commute hcomm, ← add_smul]
                congr 2; apply Complex.ext
                · simp [z, hw]
                · simp [z]; ring
              rw [hexp0, htail_eq]
              simp only [B'', Fin.cons_zero, Fin.cons_succ, Matrix.mul_assoc]
        -- Now build the single-variable holomorphic function `F : ℂ → EuclideanSpace ℂ (I × I)`!
        let c0 : ℂ := Complex.ofReal (Real.log (Z 0) / 2)
        let cTail : ℂ := Complex.ofReal (∑ j : Fin (k + 1), (σ j / 2) * Real.log (Z j.succ))
        let Fmat : ℂ → Matrix I I ℂ := fun ζ =>
          (Complex.exp (-ζ * c0 - (1 - ζ) * cTail)) •
            (NormedSpace.exp (((-ζ) * ((β / 2 : ℝ) : ℂ)) • H 0) * (Uphase 0 * B 0) *
              thermalTailMat β k σ (fun j => H j.succ) (fun j => B j.succ) (fun j => Uphase j.succ) (1 - ζ))
        let F : ℂ → EuclideanSpace ℂ (I × I) := fun ζ => hsVecCLM I I (Fmat ζ)
        have hF_diff : Differentiable ℂ F := by
          refine (hsVecCLM I I).differentiable.comp ?_
          have hsc : Differentiable ℂ (fun ζ : ℂ => Complex.exp (-ζ * c0 - (1 - ζ) * cTail)) :=
            Complex.differentiable_exp.comp
              ((differentiable_id.neg.mul_const c0).sub ((differentiable_const 1 |>.sub differentiable_id).mul_const cTail))
          have h0 : Differentiable ℂ (fun ζ : ℂ => NormedSpace.exp (((-ζ) * ((β / 2 : ℝ) : ℂ)) • H 0)) :=
            differentiable_exp_neg_mul_smul ((β / 2 : ℝ) : ℂ) (H 0)
          have htl : Differentiable ℂ (fun ζ : ℂ =>
              thermalTailMat β k σ (fun j => H j.succ) (fun j => B j.succ) (fun j => Uphase j.succ) (1 - ζ)) :=
            (htailMat_diff k σ _ _ _).comp (differentiable_const 1 |>.sub differentiable_id)
          exact hsc.smul ((h0.mul_const _).mul htl)
        -- Uniform boundedness of `F` on `0 < Re ζ < 1`
        obtain ⟨Mtail, hMtail_nn, hMtail⟩ := htailMat_opNorm k σ (fun j => H j.succ)
          (fun j => B j.succ) (fun j => Uphase j.succ) (fun j => hH j.succ) (fun j => hUphase_norm j.succ)
        have hF_bdd : ∃ M : ℝ, ∀ ζ : ℂ, 0 < ζ.re → ζ.re < 1 → ‖F ζ‖ ≤ M := by
          set csc := Real.exp (|Real.log (Z 0) / 2| + |∑ j : Fin (k + 1), (σ j / 2) * Real.log (Z j.succ)|)
          set cH0 := Real.exp (|β / 2| * ‖H 0‖)
          refine ⟨csc * (Real.sqrt (Fintype.card I : ℝ) * (cH0 * ‖B 0‖ * Mtail)), fun ζ h0 h1 => ?_⟩
          change hsNorm (Fmat ζ) ≤ _
          dsimp only [Fmat]
          rw [hsNorm_smul]
          have hsc_le : ‖Complex.exp (-ζ * c0 - (1 - ζ) * cTail)‖ ≤ csc := by
            rw [Complex.norm_exp]
            refine Real.exp_le_exp.mpr ?_
            have hre : (-ζ * c0 - (1 - ζ) * cTail).re =
                -ζ.re * (Real.log (Z 0) / 2) - (1 - ζ.re) * (∑ j : Fin (k + 1), (σ j / 2) * Real.log (Z j.succ)) := by
              dsimp [c0, cTail]; simp
            rw [hre]
            have h1' : -ζ.re * (Real.log (Z 0) / 2) ≤ |Real.log (Z 0) / 2| := by
              calc -ζ.re * (Real.log (Z 0) / 2)
                  ≤ |-ζ.re * (Real.log (Z 0) / 2)| := le_abs_self _
                _ = |ζ.re| * |Real.log (Z 0) / 2| := by rw [abs_mul, abs_neg]
                _ ≤ 1 * |Real.log (Z 0) / 2| :=
                    mul_le_mul_of_nonneg_right (by rw [abs_of_pos h0]; linarith) (abs_nonneg _)
                _ = |Real.log (Z 0) / 2| := one_mul _
            have h2' : -(1 - ζ.re) * (∑ j : Fin (k + 1), (σ j / 2) * Real.log (Z j.succ)) ≤
                |∑ j : Fin (k + 1), (σ j / 2) * Real.log (Z j.succ)| := by
              calc -(1 - ζ.re) * (∑ j : Fin (k + 1), (σ j / 2) * Real.log (Z j.succ))
                  ≤ |-(1 - ζ.re) * (∑ j : Fin (k + 1), (σ j / 2) * Real.log (Z j.succ))| := le_abs_self _
                _ = |1 - ζ.re| * |∑ j : Fin (k + 1), (σ j / 2) * Real.log (Z j.succ)| := by
                    rw [abs_mul, abs_neg]
                _ ≤ 1 * |∑ j : Fin (k + 1), (σ j / 2) * Real.log (Z j.succ)| :=
                    mul_le_mul_of_nonneg_right (by rw [abs_of_pos (by linarith)]; linarith) (abs_nonneg _)
                _ = _ := one_mul _
            linarith
          have hhs_op : ∀ X : Matrix I I ℂ, hsNorm X ≤ Real.sqrt (Fintype.card I : ℝ) * ‖X‖ := by
            intro X
            calc hsNorm X = hsNorm (X * (1 : Matrix I I ℂ)) := by rw [Matrix.mul_one]
              _ ≤ ‖X‖ * hsNorm (1 : Matrix I I ℂ) := hsNorm_mul_left_le X 1
              _ = Real.sqrt (Fintype.card I : ℝ) * ‖X‖ := by
                  have h1hs : hsNorm (1 : Matrix I I ℂ) = Real.sqrt (Fintype.card I : ℝ) := by
                    rw [hsNorm_eq_sqrt_trace]; simp [Matrix.trace_one]
                  rw [h1hs, mul_comm]
          have hH0_le : ‖NormedSpace.exp (((-ζ) * ((β / 2 : ℝ) : ℂ)) • H 0)‖ ≤ cH0 := by
            have hre : |((-ζ) * ((β / 2 : ℝ) : ℂ)).re| ≤ |β / 2| := by
              simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im,
                mul_zero, sub_zero, abs_mul, abs_neg]
              exact mul_le_of_le_one_left (abs_nonneg _) (by rw [abs_of_pos h0]; linarith)
            exact (hermitian_exp_l2_opNorm_le _ (hH 0) _).trans
              (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hre (norm_nonneg _)))
          have htl_le : ‖thermalTailMat β k σ (fun j => H j.succ) (fun j => B j.succ)
              (fun j => Uphase j.succ) (1 - ζ)‖ ≤ Mtail := by
            refine hMtail (1 - ζ) ?_
            simp only [Complex.sub_re, Complex.one_re]
            rw [abs_of_pos (by linarith)]; linarith
          have hUB : ‖Uphase 0 * B 0‖ ≤ ‖B 0‖ :=
            (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (hUphase_norm 0))
          have hmat_le : hsNorm (NormedSpace.exp (((-ζ) * ((β / 2 : ℝ) : ℂ)) • H 0) * (Uphase 0 * B 0) *
              thermalTailMat β k σ (fun j => H j.succ) (fun j => B j.succ) (fun j => Uphase j.succ) (1 - ζ)) ≤
              Real.sqrt (Fintype.card I : ℝ) * (cH0 * ‖B 0‖ * Mtail) := by
            refine (hhs_op _).trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
            exact (norm_mul_le _ _).trans (mul_le_mul
              ((norm_mul_le _ _).trans (mul_le_mul hH0_le hUB (norm_nonneg _) (Real.exp_pos _).le))
              htl_le (norm_nonneg _) (by positivity))
          exact mul_le_mul hsc_le hmat_le (hsNorm_nonneg _) (Real.exp_pos _).le
        -- Boundary Re ζ = 0: `‖F ζ‖ ≤ C_B` (by IH!)
        have hbd0 : ∀ ζ : ℂ, ζ.re = 0 → ‖F ζ‖ ≤ C_B := by
          intro ζ hζ
          change hsNorm (Fmat ζ) ≤ C_B
          dsimp only [Fmat]
          rw [hsNorm_smul]
          have hsc : ‖Complex.exp (-ζ * c0 - (1 - ζ) * cTail)‖ =
              (∏ j : Fin (k + 1), Z j.succ ^ (σ j / 2))⁻¹ := by
            rw [Complex.norm_exp]
            have hre : (-ζ * c0 - (1 - ζ) * cTail).re =
                -(∑ j : Fin (k + 1), (σ j / 2) * Real.log (Z j.succ)) := by
              dsimp [c0, cTail]; simp [hζ]
            rw [hre, Real.exp_neg, Real.exp_sum]
            congr 1
            refine Finset.prod_congr rfl fun j _ => ?_
            rw [Real.rpow_def_of_pos (hZ_pos j.succ), mul_comm]
          have hU0_norm : ‖NormedSpace.exp (((-ζ) * ((β / 2 : ℝ) : ℂ)) • H 0)‖ ≤ 1 := by
            have heq : (-ζ) * ((β / 2 : ℝ) : ℂ) = Complex.I * (-(ζ.im * (β / 2)) : ℝ) := by
              apply Complex.ext <;> simp [hζ]
            rw [heq]
            exact (hermitian_exp_unitary_of_re_zero (H 0) (hH 0) _).2.2
          have h1ζ_re : (1 - ζ).re = 1 := by simp [hζ]
          obtain ⟨B'', V_r, hB''_le, hVr, htail_eq⟩ :=
            htailMat_re1_z k σ (fun j => H j.succ) (fun j => B j.succ) (fun j => Uphase j.succ)
              (fun j => hH j.succ) (fun j => hUphase_norm j.succ) (1 - ζ) h1ζ_re
          rw [hsc, htail_eq]
          have hprod_Z_pos : 0 < ∏ j : Fin (k + 1), Z j.succ ^ (σ j / 2) :=
            Finset.prod_pos fun j _ => Real.rpow_pos_of_pos (hZ_pos j.succ) _
          have hleft_op : ‖NormedSpace.exp (((-ζ) * ((β / 2 : ℝ) : ℂ)) • H 0) * (Uphase 0 * B 0)‖ ≤ ‖B 0‖ :=
            (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hU0_norm).trans
              ((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (hUphase_norm 0))))
          have hih := ih σ (fun j => H j.succ) B'' hσ_nn hσ_sum (fun j => hH j.succ)
          have hB''_prod : (∏ j : Fin k, ‖B'' j‖) ≤ ∏ j : Fin k, ‖B j.succ‖ :=
            Finset.prod_le_prod (fun j _ => norm_nonneg _) (fun j _ => hB''_le j)
          calc (∏ j : Fin (k + 1), Z j.succ ^ (σ j / 2))⁻¹ *
                hsNorm (NormedSpace.exp _ * (Uphase 0 * B 0) * (thermalWord z k σ _ B'' * V_r))
              ≤ (∏ j : Fin (k + 1), Z j.succ ^ (σ j / 2))⁻¹ *
                (‖NormedSpace.exp _ * (Uphase 0 * B 0)‖ * hsNorm (thermalWord z k σ _ B'' * V_r)) :=
                mul_le_mul_of_nonneg_left (hsNorm_mul_left_le _ _) (inv_nonneg.mpr hprod_Z_pos.le)
            _ ≤ (∏ j : Fin (k + 1), Z j.succ ^ (σ j / 2))⁻¹ *
                (‖B 0‖ * (hsNorm (thermalWord z k σ _ B'') * 1)) := by
                refine mul_le_mul_of_nonneg_left (mul_le_mul hleft_op ?_ (hsNorm_nonneg _) (norm_nonneg _))
                  (inv_nonneg.mpr hprod_Z_pos.le)
                exact (hsNorm_mul_right_le _ _).trans (mul_le_mul_of_nonneg_left hVr (hsNorm_nonneg _))
            _ ≤ (∏ j : Fin (k + 1), Z j.succ ^ (σ j / 2))⁻¹ *
                (‖B 0‖ * (((∏ j : Fin k, ‖B j.succ‖) * ∏ j : Fin (k + 1), Z j.succ ^ (σ j / 2)) * 1)) := by
                refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
                  (inv_nonneg.mpr hprod_Z_pos.le)
                rw [mul_one, mul_one]
                exact hih.trans (mul_le_mul_of_nonneg_right hB''_prod hprod_Z_pos.le)
            _ = C_B := by
                dsimp only [C_B]
                rw [mul_one, Fin.prod_univ_succ (f := fun j : Fin (k + 1) => ‖B j‖)]
                field_simp [hprod_Z_pos.ne']
        -- Boundary Re ζ = 1: `‖F ζ‖ ≤ C_B` (by `hsNorm_exp_hermitian_eq` + `htailMat_re0`!)
        have hbd1 : ∀ ζ : ℂ, ζ.re = 1 → ‖F ζ‖ ≤ C_B := by
          intro ζ hζ
          change hsNorm (Fmat ζ) ≤ C_B
          dsimp only [Fmat]
          rw [hsNorm_smul]
          have hsc : ‖Complex.exp (-ζ * c0 - (1 - ζ) * cTail)‖ = (Real.sqrt (Z 0))⁻¹ := by
            rw [Complex.norm_exp]
            have hre : (-ζ * c0 - (1 - ζ) * cTail).re = -(Real.log (Z 0) / 2) := by
              dsimp [c0, cTail]; simp [hζ]
            rw [hre, Real.exp_neg, Real.sqrt_eq_rpow, Real.rpow_def_of_pos (hZ_pos 0), div_eq_mul_inv]
            congr 1; ring
          have h1ζ_re : (1 - ζ).re = 0 := by simp [hζ]
          have htl_op := htailMat_re0 k σ (fun j => H j.succ) (fun j => B j.succ)
            (fun j => Uphase j.succ) (fun j => hH j.succ) (fun j => hUphase_norm j.succ) (1 - ζ) h1ζ_re
          have h0_hs : hsNorm (NormedSpace.exp (((-ζ) * ((β / 2 : ℝ) : ℂ)) • H 0)) = Real.sqrt (Z 0) := by
            have heq : ((-ζ) * ((β / 2 : ℝ) : ℂ)) = -(ζ * ((β / 2 : ℝ) : ℂ)) := by ring
            rw [heq, hsNorm_exp_hermitian_eq (H 0) (hH 0) (ζ * ((β / 2 : ℝ) : ℂ))]
            have hre2 : -2 * (ζ * ((β / 2 : ℝ) : ℂ)).re = -β := by simp [hζ]; ring
            rw [hre2]
          have hUB : ‖Uphase 0 * B 0‖ ≤ ‖B 0‖ :=
            (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (hUphase_norm 0))
          have hsqZ0 : 0 < Real.sqrt (Z 0) := Real.sqrt_pos.mpr (hZ_pos 0)
          rw [hsc]
          calc (Real.sqrt (Z 0))⁻¹ *
                hsNorm (NormedSpace.exp (((-ζ) * ((β / 2 : ℝ) : ℂ)) • H 0) * (Uphase 0 * B 0) *
                  thermalTailMat β k σ _ _ _ (1 - ζ))
              ≤ (Real.sqrt (Z 0))⁻¹ *
                ((hsNorm (NormedSpace.exp (((-ζ) * ((β / 2 : ℝ) : ℂ)) • H 0)) * ‖Uphase 0 * B 0‖) *
                  ‖thermalTailMat β k σ _ _ _ (1 - ζ)‖) := by
                refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hsqZ0.le)
                exact (hsNorm_mul_right_le _ _).trans
                  (mul_le_mul_of_nonneg_right (hsNorm_mul_right_le _ _) (norm_nonneg _))
            _ ≤ (Real.sqrt (Z 0))⁻¹ * ((Real.sqrt (Z 0) * ‖B 0‖) * ∏ j : Fin k, ‖B j.succ‖) := by
                rw [h0_hs]
                refine mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left hUB hsqZ0.le)
                  htl_op (norm_nonneg _) (mul_nonneg hsqZ0.le (norm_nonneg _))) (inv_nonneg.mpr hsqZ0.le)
            _ = C_B := by
                dsimp only [C_B]
                rw [Fin.prod_univ_succ (f := fun j : Fin (k + 1) => ‖B j‖)]
                field_simp [hsqZ0.ne']
        -- Apply Phragmen-Lindelof on the vertical strip `0 < Re ζ < 1` at `ζ = τ 0`!
        have hPL : ‖F (τ 0 : ℂ)‖ ≤ C_B := by
          obtain ⟨M, hM⟩ := hF_bdd
          refine PhragmenLindelof.vertical_strip (a := 0) (b := 1) hF_diff.diffContOnCl ?_
            hbd0 hbd1 (by simp [hτ_nn 0]) (by simp [hτ0_le])
          refine ⟨0, by positivity, 0, ?_⟩
          rw [Asymptotics.isBigO_iff]
          refine ⟨max M 0, ?_⟩
          rw [Filter.eventually_inf_principal]
          refine Filter.Eventually.of_forall fun ζ hζ => ?_
          simp only [Set.mem_preimage, Set.mem_Ioo] at hζ
          simp only [zero_mul, Real.exp_zero, mul_one, Real.norm_eq_abs, abs_one]
          exact (hM ζ hζ.1 hζ.2).trans (le_max_left M 0)
        -- Evaluate `F (τ 0)`!
        have htail_eval : ∀ (m : ℕ) (σ' : Fin (m + 1) → ℝ) (H' : Fin (m + 1) → Matrix I I ℂ)
            (B' : Fin m → Matrix I I ℂ) (τ' : Fin (m + 1) → ℝ),
            (∀ j, s * σ' j = τ' j) →
            thermalTailMat β m σ' H' B' (fun j => NormedSpace.exp ((Complex.I * (-(τ' j * t) : ℝ)) • H' j)) (s : ℂ) =
              thermalWord z m τ' H' B' := by
          intro m
          induction m with
          | zero =>
            intro σ' H' B' τ' hτ'
            dsimp only [thermalTailMat, thermalWord]
            have hcomm : Commute (((-(s : ℂ)) * ((σ' 0 * (β / 2) : ℝ) : ℂ)) • H' 0)
                ((Complex.I * (-(τ' 0 * t) : ℝ)) • H' 0) := by
              show _ * _ = _ * _
              simp [smul_smul, mul_comm]
            rw [← NormedSpace.exp_add_of_commute hcomm, ← add_smul]
            congr 2; apply Complex.ext
            · simp [z, ← hτ' 0]; ring
            · simp [z]
          | succ m ihm =>
            intro σ' H' B' τ' hτ'
            dsimp only [thermalTailMat, thermalWord]
            have hcomm : Commute (((-(s : ℂ)) * ((σ' 0 * (β / 2) : ℝ) : ℂ)) • H' 0)
                ((Complex.I * (-(τ' 0 * t) : ℝ)) • H' 0) := by
              show _ * _ = _ * _
              simp [smul_smul, mul_comm]
            have hexp0 : NormedSpace.exp (((-(s : ℂ)) * ((σ' 0 * (β / 2) : ℝ) : ℂ)) • H' 0) *
                NormedSpace.exp ((Complex.I * (-(τ' 0 * t) : ℝ)) • H' 0) =
                NormedSpace.exp (((-(τ' 0 : ℂ)) * z) • H' 0) := by
              rw [← NormedSpace.exp_add_of_commute hcomm, ← add_smul]
              congr 2; apply Complex.ext
              · simp [z, ← hτ' 0]; ring
              · simp [z]
            rw [ihm (fun j => σ' j.succ) (fun j => H' j.succ) (fun j => B' j.succ)
              (fun j => τ' j.succ) (fun j => hτ' j.succ), ← Matrix.mul_assoc _ (NormedSpace.exp _) (B' 0),
              hexp0]
        have hF_val : Fmat (τ 0 : ℂ) =
            (Complex.exp (-(τ 0 : ℂ) * c0 - (1 - (τ 0 : ℂ)) * cTail)) • thermalWord z (k + 1) τ H B := by
          dsimp only [Fmat]
          congr 1
          have h1s : (1 : ℂ) - (τ 0 : ℂ) = (s : ℂ) := by dsimp [s]; push_cast; ring
          rw [h1s]
          have htail_eq := htail_eval k σ (fun j => H j.succ) (fun j => B j.succ) (fun j => τ j.succ)
            (fun j => by dsimp [σ]; exact mul_div_cancel₀ _ hs_pos.ne')
          change NormedSpace.exp (((-(τ 0 : ℂ)) * ((β / 2 : ℝ) : ℂ)) • H 0) * (Uphase 0 * B 0) *
            thermalTailMat β k σ (fun j => H j.succ) (fun j => B j.succ)
              (fun j => NormedSpace.exp ((Complex.I * (-(τ j.succ * t) : ℝ)) • H j.succ)) (s : ℂ) = _
          rw [htail_eq]
          dsimp only [thermalWord, Uphase]
          have hcomm : Commute (((-(τ 0 : ℂ)) * ((β / 2 : ℝ) : ℂ)) • H 0)
              ((Complex.I * (-(τ 0 * t) : ℝ)) • H 0) := by
            show _ * _ = _ * _
            simp [smul_smul, mul_comm]
          have hexp0 : NormedSpace.exp (((-(τ 0 : ℂ)) * ((β / 2 : ℝ) : ℂ)) • H 0) *
              NormedSpace.exp ((Complex.I * (-(τ 0 * t) : ℝ)) • H 0) =
              NormedSpace.exp (((-(τ 0 : ℂ)) * z) • H 0) := by
            rw [← NormedSpace.exp_add_of_commute hcomm, ← add_smul]
            congr 2; apply Complex.ext
            · simp [z]
            · simp [z]
          rw [← Matrix.mul_assoc _ (NormedSpace.exp _) (B 0), hexp0]
        change hsNorm (Fmat (τ 0 : ℂ)) ≤ C_B at hPL
        rw [hF_val, hsNorm_smul] at hPL
        have hsc_val : ‖Complex.exp (-(τ 0 : ℂ) * c0 - (1 - (τ 0 : ℂ)) * cTail)‖ =
            (∏ j : Fin (k + 2), Z j ^ (τ j / 2))⁻¹ := by
          rw [Complex.norm_exp]
          have hre : (-(τ 0 : ℂ) * c0 - (1 - (τ 0 : ℂ)) * cTail).re =
              -((τ 0 / 2) * Real.log (Z 0) + ∑ j : Fin (k + 1), (τ j.succ / 2) * Real.log (Z j.succ)) := by
            dsimp only [c0, cTail]
            have h1 : (-(τ 0 : ℂ) * Complex.ofReal (Real.log (Z 0) / 2)).re =
                -(τ 0 * (Real.log (Z 0) / 2)) := by simp
            have h2 : ((1 - (τ 0 : ℂ)) * Complex.ofReal (∑ j : Fin (k + 1), (σ j / 2) * Real.log (Z j.succ))).re =
                (1 - τ 0) * ∑ j : Fin (k + 1), (σ j / 2) * Real.log (Z j.succ) := by simp
            rw [Complex.sub_re, h1, h2]
            have hs_mul : (1 - τ 0) * ∑ j : Fin (k + 1), (σ j / 2) * Real.log (Z j.succ) =
                ∑ j : Fin (k + 1), (τ j.succ / 2) * Real.log (Z j.succ) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => ?_
              have h1 : 1 - τ 0 = s := rfl
              rw [h1]; dsimp [σ]; field_simp [hs_pos.ne']
            linarith
          rw [hre, Real.exp_neg, Real.exp_add, Real.exp_sum]
          congr 1
          conv_rhs => rw [Fin.prod_univ_succ]
          have h0 : Real.exp ((τ 0 / 2) * Real.log (Z 0)) = Z 0 ^ (τ 0 / 2) := by
            rw [Real.rpow_def_of_pos (hZ_pos 0), mul_comm]
          have ht : (∏ j : Fin (k + 1), Real.exp ((τ j.succ / 2) * Real.log (Z j.succ))) =
              ∏ j : Fin (k + 1), Z j.succ ^ (τ j.succ / 2) :=
            Finset.prod_congr rfl fun j _ => by rw [Real.rpow_def_of_pos (hZ_pos j.succ), mul_comm]
          rw [h0, ht]
        rw [hsc_val] at hPL
        have hprod_pos : 0 < ∏ j : Fin (k + 2), Z j ^ (τ j / 2) :=
          Finset.prod_pos fun j _ => Real.rpow_pos_of_pos (hZ_pos j) _
        have hmul := mul_le_mul_of_nonneg_right hPL hprod_pos.le
        rwa [mul_comm, ← mul_assoc, mul_inv_cancel₀ hprod_pos.ne', one_mul] at hmul

end ThermalHS

/-! ## Section 2 (Part A): Finite-Matrix Coupled Dyson Series, Derived Realigned Nuclear Norm, and 8-Overlap `F_22` Wiring (`prop:replica` (vi)) -/

section CoupledDyson

local instance {J : Type*} [Fintype J] [DecidableEq J] : NormedAlgebra ℚ (Matrix J J ℂ) :=
  NormedAlgebra.restrictScalars ℚ ℂ _

/-- Uncoupled two-bank Hamiltonian `H_0 = H_1 ⊗ 1 + 1 ⊗ H_2`. -/
def coupledFreeHam {A B : Type*} [DecidableEq A] [DecidableEq B]
    (H_1 : Matrix A A ℂ) (H_2 : Matrix B B ℂ) : Matrix (A × B) (A × B) ℂ :=
  Matrix.kroneckerMap (· * ·) H_1 (1 : Matrix B B ℂ) +
  Matrix.kroneckerMap (· * ·) (1 : Matrix A A ℂ) H_2

/-- Explicit product-operator interaction `V_12 = ∑_α P_α ⊗ Q_α`. -/
def productInteraction {A B α : Type*} [Fintype α]
    (P : α → Matrix A A ℂ) (Q : α → Matrix B B ℂ) : Matrix (A × B) (A × B) ℂ :=
  ∑ a : α, Matrix.kroneckerMap (· * ·) (P a) (Q a)

/-- Operator norm bound and PSD sandwich derived directly from a product-operator
decomposition `V_12 = ∑_α P_α ⊗ Q_α` with `∑_α ‖P_α‖ ‖Q_α‖ ≤ w`. -/
theorem productInteraction_opNorm_and_sandwich
    {A B α : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] [Fintype α]
    (P : α → Matrix A A ℂ) (Q : α → Matrix B B ℂ) (w : ℝ)
    (hV_herm : (productInteraction P Q).IsHermitian)
    (hbill : ∑ a : α, ‖P a‖ * ‖Q a‖ ≤ w) :
    ‖productInteraction P Q‖ ≤ w ∧
    ((w : ℂ) • (1 : Matrix (A × B) (A × B) ℂ) - productInteraction P Q).PosSemidef ∧
    (productInteraction P Q + (w : ℂ) • (1 : Matrix (A × B) (A × B) ℂ)).PosSemidef := by
  have hop : ‖productInteraction P Q‖ ≤ w := by
    unfold productInteraction
    calc ‖∑ a : α, Matrix.kroneckerMap (· * ·) (P a) (Q a)‖
        ≤ ∑ a : α, ‖Matrix.kroneckerMap (· * ·) (P a) (Q a)‖ := norm_sum_le _ _
      _ ≤ ∑ a : α, ‖P a‖ * ‖Q a‖ := Finset.sum_le_sum fun a _ => l2_opNorm_kronecker_le (P a) (Q a)
      _ ≤ w := hbill
  obtain ⟨hub, hlb⟩ := hermitian_posSemidef_sandwich_of_opNorm_le _ hV_herm w hop
  exact ⟨hop, hub, hlb⟩

/-- Uncoupled Kronecker factorization of the free thermal propagator:
`exp (c • (H_1 ⊗ 1 + 1 ⊗ H_2)) = exp (c • H_1) ⊗ exp (c • H_2)`. -/
theorem exp_coupledFreeHam_eq_kronecker
    {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (H_1 : Matrix A A ℂ) (H_2 : Matrix B B ℂ) (c : ℂ) :
    NormedSpace.exp (c • coupledFreeHam H_1 H_2) =
      Matrix.kroneckerMap (· * ·) (NormedSpace.exp (c • H_1)) (NormedSpace.exp (c • H_2)) := by
  letI : NormedAlgebra ℚ (Matrix A A ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  letI : NormedAlgebra ℚ (Matrix B B ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  letI : NormedAlgebra ℚ (Matrix (A × B) (A × B) ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  set H1I : Matrix (A × B) (A × B) ℂ := Matrix.kroneckerMap (· * ·) H_1 (1 : Matrix B B ℂ)
  set IH2 : Matrix (A × B) (A × B) ℂ := Matrix.kroneckerMap (· * ·) (1 : Matrix A A ℂ) H_2
  have hkron_mul : ∀ (P₁ P₂ : Matrix A A ℂ) (Q₁ Q₂ : Matrix B B ℂ),
      Matrix.kroneckerMap (· * ·) P₁ Q₁ * Matrix.kroneckerMap (· * ·) P₂ Q₂ =
      Matrix.kroneckerMap (· * ·) (P₁ * P₂) (Q₁ * Q₂) := fun P₁ P₂ Q₁ Q₂ =>
    (Matrix.mul_kronecker_mul P₁ P₂ Q₁ Q₂).symm
  have hcomm : Commute (c • H1I) (c • IH2) := by
    show (c • H1I) * (c • IH2) = (c • IH2) * (c • H1I)
    simp only [Matrix.smul_mul, Matrix.mul_smul, H1I, IH2, hkron_mul, Matrix.mul_one, Matrix.one_mul]
  let leftAlg : Matrix A A ℂ →ₐ[ℂ] Matrix (A × B) (A × B) ℂ :=
    { toFun := fun M => Matrix.kroneckerMap (· * ·) M (1 : Matrix B B ℂ)
      map_one' := by
        ext ⟨a1, b1⟩ ⟨a2, b2⟩
        by_cases ha : a1 = a2 <;> by_cases hb : b1 = b2 <;>
          simp [Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.ext_iff, ha, hb]
      map_mul' := fun M N => by rw [hkron_mul, Matrix.mul_one]
      map_zero' := by ext ⟨a1, b1⟩ ⟨a2, b2⟩; simp [Matrix.kroneckerMap_apply]
      map_add' := fun M N => by ext ⟨a1, b1⟩ ⟨a2, b2⟩; simp [Matrix.kroneckerMap_apply, add_mul]
      commutes' := fun r => by
        ext ⟨a1, b1⟩ ⟨a2, b2⟩
        by_cases ha : a1 = a2 <;> by_cases hb : b1 = b2 <;>
          simp [Algebra.algebraMap_eq_smul_one, Matrix.kroneckerMap_apply, Prod.ext_iff, ha, hb] }
  let rightAlg : Matrix B B ℂ →ₐ[ℂ] Matrix (A × B) (A × B) ℂ :=
    { toFun := fun M => Matrix.kroneckerMap (· * ·) (1 : Matrix A A ℂ) M
      map_one' := by
        ext ⟨a1, b1⟩ ⟨a2, b2⟩
        by_cases ha : a1 = a2 <;> by_cases hb : b1 = b2 <;>
          simp [Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.ext_iff, ha, hb]
      map_mul' := fun M N => by rw [hkron_mul, Matrix.mul_one]
      map_zero' := by ext ⟨a1, b1⟩ ⟨a2, b2⟩; simp [Matrix.kroneckerMap_apply]
      map_add' := fun M N => by ext ⟨a1, b1⟩ ⟨a2, b2⟩; simp [Matrix.kroneckerMap_apply, mul_add]
      commutes' := fun r => by
        ext ⟨a1, b1⟩ ⟨a2, b2⟩
        by_cases ha : a1 = a2 <;> by_cases hb : b1 = b2 <;>
          simp [Algebra.algebraMap_eq_smul_one, Matrix.kroneckerMap_apply, Prod.ext_iff, ha, hb] }
  have hleft_cont : Continuous leftAlg := by
    apply continuous_matrix; intro i j
    change Continuous (fun M : Matrix A A ℂ => M i.1 j.1 * (1 : Matrix B B ℂ) i.2 j.2)
    fun_prop
  have hright_cont : Continuous rightAlg := by
    apply continuous_matrix; intro i j
    change Continuous (fun M : Matrix B B ℂ => (1 : Matrix A A ℂ) i.1 j.1 * M i.2 j.2)
    fun_prop
  have hsmul : c • coupledFreeHam H_1 H_2 = c • H1I + c • IH2 := smul_add c H1I IH2
  rw [hsmul, NormedSpace.exp_add_of_commute hcomm]
  have h1 : NormedSpace.exp (c • H1I) =
      Matrix.kroneckerMap (· * ·) (NormedSpace.exp (c • H_1)) 1 := by
    have heq : c • H1I = leftAlg (c • H_1) := by
      ext ⟨a1, b1⟩ ⟨a2, b2⟩; simp [leftAlg, H1I, Matrix.kroneckerMap_apply]
    rw [heq]
    exact (NormedSpace.map_exp (leftAlg.restrictScalars ℚ) hleft_cont (c • H_1)).symm
  have h2 : NormedSpace.exp (c • IH2) =
      Matrix.kroneckerMap (· * ·) 1 (NormedSpace.exp (c • H_2)) := by
    have heq : c • IH2 = rightAlg (c • H_2) := by
      ext ⟨a1, b1⟩ ⟨a2, b2⟩; simp [rightAlg, IH2, Matrix.kroneckerMap_apply]
    rw [heq]
    exact (NormedSpace.map_exp (rightAlg.restrictScalars ℚ) hright_cont (c • H_2)).symm
  rw [h1, h2, hkron_mul, Matrix.mul_one, Matrix.one_mul]

/-- Hermiticity of `coupledFreeHam H_1 H_2` when `H_1` and `H_2` are Hermitian. -/
theorem coupledFreeHam_isHermitian
    {A B : Type*} [DecidableEq A] [DecidableEq B]
    (H_1 : Matrix A A ℂ) (hH1 : H_1.IsHermitian)
    (H_2 : Matrix B B ℂ) (hH2 : H_2.IsHermitian) :
    (coupledFreeHam H_1 H_2).IsHermitian := by
  unfold coupledFreeHam
  refine Matrix.IsHermitian.add ?_ ?_
  · ext ⟨a1, b1⟩ ⟨a2, b2⟩
    simp only [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, star_mul']
    have h1 : star (H_1 a2 a1) = H_1 a1 a2 := by
      simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hH1.eq a1) a2
    have h2 : star ((1 : Matrix B B ℂ) b2 b1) = (1 : Matrix B B ℂ) b1 b2 := by
      by_cases hb : b1 = b2 <;> simp [hb, Matrix.one_apply, eq_comm]
    rw [h1, h2, mul_comm]
  · ext ⟨a1, b1⟩ ⟨a2, b2⟩
    simp only [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, star_mul']
    have h1 : star ((1 : Matrix A A ℂ) a2 a1) = (1 : Matrix A A ℂ) a1 a2 := by
      by_cases ha : a1 = a2 <;> simp [ha, Matrix.one_apply, eq_comm]
    have h2 : star (H_2 b2 b1) = H_2 b1 b2 := by
      simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hH2.eq b1) b2
    rw [h1, h2, mul_comm]

/-- Helper: imaginary part of `Tr(exp((-β) • X))` is zero for Hermitian `X`. -/
private theorem gibbs_trace_im_zero
    {J : Type*} [Fintype J] [DecidableEq J] (X : Matrix J J ℂ) (hX : X.IsHermitian) (β : ℝ) :
    (NormedSpace.exp (Complex.ofReal (-β) • X)).trace.im = 0 := by
  letI : NormedAlgebra ℚ (Matrix J J ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  have hherm : (NormedSpace.exp (Complex.ofReal (-β) • X)).IsHermitian := by
    change star (NormedSpace.exp (Complex.ofReal (-β) • X)) = _
    rw [NormedSpace.star_exp, star_smul, Complex.star_def, Complex.conj_ofReal,
      (show star X = X from hX)]
  have htr0 : (NormedSpace.exp (Complex.ofReal (-β) • X))ᴴ.trace =
      (NormedSpace.exp (Complex.ofReal (-β) • X)).trace := congrArg Matrix.trace hherm.eq
  rw [Matrix.trace_conjTranspose] at htr0
  have htr := congrArg Complex.im htr0
  simp only [Complex.star_def, Complex.conj_im] at htr
  linarith

/-- Gibbs trace of `coupledFreeHam H_1 H_2` factors as `Z_1 * Z_2`. -/
theorem gibbs_trace_coupledFreeHam
    {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (H_1 : Matrix A A ℂ) (hH1 : H_1.IsHermitian)
    (H_2 : Matrix B B ℂ) (hH2 : H_2.IsHermitian) (β : ℝ) :
    (NormedSpace.exp (Complex.ofReal (-β) • coupledFreeHam H_1 H_2)).trace.re =
      (NormedSpace.exp (Complex.ofReal (-β) • H_1)).trace.re *
      (NormedSpace.exp (Complex.ofReal (-β) • H_2)).trace.re := by
  rw [exp_coupledFreeHam_eq_kronecker, Matrix.trace_kronecker, Complex.mul_re,
    gibbs_trace_im_zero H_1 hH1 β, gibbs_trace_im_zero H_2 hH2 β, mul_zero, sub_zero]

/-- Derivative of `s ↦ exp ((s : ℂ) • M)` along `ℝ`: `d/ds exp(s M) = exp(s M) * M = M * exp(s M)`. -/
private theorem hasDerivAt_exp_real_smul
    {I : Type*} [Fintype I] [DecidableEq I] (M : Matrix I I ℂ) (s : ℝ) :
    HasDerivAt (fun u : ℝ => NormedSpace.exp ((u : ℂ) • M))
      (NormedSpace.exp ((s : ℂ) • M) * M) s := by
  letI : NormedAlgebra ℚ (Matrix I I ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  have hc := hasDerivAt_exp_smul_const (𝕂 := ℂ) M (s : ℂ)
  have hcomp := (hc.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt s Complex.ofRealCLM.hasDerivAt
  convert hcomp using 1
  simp

/-- Exact 1-step finite-matrix Duhamel integral identity:
`exp((-u z)(H_0 + V_12)) = exp((-u z) H_0) + (-z) • ∫_0^u exp((-(u - s) z) H_0) * V_12 * exp((-s z)(H_0 + V_12)) ds`. -/
theorem matrix_duhamel_step
    {I : Type*} [Fintype I] [DecidableEq I]
    (H_0 V_12 : Matrix I I ℂ) (z : ℂ) (u : ℝ) :
    NormedSpace.exp (((-(u : ℂ)) * z) • (H_0 + V_12)) =
      NormedSpace.exp (((-(u : ℂ)) * z) • H_0) +
      (-z) • ∫ s in (0 : ℝ)..u,
        NormedSpace.exp (((-((u - s : ℝ) : ℂ)) * z) • H_0) * V_12 *
          NormedSpace.exp (((-(s : ℂ)) * z) • (H_0 + V_12)) := by
  letI : NormedAlgebra ℚ (Matrix I I ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  set H := H_0 + V_12
  let E0 (r : ℝ) : Matrix I I ℂ := NormedSpace.exp (((-(r : ℂ)) * z) • H_0)
  let E (r : ℝ) : Matrix I I ℂ := NormedSpace.exp (((-(r : ℂ)) * z) • H)
  let f (s : ℝ) : Matrix I I ℂ := E0 (u - s) * E s
  have hE0_deriv : ∀ s : ℝ, HasDerivAt (fun r : ℝ => E0 (u - r)) (E0 (u - s) * (z • H_0)) s := by
    intro s
    have h1 : HasDerivAt (fun r : ℝ => u - r) (-1) s := (hasDerivAt_id s).const_sub u
    have h2 : HasDerivAt (fun r : ℝ => NormedSpace.exp ((r : ℂ) • ((-z) • H_0)))
        (NormedSpace.exp (((u - s : ℝ) : ℂ) • ((-z) • H_0)) * ((-z) • H_0)) (u - s) :=
      hasDerivAt_exp_real_smul ((-z) • H_0) (u - s)
    have hcomp := h2.scomp s h1
    dsimp only [Function.comp_def] at hcomp
    have hfun : (fun r : ℝ => NormedSpace.exp (((u - r : ℝ) : ℂ) • ((-z) • H_0))) =
        (fun r : ℝ => E0 (u - r)) := by
      funext r
      change NormedSpace.exp (((u - r : ℝ) : ℂ) • ((-z) • H_0)) =
        NormedSpace.exp (((-((u - r : ℝ) : ℂ)) * z) • H_0)
      rw [smul_smul]; congr 2; ring
    rw [hfun] at hcomp
    convert hcomp using 1
    have hs_eq := congrFun hfun s
    dsimp only [E0] at hs_eq ⊢
    rw [← hs_eq]
    ext i j
    simp
  have hE_deriv : ∀ s : ℝ, HasDerivAt E (E s * ((-z) • H)) s := by
    intro s
    have h := hasDerivAt_exp_real_smul ((-z) • H) s
    have hfun : (fun r : ℝ => NormedSpace.exp ((r : ℂ) • ((-z) • H))) = E := by
      funext r
      change NormedSpace.exp ((r : ℂ) • ((-z) • H)) =
        NormedSpace.exp (((-(r : ℂ)) * z) • H)
      rw [smul_smul]; congr 2; ring
    rw [hfun] at h
    convert h using 1
    exact congrArg (· * ((-z) • H)) (congrFun hfun s).symm
  have hcomm_E : ∀ s : ℝ, E s * ((-z) • H) = ((-z) • H) * E s := by
    intro s
    dsimp [E]
    have h1 : Commute (((-(s : ℂ)) * z) • H) ((-z) • H) := by
      show _ * _ = _ * _; simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm]
    exact h1.exp_left.eq
  have hf_deriv : ∀ s : ℝ, HasDerivAt f ((-z) • (E0 (u - s) * V_12 * E s)) s := by
    intro s
    have hmul := (hE0_deriv s).mul (hE_deriv s)
    convert hmul using 1
    rw [hcomm_E s]
    dsimp [H]
    ext i j
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
      Matrix.smul_apply, Matrix.add_apply, Matrix.mul_assoc, smul_eq_mul]
    ring
  have hcont : Continuous (fun s : ℝ => (-z) • (E0 (u - s) * V_12 * E s)) := by
    have hE0c : Continuous (fun s : ℝ => E0 (u - s)) := by
      dsimp [E0]
      exact NormedSpace.exp_continuous.comp
        (((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).neg.mul
          continuous_const).smul continuous_const)
    have hEc : Continuous E := by
      dsimp [E]
      exact NormedSpace.exp_continuous.comp
        ((Complex.continuous_ofReal.neg.mul continuous_const).smul continuous_const)
    exact continuous_const.smul ((hE0c.mul continuous_const).mul hEc)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => hf_deriv s) (hcont.intervalIntegrable 0 u)
  rw [intervalIntegral.integral_smul] at hftc
  have hf0 : f 0 = E0 u := by
    dsimp [f, E, E0]; simp [NormedSpace.exp_zero]
  have hfu : f u = E u := by
    dsimp [f, E, E0]; simp [NormedSpace.exp_zero]
  rw [hfu, hf0] at hftc
  exact eq_add_of_sub_eq' hftc.symm

/-- Recursive interaction-picture Duhamel/Dyson term `X_k(u)` at order `k` and parameter `u`:
`X_0(u) = exp(-u z H_0)`, `X_{k+1}(u) = (-z) • ∫_0^u exp(-(u-s) z H_0) * V_12 * X_k(s) ds`. -/
def dysonTermAt {I : Type*} [Fintype I] [DecidableEq I]
    (H_0 V_12 : Matrix I I ℂ) (z : ℂ) : ℕ → ℝ → Matrix I I ℂ
  | 0, u => NormedSpace.exp (((-(u : ℂ)) * z) • H_0)
  | k + 1, u =>
      (-z) • ∫ s in (0 : ℝ)..u,
        NormedSpace.exp (((-((u - s : ℝ) : ℂ)) * z) • H_0) * V_12 * dysonTermAt H_0 V_12 z k s

/-- Recursive interaction-picture Duhamel/Dyson truncation remainder `R_K(u)` after order `K`:
`R_0(u) = (-z) • ∫_0^u exp(-(u-s) z H_0) * V_12 * exp(-s z (H_0 + V_12)) ds`,
`R_{K+1}(u) = (-z) • ∫_0^u exp(-(u-s) z H_0) * V_12 * R_K(s) ds`. -/
def dysonRemAt {I : Type*} [Fintype I] [DecidableEq I]
    (H_0 V_12 : Matrix I I ℂ) (z : ℂ) : ℕ → ℝ → Matrix I I ℂ
  | 0, u =>
      (-z) • ∫ s in (0 : ℝ)..u,
        NormedSpace.exp (((-((u - s : ℝ) : ℂ)) * z) • H_0) * V_12 *
          NormedSpace.exp (((-(s : ℂ)) * z) • (H_0 + V_12))
  | k + 1, u =>
      (-z) • ∫ s in (0 : ℝ)..u,
        NormedSpace.exp (((-((u - s : ℝ) : ℂ)) * z) • H_0) * V_12 * dysonRemAt H_0 V_12 z k s

/-- Helper: factoring `exp(-(u - s) z H_0) = exp(-u z H_0) * exp(s z H_0)` for continuity. -/
private theorem exp_sub_split {I : Type*} [Fintype I] [DecidableEq I]
    (H_0 : Matrix I I ℂ) (z : ℂ) (u s : ℝ) :
    NormedSpace.exp (((-((u - s : ℝ) : ℂ)) * z) • H_0) =
      NormedSpace.exp (((-(u : ℂ)) * z) • H_0) * NormedSpace.exp (((s : ℂ) * z) • H_0) := by
  letI : NormedAlgebra ℚ (Matrix I I ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  have hcomm : Commute (((-(u : ℂ)) * z) • H_0) (((s : ℂ) * z) • H_0) := by
    show _ * _ = _ * _; simp [smul_smul, mul_comm]
  rw [← NormedSpace.exp_add_of_commute hcomm, ← add_smul]
  congr 2; push_cast; ring

/-- Helper: pulling a constant left matrix factor out of a matrix-valued `intervalIntegral`. -/
private theorem intervalIntegral_mul_left_const {I : Type*} [Fintype I] [DecidableEq I]
    (L : Matrix I I ℂ) (f : ℝ → Matrix I I ℂ) (a b : ℝ)
    (hf : IntervalIntegrable f volume a b) :
    (∫ s in a..b, L * f s) = L * ∫ s in a..b, f s := by
  let mulL : Matrix I I ℂ →L[ℝ] Matrix I I ℂ :=
    { toLinearMap :=
        { toFun := fun X => L * X
          map_add' := fun X Y => Matrix.mul_add L X Y
          map_smul' := fun r X => by
            ext i j; simp [Matrix.mul_apply, Matrix.smul_apply, Complex.real_smul, Finset.mul_sum,
              mul_left_comm] }
      cont := continuous_const.mul continuous_id }
  exact mulL.intervalIntegral_comp_comm hf

/-- Continuity of `u ↦ dysonTermAt H_0 V_12 z k u` for every `k : ℕ`. -/
theorem continuous_dysonTermAt {I : Type*} [Fintype I] [DecidableEq I]
    (H_0 V_12 : Matrix I I ℂ) (z : ℂ) :
    ∀ k : ℕ, Continuous (dysonTermAt H_0 V_12 z k)
  | 0 => by
      dsimp [dysonTermAt]
      exact NormedSpace.exp_continuous.comp
        ((Complex.continuous_ofReal.neg.mul continuous_const).smul continuous_const)
  | k + 1 => by
      have hk := continuous_dysonTermAt H_0 V_12 z k
      have hinner : Continuous (fun s : ℝ => NormedSpace.exp (((s : ℂ) * z) • H_0) * V_12 *
          dysonTermAt H_0 V_12 z k s) :=
        ((NormedSpace.exp_continuous.comp
          ((Complex.continuous_ofReal.mul continuous_const).smul continuous_const)).mul
          continuous_const).mul hk
      have hrew : dysonTermAt H_0 V_12 z (k + 1) = fun u : ℝ =>
          (-z) • (NormedSpace.exp (((-(u : ℂ)) * z) • H_0) *
            ∫ s in (0 : ℝ)..u, NormedSpace.exp (((s : ℂ) * z) • H_0) * V_12 *
              dysonTermAt H_0 V_12 z k s) := by
        funext u
        dsimp [dysonTermAt]
        congr 1
        have heq : (fun s : ℝ => NormedSpace.exp (((-((u - s : ℝ) : ℂ)) * z) • H_0) *
            V_12 * dysonTermAt H_0 V_12 z k s) =
          (fun s : ℝ => NormedSpace.exp (((-(u : ℂ)) * z) • H_0) *
            (NormedSpace.exp (((s : ℂ) * z) • H_0) * V_12 * dysonTermAt H_0 V_12 z k s)) := by
          funext s; rw [exp_sub_split]; simp only [Matrix.mul_assoc]
        rw [heq]
        exact intervalIntegral_mul_left_const _ _ 0 u (hinner.intervalIntegrable 0 u)
      rw [hrew]
      have hE0 : Continuous (fun u : ℝ => NormedSpace.exp (((-(u : ℂ)) * z) • H_0)) :=
        NormedSpace.exp_continuous.comp
          ((Complex.continuous_ofReal.neg.mul continuous_const).smul continuous_const)
      have hprim : Continuous (fun u : ℝ => ∫ s in (0 : ℝ)..u,
          NormedSpace.exp (((s : ℂ) * z) • H_0) * V_12 * dysonTermAt H_0 V_12 z k s) :=
        intervalIntegral.continuous_primitive (fun a b => hinner.intervalIntegrable a b) 0
      exact continuous_const.smul (hE0.mul hprim)

/-- Continuity of `u ↦ dysonRemAt H_0 V_12 z K u` for every `K : ℕ`. -/
theorem continuous_dysonRemAt {I : Type*} [Fintype I] [DecidableEq I]
    (H_0 V_12 : Matrix I I ℂ) (z : ℂ) :
    ∀ k : ℕ, Continuous (dysonRemAt H_0 V_12 z k)
  | 0 => by
      have hinner : Continuous (fun s : ℝ => NormedSpace.exp (((s : ℂ) * z) • H_0) * V_12 *
          NormedSpace.exp (((-(s : ℂ)) * z) • (H_0 + V_12))) :=
        ((NormedSpace.exp_continuous.comp
          ((Complex.continuous_ofReal.mul continuous_const).smul continuous_const)).mul
          continuous_const).mul
          (NormedSpace.exp_continuous.comp
            ((Complex.continuous_ofReal.neg.mul continuous_const).smul continuous_const))
      have hrew : dysonRemAt H_0 V_12 z 0 = fun u : ℝ =>
          (-z) • (NormedSpace.exp (((-(u : ℂ)) * z) • H_0) *
            ∫ s in (0 : ℝ)..u, NormedSpace.exp (((s : ℂ) * z) • H_0) * V_12 *
              NormedSpace.exp (((-(s : ℂ)) * z) • (H_0 + V_12))) := by
        funext u
        dsimp [dysonRemAt]
        congr 1
        have heq : (fun s : ℝ => NormedSpace.exp (((-((u - s : ℝ) : ℂ)) * z) • H_0) *
            V_12 * NormedSpace.exp (((-(s : ℂ)) * z) • (H_0 + V_12))) =
          (fun s : ℝ => NormedSpace.exp (((-(u : ℂ)) * z) • H_0) *
            (NormedSpace.exp (((s : ℂ) * z) • H_0) * V_12 *
              NormedSpace.exp (((-(s : ℂ)) * z) • (H_0 + V_12)))) := by
          funext s; rw [exp_sub_split]; simp only [Matrix.mul_assoc]
        rw [heq]
        exact intervalIntegral_mul_left_const _ _ 0 u (hinner.intervalIntegrable 0 u)
      rw [hrew]
      have hE0 : Continuous (fun u : ℝ => NormedSpace.exp (((-(u : ℂ)) * z) • H_0)) :=
        NormedSpace.exp_continuous.comp
          ((Complex.continuous_ofReal.neg.mul continuous_const).smul continuous_const)
      have hprim := intervalIntegral.continuous_primitive (fun a b => hinner.intervalIntegrable (μ := volume) a b) 0
      exact continuous_const.smul (hE0.mul hprim)
  | k + 1 => by
      have hk := continuous_dysonRemAt H_0 V_12 z k
      have hinner : Continuous (fun s : ℝ => NormedSpace.exp (((s : ℂ) * z) • H_0) * V_12 *
          dysonRemAt H_0 V_12 z k s) :=
        ((NormedSpace.exp_continuous.comp
          ((Complex.continuous_ofReal.mul continuous_const).smul continuous_const)).mul
          continuous_const).mul hk
      have hrew : dysonRemAt H_0 V_12 z (k + 1) = fun u : ℝ =>
          (-z) • (NormedSpace.exp (((-(u : ℂ)) * z) • H_0) *
            ∫ s in (0 : ℝ)..u, NormedSpace.exp (((s : ℂ) * z) • H_0) * V_12 *
              dysonRemAt H_0 V_12 z k s) := by
        funext u
        dsimp [dysonRemAt]
        congr 1
        have heq : (fun s : ℝ => NormedSpace.exp (((-((u - s : ℝ) : ℂ)) * z) • H_0) *
            V_12 * dysonRemAt H_0 V_12 z k s) =
          (fun s : ℝ => NormedSpace.exp (((-(u : ℂ)) * z) • H_0) *
            (NormedSpace.exp (((s : ℂ) * z) • H_0) * V_12 * dysonRemAt H_0 V_12 z k s)) := by
          funext s; rw [exp_sub_split]; simp only [Matrix.mul_assoc]
        rw [heq]
        exact intervalIntegral_mul_left_const _ _ 0 u (hinner.intervalIntegrable 0 u)
      rw [hrew]
      have hE0 : Continuous (fun u : ℝ => NormedSpace.exp (((-(u : ℂ)) * z) • H_0)) :=
        NormedSpace.exp_continuous.comp
          ((Complex.continuous_ofReal.neg.mul continuous_const).smul continuous_const)
      have hprim := intervalIntegral.continuous_primitive (fun a b => hinner.intervalIntegrable (μ := volume) a b) 0
      exact continuous_const.smul (hE0.mul hprim)

/-- Exact Dyson expansion identity for EVERY truncation order `K : ℕ` and `u : ℝ`:
`exp((-u z)(H_0 + V_12)) = (∑ k ∈ range (K + 1), dysonTermAt H_0 V_12 z k u) + dysonRemAt H_0 V_12 z K u`. -/
theorem dyson_expansion_identity
    {I : Type*} [Fintype I] [DecidableEq I]
    (H_0 V_12 : Matrix I I ℂ) (z : ℂ) :
    ∀ (K : ℕ) (u : ℝ),
      NormedSpace.exp (((-(u : ℂ)) * z) • (H_0 + V_12)) =
        (∑ k ∈ Finset.range (K + 1), dysonTermAt H_0 V_12 z k u) + dysonRemAt H_0 V_12 z K u := by
  have hstep : ∀ (k : ℕ) (u : ℝ),
      dysonRemAt H_0 V_12 z k u =
        dysonTermAt H_0 V_12 z (k + 1) u + dysonRemAt H_0 V_12 z (k + 1) u := by
    intro k
    induction k with
    | zero =>
      intro u
      dsimp only [dysonRemAt, dysonTermAt]
      have hpt : ∀ s : ℝ,
          NormedSpace.exp (((-((u - s : ℝ) : ℂ)) * z) • H_0) * V_12 *
            NormedSpace.exp (((-(s : ℂ)) * z) • (H_0 + V_12)) =
          NormedSpace.exp (((-((u - s : ℝ) : ℂ)) * z) • H_0) * V_12 *
            NormedSpace.exp (((-(s : ℂ)) * z) • H_0) +
          NormedSpace.exp (((-((u - s : ℝ) : ℂ)) * z) • H_0) * V_12 *
            dysonRemAt H_0 V_12 z 0 s := by
        intro s
        rw [matrix_duhamel_step H_0 V_12 z s, Matrix.mul_add]
        rfl
      have hcont1 : Continuous (fun s : ℝ =>
          NormedSpace.exp (((-((u - s : ℝ) : ℂ)) * z) • H_0) * V_12 *
            NormedSpace.exp (((-(s : ℂ)) * z) • H_0)) := by
        have hE0u : Continuous (fun s : ℝ => NormedSpace.exp (((-((u - s : ℝ) : ℂ)) * z) • H_0)) :=
          NormedSpace.exp_continuous.comp
            (((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).neg.mul
              continuous_const).smul continuous_const)
        exact (hE0u.mul continuous_const).mul (continuous_dysonTermAt H_0 V_12 z 0)
      have hcont2 : Continuous (fun s : ℝ =>
          NormedSpace.exp (((-((u - s : ℝ) : ℂ)) * z) • H_0) * V_12 *
            dysonRemAt H_0 V_12 z 0 s) := by
        have hE0u : Continuous (fun s : ℝ => NormedSpace.exp (((-((u - s : ℝ) : ℂ)) * z) • H_0)) :=
          NormedSpace.exp_continuous.comp
            (((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).neg.mul
              continuous_const).smul continuous_const)
        exact (hE0u.mul continuous_const).mul (continuous_dysonRemAt H_0 V_12 z 0)
      simp_rw [hpt]
      rw [intervalIntegral.integral_add (hcont1.intervalIntegrable 0 u) (hcont2.intervalIntegrable 0 u),
        smul_add]
      rfl
    | succ k ih =>
      intro u
      dsimp only [dysonRemAt, dysonTermAt]
      have hpt : ∀ s : ℝ,
          NormedSpace.exp (((-((u - s : ℝ) : ℂ)) * z) • H_0) * V_12 *
            dysonRemAt H_0 V_12 z k s =
          NormedSpace.exp (((-((u - s : ℝ) : ℂ)) * z) • H_0) * V_12 *
            dysonTermAt H_0 V_12 z (k + 1) s +
          NormedSpace.exp (((-((u - s : ℝ) : ℂ)) * z) • H_0) * V_12 *
            dysonRemAt H_0 V_12 z (k + 1) s := fun s => by
        rw [ih s, Matrix.mul_add]
      have hE0u : Continuous (fun s : ℝ => NormedSpace.exp (((-((u - s : ℝ) : ℂ)) * z) • H_0)) :=
        NormedSpace.exp_continuous.comp
          (((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).neg.mul
            continuous_const).smul continuous_const)
      have hcont1 : Continuous (fun s : ℝ =>
          NormedSpace.exp (((-((u - s : ℝ) : ℂ)) * z) • H_0) * V_12 *
            dysonTermAt H_0 V_12 z (k + 1) s) :=
        (hE0u.mul continuous_const).mul (continuous_dysonTermAt H_0 V_12 z (k + 1))
      have hcont2 : Continuous (fun s : ℝ =>
          NormedSpace.exp (((-((u - s : ℝ) : ℂ)) * z) • H_0) * V_12 *
            dysonRemAt H_0 V_12 z (k + 1) s) :=
        (hE0u.mul continuous_const).mul (continuous_dysonRemAt H_0 V_12 z (k + 1))
      simp_rw [hpt]
      rw [intervalIntegral.integral_add (hcont1.intervalIntegrable 0 u) (hcont2.intervalIntegrable 0 u),
        smul_add]
      rfl
  intro K
  induction K with
  | zero =>
    intro u
    rw [Finset.sum_range_one]
    exact matrix_duhamel_step H_0 V_12 z u
  | succ K ih =>
    intro u
    rw [ih u, hstep K u]
    conv_rhs => rw [Finset.sum_range_succ]
    rw [add_assoc]

/-- Explicit finite thermal word prefix data for `multilinear_thermal_hs_bound` induction. -/
private structure ThermalWordPrefix {I : Type*} [Fintype I] [DecidableEq I]
    (H_0 : Matrix I I ℂ) (β t : ℝ) where
  len : ℕ
  τ : Fin len → ℝ
  B : Fin len → Matrix I I ℂ
  hτ : ∀ j, 0 ≤ τ j

private def ThermalWordPrefix.elapsed {I : Type*} [Fintype I] [DecidableEq I]
    {H_0 : Matrix I I ℂ} {β t : ℝ} (W : ThermalWordPrefix H_0 β t) : ℝ :=
  ∑ j : Fin W.len, W.τ j

private def ThermalWordPrefix.normProd {I : Type*} [Fintype I] [DecidableEq I]
    {H_0 : Matrix I I ℂ} {β t : ℝ} (W : ThermalWordPrefix H_0 β t) : ℝ :=
  ∏ j : Fin W.len, ‖W.B j‖

private def ThermalWordPrefix.eval {I : Type*} [Fintype I] [DecidableEq I]
    {H_0 : Matrix I I ℂ} {β t : ℝ} (W : ThermalWordPrefix H_0 β t) : Matrix I I ℂ :=
  let z := Complex.ofReal (β / 2) + Complex.I * (t : ℂ)
  (List.ofFn fun j : Fin W.len => NormedSpace.exp (((-(W.τ j : ℂ)) * z) • H_0) * W.B j).prod

private def ThermalWordPrefix.empty {I : Type*} [Fintype I] [DecidableEq I]
    (H_0 : Matrix I I ℂ) (β t : ℝ) : ThermalWordPrefix H_0 β t where
  len := 0
  τ := Fin.elim0
  B := Fin.elim0
  hτ := fun j => Fin.elim0 j

private def ThermalWordPrefix.snoc {I : Type*} [Fintype I] [DecidableEq I]
    {H_0 : Matrix I I ℂ} {β t : ℝ} (W : ThermalWordPrefix H_0 β t)
    (δ : ℝ) (hδ : 0 ≤ δ) (M : Matrix I I ℂ) : ThermalWordPrefix H_0 β t where
  len := W.len + 1
  τ := Fin.snoc W.τ δ
  B := Fin.snoc W.B M
  hτ := fun j => Fin.lastCases (by simp [hδ]) (fun i => by simp [W.hτ i]) j

private theorem ThermalWordPrefix.eval_snoc {I : Type*} [Fintype I] [DecidableEq I]
    {H_0 : Matrix I I ℂ} {β t : ℝ} (W : ThermalWordPrefix H_0 β t)
    (δ : ℝ) (hδ : 0 ≤ δ) (M : Matrix I I ℂ) :
    (W.snoc δ hδ M).eval =
      W.eval * (NormedSpace.exp (((-(δ : ℂ)) * (Complex.ofReal (β / 2) + Complex.I * (t : ℂ))) • H_0) * M) := by
  unfold ThermalWordPrefix.eval ThermalWordPrefix.snoc
  dsimp only
  rw [List.ofFn_succ']
  have h1 : (fun j : Fin W.len =>
      NormedSpace.exp (((-((Fin.snoc (α := fun _ => ℝ) W.τ δ) j.castSucc : ℝ) : ℂ) *
        (Complex.ofReal (β / 2) + Complex.I * (t : ℂ))) • H_0) *
      (Fin.snoc (α := fun _ => Matrix I I ℂ) W.B M) j.castSucc) =
      (fun j : Fin W.len =>
        NormedSpace.exp (((-(W.τ j : ℂ)) *
          (Complex.ofReal (β / 2) + Complex.I * (t : ℂ))) • H_0) * W.B j) := by
    ext j a b; simp
  rw [h1]
  simp only [Fin.snoc_last, List.prod_concat]

private theorem ThermalWordPrefix.elapsed_snoc {I : Type*} [Fintype I] [DecidableEq I]
    {H_0 : Matrix I I ℂ} {β t : ℝ} (W : ThermalWordPrefix H_0 β t)
    (δ : ℝ) (hδ : 0 ≤ δ) (M : Matrix I I ℂ) :
    (W.snoc δ hδ M).elapsed = W.elapsed + δ := by
  unfold ThermalWordPrefix.elapsed ThermalWordPrefix.snoc
  rw [Fin.sum_univ_castSucc]; simp

private theorem ThermalWordPrefix.normProd_snoc {I : Type*} [Fintype I] [DecidableEq I]
    {H_0 : Matrix I I ℂ} {β t : ℝ} (W : ThermalWordPrefix H_0 β t)
    (δ : ℝ) (hδ : 0 ≤ δ) (M : Matrix I I ℂ) :
    (W.snoc δ hδ M).normProd = W.normProd * ‖M‖ := by
  unfold ThermalWordPrefix.normProd ThermalWordPrefix.snoc
  rw [Fin.prod_univ_castSucc]; simp

/-- Applying `multilinear_thermal_hs_bound` to `W.eval * exp((-u z) H_end)` when `W.elapsed + u = 1`. -/
private theorem ThermalWordPrefix.hsNorm_mul_exp_le
    {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    {H_0 : Matrix I I ℂ} (hH0 : H_0.IsHermitian) {β t : ℝ}
    (W : ThermalWordPrefix H_0 β t) (H_end : Matrix I I ℂ) (hHend : H_end.IsHermitian)
    (u : ℝ) (hu : 0 ≤ u) (hsum : W.elapsed + u = 1) :
    hsNorm (W.eval * NormedSpace.exp (((-(u : ℂ)) * (Complex.ofReal (β / 2) + Complex.I * (t : ℂ))) • H_end)) ≤
      W.normProd *
        ((NormedSpace.exp (Complex.ofReal (-β) • H_0)).trace.re) ^ (W.elapsed / 2) *
        ((NormedSpace.exp (Complex.ofReal (-β) • H_end)).trace.re) ^ (u / 2) := by
  set z := Complex.ofReal (β / 2) + Complex.I * (t : ℂ)
  let τ : Fin (W.len + 1) → ℝ := Fin.snoc W.τ u
  let H : Fin (W.len + 1) → Matrix I I ℂ := Fin.snoc (fun _ => H_0) H_end
  have htw : ∀ (m : ℕ) (τ' : Fin m → ℝ) (B' : Fin m → Matrix I I ℂ),
      (List.ofFn fun j : Fin m => NormedSpace.exp (((-(τ' j : ℂ)) * z) • H_0) * B' j).prod *
        NormedSpace.exp (((-(u : ℂ)) * z) • H_end) =
      thermalWord z m (Fin.snoc τ' u) (Fin.snoc (fun _ => H_0) H_end) B' := by
    intro m
    induction m with
    | zero =>
      intro τ' B'
      dsimp only [thermalWord]
      rw [show (0 : Fin 1) = Fin.last 0 from rfl, Fin.snoc_last, Fin.snoc_last]
      simp
    | succ m ihm =>
      intro τ' B'
      rw [List.ofFn_succ, List.prod_cons, Matrix.mul_assoc, ihm (fun j => τ' j.succ) (fun j => B' j.succ)]
      dsimp only [thermalWord]
      have h0 : Fin.snoc (α := fun _ => ℝ) τ' u (0 : Fin (m + 2)) = τ' 0 := by
        change Fin.snoc (α := fun _ => ℝ) τ' u ((0 : Fin (m + 1)).castSucc) = τ' 0; simp
      have hH0' : Fin.snoc (α := fun _ => Matrix I I ℂ) (fun _ : Fin (m + 1) => H_0) H_end (0 : Fin (m + 2)) = H_0 := by
        change Fin.snoc (α := fun _ => Matrix I I ℂ) (fun _ : Fin (m + 1) => H_0) H_end ((0 : Fin (m + 1)).castSucc) = H_0; simp
      have hτs : (fun j : Fin (m + 1) => Fin.snoc (α := fun _ => ℝ) τ' u j.succ) =
          Fin.snoc (α := fun _ => ℝ) (fun j : Fin m => τ' j.succ) u := by
        ext j; refine Fin.lastCases ?_ ?_ j
        · simp [Fin.succ_last]
        · intro i
          rw [show i.castSucc.succ = i.succ.castSucc from (Fin.castSucc_succ i).symm,
            Fin.snoc_castSucc, Fin.snoc_castSucc]
      have hHs : (fun j : Fin (m + 1) => Fin.snoc (α := fun _ => Matrix I I ℂ) (fun _ : Fin (m + 1) => H_0) H_end j.succ) =
          Fin.snoc (α := fun _ => Matrix I I ℂ) (fun _ : Fin m => H_0) H_end := by
        ext j a b; refine Fin.lastCases ?_ ?_ j
        · simp [Fin.succ_last]
        · intro i
          rw [show i.castSucc.succ = i.succ.castSucc from (Fin.castSucc_succ i).symm,
            Fin.snoc_castSucc, Fin.snoc_castSucc]
      rw [h0, hH0', hτs, hHs]
  have heq : W.eval * NormedSpace.exp (((-(u : ℂ)) * z) • H_end) =
      thermalWord z W.len τ H W.B := htw W.len W.τ W.B
  rw [heq]
  have hτ_nn : ∀ j, 0 ≤ τ j := fun j => Fin.lastCases (by simp [τ, hu]) (fun i => by simp [τ, W.hτ i]) j
  have hτ_sum : ∑ j : Fin (W.len + 1), τ j = 1 := by
    rw [Fin.sum_univ_castSucc]; simpa [τ, ThermalWordPrefix.elapsed] using hsum
  have hH_herm : ∀ j, (H j).IsHermitian := fun j =>
    Fin.lastCases (by simp [H, hHend]) (fun i => by simp [H, hH0]) j
  have hbound := multilinear_thermal_hs_bound β t W.len τ H W.B hτ_nn hτ_sum hH_herm
  refine hbound.trans_eq ?_
  rw [Fin.prod_univ_castSucc, mul_assoc]
  congr 1
  simp only [τ, H, Fin.snoc_castSucc, Fin.snoc_last]
  congr 1
  have hZ0_pos : 0 < (NormedSpace.exp (Complex.ofReal (-β) • H_0)).trace.re :=
    gibbs_trace_re_pos H_0 hH0 β
  rw [← Real.rpow_sum_of_pos hZ0_pos, ← Finset.sum_div]
  rfl

/-- Helper: `hsNorm (∫ s in a..b, f s) ≤ ∫ s in a..b, hsNorm (f s)` for continuous `f`. -/
private theorem hsNorm_intervalIntegral_le {P Q : Type*} [Fintype P] [Fintype Q]
    [DecidableEq P] [DecidableEq Q]
    (f : ℝ → Matrix P Q ℂ) (a b : ℝ) (hab : a ≤ b) (hf : ContinuousOn f (Set.Icc a b)) :
    hsNorm (∫ s in a..b, f s) ≤ ∫ s in a..b, hsNorm (f s) := by
  have h1 : hsVec (∫ s in a..b, f s) = ∫ s in a..b, hsVec (f s) :=
    ((hsVecCLM P Q).restrictScalars ℝ).intervalIntegral_comp_comm (hf.intervalIntegrable_of_Icc hab) |>.symm
  unfold hsNorm
  rw [h1]
  exact intervalIntegral.norm_integral_le_integral_norm hab

set_option maxHeartbeats 400000 in
/-- **Derived Complex-Cap Hilbert–Schmidt Dyson Remainder Bound** (discharging `hRK` of
`JtCoupledTfdReplica.jt_tfd_dyson_cap_tail_bound`):
for ANY Hermitian `H_1, H_2`, Hermitian `V_12` with `‖V_12‖ ≤ w`, `β, t : ℝ`, and `K : ℕ`:
`hsNorm (dysonRemAt (coupledFreeHam H_1 H_2) V_12 (β/2 + i t) K 1) ≤`
`max (√Z_12) (√(Z_1 Z_2)) * (w * |β/2 + i t|)^{K+1} / (K+1)!`. -/
theorem coupled_dyson_rem_hsNorm_bound
    {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] [Nonempty A] [Nonempty B]
    (H_1 : Matrix A A ℂ) (hH1 : H_1.IsHermitian)
    (H_2 : Matrix B B ℂ) (hH2 : H_2.IsHermitian)
    (V_12 : Matrix (A × B) (A × B) ℂ) (hV : V_12.IsHermitian)
    (β t w : ℝ) (hw : 0 ≤ w) (hV_norm : ‖V_12‖ ≤ w) (K : ℕ) :
    let H_0 := coupledFreeHam H_1 H_2
    let H := H_0 + V_12
    let z := Complex.ofReal (β / 2) + Complex.I * (t : ℂ)
    let Z_1 := (NormedSpace.exp (Complex.ofReal (-β) • H_1)).trace.re
    let Z_2 := (NormedSpace.exp (Complex.ofReal (-β) • H_2)).trace.re
    let Z_12 := physicalTFDNormSq (physicalThermalAmplitude H β t)
    hsNorm (dysonRemAt H_0 V_12 z K 1) ≤
      max (Real.sqrt Z_12) (Real.sqrt (Z_1 * Z_2)) *
        ((w * ‖z‖) ^ (K + 1) / ((K + 1).factorial : ℝ)) := by
  dsimp only
  set H_0 := coupledFreeHam H_1 H_2
  set H := H_0 + V_12
  set z := Complex.ofReal (β / 2) + Complex.I * (t : ℂ)
  set Z_1 := (NormedSpace.exp (Complex.ofReal (-β) • H_1)).trace.re
  set Z_2 := (NormedSpace.exp (Complex.ofReal (-β) • H_2)).trace.re
  set Z_12 := physicalTFDNormSq (physicalThermalAmplitude H β t)
  have hH0 : H_0.IsHermitian := coupledFreeHam_isHermitian H_1 hH1 H_2 hH2
  have hH : H.IsHermitian := hH0.add hV
  have hZ0_eq : (NormedSpace.exp (Complex.ofReal (-β) • H_0)).trace.re = Z_1 * Z_2 :=
    gibbs_trace_coupledFreeHam H_1 hH1 H_2 hH2 β
  have hZ12_eq : (NormedSpace.exp (Complex.ofReal (-β) • H)).trace.re = Z_12 := by
    have h := congrArg Complex.re (physical_thermal_amplitude_gibbs H hH β t)
    simpa [Z_12] using h.symm
  have hZ0_pos : 0 < Z_1 * Z_2 := mul_pos (gibbs_trace_re_pos H_1 hH1 β) (gibbs_trace_re_pos H_2 hH2 β)
  have hZ12_pos : 0 < Z_12 := by rw [← hZ12_eq]; exact gibbs_trace_re_pos H hH β
  set M_Z : ℝ := max (Real.sqrt Z_12) (Real.sqrt (Z_1 * Z_2))
  have hMZ_nn : 0 ≤ M_Z := le_trans (Real.sqrt_nonneg _) (le_max_left _ _)
  -- General prefix induction: for all k, all u ∈ [0, 1], and all prefixes W with W.elapsed + u = 1:
  have hgen : ∀ (k : ℕ) (u : ℝ) (W : ThermalWordPrefix H_0 β t),
      0 ≤ u → W.elapsed + u = 1 →
      hsNorm (W.eval * dysonRemAt H_0 V_12 z k u) ≤
        W.normProd * M_Z * ((w * ‖z‖ * u) ^ (k + 1) / ((k + 1).factorial : ℝ)) := by
    intro k
    induction k with
    | zero =>
      intro u W hu hsum
      dsimp only [dysonRemAt]
      rw [Matrix.mul_smul, hsNorm_smul, norm_neg]
      have hcont_int : Continuous (fun s : ℝ =>
          NormedSpace.exp (((-((u - s : ℝ) : ℂ)) * z) • H_0) * V_12 *
            NormedSpace.exp (((-(s : ℂ)) * z) • H)) := by
        have hE0u : Continuous (fun s : ℝ => NormedSpace.exp (((-((u - s : ℝ) : ℂ)) * z) • H_0)) :=
          NormedSpace.exp_continuous.comp
            (((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).neg.mul
              continuous_const).smul continuous_const)
        have hEs : Continuous (fun s : ℝ => NormedSpace.exp (((-(s : ℂ)) * z) • H)) :=
          NormedSpace.exp_continuous.comp
            ((Complex.continuous_ofReal.neg.mul continuous_const).smul continuous_const)
        exact (hE0u.mul continuous_const).mul hEs
      rw [← intervalIntegral_mul_left_const W.eval _ 0 u (hcont_int.intervalIntegrable 0 u)]
      have hle_int := hsNorm_intervalIntegral_le
        (fun s => W.eval * (NormedSpace.exp (((-((u - s : ℝ) : ℂ)) * z) • H_0) * V_12 *
          NormedSpace.exp (((-(s : ℂ)) * z) • H))) 0 u hu
        ((continuous_const.mul hcont_int).continuousOn)
      have hpt : ∀ s ∈ Set.Icc (0 : ℝ) u,
          hsNorm (W.eval * (NormedSpace.exp (((-((u - s : ℝ) : ℂ)) * z) • H_0) * V_12 *
            NormedSpace.exp (((-(s : ℂ)) * z) • H))) ≤ W.normProd * w * M_Z := by
        intro s hs
        have hus : 0 ≤ u - s := by linarith [hs.2]
        let W' := W.snoc (u - s) hus V_12
        have heval : W.eval * (NormedSpace.exp (((-((u - s : ℝ) : ℂ)) * z) • H_0) * V_12 *
            NormedSpace.exp (((-(s : ℂ)) * z) • H)) =
            W'.eval * NormedSpace.exp (((-(s : ℂ)) * z) • H) := by
          dsimp only [W', z]
          rw [W.eval_snoc (u - s) hus V_12]
          simp only [Matrix.mul_assoc]
        rw [heval]
        have hsum' : W'.elapsed + s = 1 := by rw [W.elapsed_snoc]; linarith
        have hb := W'.hsNorm_mul_exp_le hH0 H hH s hs.1 hsum'
        rw [W.normProd_snoc, hZ0_eq, hZ12_eq] at hb
        have hMZ_bound : (Z_1 * Z_2) ^ (W'.elapsed / 2) * Z_12 ^ (s / 2) ≤ M_Z := by
          have h1 : (Z_1 * Z_2) ^ (W'.elapsed / 2) = (Real.sqrt (Z_1 * Z_2)) ^ W'.elapsed := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hZ0_pos.le]; congr 1; ring
          have h2 : Z_12 ^ (s / 2) = (Real.sqrt Z_12) ^ s := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hZ12_pos.le]; congr 1; ring
          rw [h1, h2]
          have hWel : 0 ≤ W'.elapsed := Finset.sum_nonneg fun j _ => W'.hτ j
          have hle1 : (Real.sqrt (Z_1 * Z_2)) ^ W'.elapsed ≤ M_Z ^ W'.elapsed :=
            Real.rpow_le_rpow (Real.sqrt_nonneg _) (le_max_right _ _) hWel
          have hle2 : (Real.sqrt Z_12) ^ s ≤ M_Z ^ s :=
            Real.rpow_le_rpow (Real.sqrt_nonneg _) (le_max_left _ _) hs.1
          have hMZ_pos : 0 < M_Z := lt_of_lt_of_le (Real.sqrt_pos.mpr hZ12_pos) (le_max_left _ _)
          calc (Real.sqrt (Z_1 * Z_2)) ^ W'.elapsed * (Real.sqrt Z_12) ^ s
              ≤ M_Z ^ W'.elapsed * M_Z ^ s := mul_le_mul hle1 hle2 (Real.rpow_nonneg (Real.sqrt_nonneg _) _)
                (Real.rpow_nonneg hMZ_nn _)
            _ = M_Z ^ (W'.elapsed + s) := (Real.rpow_add hMZ_pos _ _).symm
            _ = M_Z := by rw [hsum', Real.rpow_one]
        have hWnn : 0 ≤ W.normProd := Finset.prod_nonneg fun j _ => norm_nonneg _
        calc hsNorm (W'.eval * NormedSpace.exp (((-(s : ℂ)) * z) • H))
            ≤ W.normProd * ‖V_12‖ * (Z_1 * Z_2) ^ (W'.elapsed / 2) * Z_12 ^ (s / 2) := hb
          _ = W.normProd * ‖V_12‖ * ((Z_1 * Z_2) ^ (W'.elapsed / 2) * Z_12 ^ (s / 2)) := by ring
          _ ≤ W.normProd * w * M_Z :=
              mul_le_mul (mul_le_mul_of_nonneg_left hV_norm hWnn) hMZ_bound
                (mul_nonneg (Real.rpow_nonneg hZ0_pos.le _) (Real.rpow_nonneg hZ12_pos.le _))
                (mul_nonneg hWnn hw)
      have hcont_hs : Continuous (fun s : ℝ => hsNorm (W.eval *
          (NormedSpace.exp (((-((u - s : ℝ) : ℂ)) * z) • H_0) * V_12 *
            NormedSpace.exp (((-(s : ℂ)) * z) • H)))) :=
        ((hsVecCLM _ _).continuous.norm).comp (continuous_const.mul hcont_int)
      have hint_mono := intervalIntegral.integral_mono_on hu
        (hcont_hs.intervalIntegrable (μ := volume) 0 u)
        (intervalIntegrable_const (μ := volume)) hpt
      simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint_mono
      calc ‖z‖ * hsNorm (∫ s in (0 : ℝ)..u, W.eval * (NormedSpace.exp (((-((u - s : ℝ) : ℂ)) * z) • H_0) *
              V_12 * NormedSpace.exp (((-(s : ℂ)) * z) • H)))
          ≤ ‖z‖ * (u * (W.normProd * w * M_Z)) := mul_le_mul_of_nonneg_left (hle_int.trans hint_mono) (norm_nonneg _)
        _ = W.normProd * M_Z * ((w * ‖z‖ * u) ^ 1 / ((1 : ℕ).factorial : ℝ)) := by simp; ring
    | succ k ih =>
      intro u W hu hsum
      dsimp only [dysonRemAt]
      rw [Matrix.mul_smul, hsNorm_smul, norm_neg]
      have hcont_int : Continuous (fun s : ℝ =>
          NormedSpace.exp (((-((u - s : ℝ) : ℂ)) * z) • H_0) * V_12 * dysonRemAt H_0 V_12 z k s) := by
        have hE0u : Continuous (fun s : ℝ => NormedSpace.exp (((-((u - s : ℝ) : ℂ)) * z) • H_0)) :=
          NormedSpace.exp_continuous.comp
            (((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).neg.mul
              continuous_const).smul continuous_const)
        exact (hE0u.mul continuous_const).mul (continuous_dysonRemAt H_0 V_12 z k)
      rw [← intervalIntegral_mul_left_const W.eval _ 0 u (hcont_int.intervalIntegrable 0 u)]
      have hle_int := hsNorm_intervalIntegral_le
        (fun s => W.eval * (NormedSpace.exp (((-((u - s : ℝ) : ℂ)) * z) • H_0) * V_12 *
          dysonRemAt H_0 V_12 z k s)) 0 u hu
        ((continuous_const.mul hcont_int).continuousOn)
      have hpt : ∀ s ∈ Set.Icc (0 : ℝ) u,
          hsNorm (W.eval * (NormedSpace.exp (((-((u - s : ℝ) : ℂ)) * z) • H_0) * V_12 *
            dysonRemAt H_0 V_12 z k s)) ≤
          W.normProd * w * M_Z * ((w * ‖z‖ * s) ^ (k + 1) / ((k + 1).factorial : ℝ)) := by
        intro s hs
        have hus : 0 ≤ u - s := by linarith [hs.2]
        let W' := W.snoc (u - s) hus V_12
        have heval : W.eval * (NormedSpace.exp (((-((u - s : ℝ) : ℂ)) * z) • H_0) * V_12 *
            dysonRemAt H_0 V_12 z k s) = W'.eval * dysonRemAt H_0 V_12 z k s := by
          dsimp only [W', z]
          rw [W.eval_snoc (u - s) hus V_12]
          simp only [Matrix.mul_assoc]
        rw [heval]
        have hsum' : W'.elapsed + s = 1 := by rw [W.elapsed_snoc]; linarith
        have hb := ih s W' hs.1 hsum'
        rw [W.normProd_snoc] at hb
        have hWnn : 0 ≤ W.normProd := Finset.prod_nonneg fun j _ => norm_nonneg _
        refine hb.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hV_norm hWnn) hMZ_nn) ?_)
        have := hs.1; positivity
      have hcont_hs : Continuous (fun s : ℝ => hsNorm (W.eval *
          (NormedSpace.exp (((-((u - s : ℝ) : ℂ)) * z) • H_0) * V_12 * dysonRemAt H_0 V_12 z k s))) :=
        ((hsVecCLM _ _).continuous.norm).comp (continuous_const.mul hcont_int)
      have hcont_rhs : Continuous (fun s : ℝ =>
          W.normProd * w * M_Z * ((w * ‖z‖ * s) ^ (k + 1) / ((k + 1).factorial : ℝ))) := by fun_prop
      have hint_mono := intervalIntegral.integral_mono_on hu
        (hcont_hs.intervalIntegrable (μ := volume) 0 u)
        (hcont_rhs.intervalIntegrable (μ := volume) 0 u) hpt
      have hpow_int : (∫ s in (0 : ℝ)..u,
          W.normProd * w * M_Z * ((w * ‖z‖ * s) ^ (k + 1) / ((k + 1).factorial : ℝ))) =
          W.normProd * w * M_Z * ((w * ‖z‖) ^ (k + 1) / ((k + 1).factorial : ℝ)) *
            (u ^ (k + 2) / (k + 2 : ℝ)) := by
        have hrew : (fun s : ℝ =>
            W.normProd * w * M_Z * ((w * ‖z‖ * s) ^ (k + 1) / ((k + 1).factorial : ℝ))) =
          (fun s : ℝ => (W.normProd * w * M_Z * ((w * ‖z‖) ^ (k + 1) / ((k + 1).factorial : ℝ))) *
            s ^ (k + 1)) := by ext s; rw [mul_pow]; ring
        rw [hrew, intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero _),
          sub_zero]
        push_cast; ring
      rw [hpow_int] at hint_mono
      calc ‖z‖ * hsNorm (∫ s in (0 : ℝ)..u, W.eval * (NormedSpace.exp (((-((u - s : ℝ) : ℂ)) * z) • H_0) *
              V_12 * dysonRemAt H_0 V_12 z k s))
          ≤ ‖z‖ * (W.normProd * w * M_Z * ((w * ‖z‖) ^ (k + 1) / ((k + 1).factorial : ℝ)) *
              (u ^ (k + 2) / (k + 2 : ℝ))) :=
            mul_le_mul_of_nonneg_left (hle_int.trans hint_mono) (norm_nonneg _)
        _ = W.normProd * M_Z * ((w * ‖z‖ * u) ^ (k + 2) / ((k + 2).factorial : ℝ)) := by
            have hfac : ((k + 2).factorial : ℝ) = ((k : ℝ) + 2) * ((k + 1).factorial : ℝ) := by
              rw [Nat.factorial_succ, Nat.cast_mul]; push_cast; ring
            rw [hfac]
            simp only [mul_pow, pow_succ]
            have hf1 : ((k + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
            have hf2 : ((k : ℝ) + 2) ≠ 0 := by positivity
            field_simp [hf1, hf2]
  have h1 := hgen K 1 (ThermalWordPrefix.empty H_0 β t) zero_le_one (by simp [ThermalWordPrefix.elapsed, ThermalWordPrefix.empty])
  simpa [ThermalWordPrefix.eval, ThermalWordPrefix.normProd, ThermalWordPrefix.empty, Matrix.one_mul] using h1

set_option maxHeartbeats 400000 in
/-- **Derived Realigned Nuclear Norm Bound for Each Coupled Dyson Term `X_k(z)`**:
when `V_12 = ∑_α P_α ⊗ Q_α` with `∑_α ‖P_α‖ ‖Q_α‖ ≤ w`, EVERY order-`k` coupled Dyson term
satisfies `rectNuclearNorm (physicalVectorizedCut (dysonTermAt H_0 V_12 z k 1)) ≤ √(Z_1 Z_2) * (w * |z|)^k / k!`. -/
theorem coupled_dyson_term_realigned_nuclear_bound
    {A B α : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    [Nonempty A] [Nonempty B] [Fintype α]
    (H_1 : Matrix A A ℂ) (hH1 : H_1.IsHermitian)
    (H_2 : Matrix B B ℂ) (hH2 : H_2.IsHermitian)
    (P : α → Matrix A A ℂ) (Q : α → Matrix B B ℂ)
    (β t w : ℝ) (hw : 0 ≤ w) (hbill : ∑ a : α, ‖P a‖ * ‖Q a‖ ≤ w) (k : ℕ) :
    let H_0 := coupledFreeHam H_1 H_2
    let V_12 := productInteraction P Q
    let z := Complex.ofReal (β / 2) + Complex.I * (t : ℂ)
    let Z_1 := (NormedSpace.exp (Complex.ofReal (-β) • H_1)).trace.re
    let Z_2 := (NormedSpace.exp (Complex.ofReal (-β) • H_2)).trace.re
    rectNuclearNorm (physicalVectorizedCut (dysonTermAt H_0 V_12 z k 1)) ≤
      Real.sqrt (Z_1 * Z_2) * ((w * ‖z‖) ^ k / (k.factorial : ℝ)) := by
  dsimp only
  set H_0 := coupledFreeHam H_1 H_2
  set V_12 := productInteraction P Q
  set z := Complex.ofReal (β / 2) + Complex.I * (t : ℂ)
  set Z_1 := (NormedSpace.exp (Complex.ofReal (-β) • H_1)).trace.re
  set Z_2 := (NormedSpace.exp (Complex.ofReal (-β) • H_2)).trace.re
  have hZ1_pos : 0 < Z_1 := gibbs_trace_re_pos H_1 hH1 β
  have hZ2_pos : 0 < Z_2 := gibbs_trace_re_pos H_2 hH2 β
  -- Continuous ℝ-linear map `physicalVectorizedCut`
  let cutCLM : Matrix (A × B) (A × B) ℂ →L[ℝ] Matrix (A × A) (B × B) ℂ :=
    { toLinearMap :=
        { toFun := physicalVectorizedCut
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      cont := by
        apply continuous_matrix; intro u v
        exact continuous_apply_apply (u.1, v.1) (u.2, v.2) }
  -- General prefix induction on `k` with bank-1 prefix `W1` and bank-2 prefix `W2`!
  have hgen : ∀ (m : ℕ) (u : ℝ) (W1 : ThermalWordPrefix H_1 β t) (W2 : ThermalWordPrefix H_2 β t),
      0 ≤ u → W1.elapsed + u = 1 → W2.elapsed + u = 1 →
      rectNuclearNorm (physicalVectorizedCut
          (Matrix.kroneckerMap (· * ·) W1.eval W2.eval * dysonTermAt H_0 V_12 z m u)) ≤
        W1.normProd * W2.normProd * Real.sqrt (Z_1 * Z_2) * ((w * ‖z‖ * u) ^ m / (m.factorial : ℝ)) := by
    intro m
    induction m with
    | zero =>
      intro u W1 W2 hu hsum1 hsum2
      dsimp only [dysonTermAt]
      rw [exp_coupledFreeHam_eq_kronecker, ← Matrix.mul_kronecker_mul,
        rectNuclearNorm_physicalVectorizedCut_kronecker]
      have h1 := W1.hsNorm_mul_exp_le hH1 H_1 hH1 u hu hsum1
      have h2 := W2.hsNorm_mul_exp_le hH2 H_2 hH2 u hu hsum2
      have hpow1 : Z_1 ^ (W1.elapsed / 2) * Z_1 ^ (u / 2) = Real.sqrt Z_1 := by
        rw [← Real.rpow_add hZ1_pos, show W1.elapsed / 2 + u / 2 = (W1.elapsed + u) / 2 by ring,
          hsum1, Real.sqrt_eq_rpow]
      have hpow2 : Z_2 ^ (W2.elapsed / 2) * Z_2 ^ (u / 2) = Real.sqrt Z_2 := by
        rw [← Real.rpow_add hZ2_pos, show W2.elapsed / 2 + u / 2 = (W2.elapsed + u) / 2 by ring,
          hsum2, Real.sqrt_eq_rpow]
      have h1' : hsNorm (W1.eval * NormedSpace.exp (((-(u : ℂ)) * z) • H_1)) ≤ W1.normProd * Real.sqrt Z_1 := by
        rwa [mul_assoc, hpow1] at h1
      have h2' : hsNorm (W2.eval * NormedSpace.exp (((-(u : ℂ)) * z) • H_2)) ≤ W2.normProd * Real.sqrt Z_2 := by
        rwa [mul_assoc, hpow2] at h2
      have hW1nn : 0 ≤ W1.normProd := Finset.prod_nonneg fun _ _ => norm_nonneg _
      have hW2nn : 0 ≤ W2.normProd := Finset.prod_nonneg fun _ _ => norm_nonneg _
      calc hsNorm (W1.eval * NormedSpace.exp (((-(u : ℂ)) * z) • H_1)) *
            hsNorm (W2.eval * NormedSpace.exp (((-(u : ℂ)) * z) • H_2))
          ≤ (W1.normProd * Real.sqrt Z_1) * (W2.normProd * Real.sqrt Z_2) :=
            mul_le_mul h1' h2' (hsNorm_nonneg _) (mul_nonneg hW1nn (Real.sqrt_nonneg _))
        _ = W1.normProd * W2.normProd * Real.sqrt (Z_1 * Z_2) * ((w * ‖z‖ * u) ^ 0 / ((0 : ℕ).factorial : ℝ)) := by
            rw [Real.sqrt_mul hZ1_pos.le]; simp; ring
    | succ m ih =>
      intro u W1 W2 hu hsum1 hsum2
      dsimp only [dysonTermAt]
      rw [Matrix.mul_smul]
      have hcut_smul : physicalVectorizedCut ((-z) • (Matrix.kroneckerMap (· * ·) W1.eval W2.eval *
          ∫ s in (0 : ℝ)..u, NormedSpace.exp (((-((u - s : ℝ) : ℂ)) * z) • H_0) * V_12 *
            dysonTermAt H_0 V_12 z m s)) =
          (-z) • physicalVectorizedCut (Matrix.kroneckerMap (· * ·) W1.eval W2.eval *
            ∫ s in (0 : ℝ)..u, NormedSpace.exp (((-((u - s : ℝ) : ℂ)) * z) • H_0) * V_12 *
              dysonTermAt H_0 V_12 z m s) := rfl
      rw [hcut_smul, rectNuclearNorm_smul, norm_neg]
      have hcont_int : Continuous (fun s : ℝ =>
          NormedSpace.exp (((-((u - s : ℝ) : ℂ)) * z) • H_0) * V_12 * dysonTermAt H_0 V_12 z m s) := by
        have hE0u : Continuous (fun s : ℝ => NormedSpace.exp (((-((u - s : ℝ) : ℂ)) * z) • H_0)) :=
          NormedSpace.exp_continuous.comp
            (((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).neg.mul
              continuous_const).smul continuous_const)
        exact (hE0u.mul continuous_const).mul (continuous_dysonTermAt H_0 V_12 z m)
      rw [← intervalIntegral_mul_left_const (Matrix.kroneckerMap (· * ·) W1.eval W2.eval) _ 0 u
        (hcont_int.intervalIntegrable 0 u)]
      have hcut_int : physicalVectorizedCut (∫ s in (0 : ℝ)..u,
          Matrix.kroneckerMap (· * ·) W1.eval W2.eval *
            (NormedSpace.exp (((-((u - s : ℝ) : ℂ)) * z) • H_0) * V_12 * dysonTermAt H_0 V_12 z m s)) =
          ∫ s in (0 : ℝ)..u, physicalVectorizedCut (Matrix.kroneckerMap (· * ·) W1.eval W2.eval *
            (NormedSpace.exp (((-((u - s : ℝ) : ℂ)) * z) • H_0) * V_12 * dysonTermAt H_0 V_12 z m s)) :=
        (cutCLM.intervalIntegral_comp_comm ((continuous_const.mul hcont_int).intervalIntegrable 0 u)).symm
      rw [hcut_int]
      have hle_int := rectNuclearNorm_intervalIntegral_le
        (fun s => physicalVectorizedCut (Matrix.kroneckerMap (· * ·) W1.eval W2.eval *
          (NormedSpace.exp (((-((u - s : ℝ) : ℂ)) * z) • H_0) * V_12 * dysonTermAt H_0 V_12 z m s)))
        0 u hu ((cutCLM.continuous.comp (continuous_const.mul hcont_int)).continuousOn)
      have hpt : ∀ s ∈ Set.Icc (0 : ℝ) u,
          rectNuclearNorm (physicalVectorizedCut (Matrix.kroneckerMap (· * ·) W1.eval W2.eval *
            (NormedSpace.exp (((-((u - s : ℝ) : ℂ)) * z) • H_0) * V_12 * dysonTermAt H_0 V_12 z m s))) ≤
          W1.normProd * W2.normProd * w * Real.sqrt (Z_1 * Z_2) * ((w * ‖z‖ * s) ^ m / (m.factorial : ℝ)) := by
        intro s hs
        have hus : 0 ≤ u - s := by linarith [hs.2]
        have hdecomp : Matrix.kroneckerMap (· * ·) W1.eval W2.eval *
            (NormedSpace.exp (((-((u - s : ℝ) : ℂ)) * z) • H_0) * V_12 * dysonTermAt H_0 V_12 z m s) =
            ∑ a : α, Matrix.kroneckerMap (· * ·) ((W1.snoc (u - s) hus (P a)).eval)
              ((W2.snoc (u - s) hus (Q a)).eval) * dysonTermAt H_0 V_12 z m s := by
          rw [exp_coupledFreeHam_eq_kronecker, show V_12 = ∑ a : α, Matrix.kroneckerMap (· * ·) (P a) (Q a) from rfl,
            Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [W1.eval_snoc (u - s) hus (P a), W2.eval_snoc (u - s) hus (Q a)]
          simp only [← Matrix.mul_assoc]
          congr 1
          rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
            Matrix.mul_assoc W1.eval, Matrix.mul_assoc W2.eval]
        have hcut_sum : physicalVectorizedCut (∑ a : α,
            Matrix.kroneckerMap (· * ·) ((W1.snoc (u - s) hus (P a)).eval)
              ((W2.snoc (u - s) hus (Q a)).eval) * dysonTermAt H_0 V_12 z m s) =
            ∑ a : α, physicalVectorizedCut (Matrix.kroneckerMap (· * ·) ((W1.snoc (u - s) hus (P a)).eval)
              ((W2.snoc (u - s) hus (Q a)).eval) * dysonTermAt H_0 V_12 z m s) :=
          map_sum cutCLM _ _
        rw [hdecomp, hcut_sum]
        have hW1nn : 0 ≤ W1.normProd := Finset.prod_nonneg fun _ _ => norm_nonneg _
        have hW2nn : 0 ≤ W2.normProd := Finset.prod_nonneg fun _ _ => norm_nonneg _
        calc rectNuclearNorm (∑ a : α, physicalVectorizedCut (Matrix.kroneckerMap (· * ·)
              ((W1.snoc (u - s) hus (P a)).eval) ((W2.snoc (u - s) hus (Q a)).eval) *
              dysonTermAt H_0 V_12 z m s))
            ≤ ∑ a : α, rectNuclearNorm (physicalVectorizedCut (Matrix.kroneckerMap (· * ·)
                ((W1.snoc (u - s) hus (P a)).eval) ((W2.snoc (u - s) hus (Q a)).eval) *
                dysonTermAt H_0 V_12 z m s)) := rectNuclearNorm_sum_le _ _
          _ ≤ ∑ a : α, (W1.normProd * ‖P a‖) * (W2.normProd * ‖Q a‖) * Real.sqrt (Z_1 * Z_2) *
                ((w * ‖z‖ * s) ^ m / (m.factorial : ℝ)) := by
              refine Finset.sum_le_sum fun a _ => ?_
              have h1 := ih s (W1.snoc (u - s) hus (P a)) (W2.snoc (u - s) hus (Q a)) hs.1
                (by rw [W1.elapsed_snoc]; linarith) (by rw [W2.elapsed_snoc]; linarith)
              rwa [W1.normProd_snoc, W2.normProd_snoc] at h1
          _ = (∑ a : α, ‖P a‖ * ‖Q a‖) *
                (W1.normProd * W2.normProd * Real.sqrt (Z_1 * Z_2) * ((w * ‖z‖ * s) ^ m / (m.factorial : ℝ))) := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun a _ => by ring
          _ ≤ w * (W1.normProd * W2.normProd * Real.sqrt (Z_1 * Z_2) * ((w * ‖z‖ * s) ^ m / (m.factorial : ℝ))) := by
              refine mul_le_mul_of_nonneg_right hbill ?_
              have := hs.1; positivity
          _ = W1.normProd * W2.normProd * w * Real.sqrt (Z_1 * Z_2) * ((w * ‖z‖ * s) ^ m / (m.factorial : ℝ)) := by
              ring
      have hcont_lhs : Continuous (fun s : ℝ => rectNuclearNorm (physicalVectorizedCut
          (Matrix.kroneckerMap (· * ·) W1.eval W2.eval *
            (NormedSpace.exp (((-((u - s : ℝ) : ℂ)) * z) • H_0) * V_12 * dysonTermAt H_0 V_12 z m s)))) :=
        continuous_rectNuclearNorm.comp (cutCLM.continuous.comp (continuous_const.mul hcont_int))
      have hcont_rhs : Continuous (fun s : ℝ =>
          W1.normProd * W2.normProd * w * Real.sqrt (Z_1 * Z_2) * ((w * ‖z‖ * s) ^ m / (m.factorial : ℝ))) := by
        fun_prop
      have hint_mono := intervalIntegral.integral_mono_on hu
        (hcont_lhs.intervalIntegrable (μ := volume) 0 u)
        (hcont_rhs.intervalIntegrable (μ := volume) 0 u) hpt
      have hpow_int : (∫ s in (0 : ℝ)..u,
          W1.normProd * W2.normProd * w * Real.sqrt (Z_1 * Z_2) * ((w * ‖z‖ * s) ^ m / (m.factorial : ℝ))) =
          W1.normProd * W2.normProd * w * Real.sqrt (Z_1 * Z_2) * ((w * ‖z‖) ^ m / (m.factorial : ℝ)) *
            (u ^ (m + 1) / (m + 1 : ℝ)) := by
        have hrew : (fun s : ℝ =>
            W1.normProd * W2.normProd * w * Real.sqrt (Z_1 * Z_2) * ((w * ‖z‖ * s) ^ m / (m.factorial : ℝ))) =
          (fun s : ℝ => (W1.normProd * W2.normProd * w * Real.sqrt (Z_1 * Z_2) * ((w * ‖z‖) ^ m / (m.factorial : ℝ))) *
            s ^ m) := by ext s; rw [mul_pow]; ring
        rw [hrew, intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero _), sub_zero]
      rw [hpow_int] at hint_mono
      calc ‖z‖ * rectNuclearNorm (∫ s in (0 : ℝ)..u, physicalVectorizedCut (Matrix.kroneckerMap (· * ·) W1.eval W2.eval *
              (NormedSpace.exp (((-((u - s : ℝ) : ℂ)) * z) • H_0) * V_12 * dysonTermAt H_0 V_12 z m s)))
          ≤ ‖z‖ * (W1.normProd * W2.normProd * w * Real.sqrt (Z_1 * Z_2) * ((w * ‖z‖) ^ m / (m.factorial : ℝ)) *
              (u ^ (m + 1) / (m + 1 : ℝ))) :=
            mul_le_mul_of_nonneg_left (hle_int.trans hint_mono) (norm_nonneg _)
        _ = W1.normProd * W2.normProd * Real.sqrt (Z_1 * Z_2) * ((w * ‖z‖ * u) ^ (m + 1) / ((m + 1).factorial : ℝ)) := by
            have hfac : ((m + 1).factorial : ℝ) = ((m : ℝ) + 1) * (m.factorial : ℝ) := by
              rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
            rw [hfac]
            simp only [mul_pow, pow_succ]
            have hf1 : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
            have hf2 : ((m : ℝ) + 1) ≠ 0 := by positivity
            field_simp [hf1, hf2]
  have h1 := hgen k 1 (ThermalWordPrefix.empty H_1 β t) (ThermalWordPrefix.empty H_2 β t) zero_le_one
    (by simp [ThermalWordPrefix.elapsed, ThermalWordPrefix.empty])
    (by simp [ThermalWordPrefix.elapsed, ThermalWordPrefix.empty])
  have hkron1 : Matrix.kroneckerMap (· * ·) (1 : Matrix A A ℂ) (1 : Matrix B B ℂ) = 1 := by
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    by_cases ha : a1 = a2 <;> by_cases hb : b1 = b2 <;>
      simp [Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.ext_iff, ha, hb]
  simpa [ThermalWordPrefix.eval, ThermalWordPrefix.normProd, ThermalWordPrefix.empty,
    hkron1, Matrix.one_mul] using h1

/-- **Derived Realigned Nuclear Norm Bound `‖R_X‖_1 ≤ √(Z_1 Z_2) e^{w |z|}`** (ZERO external `hnuc`!):
for ANY finite-dimensional coupled Hermitian Hamiltonian `H = H_1 ⊗ 1 + 1 ⊗ H_2 + ∑_α P_α ⊗ Q_α`
with `∑_α ‖P_α‖ ‖Q_α‖ ≤ w` (`0 ≤ w`), the realigned thermal amplitude
`R_X = physicalVectorizedCut (physicalThermalAmplitude H β t)` satisfies
`rectNuclearNorm R_X ≤ √(Z_1 Z_2) * exp (w * |β/2 + i t|)`. -/
theorem coupled_tfd_derived_realigned_nuclear_bound
    {A B α : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    [Nonempty A] [Nonempty B] [Fintype α]
    (H_1 : Matrix A A ℂ) (hH1 : H_1.IsHermitian)
    (H_2 : Matrix B B ℂ) (hH2 : H_2.IsHermitian)
    (P : α → Matrix A A ℂ) (Q : α → Matrix B B ℂ)
    (hV_herm : (productInteraction P Q).IsHermitian)
    (β t w : ℝ) (hw : 0 ≤ w) (hbill : ∑ a : α, ‖P a‖ * ‖Q a‖ ≤ w) :
    let H := coupledFreeHam H_1 H_2 + productInteraction P Q
    let K := physicalThermalAmplitude H β t
    let Z_1 := (NormedSpace.exp (Complex.ofReal (-β) • H_1)).trace.re
    let Z_2 := (NormedSpace.exp (Complex.ofReal (-β) • H_2)).trace.re
    rectNuclearNorm (physicalVectorizedCut K) ≤
      Real.sqrt (Z_1 * Z_2) * Real.exp (w * ‖(Complex.ofReal (β / 2) + Complex.I * (t : ℂ))‖) := by
  dsimp only
  set H_0 := coupledFreeHam H_1 H_2
  set V_12 := productInteraction P Q
  set H := H_0 + V_12
  set z := Complex.ofReal (β / 2) + Complex.I * (t : ℂ)
  set K := physicalThermalAmplitude H β t
  set Z_1 := (NormedSpace.exp (Complex.ofReal (-β) • H_1)).trace.re
  set Z_2 := (NormedSpace.exp (Complex.ofReal (-β) • H_2)).trace.re
  set Z_12 := physicalTFDNormSq K
  have hV_op : ‖V_12‖ ≤ w := (productInteraction_opNorm_and_sandwich P Q w hV_herm hbill).1
  have hK_eq : K = NormedSpace.exp (((-((1 : ℝ) : ℂ)) * z) • (H_0 + V_12)) := by
    unfold K physicalThermalAmplitude
    congr 2; dsimp [z]; push_cast; ring
  have hbound_N : ∀ N : ℕ,
      rectNuclearNorm (physicalVectorizedCut K) ≤
        Real.sqrt (Z_1 * Z_2) * Real.exp (w * ‖z‖) +
        Real.sqrt (Fintype.card (A × A) : ℝ) *
          (max (Real.sqrt Z_12) (Real.sqrt (Z_1 * Z_2)) * ((w * ‖z‖) ^ (N + 1) / ((N + 1).factorial : ℝ))) := by
    intro N
    have hexp := dyson_expansion_identity H_0 V_12 z N 1
    rw [← hK_eq] at hexp
    have hcut_add : physicalVectorizedCut K =
        (∑ k ∈ Finset.range (N + 1), physicalVectorizedCut (dysonTermAt H_0 V_12 z k 1)) +
        physicalVectorizedCut (dysonRemAt H_0 V_12 z N 1) := by
      rw [hexp]
      ext u v
      simp [physicalVectorizedCut, Matrix.add_apply, Matrix.sum_apply]
    rw [hcut_add]
    have hpart_sum : rectNuclearNorm (∑ k ∈ Finset.range (N + 1),
          physicalVectorizedCut (dysonTermAt H_0 V_12 z k 1)) ≤
        Real.sqrt (Z_1 * Z_2) * Real.exp (w * ‖z‖) := by
      calc rectNuclearNorm (∑ k ∈ Finset.range (N + 1),
              physicalVectorizedCut (dysonTermAt H_0 V_12 z k 1))
          ≤ ∑ k ∈ Finset.range (N + 1),
              rectNuclearNorm (physicalVectorizedCut (dysonTermAt H_0 V_12 z k 1)) :=
            rectNuclearNorm_sum_le _ _
        _ ≤ ∑ k ∈ Finset.range (N + 1),
              Real.sqrt (Z_1 * Z_2) * ((w * ‖z‖) ^ k / (k.factorial : ℝ)) :=
            Finset.sum_le_sum fun k _ => coupled_dyson_term_realigned_nuclear_bound H_1 hH1 H_2 hH2 P Q β t w hw hbill k
        _ = Real.sqrt (Z_1 * Z_2) * ∑ k ∈ Finset.range (N + 1), (w * ‖z‖) ^ k / (k.factorial : ℝ) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ Real.sqrt (Z_1 * Z_2) * Real.exp (w * ‖z‖) := by
            refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
            rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
            exact (Real.summable_pow_div_factorial (w * ‖z‖)).sum_le_tsum (Finset.range (N + 1))
              (fun k _ => by positivity)
    have hrem_cut_hs : hsNorm (physicalVectorizedCut (dysonRemAt H_0 V_12 z N 1)) =
        hsNorm (dysonRemAt H_0 V_12 z N 1) := by
      apply (sq_eq_sq₀ (hsNorm_nonneg _) (hsNorm_nonneg _)).mp
      rw [hsNorm_sq, hsNorm_sq, ← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
      let e : ((A × A) × (B × B)) ≃ ((A × B) × (A × B)) :=
        ⟨fun p => ((p.1.1, p.2.1), (p.1.2, p.2.2)), fun p => ((p.1.1, p.2.1), (p.1.2, p.2.2)),
          fun _ => rfl, fun _ => rfl⟩
      rw [← e.sum_comp]; rfl
    have hrem_nuc : rectNuclearNorm (physicalVectorizedCut (dysonRemAt H_0 V_12 z N 1)) ≤
        Real.sqrt (Fintype.card (A × A) : ℝ) *
          (max (Real.sqrt Z_12) (Real.sqrt (Z_1 * Z_2)) * ((w * ‖z‖) ^ (N + 1) / ((N + 1).factorial : ℝ))) := by
      calc rectNuclearNorm (physicalVectorizedCut (dysonRemAt H_0 V_12 z N 1))
          ≤ Real.sqrt (Fintype.card (A × A) : ℝ) * hsNorm (physicalVectorizedCut (dysonRemAt H_0 V_12 z N 1)) :=
            rectNuclearNorm_le_sqrt_card_mul_hsNorm _
        _ = Real.sqrt (Fintype.card (A × A) : ℝ) * hsNorm (dysonRemAt H_0 V_12 z N 1) := by rw [hrem_cut_hs]
        _ ≤ Real.sqrt (Fintype.card (A × A) : ℝ) *
              (max (Real.sqrt Z_12) (Real.sqrt (Z_1 * Z_2)) * ((w * ‖z‖) ^ (N + 1) / ((N + 1).factorial : ℝ))) :=
            mul_le_mul_of_nonneg_left
              (coupled_dyson_rem_hsNorm_bound H_1 hH1 H_2 hH2 V_12 hV_herm β t w hw hV_op N)
              (Real.sqrt_nonneg _)
    exact (rectNuclearNorm_add_le _ _).trans (add_le_add hpart_sum hrem_nuc)
  -- Take `N → ∞`: `(w * ‖z‖)^{N+1} / (N+1)! → 0`
  have htend : Filter.Tendsto (fun N : ℕ =>
      Real.sqrt (Z_1 * Z_2) * Real.exp (w * ‖z‖) +
      Real.sqrt (Fintype.card (A × A) : ℝ) *
        (max (Real.sqrt Z_12) (Real.sqrt (Z_1 * Z_2)) * ((w * ‖z‖) ^ (N + 1) / ((N + 1).factorial : ℝ))))
      Filter.atTop (𝓝 (Real.sqrt (Z_1 * Z_2) * Real.exp (w * ‖z‖))) := by
    have h0 : Filter.Tendsto (fun N : ℕ => (w * ‖z‖) ^ (N + 1) / ((N + 1).factorial : ℝ))
        Filter.atTop (𝓝 0) :=
      ((Real.summable_pow_div_factorial (w * ‖z‖)).tendsto_atTop_zero).comp (Filter.tendsto_add_atTop_nat 1)
    simpa using (tendsto_const_nhds.add ((tendsto_const_nhds.mul (tendsto_const_nhds.mul h0))))
  exact ge_of_tendsto htend (Filter.Eventually.of_forall hbound_N)

/-- **Unconditional Finite-Matrix Physical TFD Disk-Cycle & Entropy Return (`prop:replica` (vi))**:
discharges BOTH `hV_ub`/`hV_lb` AND `hnuc` of
`JtCoupledTfdReplica.jt_tfd_physical_disk_cycle_entropy_return` directly from any explicit
product-operator decomposition `V_12 = ∑_α P_α ⊗ Q_α` (`∑_α ‖P_α‖ ‖Q_α‖ ≤ w`), with ZERO external
`hnuc` or operator-sandwich premise! -/
theorem jt_tfd_product_coupled_disk_cycle_entropy_return
    {A B α : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    [Nonempty A] [Nonempty B] [Fintype α]
    (H_1 : Matrix A A ℂ) (hH1 : H_1.IsHermitian)
    (H_2 : Matrix B B ℂ) (hH2 : H_2.IsHermitian)
    (P : α → Matrix A A ℂ) (Q : α → Matrix B B ℂ)
    (hV : (productInteraction P Q).IsHermitian)
    (β t w : ℝ) (hβ : 0 ≤ β) (hw : 0 ≤ w)
    (hbill : ∑ a : α, ‖P a‖ * ‖Q a‖ ≤ w) :
    let V_12 := productInteraction P Q
    let H := coupledFreeHam H_1 H_2 + V_12
    let K := physicalThermalAmplitude H β t
    let hsand := productInteraction_opNorm_and_sandwich P Q w hV hbill
    let hK := (jt_tfd_coupled_own_partition_sandwich H_1 hH1 H_2 hH2 V_12 hV β t w hβ hw hsand.2.1 hsand.2.2).2.2.2.1
    let Z_1 := (NormedSpace.exp (Complex.ofReal (-β) • H_1)).trace.re
    let Z_2 := (NormedSpace.exp (Complex.ofReal (-β) • H_2)).trace.re
    let Z_12 := physicalTFDNormSq K
    let ρ_A := physicalTFDReducedDensity K hK
    let p := spectralDensityEigenvalues ρ_A
    let L := Real.exp ((‖(Complex.ofReal (β / 2) + Complex.I * (t : ℂ))‖ + β / 2) * w)
    (Z_12 : ℂ) = (NormedSpace.exp ((Complex.ofReal (-β)) • H)).trace ∧
    Real.exp (-β * w) * (Z_1 * Z_2) ≤ Z_12 ∧
    Z_12 ≤ Real.exp (β * w) * (Z_1 * Z_2) ∧
    Z_12 • ρ_A.matrix = physicalVectorizedCut K * (physicalVectorizedCut K)ᴴ ∧
    (∀ n : ℕ, (spectralPowerSum p (n + 1) : ℂ) =
      (((Z_12 : ℂ)⁻¹) ^ (n + 1)) *
        (physicalReplicaTensor (n + 1) K *
          (physicalReplicaTensor (n + 1) K)ᴴ.submatrix
            (physicalPartialCycle A B (n + 1)) (physicalPartialCycle A B (n + 1))).trace) ∧
    (∑ i : A × A, Real.sqrt (p i)) ≤ L ∧
    (∀ s₀ : ℂ, (1 / 2 : ℝ) < s₀.re →
      HasDerivAt (fun s => ∑ i : A × A, replicaTerm (p i) s)
        (∑ i : A × A, replicaDerivTerm (p i) s₀) s₀) ∧
    HasDerivAt (fun s => ∑ i : A × A, replicaTerm (p i) s) (-(vonNeumannEntropy ρ_A.matrix : ℂ)) 1 ∧
    0 ≤ vonNeumannEntropy ρ_A.matrix ∧
    vonNeumannEntropy ρ_A.matrix ≤ 2 * Real.log L ∧
    (∀ K_deg : ℕ, 1 ≤ K_deg →
      0 ≤ vonNeumannEntropy ρ_A.matrix - integerEntropyPoly K_deg (spectralPowerSum p) ∧
      vonNeumannEntropy ρ_A.matrix - integerEntropyPoly K_deg (spectralPowerSum p) ≤
        L * Real.sqrt (Real.pi / (K_deg : ℝ))) := by
  dsimp only
  set V_12 := productInteraction P Q
  have hsand := productInteraction_opNorm_and_sandwich P Q w hV hbill
  have hnuc_derived :
      let H := Matrix.kroneckerMap (· * ·) H_1 (1 : Matrix B B ℂ) +
        Matrix.kroneckerMap (· * ·) (1 : Matrix A A ℂ) H_2 + V_12
      let K := physicalThermalAmplitude H β t
      let hK := (jt_tfd_coupled_own_partition_sandwich H_1 hH1 H_2 hH2 V_12 hV β t w hβ hw hsand.2.1 hsand.2.2).2.2.2.1
      let Z_1 := (NormedSpace.exp (Complex.ofReal (-β) • H_1)).trace.re
      let Z_2 := (NormedSpace.exp (Complex.ofReal (-β) • H_2)).trace.re
      (∑ i : A × A, Real.sqrt (physicalTFDNormSq K *
        spectralDensityEigenvalues (physicalTFDReducedDensity K hK) i)) ≤
        Real.sqrt (Z_1 * Z_2) * Real.exp (w * ‖(Complex.ofReal (β / 2) + Complex.I * (t : ℂ))‖) := by
    dsimp only
    rw [← rectNuclearNorm_physicalVectorizedCut_eq]
    exact coupled_tfd_derived_realigned_nuclear_bound H_1 hH1 H_2 hH2 P Q hV β t w hw hbill
  exact jt_tfd_physical_disk_cycle_entropy_return H_1 hH1 H_2 hH2 V_12 hV β t w hβ hw
    hsand.2.1 hsand.2.2 hnuc_derived

/-! ### Direct 8-Overlap `F_22` Cycle Contraction Wiring via `jt_tfd_dyson_cap_and_f22_error` -/

/-- Entrywise matrix complex conjugation (so `R_{M*} = (R_M)*`, preserving `hsNorm`). -/
def matrixEntryConj {P Q : Type*} (M : Matrix P Q ℂ) : Matrix P Q ℂ :=
  fun i j => star (M i j)

/-- Unvectorization from `EuclideanSpace ℂ ((A × B) × (A × B))` back to `Matrix (A × B) (A × B) ℂ`. -/
def ofHsVec {P Q : Type*} [Fintype P] [Fintype Q] (v : EuclideanSpace ℂ (P × Q)) : Matrix P Q ℂ :=
  fun i j => v (i, j)

/-- Exact 4-overlap purity cycle contraction `Tr(R_{M0} R_{M1}ᵀ R_{M2} R_{M3}ᵀ)` on HS vectors. -/
def cycle2Contraction {A B : Type*} [Fintype A] [Fintype B]
    (M0 M1 M2 M3 : Matrix (A × B) (A × B) ℂ) : ℂ :=
  (physicalVectorizedCut M0 * (physicalVectorizedCut M1)ᵀ *
    physicalVectorizedCut M2 * (physicalVectorizedCut M3)ᵀ).trace

/-- Exact 8-overlap `F_22` cycle contraction as an explicit `ContinuousMultilinearMap ℂ`
on `Fin 8 → EuclideanSpace ℂ ((A × B) × (A × B))`, with operator norm `≤ 1`! -/
def f22CycleMultilinear {A B : Type*} [Fintype A] [Fintype B] :
    ContinuousMultilinearMap ℂ (fun _ : Fin 8 => EuclideanSpace ℂ ((A × B) × (A × B))) ℂ :=
  let hadd0 : ∀ M0 M0' M1 M2 M3 : Matrix (A × B) (A × B) ℂ,
      cycle2Contraction (M0 + M0') M1 M2 M3 = cycle2Contraction M0 M1 M2 M3 + cycle2Contraction M0' M1 M2 M3 := by
    intro M0 M0' M1 M2 M3
    unfold cycle2Contraction
    have h : physicalVectorizedCut (M0 + M0') = physicalVectorizedCut M0 + physicalVectorizedCut M0' := rfl
    rw [h, Matrix.add_mul, Matrix.add_mul, Matrix.add_mul, Matrix.trace_add]
  let hadd1 : ∀ M0 M1 M1' M2 M3 : Matrix (A × B) (A × B) ℂ,
      cycle2Contraction M0 (M1 + M1') M2 M3 = cycle2Contraction M0 M1 M2 M3 + cycle2Contraction M0 M1' M2 M3 := by
    intro M0 M1 M1' M2 M3
    unfold cycle2Contraction
    have h : (physicalVectorizedCut (M1 + M1'))ᵀ = (physicalVectorizedCut M1)ᵀ + (physicalVectorizedCut M1')ᵀ := rfl
    rw [h, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, Matrix.trace_add]
  let hadd2 : ∀ M0 M1 M2 M2' M3 : Matrix (A × B) (A × B) ℂ,
      cycle2Contraction M0 M1 (M2 + M2') M3 = cycle2Contraction M0 M1 M2 M3 + cycle2Contraction M0 M1 M2' M3 := by
    intro M0 M1 M2 M2' M3
    unfold cycle2Contraction
    have h : physicalVectorizedCut (M2 + M2') = physicalVectorizedCut M2 + physicalVectorizedCut M2' := rfl
    rw [h, Matrix.mul_add, Matrix.add_mul, Matrix.trace_add]
  let hadd3 : ∀ M0 M1 M2 M3 M3' : Matrix (A × B) (A × B) ℂ,
      cycle2Contraction M0 M1 M2 (M3 + M3') = cycle2Contraction M0 M1 M2 M3 + cycle2Contraction M0 M1 M2 M3' := by
    intro M0 M1 M2 M3 M3'
    unfold cycle2Contraction
    have h : (physicalVectorizedCut (M3 + M3'))ᵀ = (physicalVectorizedCut M3)ᵀ + (physicalVectorizedCut M3')ᵀ := rfl
    rw [h, Matrix.mul_add, Matrix.trace_add]
  let hsmul0 : ∀ (c : ℂ) (M0 M1 M2 M3 : Matrix (A × B) (A × B) ℂ),
      cycle2Contraction (c • M0) M1 M2 M3 = c * cycle2Contraction M0 M1 M2 M3 := by
    intro c M0 M1 M2 M3; unfold cycle2Contraction
    have h : physicalVectorizedCut (c • M0) = c • physicalVectorizedCut M0 := rfl
    rw [h, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  let hsmul1 : ∀ (c : ℂ) (M0 M1 M2 M3 : Matrix (A × B) (A × B) ℂ),
      cycle2Contraction M0 (c • M1) M2 M3 = c * cycle2Contraction M0 M1 M2 M3 := by
    intro c M0 M1 M2 M3; unfold cycle2Contraction
    have h : (physicalVectorizedCut (c • M1))ᵀ = c • (physicalVectorizedCut M1)ᵀ := rfl
    rw [h, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  let hsmul2 : ∀ (c : ℂ) (M0 M1 M2 M3 : Matrix (A × B) (A × B) ℂ),
      cycle2Contraction M0 M1 (c • M2) M3 = c * cycle2Contraction M0 M1 M2 M3 := by
    intro c M0 M1 M2 M3; unfold cycle2Contraction
    have h : physicalVectorizedCut (c • M2) = c • physicalVectorizedCut M2 := rfl
    rw [h, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  let hsmul3 : ∀ (c : ℂ) (M0 M1 M2 M3 : Matrix (A × B) (A × B) ℂ),
      cycle2Contraction M0 M1 M2 (c • M3) = c * cycle2Contraction M0 M1 M2 M3 := by
    intro c M0 M1 M2 M3; unfold cycle2Contraction
    have h : (physicalVectorizedCut (c • M3))ᵀ = c • (physicalVectorizedCut M3)ᵀ := rfl
    rw [h, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  MultilinearMap.mkContinuous
    { toFun := fun v =>
        cycle2Contraction (ofHsVec (v 0)) (ofHsVec (v 1)) (ofHsVec (v 2)) (ofHsVec (v 3)) *
        cycle2Contraction (ofHsVec (v 4)) (ofHsVec (v 5)) (ofHsVec (v 6)) (ofHsVec (v 7))
      map_update_add' := fun v i x y => by
        have hofAdd : ofHsVec (x + y) = ofHsVec x + ofHsVec y := rfl
        have hne : ∀ a b : Fin 8, a.val ≠ b.val → a ≠ b := fun _ _ h hab => h (congrArg Fin.val hab)
        have hupd : ∀ (j : Fin 8) (z : EuclideanSpace ℂ ((A × B) × (A × B))),
            j ≠ i → Function.update v i z j = v j := fun j z hj => Function.update_of_ne hj z v
        have hself : ∀ (j : Fin 8) (z : EuclideanSpace ℂ ((A × B) × (A × B))),
            j.val = i.val → Function.update v i z j = z := fun j z hj => by
          rw [Fin.ext hj, Function.update_self]
        fin_cases i
        · simp only [hself 0 _ rfl, hupd 1 _ (hne 1 0 (by decide)),
            hupd 2 _ (hne 2 0 (by decide)), hupd 3 _ (hne 3 0 (by decide)),
            hupd 4 _ (hne 4 0 (by decide)), hupd 5 _ (hne 5 0 (by decide)),
            hupd 6 _ (hne 6 0 (by decide)), hupd 7 _ (hne 7 0 (by decide)),
            hofAdd, hadd0, add_mul]
        · simp only [hself 1 _ rfl, hupd 0 _ (hne 0 1 (by decide)),
            hupd 2 _ (hne 2 1 (by decide)), hupd 3 _ (hne 3 1 (by decide)),
            hupd 4 _ (hne 4 1 (by decide)), hupd 5 _ (hne 5 1 (by decide)),
            hupd 6 _ (hne 6 1 (by decide)), hupd 7 _ (hne 7 1 (by decide)),
            hofAdd, hadd1, add_mul]
        · simp only [hself 2 _ rfl, hupd 0 _ (hne 0 2 (by decide)),
            hupd 1 _ (hne 1 2 (by decide)), hupd 3 _ (hne 3 2 (by decide)),
            hupd 4 _ (hne 4 2 (by decide)), hupd 5 _ (hne 5 2 (by decide)),
            hupd 6 _ (hne 6 2 (by decide)), hupd 7 _ (hne 7 2 (by decide)),
            hofAdd, hadd2, add_mul]
        · simp only [hself 3 _ rfl, hupd 0 _ (hne 0 3 (by decide)),
            hupd 1 _ (hne 1 3 (by decide)), hupd 2 _ (hne 2 3 (by decide)),
            hupd 4 _ (hne 4 3 (by decide)), hupd 5 _ (hne 5 3 (by decide)),
            hupd 6 _ (hne 6 3 (by decide)), hupd 7 _ (hne 7 3 (by decide)),
            hofAdd, hadd3, add_mul]
        · simp only [hself 4 _ rfl, hupd 0 _ (hne 0 4 (by decide)),
            hupd 1 _ (hne 1 4 (by decide)), hupd 2 _ (hne 2 4 (by decide)),
            hupd 3 _ (hne 3 4 (by decide)), hupd 5 _ (hne 5 4 (by decide)),
            hupd 6 _ (hne 6 4 (by decide)), hupd 7 _ (hne 7 4 (by decide)),
            hofAdd, hadd0, mul_add]
        · simp only [hself 5 _ rfl, hupd 0 _ (hne 0 5 (by decide)),
            hupd 1 _ (hne 1 5 (by decide)), hupd 2 _ (hne 2 5 (by decide)),
            hupd 3 _ (hne 3 5 (by decide)), hupd 4 _ (hne 4 5 (by decide)),
            hupd 6 _ (hne 6 5 (by decide)), hupd 7 _ (hne 7 5 (by decide)),
            hofAdd, hadd1, mul_add]
        · simp only [hself 6 _ rfl, hupd 0 _ (hne 0 6 (by decide)),
            hupd 1 _ (hne 1 6 (by decide)), hupd 2 _ (hne 2 6 (by decide)),
            hupd 3 _ (hne 3 6 (by decide)), hupd 4 _ (hne 4 6 (by decide)),
            hupd 5 _ (hne 5 6 (by decide)), hupd 7 _ (hne 7 6 (by decide)),
            hofAdd, hadd2, mul_add]
        · simp only [hself 7 _ rfl, hupd 0 _ (hne 0 7 (by decide)),
            hupd 1 _ (hne 1 7 (by decide)), hupd 2 _ (hne 2 7 (by decide)),
            hupd 3 _ (hne 3 7 (by decide)), hupd 4 _ (hne 4 7 (by decide)),
            hupd 5 _ (hne 5 7 (by decide)), hupd 6 _ (hne 6 7 (by decide)),
            hofAdd, hadd3, mul_add]
      map_update_smul' := fun v i c x => by
        have hofSmul : ofHsVec (c • x) = c • ofHsVec x := rfl
        have hne : ∀ a b : Fin 8, a.val ≠ b.val → a ≠ b := fun _ _ h hab => h (congrArg Fin.val hab)
        have hupd : ∀ (j : Fin 8) (z : EuclideanSpace ℂ ((A × B) × (A × B))),
            j ≠ i → Function.update v i z j = v j := fun j z hj => Function.update_of_ne hj z v
        have hself : ∀ (j : Fin 8) (z : EuclideanSpace ℂ ((A × B) × (A × B))),
            j.val = i.val → Function.update v i z j = z := fun j z hj => by
          rw [Fin.ext hj, Function.update_self]
        fin_cases i
        · simp only [hself 0 _ rfl, hupd 1 _ (hne 1 0 (by decide)),
            hupd 2 _ (hne 2 0 (by decide)), hupd 3 _ (hne 3 0 (by decide)),
            hupd 4 _ (hne 4 0 (by decide)), hupd 5 _ (hne 5 0 (by decide)),
            hupd 6 _ (hne 6 0 (by decide)), hupd 7 _ (hne 7 0 (by decide)),
            hofSmul, hsmul0, smul_eq_mul]; ring
        · simp only [hself 1 _ rfl, hupd 0 _ (hne 0 1 (by decide)),
            hupd 2 _ (hne 2 1 (by decide)), hupd 3 _ (hne 3 1 (by decide)),
            hupd 4 _ (hne 4 1 (by decide)), hupd 5 _ (hne 5 1 (by decide)),
            hupd 6 _ (hne 6 1 (by decide)), hupd 7 _ (hne 7 1 (by decide)),
            hofSmul, hsmul1, smul_eq_mul]; ring
        · simp only [hself 2 _ rfl, hupd 0 _ (hne 0 2 (by decide)),
            hupd 1 _ (hne 1 2 (by decide)), hupd 3 _ (hne 3 2 (by decide)),
            hupd 4 _ (hne 4 2 (by decide)), hupd 5 _ (hne 5 2 (by decide)),
            hupd 6 _ (hne 6 2 (by decide)), hupd 7 _ (hne 7 2 (by decide)),
            hofSmul, hsmul2, smul_eq_mul]; ring
        · simp only [hself 3 _ rfl, hupd 0 _ (hne 0 3 (by decide)),
            hupd 1 _ (hne 1 3 (by decide)), hupd 2 _ (hne 2 3 (by decide)),
            hupd 4 _ (hne 4 3 (by decide)), hupd 5 _ (hne 5 3 (by decide)),
            hupd 6 _ (hne 6 3 (by decide)), hupd 7 _ (hne 7 3 (by decide)),
            hofSmul, hsmul3, smul_eq_mul]; ring
        · simp only [hself 4 _ rfl, hupd 0 _ (hne 0 4 (by decide)),
            hupd 1 _ (hne 1 4 (by decide)), hupd 2 _ (hne 2 4 (by decide)),
            hupd 3 _ (hne 3 4 (by decide)), hupd 5 _ (hne 5 4 (by decide)),
            hupd 6 _ (hne 6 4 (by decide)), hupd 7 _ (hne 7 4 (by decide)),
            hofSmul, hsmul0, smul_eq_mul]; ring
        · simp only [hself 5 _ rfl, hupd 0 _ (hne 0 5 (by decide)),
            hupd 1 _ (hne 1 5 (by decide)), hupd 2 _ (hne 2 5 (by decide)),
            hupd 3 _ (hne 3 5 (by decide)), hupd 4 _ (hne 4 5 (by decide)),
            hupd 6 _ (hne 6 5 (by decide)), hupd 7 _ (hne 7 5 (by decide)),
            hofSmul, hsmul1, smul_eq_mul]; ring
        · simp only [hself 6 _ rfl, hupd 0 _ (hne 0 6 (by decide)),
            hupd 1 _ (hne 1 6 (by decide)), hupd 2 _ (hne 2 6 (by decide)),
            hupd 3 _ (hne 3 6 (by decide)), hupd 4 _ (hne 4 6 (by decide)),
            hupd 5 _ (hne 5 6 (by decide)), hupd 7 _ (hne 7 6 (by decide)),
            hofSmul, hsmul2, smul_eq_mul]; ring
        · simp only [hself 7 _ rfl, hupd 0 _ (hne 0 7 (by decide)),
            hupd 1 _ (hne 1 7 (by decide)), hupd 2 _ (hne 2 7 (by decide)),
            hupd 3 _ (hne 3 7 (by decide)), hupd 4 _ (hne 4 7 (by decide)),
            hupd 5 _ (hne 5 7 (by decide)), hupd 6 _ (hne 6 7 (by decide)),
            hofSmul, hsmul3, smul_eq_mul]; ring }
    1
    (fun v => by
      have hcyc : ∀ (M0 M1 M2 M3 : Matrix (A × B) (A × B) ℂ),
          ‖cycle2Contraction M0 M1 M2 M3‖ ≤ hsNorm M0 * hsNorm M1 * hsNorm M2 * hsNorm M3 := by
        intro M0 M1 M2 M3
        unfold cycle2Contraction
        have hcut_hs : ∀ M : Matrix (A × B) (A × B) ℂ, hsNorm (physicalVectorizedCut M) = hsNorm M := by
          intro M
          apply (sq_eq_sq₀ (hsNorm_nonneg _) (hsNorm_nonneg _)).mp
          rw [hsNorm_sq, hsNorm_sq, ← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
          let e : ((A × A) × (B × B)) ≃ ((A × B) × (A × B)) :=
            ⟨fun p => ((p.1.1, p.2.1), (p.1.2, p.2.2)), fun p => ((p.1.1, p.2.1), (p.1.2, p.2.2)),
              fun _ => rfl, fun _ => rfl⟩
          rw [← e.sum_comp]; rfl
        have htrans_hs : ∀ M : Matrix (A × A) (B × B) ℂ, hsNorm Mᵀ = hsNorm M := by
          intro M
          apply (sq_eq_sq₀ (hsNorm_nonneg _) (hsNorm_nonneg _)).mp
          rw [hsNorm_sq, hsNorm_sq, Finset.sum_comm]; rfl
        rw [Matrix.mul_assoc (physicalVectorizedCut M0 * (physicalVectorizedCut M1)ᵀ)]
        calc ‖((physicalVectorizedCut M0 * (physicalVectorizedCut M1)ᵀ) *
                (physicalVectorizedCut M2 * (physicalVectorizedCut M3)ᵀ)).trace‖
            ≤ hsNorm (physicalVectorizedCut M0 * (physicalVectorizedCut M1)ᵀ) *
              hsNorm (physicalVectorizedCut M2 * (physicalVectorizedCut M3)ᵀ) :=
              norm_trace_mul_le_hsNorm _ _
          _ ≤ (hsNorm (physicalVectorizedCut M0) * hsNorm (physicalVectorizedCut M1)ᵀ) *
              (hsNorm (physicalVectorizedCut M2) * hsNorm (physicalVectorizedCut M3)ᵀ) :=
              mul_le_mul (hsNorm_mul_le_hsNorm _ _) (hsNorm_mul_le_hsNorm _ _)
                (hsNorm_nonneg _) (mul_nonneg (hsNorm_nonneg _) (hsNorm_nonneg _))
          _ = hsNorm M0 * hsNorm M1 * hsNorm M2 * hsNorm M3 := by
              rw [htrans_hs, htrans_hs, hcut_hs, hcut_hs, hcut_hs, hcut_hs]; ring
      have hhs_v : ∀ i : Fin 8, hsNorm (ofHsVec (v i)) = ‖v i‖ := fun i => rfl
      change ‖cycle2Contraction (ofHsVec (v 0)) (ofHsVec (v 1)) (ofHsVec (v 2)) (ofHsVec (v 3)) *
        cycle2Contraction (ofHsVec (v 4)) (ofHsVec (v 5)) (ofHsVec (v 6)) (ofHsVec (v 7))‖ ≤ 1 * ∏ i : Fin 8, ‖v i‖
      rw [one_mul, norm_mul, Fin.prod_univ_eight]
      calc ‖cycle2Contraction (ofHsVec (v 0)) (ofHsVec (v 1)) (ofHsVec (v 2)) (ofHsVec (v 3))‖ *
            ‖cycle2Contraction (ofHsVec (v 4)) (ofHsVec (v 5)) (ofHsVec (v 6)) (ofHsVec (v 7))‖
          ≤ (hsNorm (ofHsVec (v 0)) * hsNorm (ofHsVec (v 1)) * hsNorm (ofHsVec (v 2)) * hsNorm (ofHsVec (v 3))) *
            (hsNorm (ofHsVec (v 4)) * hsNorm (ofHsVec (v 5)) * hsNorm (ofHsVec (v 6)) * hsNorm (ofHsVec (v 7))) :=
            mul_le_mul (hcyc _ _ _ _) (hcyc _ _ _ _) (norm_nonneg _)
              (mul_nonneg (mul_nonneg (mul_nonneg (hsNorm_nonneg _) (hsNorm_nonneg _)) (hsNorm_nonneg _)) (hsNorm_nonneg _))
        _ = ‖v 0‖ * ‖v 1‖ * ‖v 2‖ * ‖v 3‖ * ‖v 4‖ * ‖v 5‖ * ‖v 6‖ * ‖v 7‖ := by
            simp_rw [hhs_v]; ring)

theorem f22CycleMultilinear_opNorm_le_one {A B : Type*} [Fintype A] [Fintype B] :
    ‖f22CycleMultilinear (A := A) (B := B)‖ ≤ 1 := by
  unfold f22CycleMultilinear
  exact MultilinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Exact identification of `f22CycleMultilinear` evaluated on normalized thermal amplitudes
`(K̂_t, K̂_t*, K̂_t, K̂_t*, K̂_{t'}, K̂_{t'}*, K̂_{t'}, K̂_{t'}*)` with the two-time purity product
`F_22(t, t') = Tr(ρ_A(t)^2) * Tr(ρ_A(t')^2)`. -/
theorem f22CycleMultilinear_eq_purity_product
    {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (K_t K_t' : Matrix (A × B) (A × B) ℂ)
    (hKt : 0 < physicalTFDNormSq K_t) (hKt' : 0 < physicalTFDNormSq K_t') :
    let n_t : Matrix (A × B) (A × B) ℂ := ((Real.sqrt (physicalTFDNormSq K_t))⁻¹ : ℝ) • K_t
    let n_t' : Matrix (A × B) (A × B) ℂ := ((Real.sqrt (physicalTFDNormSq K_t'))⁻¹ : ℝ) • K_t'
    let args : Fin 8 → EuclideanSpace ℂ ((A × B) × (A × B)) :=
      ![hsVec n_t, hsVec (matrixEntryConj n_t), hsVec n_t, hsVec (matrixEntryConj n_t),
        hsVec n_t', hsVec (matrixEntryConj n_t'), hsVec n_t', hsVec (matrixEntryConj n_t')]
    f22CycleMultilinear args =
      ((physicalTFDReducedDensity K_t hKt).matrix ^ 2).trace *
      ((physicalTFDReducedDensity K_t' hKt').matrix ^ 2).trace := by
  dsimp only
  have hsingle : ∀ (K : Matrix (A × B) (A × B) ℂ) (hK : 0 < physicalTFDNormSq K),
      let nK : Matrix (A × B) (A × B) ℂ := ((Real.sqrt (physicalTFDNormSq K))⁻¹ : ℝ) • K
      cycle2Contraction nK (matrixEntryConj nK) nK (matrixEntryConj nK) =
        ((physicalTFDReducedDensity K hK).matrix ^ 2).trace := by
    intro K hK nK
    have hconjT : (physicalVectorizedCut (matrixEntryConj nK))ᵀ = (physicalVectorizedCut nK)ᴴ := by
      ext u v; rfl
    have hRR : physicalVectorizedCut nK * (physicalVectorizedCut nK)ᴴ =
        (physicalTFDReducedDensity K hK).matrix := by
      have hcut_smul : physicalVectorizedCut nK =
          ((Real.sqrt (physicalTFDNormSq K))⁻¹ : ℝ) • physicalVectorizedCut K := rfl
      rw [hcut_smul, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        show star ((Real.sqrt (physicalTFDNormSq K))⁻¹ : ℝ) = (Real.sqrt (physicalTFDNormSq K))⁻¹ by simp,
        ← sq, inv_pow, Real.sq_sqrt hK.le]
      have hgram := jt_tfd_physical_gram_realignment K hK
      have h1 : (physicalTFDNormSq K)⁻¹ • (physicalTFDNormSq K • (physicalTFDReducedDensity K hK).matrix) =
          (physicalTFDNormSq K)⁻¹ • (physicalVectorizedCut K * (physicalVectorizedCut K)ᴴ) :=
        congrArg (fun M => (physicalTFDNormSq K)⁻¹ • M) hgram
      rw [smul_smul, inv_mul_cancel₀ hK.ne', one_smul] at h1
      exact h1.symm
    unfold cycle2Contraction
    rw [hconjT, Matrix.mul_assoc (physicalVectorizedCut nK * (physicalVectorizedCut nK)ᴴ),
      hRR, sq]
  change cycle2Contraction (ofHsVec (hsVec (((Real.sqrt (physicalTFDNormSq K_t))⁻¹ : ℝ) • K_t)))
      (ofHsVec (hsVec (matrixEntryConj (((Real.sqrt (physicalTFDNormSq K_t))⁻¹ : ℝ) • K_t))))
      (ofHsVec (hsVec (((Real.sqrt (physicalTFDNormSq K_t))⁻¹ : ℝ) • K_t)))
      (ofHsVec (hsVec (matrixEntryConj (((Real.sqrt (physicalTFDNormSq K_t))⁻¹ : ℝ) • K_t)))) *
    cycle2Contraction (ofHsVec (hsVec (((Real.sqrt (physicalTFDNormSq K_t'))⁻¹ : ℝ) • K_t')))
      (ofHsVec (hsVec (matrixEntryConj (((Real.sqrt (physicalTFDNormSq K_t'))⁻¹ : ℝ) • K_t'))))
      (ofHsVec (hsVec (((Real.sqrt (physicalTFDNormSq K_t'))⁻¹ : ℝ) • K_t')))
      (ofHsVec (hsVec (matrixEntryConj (((Real.sqrt (physicalTFDNormSq K_t'))⁻¹ : ℝ) • K_t')))) = _
  have hof : ∀ M : Matrix (A × B) (A × B) ℂ, ofHsVec (hsVec M) = M := fun _ => rfl
  simp_rw [hof]
  rw [hsingle K_t hKt, hsingle K_t' hKt']

/-- **Direct Coupled Dyson Remainder & 8-Overlap `F_22` Contraction Error Theorem (`prop:replica` (vi))**:
wires BOTH `JtCoupledTfdReplica.jt_tfd_dyson_cap_tail_bound` (discharging `hRK` with the actual
finite-matrix coupled Dyson remainder `R_K`) AND `JtCoupledTfdReplica.jt_tfd_dyson_cap_and_f22_error`
(at `m = 8` on the actual 8-overlap `f22CycleMultilinear` contraction) on ONE coupled two-JT
Hamiltonian `H = H_1 ⊗ 1 + 1 ⊗ H_2 + V_12` (`V_12 = ∑_α P_α ⊗ Q_α`, `∑_α ‖P_α‖ ‖Q_α‖ ≤ w`),
yielding `‖F_22^{(≤K)}(t, t') - F_22(t, t')‖ ≤ (1 + ε_K)^8 - 1` with
`ε_K = e^{β w / 2} (w * max(|β/2 + i t|, |β/2 + i t'|))^{K+1} / (K+1)!` and NO `e^{w |t|}` multiplier! -/
theorem jt_tfd_coupled_dyson_remainder_and_f22_wiring
    {A B α : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    [Nonempty A] [Nonempty B] [Fintype α]
    (H_1 : Matrix A A ℂ) (hH1 : H_1.IsHermitian)
    (H_2 : Matrix B B ℂ) (hH2 : H_2.IsHermitian)
    (P : α → Matrix A A ℂ) (Q : α → Matrix B B ℂ)
    (hV : (productInteraction P Q).IsHermitian)
    (β t t' w : ℝ) (hβ : 0 ≤ β) (hw : 0 ≤ w)
    (hbill : ∑ a : α, ‖P a‖ * ‖Q a‖ ≤ w) (K : ℕ) :
    let H_0 := coupledFreeHam H_1 H_2
    let V_12 := productInteraction P Q
    let H := H_0 + V_12
    let z_t := Complex.ofReal (β / 2) + Complex.I * (t : ℂ)
    let z_t' := Complex.ofReal (β / 2) + Complex.I * (t' : ℂ)
    let K_t := physicalThermalAmplitude H β t
    let K_t' := physicalThermalAmplitude H β t'
    let K_t_trunc := ∑ k ∈ Finset.range (K + 1), dysonTermAt H_0 V_12 z_t k 1
    let K_t'_trunc := ∑ k ∈ Finset.range (K + 1), dysonTermAt H_0 V_12 z_t' k 1
    let R_Kt := dysonRemAt H_0 V_12 z_t K 1
    let R_Kt' := dysonRemAt H_0 V_12 z_t' K 1
    let hsand := productInteraction_opNorm_and_sandwich P Q w hV hbill
    let hKt := (jt_tfd_coupled_own_partition_sandwich H_1 hH1 H_2 hH2 V_12 hV β t w hβ hw hsand.2.1 hsand.2.2).2.2.2.1
    let hKt' := (jt_tfd_coupled_own_partition_sandwich H_1 hH1 H_2 hH2 V_12 hV β t' w hβ hw hsand.2.1 hsand.2.2).2.2.2.1
    let Z_12 := physicalTFDNormSq K_t
    let n_t_trunc : Matrix (A × B) (A × B) ℂ := ((Real.sqrt Z_12)⁻¹ : ℝ) • K_t_trunc
    let n_t'_trunc : Matrix (A × B) (A × B) ℂ := ((Real.sqrt Z_12)⁻¹ : ℝ) • K_t'_trunc
    let F22_exact : ℂ :=
      ((physicalTFDReducedDensity K_t hKt).matrix ^ 2).trace *
      ((physicalTFDReducedDensity K_t' hKt').matrix ^ 2).trace
    let F22_trunc : ℂ :=
      f22CycleMultilinear
        ![hsVec n_t_trunc, hsVec (matrixEntryConj n_t_trunc), hsVec n_t_trunc, hsVec (matrixEntryConj n_t_trunc),
          hsVec n_t'_trunc, hsVec (matrixEntryConj n_t'_trunc), hsVec n_t'_trunc, hsVec (matrixEntryConj n_t'_trunc)]
    let abs_z_max := max ‖z_t‖ ‖z_t'‖
    let ε_K := Real.exp (β * w / 2) * ((w * abs_z_max) ^ (K + 1) / ((K + 1).factorial : ℝ))
    K_t = K_t_trunc + R_Kt ∧
    K_t' = K_t'_trunc + R_Kt' ∧
    hsNorm R_Kt / Real.sqrt Z_12 ≤ Real.exp (β * w / 2) * ((w * ‖z_t‖) ^ (K + 1) / ((K + 1).factorial : ℝ)) ∧
    hsNorm R_Kt' / Real.sqrt Z_12 ≤ Real.exp (β * w / 2) * ((w * ‖z_t'‖) ^ (K + 1) / ((K + 1).factorial : ℝ)) ∧
    ‖F22_trunc - F22_exact‖ ≤ (1 + ε_K) ^ 8 - 1 := by
  dsimp only
  set H_0 := coupledFreeHam H_1 H_2
  set V_12 := productInteraction P Q
  set H := H_0 + V_12
  set z_t := Complex.ofReal (β / 2) + Complex.I * (t : ℂ)
  set z_t' := Complex.ofReal (β / 2) + Complex.I * (t' : ℂ)
  set K_t := physicalThermalAmplitude H β t
  set K_t' := physicalThermalAmplitude H β t'
  set K_t_trunc := ∑ k ∈ Finset.range (K + 1), dysonTermAt H_0 V_12 z_t k 1
  set K_t'_trunc := ∑ k ∈ Finset.range (K + 1), dysonTermAt H_0 V_12 z_t' k 1
  set R_Kt := dysonRemAt H_0 V_12 z_t K 1
  set R_Kt' := dysonRemAt H_0 V_12 z_t' K 1
  have hsand := productInteraction_opNorm_and_sandwich P Q w hV hbill
  obtain ⟨hH, hZ1, hZ2, hKt, hpart_lb, _⟩ :=
    jt_tfd_coupled_own_partition_sandwich H_1 hH1 H_2 hH2 V_12 hV β t w hβ hw hsand.2.1 hsand.2.2
  have hKt' := (jt_tfd_coupled_own_partition_sandwich H_1 hH1 H_2 hH2 V_12 hV β t' w hβ hw hsand.2.1 hsand.2.2).2.2.2.1
  set Z_1 := (NormedSpace.exp (Complex.ofReal (-β) • H_1)).trace.re
  set Z_2 := (NormedSpace.exp (Complex.ofReal (-β) • H_2)).trace.re
  set Z_12 := physicalTFDNormSq K_t
  have hZ12_eq_t' : physicalTFDNormSq K_t' = Z_12 := by
    apply Complex.ofReal_injective
    rw [physical_thermal_amplitude_gibbs H hH β t', ← physical_thermal_amplitude_gibbs H hH β t]
  have hKt_eq : K_t = K_t_trunc + R_Kt := by
    have h1 := dyson_expansion_identity H_0 V_12 z_t K 1
    have hK_eq : K_t = NormedSpace.exp (((-((1 : ℝ) : ℂ)) * z_t) • (H_0 + V_12)) := by
      unfold K_t physicalThermalAmplitude
      congr 2; dsimp [z_t]; push_cast; ring
    rwa [← hK_eq] at h1
  have hKt'_eq : K_t' = K_t'_trunc + R_Kt' := by
    have h1 := dyson_expansion_identity H_0 V_12 z_t' K 1
    have hK_eq : K_t' = NormedSpace.exp (((-((1 : ℝ) : ℂ)) * z_t') • (H_0 + V_12)) := by
      unfold K_t' physicalThermalAmplitude
      congr 2; dsimp [z_t']; push_cast; ring
    rwa [← hK_eq] at h1
  have hRKt_raw := coupled_dyson_rem_hsNorm_bound H_1 hH1 H_2 hH2 V_12 hV β t w hw hsand.1 K
  have hRKt'_raw := coupled_dyson_rem_hsNorm_bound H_1 hH1 H_2 hH2 V_12 hV β t' w hw hsand.1 K
  dsimp only at hRKt_raw hRKt'_raw
  rw [hZ12_eq_t'] at hRKt'_raw
  have hcap_t := (jt_tfd_dyson_cap_tail_bound (R := ℝ) K 0 le_rfl (0 : ℝ) (hsVec R_Kt)
    Z_1 Z_2 Z_12 β w ‖z_t‖ hZ1 hZ2 hKt hβ hw (norm_nonneg _) hpart_lb hRKt_raw).2.2.2
  have hcap_t' := (jt_tfd_dyson_cap_tail_bound (R := ℝ) K 0 le_rfl (0 : ℝ) (hsVec R_Kt')
    Z_1 Z_2 Z_12 β w ‖z_t'‖ hZ1 hZ2 hKt hβ hw (norm_nonneg _) hpart_lb hRKt'_raw).2.2.2
  refine ⟨hKt_eq, hKt'_eq, hcap_t, hcap_t', ?_⟩
  set abs_z_max := max ‖z_t‖ ‖z_t'‖
  set ε_K := Real.exp (β * w / 2) * ((w * abs_z_max) ^ (K + 1) / ((K + 1).factorial : ℝ))
  have hε_nn : 0 ≤ ε_K := by positivity
  let n_t : Matrix (A × B) (A × B) ℂ := ((Real.sqrt Z_12)⁻¹ : ℝ) • K_t
  let n_t' : Matrix (A × B) (A × B) ℂ := ((Real.sqrt Z_12)⁻¹ : ℝ) • K_t'
  let n_t_trunc : Matrix (A × B) (A × B) ℂ := ((Real.sqrt Z_12)⁻¹ : ℝ) • K_t_trunc
  let n_t'_trunc : Matrix (A × B) (A × B) ℂ := ((Real.sqrt Z_12)⁻¹ : ℝ) • K_t'_trunc
  let a : Fin 8 → EuclideanSpace ℂ ((A × B) × (A × B)) :=
    ![hsVec n_t, hsVec (matrixEntryConj n_t), hsVec n_t, hsVec (matrixEntryConj n_t),
      hsVec n_t', hsVec (matrixEntryConj n_t'), hsVec n_t', hsVec (matrixEntryConj n_t')]
  let b : Fin 8 → EuclideanSpace ℂ ((A × B) × (A × B)) :=
    ![hsVec n_t_trunc, hsVec (matrixEntryConj n_t_trunc), hsVec n_t_trunc, hsVec (matrixEntryConj n_t_trunc),
      hsVec n_t'_trunc, hsVec (matrixEntryConj n_t'_trunc), hsVec n_t'_trunc, hsVec (matrixEntryConj n_t'_trunc)]
  have hconj_hs : ∀ M : Matrix (A × B) (A × B) ℂ, hsNorm (matrixEntryConj M) = hsNorm M := by
    intro M
    apply (sq_eq_sq₀ (hsNorm_nonneg _) (hsNorm_nonneg _)).mp
    rw [hsNorm_sq, hsNorm_sq]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp [matrixEntryConj, Complex.normSq_conj]
  have hZ12_pos : 0 < Z_12 := hKt
  have hnorm_nt : ‖hsVec n_t‖ ≤ 1 := by
    change hsNorm n_t ≤ 1
    dsimp [n_t]
    rw [show (((Real.sqrt Z_12)⁻¹ : ℝ) • K_t) = (((Real.sqrt Z_12)⁻¹ : ℝ) : ℂ) • K_t from rfl,
      hsNorm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
      hsNorm_eq_sqrt_physicalTFDNormSq, show physicalTFDNormSq K_t = Z_12 from rfl,
      inv_mul_cancel₀ (Real.sqrt_pos.mpr hZ12_pos).ne']
  have hnorm_nt' : ‖hsVec n_t'‖ ≤ 1 := by
    change hsNorm n_t' ≤ 1
    dsimp [n_t']
    rw [show (((Real.sqrt Z_12)⁻¹ : ℝ) • K_t') = (((Real.sqrt Z_12)⁻¹ : ℝ) : ℂ) • K_t' from rfl,
      hsNorm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
      hsNorm_eq_sqrt_physicalTFDNormSq, hZ12_eq_t',
      inv_mul_cancel₀ (Real.sqrt_pos.mpr hZ12_pos).ne']
  have hdiff_t : ‖hsVec n_t_trunc - hsVec n_t‖ ≤ ε_K := by
    have hsub : hsVec n_t_trunc - hsVec n_t = hsVec ((((Real.sqrt Z_12)⁻¹ : ℝ) : ℂ) • (-R_Kt)) := by
      ext ij
      simp [hsVec, n_t_trunc, n_t, hKt_eq, Complex.real_smul]
    rw [hsub]
    change hsNorm ((((Real.sqrt Z_12)⁻¹ : ℝ) : ℂ) • (-R_Kt)) ≤ ε_K
    rw [hsNorm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
      show hsNorm (-R_Kt) = hsNorm R_Kt by rw [show -R_Kt = (-1 : ℂ) • R_Kt by ext; simp, hsNorm_smul]; simp,
      inv_mul_eq_div]
    refine hcap_t.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
    exact div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (le_max_left _ _) hw) _)
      (Nat.cast_nonneg _)
  have hdiff_t' : ‖hsVec n_t'_trunc - hsVec n_t'‖ ≤ ε_K := by
    have hsub : hsVec n_t'_trunc - hsVec n_t' = hsVec ((((Real.sqrt Z_12)⁻¹ : ℝ) : ℂ) • (-R_Kt')) := by
      ext ij
      simp [hsVec, n_t'_trunc, n_t', hKt'_eq, Complex.real_smul]
    rw [hsub]
    change hsNorm ((((Real.sqrt Z_12)⁻¹ : ℝ) : ℂ) • (-R_Kt')) ≤ ε_K
    rw [hsNorm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
      show hsNorm (-R_Kt') = hsNorm R_Kt' by rw [show -R_Kt' = (-1 : ℂ) • R_Kt' by ext; simp, hsNorm_smul]; simp,
      inv_mul_eq_div]
    refine hcap_t'.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
    exact div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (le_max_right _ _) hw) _)
      (Nat.cast_nonneg _)
  have hdiff_conj : ∀ (X Y : Matrix (A × B) (A × B) ℂ),
      ‖hsVec (matrixEntryConj X) - hsVec (matrixEntryConj Y)‖ = ‖hsVec X - hsVec Y‖ := by
    intro X Y
    have h1 : hsVec (matrixEntryConj X) - hsVec (matrixEntryConj Y) = hsVec (matrixEntryConj (X - Y)) := by
      ext ij; simp [hsVec, matrixEntryConj]
    have h2 : hsVec X - hsVec Y = hsVec (X - Y) := rfl
    rw [h1, h2]
    exact hconj_hs (X - Y)
  have ha_le : ∀ k : Fin 8, ‖a k‖ ≤ 1 := by
    intro k
    fin_cases k
    · exact hnorm_nt
    · exact (hconj_hs n_t).le.trans hnorm_nt
    · exact hnorm_nt
    · exact (hconj_hs n_t).le.trans hnorm_nt
    · exact hnorm_nt'
    · exact (hconj_hs n_t').le.trans hnorm_nt'
    · exact hnorm_nt'
    · exact (hconj_hs n_t').le.trans hnorm_nt'
  have hdiff_le : ∀ k : Fin 8, ‖b k - a k‖ ≤ ε_K := by
    intro k
    fin_cases k
    · exact hdiff_t
    · change ‖hsVec (matrixEntryConj n_t_trunc) - hsVec (matrixEntryConj n_t)‖ ≤ ε_K
      rw [hdiff_conj]; exact hdiff_t
    · exact hdiff_t
    · change ‖hsVec (matrixEntryConj n_t_trunc) - hsVec (matrixEntryConj n_t)‖ ≤ ε_K
      rw [hdiff_conj]; exact hdiff_t
    · exact hdiff_t'
    · change ‖hsVec (matrixEntryConj n_t'_trunc) - hsVec (matrixEntryConj n_t')‖ ≤ ε_K
      rw [hdiff_conj]; exact hdiff_t'
    · exact hdiff_t'
    · change ‖hsVec (matrixEntryConj n_t'_trunc) - hsVec (matrixEntryConj n_t')‖ ≤ ε_K
      rw [hdiff_conj]; exact hdiff_t'
  have hf22_eq : f22CycleMultilinear a =
      ((physicalTFDReducedDensity K_t hKt).matrix ^ 2).trace *
      ((physicalTFDReducedDensity K_t' hKt').matrix ^ 2).trace := by
    have h := f22CycleMultilinear_eq_purity_product K_t K_t' hKt hKt'
    simpa [a, n_t, n_t', Z_12, hZ12_eq_t'] using h
  rw [← hf22_eq]
  have herr := jt_tfd_dyson_cap_and_f22_error 8 f22CycleMultilinear a b ε_K hε_nn ha_le hdiff_le
  have hpow_nn : 0 ≤ (1 + ε_K) ^ 8 - 1 := by
    have h1 : (1 : ℝ) ^ 8 ≤ (1 + ε_K) ^ 8 := pow_le_pow_left₀ zero_le_one (by linarith) 8
    linarith
  exact herr.trans (mul_le_of_le_one_left hpow_nn f22CycleMultilinear_opNorm_le_one)

end CoupledDyson

/-! ## Section 3 (Part B Foundation): Standard Complex Gaussian Measure & Exact 1-Vector Moments on `vecGaussian` and `frameHaar` (`r = 1, 2, 3, 4`) -/

section GaussianAndHaarMoments

open scoped ENNReal

/-- Recursive even-power moments of the 1D Gaussian `e^{-x²} dx / √π`:
`M(0) = 1`, `M(n + 1) = ((2n + 1) / 2) * M(n)`. -/
def realGaussEvenMoment : ℕ → ℝ
  | 0 => 1
  | n + 1 => ((2 * (n : ℝ) + 1) / 2) * realGaussEvenMoment n

/-- Standard 1D real Gaussian probability measure `e^{-x²} dx / √π` on `ℝ`. -/
def realStdGauss : Measure ℝ :=
  volume.withDensity (fun x : ℝ => ENNReal.ofReal (Real.exp (-x ^ 2) / Real.sqrt Real.pi))

private theorem integrable_pow_mul_exp_neg_sq (k : ℕ) :
    Integrable (fun x : ℝ => x ^ k * Real.exp (-x ^ 2)) volume := by
  have hk : (-1 : ℝ) < (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hpos : IntegrableOn (fun x : ℝ => x ^ k * Real.exp (-x ^ 2)) (Set.Ioi 0) volume := by
    have h := integrableOn_rpow_mul_exp_neg_mul_sq (b := 1) zero_lt_one hk
    refine h.congr_fun (fun x hx => ?_) measurableSet_Ioi
    rw [Real.rpow_natCast, neg_one_mul]
  have hneg : IntegrableOn (fun x : ℝ => x ^ k * Real.exp (-x ^ 2)) (Set.Iio 0) volume := by
    rw [← (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding]
    have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Set.Iio (0 : ℝ) = Set.Ioi 0 := by
      ext x; simp [Set.mem_Ioi]
    rw [hpre]
    have heq : (fun x : ℝ => (-x) ^ k * Real.exp (-(-x) ^ 2)) =
        fun x : ℝ => (-1 : ℝ) ^ k * (x ^ k * Real.exp (-x ^ 2)) := by
      ext x; rw [neg_sq, ← mul_assoc, ← mul_pow]; simp
    exact IntegrableOn.congr_fun (hpos.const_mul ((-1 : ℝ) ^ k))
      (fun x _ => by simpa [Function.comp_def] using congrFun heq.symm x)
      measurableSet_Ioi
  rw [← integrableOn_univ, ← Set.Iio_union_Ici (a := (0 : ℝ)), integrableOn_union,
    integrableOn_Ici_iff_integrableOn_Ioi]
  exact ⟨hneg, hpos⟩

private theorem tendsto_pow_mul_exp_neg_sq_atTop (k : ℕ) :
    Filter.Tendsto (fun x : ℝ => x ^ k * Real.exp (-x ^ 2)) Filter.atTop (nhds 0) := by
  refine squeeze_zero' ?_ ?_ (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k)
  · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
    exact mul_nonneg (pow_nonneg (by linarith) k) (Real.exp_pos _).le
  · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (pow_nonneg (by linarith) k)
    nlinarith

private theorem tendsto_pow_mul_exp_neg_sq_atBot (k : ℕ) :
    Filter.Tendsto (fun x : ℝ => x ^ k * Real.exp (-x ^ 2)) Filter.atBot (nhds 0) := by
  have htop := tendsto_pow_mul_exp_neg_sq_atTop k
  have hcomp : Filter.Tendsto (fun x : ℝ => (-x) ^ k * Real.exp (-(-x) ^ 2)) Filter.atBot (nhds 0) :=
    htop.comp Filter.tendsto_neg_atBot_atTop
  have hsc : Filter.Tendsto (fun x : ℝ => (-1 : ℝ) ^ k * ((-x) ^ k * Real.exp (-(-x) ^ 2))) Filter.atBot (nhds 0) := by
    simpa using hcomp.const_mul ((-1 : ℝ) ^ k)
  refine hsc.congr fun x => ?_
  rw [neg_sq, ← mul_assoc, ← mul_pow]; simp

private theorem integral_pow_two_mul_exp_neg_sq (m : ℕ) :
    (∫ x : ℝ, x ^ (2 * m) * Real.exp (-x ^ 2)) = realGaussEvenMoment m * Real.sqrt Real.pi := by
  induction m with
  | zero =>
    simp only [Nat.mul_zero, pow_zero, one_mul, realGaussEvenMoment]
    simpa [neg_one_mul] using integral_gaussian (1 : ℝ)
  | succ m ih =>
    let F (x : ℝ) : ℝ := -(1 / 2 : ℝ) * x ^ (2 * m + 1) * Real.exp (-x ^ 2)
    have hderiv : ∀ x : ℝ, HasDerivAt F
        (x ^ (2 * (m + 1)) * Real.exp (-x ^ 2) -
          ((2 * (m : ℝ) + 1) / 2) * (x ^ (2 * m) * Real.exp (-x ^ 2))) x := by
      intro x
      have h1 : HasDerivAt (fun t : ℝ => -(1 / 2 : ℝ) * t ^ (2 * m + 1))
          (-(1 / 2 : ℝ) * (((2 * m + 1 : ℕ) : ℝ) * x ^ (2 * m))) x := by
        simpa using (hasDerivAt_pow (2 * m + 1) x).const_mul (-(1 / 2 : ℝ))
      have h2 : HasDerivAt (fun t : ℝ => Real.exp (-t ^ 2))
          (Real.exp (-x ^ 2) * (-(2 * x))) x := by
        have hsq : HasDerivAt (fun t : ℝ => -t ^ 2) (-(2 * x)) x := by
          simpa using (hasDerivAt_pow 2 x).neg
        exact hsq.exp
      convert h1.mul h2 using 1
      have hpow : x ^ (2 * (m + 1)) = x ^ (2 * m + 1) * x := by
        rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, pow_succ]
      rw [hpow]; push_cast; ring
    have htop : Filter.Tendsto F Filter.atTop (nhds 0) := by
      have h := (tendsto_pow_mul_exp_neg_sq_atTop (2 * m + 1)).const_mul (-(1 / 2 : ℝ))
      simpa [F, mul_assoc] using h
    have hbot : Filter.Tendsto F Filter.atBot (nhds 0) := by
      have h := (tendsto_pow_mul_exp_neg_sq_atBot (2 * m + 1)).const_mul (-(1 / 2 : ℝ))
      simpa [F, mul_assoc] using h
    have hint1 := integrable_pow_mul_exp_neg_sq (2 * (m + 1))
    have hint2 := (integrable_pow_mul_exp_neg_sq (2 * m)).const_mul ((2 * (m : ℝ) + 1) / 2)
    have hzero : ∫ x : ℝ, (x ^ (2 * (m + 1)) * Real.exp (-x ^ 2) -
        ((2 * (m : ℝ) + 1) / 2) * (x ^ (2 * m) * Real.exp (-x ^ 2))) = 0 := by
      have h := integral_of_hasDerivAt_of_tendsto hderiv (hint1.sub hint2) hbot htop
      simpa using h
    rw [integral_sub hint1 hint2, integral_const_mul] at hzero
    have hstep : (∫ x : ℝ, x ^ (2 * (m + 1)) * Real.exp (-x ^ 2)) =
        ((2 * (m : ℝ) + 1) / 2) * (∫ x : ℝ, x ^ (2 * m) * Real.exp (-x ^ 2)) := by linarith
    rw [hstep, ih, realGaussEvenMoment, mul_assoc]

theorem isProbabilityMeasure_realStdGauss : IsProbabilityMeasure realStdGauss := by
  refine ⟨?_⟩
  rw [realStdGauss, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hint : Integrable (fun x : ℝ => Real.exp (-x ^ 2) / Real.sqrt Real.pi) volume := by
    have h0 : Integrable (fun x : ℝ => Real.exp (-x ^ 2)) volume := by
      simpa [pow_zero] using integrable_pow_mul_exp_neg_sq 0
    exact h0.div_const _
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun x => by positivity)]
  rw [integral_div, show (∫ x : ℝ, Real.exp (-x ^ 2)) = Real.sqrt Real.pi by
    simpa [realGaussEvenMoment] using integral_pow_two_mul_exp_neg_sq 0,
    div_self (Real.sqrt_pos.mpr Real.pi_pos).ne', ENNReal.ofReal_one]

local instance : IsProbabilityMeasure realStdGauss := isProbabilityMeasure_realStdGauss

private theorem integrable_realStdGauss_pow (k : ℕ) :
    Integrable (fun x : ℝ => x ^ k) realStdGauss := by
  rw [realStdGauss, integrable_withDensity_iff (by fun_prop) (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have h := (integrable_pow_mul_exp_neg_sq k).div_const (Real.sqrt Real.pi)
  refine h.congr (Filter.Eventually.of_forall fun x => ?_)
  simp only [ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.exp (-x ^ 2) / Real.sqrt Real.pi)]
  ring

private theorem integral_realStdGauss_even_pow (m : ℕ) :
    (∫ x : ℝ, x ^ (2 * m) ∂realStdGauss) = realGaussEvenMoment m := by
  rw [realStdGauss, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have heq : (fun x : ℝ => (ENNReal.ofReal (Real.exp (-x ^ 2) / Real.sqrt Real.pi)).toReal • x ^ (2 * m)) =
      (fun x : ℝ => (x ^ (2 * m) * Real.exp (-x ^ 2)) / Real.sqrt Real.pi) := by
    funext x
    rw [ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)), smul_eq_mul]; ring
  rw [heq, integral_div, integral_pow_two_mul_exp_neg_sq m,
    mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr Real.pi_pos).ne']

/-- Standard complex Gaussian probability measure on `EuclideanSpace ℂ J`, with density
`π^{-|J|} exp(-‖z‖²) dz` with respect to real Lebesgue volume. -/
def vecGaussian (J : Type*) [Fintype J] : Measure (EuclideanSpace ℂ J) :=
  volume.withDensity (fun z : EuclideanSpace ℂ J =>
    ENNReal.ofReal (Real.exp (-‖z‖ ^ 2) / Real.pi ^ (Fintype.card J)))

/-- Real linear isometry `EuclideanSpace ℝ (J × Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℂ J` pairing
real and imaginary coordinates. -/
def realPairToComplexVec (J : Type*) [Fintype J] :
    EuclideanSpace ℝ (J × Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℂ J where
  toLinearEquiv :=
    { toFun := fun x => WithLp.toLp 2 (fun j : J => (⟨x (j, 0), x (j, 1)⟩ : ℂ))
      invFun := fun z => WithLp.toLp 2 (fun p : J × Fin 2 => if p.2 = 0 then (z p.1).re else (z p.1).im)
      left_inv := fun x => by
        ext ⟨j, k⟩; fin_cases k <;> rfl
      right_inv := fun z => by
        ext j; apply Complex.ext <;> rfl
      map_add' := fun x y => by
        ext j; apply Complex.ext <;> rfl
      map_smul' := fun r x => by
        ext j; apply Complex.ext <;> simp }
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Fin.sum_univ_two]
    change ‖(⟨x (j, 0), x (j, 1)⟩ : ℂ)‖ ^ 2 = ‖x (j, 0)‖ ^ 2 + ‖x (j, 1)‖ ^ 2
    rw [Complex.sq_norm, Complex.normSq_apply, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    ring

/-- Product real Gaussian measure on `J × Fin 2 → ℝ`. -/
def piRealGauss (J : Type*) [Fintype J] : Measure (J × Fin 2 → ℝ) :=
  Measure.pi (fun _ : J × Fin 2 => realStdGauss)

local instance (J : Type*) [Fintype J] : IsProbabilityMeasure (piRealGauss J) := by
  unfold piRealGauss; infer_instance

/-- Coordinate map `(J × Fin 2 → ℝ) → EuclideanSpace ℂ J`. -/
def toComplexVec (J : Type*) [Fintype J] (x : J × Fin 2 → ℝ) : EuclideanSpace ℂ J :=
  realPairToComplexVec J (WithLp.toLp 2 x)

private theorem toComplexVec_measurePreserving_volume (J : Type*) [Fintype J] :
    MeasurePreserving (toComplexVec J) volume volume :=
  (realPairToComplexVec J).measurePreserving.comp (PiLp.volume_preserving_toLp (J × Fin 2))

private theorem toComplexVec_measurableEmbedding (J : Type*) [Fintype J] :
    MeasurableEmbedding (toComplexVec J) :=
  (realPairToComplexVec J).toHomeomorph.measurableEmbedding.comp
    ({ toEquiv := (WithLp.equiv 2 (J × Fin 2 → ℝ)).symm
       continuous_toFun := PiLp.continuous_toLp 2 _
       continuous_invFun := PiLp.continuous_ofLp 2 _ } :
      Homeomorph (J × Fin 2 → ℝ) (EuclideanSpace ℝ (J × Fin 2))).measurableEmbedding

private theorem piRealGauss_eq_withDensity (J : Type*) [Fintype J] :
    piRealGauss J = volume.withDensity (fun x : J × Fin 2 → ℝ =>
      ENNReal.ofReal (Real.exp (-‖toComplexVec J x‖ ^ 2) / Real.pi ^ (Fintype.card J))) := by
  have hpi : piRealGauss J =
      volume.withDensity (fun x : J × Fin 2 → ℝ =>
        ∏ p : J × Fin 2, ENNReal.ofReal (Real.exp (-(x p) ^ 2) / Real.sqrt Real.pi)) := by
    unfold piRealGauss
    refine Measure.pi_eq fun s hs => ?_
    rw [withDensity_apply _ (MeasurableSet.univ_pi hs), ← lintegral_indicator (MeasurableSet.univ_pi hs)]
    let g (t : ℝ) : ℝ := Real.exp (-t ^ 2) / Real.sqrt Real.pi
    have hg_nn : ∀ t, 0 ≤ g t := fun t => by dsimp [g]; positivity
    have hg_int : Integrable g volume := by
      have h0 : Integrable (fun t : ℝ => Real.exp (-t ^ 2)) volume := by
        simpa [pow_zero] using integrable_pow_mul_exp_neg_sq 0
      exact h0.div_const _
    have hind : (Set.univ.pi s).indicator (fun x : J × Fin 2 → ℝ =>
        ∏ p : J × Fin 2, ENNReal.ofReal (g (x p))) =
        fun x => ENNReal.ofReal (∏ p : J × Fin 2, (s p).indicator g (x p)) := by
      ext x
      by_cases hx : x ∈ Set.univ.pi s
      · rw [Set.indicator_of_mem hx, ← ENNReal.ofReal_prod_of_nonneg (fun p _ => hg_nn _)]
        congr 1; exact Finset.prod_congr rfl fun p _ => (Set.indicator_of_mem (hx p (Set.mem_univ p)) g).symm
      · rw [Set.indicator_of_notMem hx]
        simp only [Set.mem_univ_pi, not_forall] at hx
        obtain ⟨p0, hp0⟩ := hx
        rw [Finset.prod_eq_zero (Finset.mem_univ p0) (Set.indicator_of_notMem hp0 g), ENNReal.ofReal_zero]
    rw [hind]
    have hprod_int : Integrable (fun x : J × Fin 2 → ℝ => ∏ p : J × Fin 2, (s p).indicator g (x p)) volume :=
      Integrable.fintype_prod fun p => hg_int.indicator (hs p)
    have hprod_nn : ∀ x : J × Fin 2 → ℝ, 0 ≤ ∏ p : J × Fin 2, (s p).indicator g (x p) := fun x =>
      Finset.prod_nonneg fun p _ => Set.indicator_nonneg (fun _ _ => hg_nn _) _
    rw [← ofReal_integral_eq_lintegral_ofReal hprod_int (Filter.Eventually.of_forall hprod_nn),
      show (volume : Measure (J × Fin 2 → ℝ)) = Measure.pi (fun _ : J × Fin 2 => (volume : Measure ℝ)) from rfl,
      MeasureTheory.integral_fintype_prod_eq_prod (f := fun p t => (s p).indicator g t),
      ENNReal.ofReal_prod_of_nonneg (fun p _ => integral_nonneg fun t => Set.indicator_nonneg (fun _ _ => hg_nn _) _)]
    refine Finset.prod_congr rfl fun p _ => ?_
    unfold realStdGauss
    rw [withDensity_apply _ (hs p), ← lintegral_indicator (hs p)]
    have heq : (s p).indicator (fun t => ENNReal.ofReal (g t)) = fun t => ENNReal.ofReal ((s p).indicator g t) := by
      ext t; by_cases ht : t ∈ s p <;> simp [ht]
    rw [heq, ← ofReal_integral_eq_lintegral_ofReal (hg_int.indicator (hs p))
      (Filter.Eventually.of_forall fun t => Set.indicator_nonneg (fun _ _ => hg_nn _) _)]
  rw [hpi]
  congr 1; funext x
  rw [← ENNReal.ofReal_prod_of_nonneg (fun p _ => by positivity), Finset.prod_div_distrib,
    ← Real.exp_sum, Finset.prod_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  congr 1
  have hsq : Real.sqrt Real.pi ^ (Fintype.card J * 2) = Real.pi ^ (Fintype.card J) := by
    rw [mul_comm, pow_mul, Real.sq_sqrt Real.pi_pos.le]
  have hnorm : ∑ p : J × Fin 2, -(x p) ^ 2 = -‖toComplexVec J x‖ ^ 2 := by
    rw [Finset.sum_neg_distrib]
    congr 1
    dsimp [toComplexVec]
    rw [(realPairToComplexVec J).norm_map, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp [Real.norm_eq_abs, sq_abs]
  rw [hsq, hnorm]

theorem toComplexVec_measurePreserving_gauss (J : Type*) [Fintype J] :
    MeasurePreserving (toComplexVec J) (piRealGauss J) (vecGaussian J) := by
  refine ⟨(toComplexVec_measurableEmbedding J).measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply (toComplexVec_measurableEmbedding J).measurable hs,
    piRealGauss_eq_withDensity, vecGaussian,
    withDensity_apply _ ((toComplexVec_measurableEmbedding J).measurable hs),
    withDensity_apply _ hs, ← lintegral_indicator ((toComplexVec_measurableEmbedding J).measurable hs),
    ← lintegral_indicator hs,
    ← (toComplexVec_measurePreserving_volume J).lintegral_comp_emb (toComplexVec_measurableEmbedding J)]
  refine lintegral_congr fun x => ?_
  by_cases hx : toComplexVec J x ∈ s
  · have hpre : x ∈ toComplexVec J ⁻¹' s := hx
    simp only [Set.indicator_of_mem hx, Set.indicator_of_mem hpre]
  · have hpre : x ∉ toComplexVec J ⁻¹' s := hx
    simp only [Set.indicator_of_notMem hx, Set.indicator_of_notMem hpre]

theorem isProbabilityMeasure_vecGaussian (J : Type*) [Fintype J] :
    IsProbabilityMeasure (vecGaussian J) := by
  rw [← (toComplexVec_measurePreserving_gauss J).map_eq]
  exact Measure.isProbabilityMeasure_map (toComplexVec_measurableEmbedding J).measurable.aemeasurable

local instance (J : Type*) [Fintype J] : IsProbabilityMeasure (vecGaussian J) :=
  isProbabilityMeasure_vecGaussian J

/-- Unitary invariance of `vecGaussian J`: left multiplication by any `U ∈ U(J)` is an exact
`LinearIsometryEquiv ℝ` preserving `vecGaussian J`. -/
def vecUnitaryIsometry {J : Type*} [Fintype J] [DecidableEq J] (U : Matrix.unitaryGroup J ℂ) :
    EuclideanSpace ℂ J ≃ₗᵢ[ℝ] EuclideanSpace ℂ J where
  toLinearEquiv :=
    { toFun := fun z => WithLp.toLp 2 (U.val *ᵥ z.ofLp)
      invFun := fun z => WithLp.toLp 2 (U.valᴴ *ᵥ z.ofLp)
      left_inv := fun z => by
        ext j; change (U.valᴴ *ᵥ (U.val *ᵥ z.ofLp)) j = z j
        rw [Matrix.mulVec_mulVec, show U.valᴴ * U.val = 1 from U.property.1, Matrix.one_mulVec]
      right_inv := fun z => by
        ext j; change (U.val *ᵥ (U.valᴴ *ᵥ z.ofLp)) j = z j
        rw [Matrix.mulVec_mulVec, show U.val * U.valᴴ = 1 from U.property.2, Matrix.one_mulVec]
      map_add' := fun x y => by ext j; change (U.val *ᵥ (x.ofLp + y.ofLp)) j = _; rw [Matrix.mulVec_add]; rfl
      map_smul' := fun r x => by
        ext j; change (U.val *ᵥ (r • x.ofLp)) j = r • (U.val *ᵥ x.ofLp) j
        rw [show r • x.ofLp = (r : ℂ) • x.ofLp by ext k; simp [Complex.real_smul], Matrix.mulVec_smul]
        simp [Complex.real_smul] }
  norm_map' z := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    have h1 : ∀ w : EuclideanSpace ℂ J, ‖w‖ ^ 2 = (star w.ofLp ⬝ᵥ w.ofLp).re := by
      intro w
      rw [EuclideanSpace.norm_sq_eq, dotProduct, Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Pi.star_apply, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [h1, h1]
    congr 1
    change star (U.val *ᵥ z.ofLp) ⬝ᵥ (U.val *ᵥ z.ofLp) = _
    rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
      show U.valᴴ * U.val = 1 from U.property.1, Matrix.vecMul_one]

theorem measurePreserving_vecUnitaryIsometry {J : Type*} [Fintype J] [DecidableEq J]
    (U : Matrix.unitaryGroup J ℂ) :
    MeasurePreserving (vecUnitaryIsometry U) (vecGaussian J) (vecGaussian J) := by
  let e := vecUnitaryIsometry U
  refine ⟨e.continuous.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply e.continuous.measurable hs, vecGaussian,
    withDensity_apply _ (e.continuous.measurable hs), withDensity_apply _ hs,
    ← lintegral_indicator (e.continuous.measurable hs), ← lintegral_indicator hs]
  conv_rhs => rw [← e.measurePreserving.lintegral_comp_emb e.toHomeomorph.measurableEmbedding]
  refine lintegral_congr fun z => ?_
  have hd : ‖e z‖ = ‖z‖ := e.norm_map z
  by_cases hz : e z ∈ s
  · have hpre : z ∈ e ⁻¹' s := hz
    simp only [Set.indicator_of_mem hz, Set.indicator_of_mem hpre, hd]
  · have hpre : z ∉ e ⁻¹' s := hz
    simp only [Set.indicator_of_notMem hz, Set.indicator_of_notMem hpre]

private theorem integral_piRealGauss_even_monomial {J : Type*} [Fintype J] (m : J × Fin 2 → ℕ) :
    (∫ x : J × Fin 2 → ℝ, (∏ p : J × Fin 2, (x p) ^ (2 * m p)) ∂piRealGauss J) =
      ∏ p : J × Fin 2, realGaussEvenMoment (m p) := by
  unfold piRealGauss
  rw [MeasureTheory.integral_fintype_prod_eq_prod (f := fun p (t : ℝ) => t ^ (2 * m p))]
  exact Finset.prod_congr rfl fun p _ => integral_realStdGauss_even_pow (m p)

private theorem integrable_piRealGauss_monomial {J : Type*} [Fintype J] (k : J × Fin 2 → ℕ) :
    Integrable (fun x : J × Fin 2 → ℝ => ∏ p : J × Fin 2, (x p) ^ (k p)) (piRealGauss J) := by
  unfold piRealGauss
  exact Integrable.fintype_prod fun p => integrable_realStdGauss_pow (k p)

private theorem integral_vecGaussian_normSq_prod {J : Type*} [Fintype J] [DecidableEq J]
    (k : J → ℕ) (hk : ∀ j, k j ≤ 4) :
    (∫ z : EuclideanSpace ℂ J, (∏ j : J, (Complex.normSq (z j)) ^ (k j)) ∂vecGaussian J) =
      ∏ j : J, ((k j).factorial : ℝ) := by
  rw [← (toComplexVec_measurePreserving_gauss J).integral_comp (toComplexVec_measurableEmbedding J)]
  have h1d : ∀ (n : ℕ), n ≤ 4 →
      (∫ p : Fin 2 → ℝ, ((p 0) ^ 2 + (p 1) ^ 2) ^ n ∂Measure.pi (fun _ : Fin 2 => realStdGauss)) =
        (n.factorial : ℝ) := by
    intro n hn
    have hbin : ∀ (a b : ℝ), (a ^ 2 + b ^ 2) ^ n =
        ∑ r ∈ Finset.range (n + 1), (Nat.choose n r : ℝ) * (a ^ (2 * r) * b ^ (2 * (n - r))) := by
      intro a b
      rw [add_pow]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← pow_mul, ← pow_mul]; ring
    simp_rw [hbin]
    have hint : ∀ r ∈ Finset.range (n + 1),
        Integrable (fun p : Fin 2 → ℝ =>
          (Nat.choose n r : ℝ) * ((p 0) ^ (2 * r) * (p 1) ^ (2 * (n - r))))
          (Measure.pi (fun _ : Fin 2 => realStdGauss)) := by
      intro r _
      have hprod : (fun p : Fin 2 → ℝ => (p 0) ^ (2 * r) * (p 1) ^ (2 * (n - r))) =
          (fun p : Fin 2 → ℝ => ∏ c : Fin 2, (p c) ^ (if c = 0 then 2 * r else 2 * (n - r))) := by
        ext p; rw [Fin.prod_univ_two]; simp
      have h1 : Integrable (fun p : Fin 2 → ℝ => (p 0) ^ (2 * r) * (p 1) ^ (2 * (n - r)))
          (Measure.pi (fun _ : Fin 2 => realStdGauss)) := by
        rw [hprod]
        exact Integrable.fintype_prod fun c => integrable_realStdGauss_pow _
      exact h1.const_mul _
    rw [integral_finset_sum _ hint]
    have hterm : ∀ r ∈ Finset.range (n + 1),
        (∫ p : Fin 2 → ℝ, (Nat.choose n r : ℝ) * ((p 0) ^ (2 * r) * (p 1) ^ (2 * (n - r)))
          ∂Measure.pi (fun _ : Fin 2 => realStdGauss)) =
        (Nat.choose n r : ℝ) * (realGaussEvenMoment r * realGaussEvenMoment (n - r)) := by
      intro r _
      rw [integral_const_mul]
      congr 1
      have hprod : (fun p : Fin 2 → ℝ => (p 0) ^ (2 * r) * (p 1) ^ (2 * (n - r))) =
          (fun p : Fin 2 → ℝ => ∏ c : Fin 2, (p c) ^ (2 * (if c = 0 then r else n - r))) := by
        ext p; rw [Fin.prod_univ_two]; simp
      rw [hprod, MeasureTheory.integral_fintype_prod_eq_prod
        (f := fun c (t : ℝ) => t ^ (2 * (if c = 0 then r else n - r))), Fin.prod_univ_two]
      simp [integral_realStdGauss_even_pow]
    rw [Finset.sum_congr rfl hterm]
    interval_cases n <;> simp [Finset.sum_range_succ, realGaussEvenMoment, Nat.factorial, Nat.choose] <;> norm_num
  -- Pull back `piRealGauss J` along `eCurry : (J → Fin 2 → ℝ) ≃ᵐ (J × Fin 2 → ℝ)` via `Measure.pi_eq`
  let μ2 : Measure (Fin 2 → ℝ) := Measure.pi (fun _ : Fin 2 => realStdGauss)
  let eCurry : (J → Fin 2 → ℝ) ≃ᵐ (J × Fin 2 → ℝ) :=
    { toEquiv := (Equiv.curry J (Fin 2) ℝ).symm
      measurable_toFun := measurable_pi_lambda _ fun p => (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)
      measurable_invFun := measurable_pi_lambda _ fun j => measurable_pi_lambda _ fun c => measurable_pi_apply (j, c) }
  have hmp : MeasurePreserving eCurry (Measure.pi (fun _ : J => μ2)) (piRealGauss J) := by
    refine ⟨eCurry.measurable, ?_⟩
    symm
    unfold piRealGauss
    refine Measure.pi_eq fun s hs => ?_
    rw [Measure.map_apply eCurry.measurable (MeasurableSet.univ_pi hs)]
    have hpre : eCurry ⁻¹' Set.univ.pi s = Set.univ.pi (fun j : J => Set.univ.pi (fun c : Fin 2 => s (j, c))) := by
      ext f
      simp only [Set.mem_preimage, Set.mem_univ_pi, eCurry, MeasurableEquiv.coe_mk, Equiv.curry_symm_apply]
      exact ⟨fun h j c => h (j, c), fun h ⟨j, c⟩ => h j c⟩
    rw [hpre, Measure.pi_pi]
    simp_rw [μ2, Measure.pi_pi]
    exact (Fintype.prod_prod_type (fun p : J × Fin 2 => realStdGauss (s p))).symm
  rw [← hmp.integral_comp eCurry.measurableEmbedding]
  have hfun : (fun f : J → Fin 2 → ℝ =>
      ∏ j : J, (Complex.normSq ((toComplexVec J (eCurry f)) j)) ^ (k j)) =
      (fun f : J → Fin 2 → ℝ => ∏ j : J, ((f j 0) ^ 2 + (f j 1) ^ 2) ^ (k j)) := by
    ext f
    refine Finset.prod_congr rfl fun j _ => ?_
    congr 1
    change Complex.normSq (⟨f j 0, f j 1⟩ : ℂ) = (f j 0) ^ 2 + (f j 1) ^ 2
    rw [Complex.normSq_apply]; ring
  rw [hfun, MeasureTheory.integral_fintype_prod_eq_prod
    (f := fun j (p : Fin 2 → ℝ) => ((p 0) ^ 2 + (p 1) ^ 2) ^ (k j))]
  exact Finset.prod_congr rfl fun j _ => h1d (k j) (hk j)

private theorem integrable_vecGaussian_normSq_prod {J : Type*} [Fintype J] [DecidableEq J]
    (k : J → ℕ) :
    Integrable (fun z : EuclideanSpace ℂ J => ∏ j : J, (Complex.normSq (z j)) ^ (k j)) (vecGaussian J) := by
  rw [← (toComplexVec_measurePreserving_gauss J).integrable_comp_emb (toComplexVec_measurableEmbedding J)]
  let μ2 : Measure (Fin 2 → ℝ) := Measure.pi (fun _ : Fin 2 => realStdGauss)
  let eCurry : (J → Fin 2 → ℝ) ≃ᵐ (J × Fin 2 → ℝ) :=
    { toEquiv := (Equiv.curry J (Fin 2) ℝ).symm
      measurable_toFun := measurable_pi_lambda _ fun p => (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)
      measurable_invFun := measurable_pi_lambda _ fun j => measurable_pi_lambda _ fun c => measurable_pi_apply (j, c) }
  have hmp : MeasurePreserving eCurry (Measure.pi (fun _ : J => μ2)) (piRealGauss J) := by
    refine ⟨eCurry.measurable, ?_⟩
    symm; unfold piRealGauss
    refine Measure.pi_eq fun s hs => ?_
    rw [Measure.map_apply eCurry.measurable (MeasurableSet.univ_pi hs)]
    have hpre : eCurry ⁻¹' Set.univ.pi s = Set.univ.pi (fun j : J => Set.univ.pi (fun c : Fin 2 => s (j, c))) := by
      ext f
      simp only [Set.mem_preimage, Set.mem_univ_pi, eCurry, MeasurableEquiv.coe_mk, Equiv.curry_symm_apply]
      exact ⟨fun h j c => h (j, c), fun h ⟨j, c⟩ => h j c⟩
    rw [hpre, Measure.pi_pi]
    simp_rw [μ2, Measure.pi_pi]
    exact (Fintype.prod_prod_type (fun p : J × Fin 2 => realStdGauss (s p))).symm
  rw [← hmp.integrable_comp_emb eCurry.measurableEmbedding]
  have hfun : (fun f : J → Fin 2 → ℝ =>
      ∏ j : J, (Complex.normSq ((toComplexVec J (eCurry f)) j)) ^ (k j)) =
      (fun f : J → Fin 2 → ℝ => ∏ j : J, ((f j 0) ^ 2 + (f j 1) ^ 2) ^ (k j)) := by
    ext f
    refine Finset.prod_congr rfl fun j _ => ?_
    congr 1
    change Complex.normSq (⟨f j 0, f j 1⟩ : ℂ) = (f j 0) ^ 2 + (f j 1) ^ 2
    rw [Complex.normSq_apply]; ring
  haveI : IsProbabilityMeasure μ2 := by dsimp [μ2]; infer_instance
  change Integrable (fun f : J → Fin 2 → ℝ =>
      ∏ j : J, (Complex.normSq ((toComplexVec J (eCurry f)) j)) ^ (k j)) (Measure.pi (fun _ : J => μ2))
  rw [hfun]
  refine Integrable.fintype_prod (μ := fun _ : J => μ2)
    (f := fun j (p : Fin 2 → ℝ) => ((p 0) ^ 2 + (p 1) ^ 2) ^ (k j)) fun j => ?_
  dsimp only
  have hbin : (fun p : Fin 2 → ℝ => ((p 0) ^ 2 + (p 1) ^ 2) ^ (k j)) =
      fun p : Fin 2 → ℝ => ∑ r ∈ Finset.range (k j + 1),
        (Nat.choose (k j) r : ℝ) * ((p 0) ^ (2 * r) * (p 1) ^ (2 * (k j - r))) := by
    ext p; rw [add_pow]; refine Finset.sum_congr rfl fun r _ => ?_; rw [← pow_mul, ← pow_mul]; ring
  rw [hbin]
  refine integrable_finset_sum _ fun r _ => ?_
  have hprod : (fun p : Fin 2 → ℝ => (p 0) ^ (2 * r) * (p 1) ^ (2 * (k j - r))) =
      (fun p : Fin 2 → ℝ => ∏ c : Fin 2, (p c) ^ (if c = 0 then 2 * r else 2 * (k j - r))) := by
    ext p; rw [Fin.prod_univ_two]; simp
  have h1 : Integrable (fun p : Fin 2 → ℝ => (p 0) ^ (2 * r) * (p 1) ^ (2 * (k j - r)))
      (Measure.pi (fun _ : Fin 2 => realStdGauss)) := by
    rw [hprod]
    exact Integrable.fintype_prod fun c => integrable_realStdGauss_pow _
  exact h1.const_mul _

private theorem integrable_vecGaussian_norm_pow {J : Type*} [Fintype J] [DecidableEq J] (r : ℕ) :
    Integrable (fun z : EuclideanSpace ℂ J => ‖z‖ ^ (2 * r)) (vecGaussian J) := by
  have heq : (fun z : EuclideanSpace ℂ J => ‖z‖ ^ (2 * r)) =
      fun z => (∑ j : J, Complex.normSq (z j)) ^ r := by
    ext z
    rw [pow_mul, EuclideanSpace.norm_sq_eq]
    congr 1
    exact Finset.sum_congr rfl fun j _ => Complex.sq_norm (z j)
  rw [heq]
  have hpow : ∀ (n : ℕ) (x : J → ℝ), (∑ j : J, x j) ^ n = ∑ f : Fin n → J, ∏ a : Fin n, x (f a) := by
    intro n x
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ih, Finset.sum_mul]
      have h1 : ∀ f : Fin n → J, (∏ a : Fin n, x (f a)) * ∑ j : J, x j =
          ∑ j : J, ∏ a : Fin (n + 1), x (Fin.snoc (α := fun _ => J) f j a) := by
        intro f
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Fin.prod_univ_castSucc]; simp
      simp_rw [h1]
      rw [← Fintype.sum_prod_type']
      let e : (Fin (n + 1) → J) ≃ ((Fin n → J) × J) :=
        ⟨fun g => (fun a => g a.castSucc, g (Fin.last n)),
         fun p => Fin.snoc (α := fun _ => J) p.1 p.2,
         fun g => by ext a; refine Fin.lastCases (by simp) (fun i => by simp) a,
         fun ⟨f, j⟩ => by ext <;> simp⟩
      rw [← e.sum_comp]
      refine Finset.sum_congr rfl fun g _ => ?_
      refine Finset.prod_congr rfl fun a _ => ?_
      change x (Fin.snoc (α := fun _ => J) (fun b => g b.castSucc) (g (Fin.last n)) a) = x (g a)
      congr 1
      refine Fin.lastCases (by simp) (fun i => by simp) a
  simp_rw [hpow]
  refine integrable_finset_sum _ fun f _ => ?_
  have hgroup : (fun z : EuclideanSpace ℂ J => ∏ a : Fin r, Complex.normSq (z (f a))) =
      fun z => ∏ j : J, (Complex.normSq (z j)) ^ ((Finset.univ.filter (fun a : Fin r => f a = j)).card) := by
    ext z
    rw [← Finset.prod_fiberwise_of_maps_to (g := f) (fun _ _ => Finset.mem_univ _)]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← Finset.prod_const]
    refine Finset.prod_congr rfl fun a ha => ?_
    rw [(Finset.mem_filter.mp ha).2]
  rw [hgroup]
  exact integrable_vecGaussian_normSq_prod _

/-- Hermitian quadratic form `z ↦ Re(zᴴ M z)` on `EuclideanSpace ℂ J`. -/
def hermQuadForm {J : Type*} [Fintype J] (M : Matrix J J ℂ) (z : EuclideanSpace ℂ J) : ℝ :=
  (star z.ofLp ⬝ᵥ (M *ᵥ z.ofLp)).re

private theorem hermQuadForm_continuous {J : Type*} [Fintype J] (M : Matrix J J ℂ) :
    Continuous (hermQuadForm M) := by
  unfold hermQuadForm
  have h1 : Continuous (fun z : EuclideanSpace ℂ J =>
      ∑ i : J, star (z i) * ∑ j : J, M i j * z j) := by
    refine continuous_finset_sum _ fun i _ => ?_
    refine (continuous_star.comp (PiLp.continuous_apply 2 _ i)).mul ?_
    refine continuous_finset_sum _ fun j _ => continuous_const.mul (PiLp.continuous_apply 2 _ j)
  exact Complex.continuous_re.comp h1

private theorem hermQuadForm_norm_le {J : Type*} [Fintype J] [DecidableEq J]
    (M : Matrix J J ℂ) (z : EuclideanSpace ℂ J) :
    |hermQuadForm M z| ≤ ‖M‖ * ‖z‖ ^ 2 := by
  unfold hermQuadForm
  have hre : |(star z.ofLp ⬝ᵥ (M *ᵥ z.ofLp)).re| ≤ ‖star z.ofLp ⬝ᵥ (M *ᵥ z.ofLp)‖ :=
    Complex.abs_re_le_norm _
  have hinner : star z.ofLp ⬝ᵥ (M *ᵥ z.ofLp) =
      @inner ℂ (EuclideanSpace ℂ J) _ z (WithLp.toLp 2 (M *ᵥ z.ofLp)) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  rw [hinner] at hre ⊢
  have hcs := @norm_inner_le_norm ℂ (EuclideanSpace ℂ J) _ _ _ z (WithLp.toLp 2 (M *ᵥ z.ofLp))
  have hop : ‖WithLp.toLp 2 (M *ᵥ z.ofLp)‖ ≤ ‖M‖ * ‖z‖ := M.l2_opNorm_mulVec z
  calc |(@inner ℂ (EuclideanSpace ℂ J) _ z (WithLp.toLp 2 (M *ᵥ z.ofLp))).re|
      ≤ ‖z‖ * ‖WithLp.toLp 2 (M *ᵥ z.ofLp)‖ := hre.trans hcs
    _ ≤ ‖z‖ * (‖M‖ * ‖z‖) := mul_le_mul_of_nonneg_left hop (norm_nonneg _)
    _ = ‖M‖ * ‖z‖ ^ 2 := by ring

private theorem integrable_vecGaussian_hermQuadForm_pow {J : Type*} [Fintype J] [DecidableEq J]
    (M : Matrix J J ℂ) (r : ℕ) :
    Integrable (fun z : EuclideanSpace ℂ J => (hermQuadForm M z) ^ r) (vecGaussian J) := by
  refine ((integrable_vecGaussian_norm_pow (J := J) r).const_mul (‖M‖ ^ r)).mono'
    ((hermQuadForm_continuous M).pow r).aestronglyMeasurable
    (Filter.Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_pow, pow_mul, ← mul_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (hermQuadForm_norm_le M z) r

/-- Exact moments `r = 1, 2, 3, 4` of `z ↦ Re(zᴴ M z)` under the standard complex Gaussian
measure `vecGaussian J`, for ANY Hermitian matrix `M : Matrix J J ℂ`, expressed purely in terms
of `t_k = Re(Tr(M^k))`. -/
theorem vecGaussian_hermQuadForm_moments
    {J : Type*} [Fintype J] [DecidableEq J]
    (M : Matrix J J ℂ) (hM : M.IsHermitian) :
    let t1 : ℝ := M.trace.re
    let t2 : ℝ := (M ^ 2).trace.re
    let t3 : ℝ := (M ^ 3).trace.re
    let t4 : ℝ := (M ^ 4).trace.re
    (∫ z, (hermQuadForm M z) ^ 1 ∂vecGaussian J) = t1 ∧
    (∫ z, (hermQuadForm M z) ^ 2 ∂vecGaussian J) = t1 ^ 2 + t2 ∧
    (∫ z, (hermQuadForm M z) ^ 3 ∂vecGaussian J) = t1 ^ 3 + 3 * t1 * t2 + 2 * t3 ∧
    (∫ z, (hermQuadForm M z) ^ 4 ∂vecGaussian J) =
      t1 ^ 4 + 6 * t1 ^ 2 * t2 + 3 * t2 ^ 2 + 8 * t1 * t3 + 6 * t4 := by
  dsimp only
  let U : Matrix.unitaryGroup J ℂ := hM.eigenvectorUnitary
  let lam : J → ℝ := hM.eigenvalues
  have hspec : U.valᴴ * M * U.val = Matrix.diagonal (fun j => (lam j : ℂ)) := by
    have h := congrArg (fun X => U.valᴴ * X * U.val) hM.spectral_theorem
    have hUU1 : U.valᴴ * U.val = 1 := U.property.1
    rw [Unitary.conjStarAlgAut_apply] at h
    dsimp only at h
    calc U.valᴴ * M * U.val
        = (U.valᴴ * U.val) * Matrix.diagonal (Complex.ofReal ∘ lam) * (U.valᴴ * U.val) := by
          rw [h]; simp only [Matrix.mul_assoc]; rfl
      _ = Matrix.diagonal (fun j => (lam j : ℂ)) := by
          rw [hUU1, Matrix.one_mul, Matrix.mul_one]; rfl
  have htk : ∀ k : ℕ, ((M ^ k).trace).re = ∑ j : J, lam j ^ k := by
    intro k
    have hpow : U.valᴴ * M ^ k * U.val = Matrix.diagonal (fun j => ((lam j ^ k : ℝ) : ℂ)) := by
      induction k with
      | zero =>
        rw [pow_zero, Matrix.mul_one, show U.valᴴ * U.val = 1 from U.property.1]
        simp [Matrix.diagonal_one]
      | succ k ih =>
        have hstep : U.valᴴ * (M ^ k * M) * U.val = (U.valᴴ * M ^ k * U.val) * (U.valᴴ * M * U.val) := by
          calc U.valᴴ * (M ^ k * M) * U.val
              = U.valᴴ * M ^ k * (1 * M) * U.val := by rw [Matrix.one_mul]; simp only [Matrix.mul_assoc]
            _ = U.valᴴ * M ^ k * ((U.val * U.valᴴ) * M) * U.val := by
                rw [show U.val * U.valᴴ = 1 from U.property.2]
            _ = (U.valᴴ * M ^ k * U.val) * (U.valᴴ * M * U.val) := by simp only [Matrix.mul_assoc]
        rw [pow_succ, hstep, ih, hspec, Matrix.diagonal_mul_diagonal]
        congr 1; ext j; rw [← Complex.ofReal_mul, ← pow_succ]
    have htr : (M ^ k).trace = (U.valᴴ * M ^ k * U.val).trace := by
      rw [Matrix.trace_mul_cycle, show U.val * U.valᴴ = 1 from U.property.2, Matrix.one_mul]
    rw [htr, hpow, Matrix.trace_diagonal, Complex.re_sum]
    exact Finset.sum_congr rfl fun j _ => Complex.ofReal_re _
  have hquad_rot : ∀ z : EuclideanSpace ℂ J,
      hermQuadForm M (vecUnitaryIsometry U z) = ∑ j : J, lam j * Complex.normSq (z j) := by
    intro z
    unfold hermQuadForm
    change (star (U.val *ᵥ z.ofLp) ⬝ᵥ (M *ᵥ (U.val *ᵥ z.ofLp))).re = _
    rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
      Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hspec]
    simp only [dotProduct, Matrix.vecMul_diagonal, Pi.star_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 : star (z.ofLp j) * (lam j : ℂ) * z.ofLp j = (lam j : ℂ) * (Complex.normSq (z j) : ℂ) := by
      rw [Complex.star_def, show (starRingEnd ℂ) (z.ofLp j) * (lam j : ℂ) * z.ofLp j =
        (lam j : ℂ) * ((starRingEnd ℂ) (z.ofLp j) * z.ofLp j) by ring, Complex.conj_mul',
        ← Complex.ofReal_pow, Complex.sq_norm]
    rw [h1, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hred : ∀ r : ℕ, (∫ z, (hermQuadForm M z) ^ r ∂vecGaussian J) =
      ∫ z, (∑ j : J, lam j * Complex.normSq (z j)) ^ r ∂vecGaussian J := by
    intro r
    rw [← (measurePreserving_vecUnitaryIsometry U).integral_comp
      (vecUnitaryIsometry U).toHomeomorph.measurableEmbedding (fun z => (hermQuadForm M z) ^ r)]
    simp_rw [hquad_rot]
  -- Helper: compute `∫ X_a`, `∫ X_a X_b`, `∫ X_a X_b X_c`, `∫ X_a X_b X_c X_d` via `integral_vecGaussian_normSq_prod`
  let X (j : J) (z : EuclideanSpace ℂ J) : ℝ := Complex.normSq (z j)
  let δ (a b : J) : ℝ := if a = b then 1 else 0
  have hprod1 : ∀ (a : J) (z : EuclideanSpace ℂ J),
      (∏ j : J, (Complex.normSq (z j)) ^ (if j = a then 1 else 0)) = X a z := by
    intro a z
    rw [Finset.prod_eq_single a (fun j _ hj => by simp [hj]) (fun ha => absurd (Finset.mem_univ a) ha)]
    simp [X]
  have hEX1 : ∀ a : J, (∫ z, X a z ∂vecGaussian J) = 1 := by
    intro a
    have h := integral_vecGaussian_normSq_prod (J := J) (fun j => if j = a then 1 else 0)
      (fun j => by by_cases hj : j = a <;> simp [hj])
    simp_rw [hprod1 a] at h
    rw [h, Finset.prod_eq_single a (fun j _ hj => by simp [hj]) (fun ha => absurd (Finset.mem_univ a) ha)]
    simp
  have hEX2 : ∀ a b : J, (∫ z, X a z * X b z ∂vecGaussian J) = 1 + δ a b := by
    intro a b
    let k : J → ℕ := fun j => (if j = a then 1 else 0) + (if j = b then 1 else 0)
    have hk : ∀ j, k j ≤ 4 := fun j => by dsimp [k]; split_ifs <;> omega
    have h := integral_vecGaussian_normSq_prod (J := J) k hk
    have hprod : (fun z : EuclideanSpace ℂ J => ∏ j : J, (Complex.normSq (z j)) ^ (k j)) =
        fun z => X a z * X b z := by
      ext z; simp only [k, pow_add, Finset.prod_mul_distrib, hprod1]
    rw [hprod] at h; rw [h]
    by_cases hab : a = b
    · subst hab
      rw [Finset.prod_eq_single a (fun j _ hj => by simp [k, hj]) (fun ha => absurd (Finset.mem_univ a) ha)]
      simp [k, δ]; norm_num
    · rw [Finset.prod_eq_mul a b hab (fun j _ hj => by simp [k, hj.1, hj.2])
        (fun ha => absurd (Finset.mem_univ a) ha) (fun hb => absurd (Finset.mem_univ b) hb)]
      simp [k, δ, hab, Ne.symm hab]
  have hEX3 : ∀ a b c : J,
      (∫ z, X a z * X b z * X c z ∂vecGaussian J) =
        1 + δ a b + δ a c + δ b c + 2 * (δ a b * δ b c) := by
    intro a b c
    let k : J → ℕ := fun j => (if j = a then 1 else 0) + (if j = b then 1 else 0) + (if j = c then 1 else 0)
    have hk : ∀ j, k j ≤ 4 := fun j => by dsimp [k]; split_ifs <;> omega
    have h := integral_vecGaussian_normSq_prod (J := J) k hk
    have hprod : (fun z : EuclideanSpace ℂ J => ∏ j : J, (Complex.normSq (z j)) ^ (k j)) =
        fun z => X a z * X b z * X c z := by
      ext z; simp only [k, pow_add, Finset.prod_mul_distrib, hprod1]
    rw [hprod] at h; rw [h]
    have hsub : (∏ j : J, ((k j).factorial : ℝ)) = ∏ j ∈ ({a, b, c} : Finset J), ((k j).factorial : ℝ) := by
      symm; refine Finset.prod_subset (Finset.subset_univ _) fun j _ hj => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      simp [k, hj.1, hj.2.1, hj.2.2]
    rw [hsub]
    by_cases hab : a = b
    · subst hab
      by_cases hac : a = c
      · subst hac
        have hs : ({a, a, a} : Finset J) = {a} := by ext x; simp
        rw [hs, Finset.prod_singleton]; simp [k, δ, Nat.factorial]; norm_num
      · have hs : ({a, a, c} : Finset J) = {a, c} := by ext x; simp
        rw [hs, Finset.prod_pair hac]; simp [k, δ, hac, Ne.symm hac]; norm_num
    · by_cases hac : a = c
      · subst hac
        have hs : ({a, b, a} : Finset J) = {a, b} := by ext x; simp [or_comm]
        rw [hs, Finset.prod_pair hab]; simp [k, δ, hab, Ne.symm hab]; norm_num
      · by_cases hbc : b = c
        · subst hbc
          have hs : ({a, b, b} : Finset J) = {a, b} := by ext x; simp
          rw [hs, Finset.prod_pair hab]; simp [k, δ, hab, Ne.symm hab]; norm_num
        · rw [Finset.prod_insert (by simp [hab, hac]), Finset.prod_pair hbc]
          simp [k, δ, hab, hac, hbc, Ne.symm hab, Ne.symm hac, Ne.symm hbc]
  have hEX4 : ∀ a b c d : J,
      (∫ z, X a z * X b z * X c z * X d z ∂vecGaussian J) =
        1 + (δ a b + δ a c + δ a d + δ b c + δ b d + δ c d) +
        (δ a b * δ c d + δ a c * δ b d + δ a d * δ b c) +
        2 * (δ a b * δ b c + δ a b * δ b d + δ a c * δ c d + δ b c * δ c d) +
        6 * (δ a b * δ b c * δ c d) := by
    intro a b c d
    let k : J → ℕ := fun j =>
      (if j = a then 1 else 0) + (if j = b then 1 else 0) +
      (if j = c then 1 else 0) + (if j = d then 1 else 0)
    have hk : ∀ j, k j ≤ 4 := fun j => by dsimp [k]; split_ifs <;> omega
    have h := integral_vecGaussian_normSq_prod (J := J) k hk
    have hprod : (fun z : EuclideanSpace ℂ J => ∏ j : J, (Complex.normSq (z j)) ^ (k j)) =
        fun z => X a z * X b z * X c z * X d z := by
      ext z; simp only [k, pow_add, Finset.prod_mul_distrib, hprod1]
    rw [hprod] at h; rw [h]
    have hsub : (∏ j : J, ((k j).factorial : ℝ)) = ∏ j ∈ ({a, b, c, d} : Finset J), ((k j).factorial : ℝ) := by
      symm; refine Finset.prod_subset (Finset.subset_univ _) fun j _ hj => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      simp [k, hj.1, hj.2.1, hj.2.2.1, hj.2.2.2]
    rw [hsub]
    -- Fast partition reduction of `∏_{j ∈ {a,b,c,d}} (k j)!` (15 partition shapes, no 64-way explosion!)
    have h4_eq : ∀ (x y z w : J),
        let k' : J → ℕ := fun j =>
          (if j = x then 1 else 0) + (if j = y then 1 else 0) +
          (if j = z then 1 else 0) + (if j = w then 1 else 0)
        (∏ j ∈ ({x, y, z, w} : Finset J), ((k' j).factorial : ℝ)) =
          1 + (δ x y + δ x z + δ x w + δ y z + δ y w + δ z w) +
          (δ x y * δ z w + δ x z * δ y w + δ x w * δ y z) +
          2 * (δ x y * δ y z + δ x y * δ y w + δ x z * δ z w + δ y z * δ z w) +
          6 * (δ x y * δ y z * δ z w) := by
      intro x y z w k'
      by_cases hxy : x = y
      · subst hxy
        by_cases hxz : x = z
        · subst hxz
          by_cases hxw : x = w
          · subst hxw
            have hs : ({x, x, x, x} : Finset J) = {x} := by ext t; simp
            rw [hs, Finset.prod_singleton]; simp [k', δ, Nat.factorial]; norm_num
          · have hs : ({x, x, x, w} : Finset J) = {x, w} := by ext t; simp
            rw [hs, Finset.prod_pair hxw]; simp [k', δ, hxw, Ne.symm hxw, Nat.factorial]; norm_num
        · by_cases hxw : x = w
          · subst hxw
            have hs : ({x, x, z, x} : Finset J) = {x, z} := by ext t; simp [or_comm]
            rw [hs, Finset.prod_pair hxz]; simp [k', δ, hxz, Ne.symm hxz, Nat.factorial]; norm_num
          · by_cases hzw : z = w
            · subst hzw
              have hs : ({x, x, z, z} : Finset J) = {x, z} := by ext t; simp
              rw [hs, Finset.prod_pair hxz]; simp [k', δ, hxz, Ne.symm hxz]; norm_num
            · have hs : ({x, x, z, w} : Finset J) = {x, z, w} := by ext t; simp
              rw [hs, Finset.prod_insert (by simp [hxz, hxw]), Finset.prod_pair hzw]
              simp [k', δ, hxz, hxw, hzw, Ne.symm hxz, Ne.symm hxw, Ne.symm hzw]; norm_num
      · by_cases hxz : x = z
        · subst hxz
          by_cases hxw : x = w
          · subst hxw
            have hs : ({x, y, x, x} : Finset J) = {x, y} := by ext t; simp [or_comm]
            rw [hs, Finset.prod_pair hxy]; simp [k', δ, hxy, Ne.symm hxy, Nat.factorial]; norm_num
          · by_cases hyw : y = w
            · subst hyw
              have hs : ({x, y, x, y} : Finset J) = {x, y} := by ext t; simp [or_comm]
              rw [hs, Finset.prod_pair hxy]; simp [k', δ, hxy, Ne.symm hxy]; norm_num
            · have hs : ({x, y, x, w} : Finset J) = {x, y, w} := by ext t; simp [or_comm, or_left_comm]
              rw [hs, Finset.prod_insert (by simp [hxy, hxw]), Finset.prod_pair hyw]
              simp [k', δ, hxy, hxw, hyw, Ne.symm hxy, Ne.symm hxw, Ne.symm hyw]; norm_num
        · by_cases hyz : y = z
          · subst hyz
            by_cases hxw : x = w
            · subst hxw
              have hs : ({x, y, y, x} : Finset J) = {x, y} := by ext t; simp [or_comm]
              rw [hs, Finset.prod_pair hxy]; simp [k', δ, hxy, Ne.symm hxy]; norm_num
            · by_cases hyw : y = w
              · subst hyw
                have hs : ({x, y, y, y} : Finset J) = {x, y} := by ext t; simp
                rw [hs, Finset.prod_pair hxy]; simp [k', δ, hxy, Ne.symm hxy, Nat.factorial]; norm_num
              · have hs : ({x, y, y, w} : Finset J) = {x, y, w} := by ext t; simp
                rw [hs, Finset.prod_insert (by simp [hxy, hxw]), Finset.prod_pair hyw]
                simp [k', δ, hxy, hxw, hyw, Ne.symm hxy, Ne.symm hxw, Ne.symm hyw]; norm_num
          · by_cases hxw : x = w
            · subst hxw
              have hs : ({x, y, z, x} : Finset J) = {x, y, z} := by ext t; simp [or_comm, or_left_comm]
              rw [hs, Finset.prod_insert (by simp [hxy, hxz]), Finset.prod_pair hyz]
              simp [k', δ, hxy, hxz, hyz, Ne.symm hxy, Ne.symm hxz, Ne.symm hyz]; norm_num
            · by_cases hyw : y = w
              · subst hyw
                have hs : ({x, y, z, y} : Finset J) = {x, y, z} := by ext t; simp [or_comm]
                rw [hs, Finset.prod_insert (by simp [hxy, hxz]), Finset.prod_pair hyz]
                simp [k', δ, hxy, hxz, hyz, Ne.symm hxy, Ne.symm hxz, Ne.symm hyz]; norm_num
              · by_cases hzw : z = w
                · subst hzw
                  have hs : ({x, y, z, z} : Finset J) = {x, y, z} := by ext t; simp
                  rw [hs, Finset.prod_insert (by simp [hxy, hxz]), Finset.prod_pair hyz]
                  simp [k', δ, hxy, hxz, hyz, Ne.symm hxy, Ne.symm hxz, Ne.symm hyz]; norm_num
                · rw [Finset.prod_insert (by simp [hxy, hxz, hxw]),
                    Finset.prod_insert (by simp [hyz, hyw]), Finset.prod_pair hzw]
                  simp [k', δ, hxy, hxz, hxw, hyz, hyw, hzw, Ne.symm hxy, Ne.symm hxz, Ne.symm hxw,
                    Ne.symm hyz, Ne.symm hyw, Ne.symm hzw]
    exact h4_eq a b c d
  -- Integrability helpers for products of `X`
  have hIX1 : ∀ a : J, Integrable (X a) (vecGaussian J) := fun a => by
    have h := integrable_vecGaussian_normSq_prod (J := J) (fun j => if j = a then 1 else 0)
    exact h.congr (Filter.Eventually.of_forall fun z => hprod1 a z)
  have hIX2 : ∀ a b : J, Integrable (fun z => X a z * X b z) (vecGaussian J) := fun a b => by
    have h := integrable_vecGaussian_normSq_prod (J := J)
      (fun j => (if j = a then 1 else 0) + (if j = b then 1 else 0))
    refine h.congr (Filter.Eventually.of_forall fun z => ?_)
    simp only [pow_add, Finset.prod_mul_distrib, hprod1]
  have hIX3 : ∀ a b c : J, Integrable (fun z => X a z * X b z * X c z) (vecGaussian J) := fun a b c => by
    have h := integrable_vecGaussian_normSq_prod (J := J)
      (fun j => (if j = a then 1 else 0) + (if j = b then 1 else 0) + (if j = c then 1 else 0))
    refine h.congr (Filter.Eventually.of_forall fun z => ?_)
    simp only [pow_add, Finset.prod_mul_distrib, hprod1]
  have hIX4 : ∀ a b c d : J, Integrable (fun z => X a z * X b z * X c z * X d z) (vecGaussian J) :=
    fun a b c d => by
      have h := integrable_vecGaussian_normSq_prod (J := J)
        (fun j => (if j = a then 1 else 0) + (if j = b then 1 else 0) +
          (if j = c then 1 else 0) + (if j = d then 1 else 0))
      refine h.congr (Filter.Eventually.of_forall fun z => ?_)
      simp only [pow_add, Finset.prod_mul_distrib, hprod1]
  have hsum_lam : ∀ k : ℕ, ∑ j : J, lam j ^ k = ((M ^ k).trace).re := fun k => (htk k).symm
  have hM1 : M ^ 1 = M := pow_one M
  -- Now evaluate r = 1, 2, 3, 4!
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- r = 1
    rw [hred 1]
    simp_rw [pow_one]
    rw [integral_finset_sum _ fun a _ => (hIX1 a).const_mul (lam a)]
    simp_rw [integral_const_mul, hEX1, mul_one]
    simpa [hM1] using hsum_lam 1
  · -- r = 2
    rw [hred 2]
    change (∫ z, (∑ j : J, lam j * X j z) ^ 2 ∂vecGaussian J) = _
    have hexp : ∀ z : EuclideanSpace ℂ J,
        (∑ j : J, lam j * X j z) ^ 2 = ∑ p : J × J, (lam p.1 * lam p.2) * (X p.1 z * X p.2 z) := by
      intro z; rw [sq, Finset.sum_mul, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
    simp_rw [hexp]
    rw [integral_finset_sum _ fun p _ => (hIX2 p.1 p.2).const_mul _]
    simp_rw [integral_const_mul, hEX2, Fintype.sum_prod_type]
    have hcalc : (∑ a : J, ∑ b : J, lam a * lam b * (1 + δ a b)) =
        (∑ a : J, lam a) ^ 2 + ∑ a : J, lam a ^ 2 := by
      simp_rw [mul_add, mul_one, Finset.sum_add_distrib]
      congr 1
      · rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
      · refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_eq_single a]
        · simp [δ, sq]
        · intro b _ hb; simp [δ, Ne.symm hb]
        · intro ha; exact absurd (Finset.mem_univ a) ha
    rw [hcalc, ← hsum_lam 2, show (∑ a : J, lam a) = M.trace.re by simpa [hM1] using hsum_lam 1]
  · -- r = 3
    rw [hred 3]
    change (∫ z, (∑ j : J, lam j * X j z) ^ 3 ∂vecGaussian J) = _
    have hexp : ∀ z : EuclideanSpace ℂ J,
        (∑ j : J, lam j * X j z) ^ 3 =
          ∑ p : (J × J) × J, (lam p.1.1 * lam p.1.2 * lam p.2) * (X p.1.1 z * X p.1.2 z * X p.2 z) := by
      intro z
      simp only [pow_succ, pow_zero, one_mul, Finset.sum_mul, Finset.mul_sum, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun c _ => by ring
    simp_rw [hexp]
    rw [integral_finset_sum _ fun p _ => (hIX3 p.1.1 p.1.2 p.2).const_mul _]
    simp_rw [integral_const_mul, hEX3]
    simp only [Fintype.sum_prod_type]
    set S1 := ∑ a : J, lam a
    set S2 := ∑ a : J, lam a ^ 2
    set S3 := ∑ a : J, lam a ^ 3
    have h111 : (∑ a : J, ∑ b : J, ∑ c : J, lam a * lam b * lam c) = S1 ^ 3 := by
      simp only [S1, pow_succ, pow_zero, one_mul, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun c _ => by ring
    have h21_ab : (∑ a : J, ∑ b : J, ∑ c : J, lam a * lam b * lam c * δ a b) = S1 * S2 := by
      have h : ∀ a : J, (∑ b : J, ∑ c : J, lam a * lam b * lam c * δ a b) = lam a ^ 2 * S1 := by
        intro a
        rw [Finset.sum_eq_single a]
        · simp only [δ, ↓reduceIte, mul_one, S1, Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ => by ring
        · intro b _ hb; simp [δ, Ne.symm hb]
        · intro ha; exact absurd (Finset.mem_univ a) ha
      simp_rw [h, ← Finset.sum_mul, mul_comm]; rfl
    have h21_ac : (∑ a : J, ∑ b : J, ∑ c : J, lam a * lam b * lam c * δ a c) = S1 * S2 := by
      have h : ∀ a b : J, (∑ c : J, lam a * lam b * lam c * δ a c) = lam a ^ 2 * lam b := by
        intro a b; rw [Finset.sum_eq_single a]
        · simp [δ]; ring
        · intro c _ hc; simp [δ, Ne.symm hc]
        · intro ha; exact absurd (Finset.mem_univ a) ha
      simp_rw [h, ← Finset.mul_sum, ← Finset.sum_mul, mul_comm]; rfl
    have h21_bc : (∑ a : J, ∑ b : J, ∑ c : J, lam a * lam b * lam c * δ b c) = S1 * S2 := by
      have h : ∀ a b : J, (∑ c : J, lam a * lam b * lam c * δ b c) = lam a * lam b ^ 2 := by
        intro a b; rw [Finset.sum_eq_single b]
        · simp [δ]; ring
        · intro c _ hc; simp [δ, Ne.symm hc]
        · intro hb; exact absurd (Finset.mem_univ b) hb
      simp_rw [h, ← Finset.mul_sum, ← Finset.sum_mul]; rfl
    have h3 : (∑ a : J, ∑ b : J, ∑ c : J, lam a * lam b * lam c * (δ a b * δ b c)) = S3 := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single a]
        · simp [δ]; ring
        · intro c _ hc; simp [δ, Ne.symm hc]
        · intro ha; exact absurd (Finset.mem_univ a) ha
      · intro b _ hb; simp [δ, Ne.symm hb]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    have hsplit : (∑ a : J, ∑ b : J, ∑ c : J,
        lam a * lam b * lam c * (1 + δ a b + δ a c + δ b c + 2 * (δ a b * δ b c))) =
        (∑ a : J, ∑ b : J, ∑ c : J, lam a * lam b * lam c) +
        (∑ a : J, ∑ b : J, ∑ c : J, lam a * lam b * lam c * δ a b) +
        (∑ a : J, ∑ b : J, ∑ c : J, lam a * lam b * lam c * δ a c) +
        (∑ a : J, ∑ b : J, ∑ c : J, lam a * lam b * lam c * δ b c) +
        2 * (∑ a : J, ∑ b : J, ∑ c : J, lam a * lam b * lam c * (δ a b * δ b c)) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun c _ => by ring
    rw [hsplit, h111, h21_ab, h21_ac, h21_bc, h3]
    have hs1 : S1 = M.trace.re := by simpa [S1, hM1] using hsum_lam 1
    have hs2 : S2 = (M ^ 2).trace.re := hsum_lam 2
    have hs3 : S3 = (M ^ 3).trace.re := hsum_lam 3
    rw [hs1, hs2, hs3]; ring
  · -- r = 4
    rw [hred 4]
    change (∫ z, (∑ j : J, lam j * X j z) ^ 4 ∂vecGaussian J) = _
    have hexp : ∀ z : EuclideanSpace ℂ J,
        (∑ j : J, lam j * X j z) ^ 4 =
          ∑ p : (J × J) × (J × J),
            (lam p.1.1 * lam p.1.2 * lam p.2.1 * lam p.2.2) *
              (X p.1.1 z * X p.1.2 z * X p.2.1 z * X p.2.2 z) := by
      intro z
      simp only [pow_succ, pow_zero, one_mul, Finset.sum_mul, Finset.mul_sum, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring
    simp_rw [hexp]
    rw [integral_finset_sum _ fun p _ => (hIX4 p.1.1 p.1.2 p.2.1 p.2.2).const_mul _]
    simp_rw [integral_const_mul, hEX4]
    simp only [Fintype.sum_prod_type]
    set S1 := ∑ a : J, lam a
    set S2 := ∑ a : J, lam a ^ 2
    set S3 := ∑ a : J, lam a ^ 3
    set S4 := ∑ a : J, lam a ^ 4
    -- Each of the 15 monomial contraction sums reduces immediately!
    have h_all : ∀ a b c d : J,
        lam a * lam b * lam c * lam d *
          (1 + (δ a b + δ a c + δ a d + δ b c + δ b d + δ c d) +
            (δ a b * δ c d + δ a c * δ b d + δ a d * δ b c) +
            2 * (δ a b * δ b c + δ a b * δ b d + δ a c * δ c d + δ b c * δ c d) +
            6 * (δ a b * δ b c * δ c d)) =
        lam a * lam b * lam c * lam d +
        (lam a * lam b * lam c * lam d * δ a b + lam a * lam b * lam c * lam d * δ a c +
         lam a * lam b * lam c * lam d * δ a d + lam a * lam b * lam c * lam d * δ b c +
         lam a * lam b * lam c * lam d * δ b d + lam a * lam b * lam c * lam d * δ c d) +
        (lam a * lam b * lam c * lam d * (δ a b * δ c d) +
         lam a * lam b * lam c * lam d * (δ a c * δ b d) +
         lam a * lam b * lam c * lam d * (δ a d * δ b c)) +
        2 * (lam a * lam b * lam c * lam d * (δ a b * δ b c) +
             lam a * lam b * lam c * lam d * (δ a b * δ b d) +
             lam a * lam b * lam c * lam d * (δ a c * δ c d) +
             lam a * lam b * lam c * lam d * (δ b c * δ c d)) +
        6 * (lam a * lam b * lam c * lam d * (δ a b * δ b c * δ c d)) := fun _ _ _ _ => by ring
    simp_rw [h_all, Finset.sum_add_distrib]
    have hmul2 : ∀ f : J → J → J → J → ℝ,
        (∑ a : J, ∑ b : J, ∑ c : J, ∑ d : J, 2 * f a b c d) =
          2 * ∑ a : J, ∑ b : J, ∑ c : J, ∑ d : J, f a b c d := fun f => by
      simp only [Finset.mul_sum]
    have hmul6 : ∀ f : J → J → J → J → ℝ,
        (∑ a : J, ∑ b : J, ∑ c : J, ∑ d : J, 6 * f a b c d) =
          6 * ∑ a : J, ∑ b : J, ∑ c : J, ∑ d : J, f a b c d := fun f => by
      simp only [Finset.mul_sum]
    rw [hmul2, hmul6]
    simp_rw [Finset.sum_add_distrib]
    have h1 : (∑ a : J, ∑ b : J, ∑ c : J, ∑ d : J, lam a * lam b * lam c * lam d) = S1 ^ 4 := by
      simp only [S1, pow_succ, pow_zero, one_mul, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring
    have h_pair : ∀ (f : J → J → J → J → ℝ),
        (∑ a : J, ∑ b : J, ∑ c : J, ∑ d : J, lam a * lam b * lam c * lam d * δ a b) = S1 ^ 2 * S2 := by
      intro _
      have hinner : ∀ a : J, (∑ b : J, ∑ c : J, ∑ d : J, lam a * lam b * lam c * lam d * δ a b) =
          lam a ^ 2 * S1 ^ 2 := by
        intro a; rw [Finset.sum_eq_single a]
        · simp only [δ, ↓reduceIte, mul_one, S1, sq, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring
        · intro b _ hb; simp [δ, Ne.symm hb]
        · intro ha; exact absurd (Finset.mem_univ a) ha
      simp_rw [hinner, ← Finset.sum_mul, mul_comm]; rfl
    have hab : (∑ a : J, ∑ b : J, ∑ c : J, ∑ d : J, lam a * lam b * lam c * lam d * δ a b) = S1 ^ 2 * S2 :=
      h_pair (fun _ _ _ _ => 0)
    have hac : (∑ a : J, ∑ b : J, ∑ c : J, ∑ d : J, lam a * lam b * lam c * lam d * δ a c) = S1 ^ 2 * S2 := by
      rw [← hab]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ =>
        Finset.sum_congr rfl fun d _ => by ring
    have had : (∑ a : J, ∑ b : J, ∑ c : J, ∑ d : J, lam a * lam b * lam c * lam d * δ a d) = S1 ^ 2 * S2 := by
      rw [← hac]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring
    have hbc : (∑ a : J, ∑ b : J, ∑ c : J, ∑ d : J, lam a * lam b * lam c * lam d * δ b c) = S1 ^ 2 * S2 := by
      rw [← hab, Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ =>
        Finset.sum_congr rfl fun d _ => by ring
    have hbd : (∑ a : J, ∑ b : J, ∑ c : J, ∑ d : J, lam a * lam b * lam c * lam d * δ b d) = S1 ^ 2 * S2 := by
      rw [← hbc]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring
    have hcd : (∑ a : J, ∑ b : J, ∑ c : J, ∑ d : J, lam a * lam b * lam c * lam d * δ c d) = S1 ^ 2 * S2 := by
      rw [← hbd]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ =>
        Finset.sum_congr rfl fun d _ => by ring
    have hab_cd : (∑ a : J, ∑ b : J, ∑ c : J, ∑ d : J, lam a * lam b * lam c * lam d * (δ a b * δ c d)) = S2 ^ 2 := by
      have hinner : ∀ a : J, (∑ b : J, ∑ c : J, ∑ d : J, lam a * lam b * lam c * lam d * (δ a b * δ c d)) =
          lam a ^ 2 * S2 := by
        intro a; rw [Finset.sum_eq_single a]
        · have hc : ∀ c : J, (∑ d : J, lam a * lam a * lam c * lam d * (δ a a * δ c d)) = lam a ^ 2 * lam c ^ 2 := by
            intro c; rw [Finset.sum_eq_single c]
            · simp [δ]; ring
            · intro d _ hd; simp [δ, Ne.symm hd]
            · intro hc; exact absurd (Finset.mem_univ c) hc
          simp_rw [hc, ← Finset.mul_sum]; rfl
        · intro b _ hb; simp [δ, Ne.symm hb]
        · intro ha; exact absurd (Finset.mem_univ a) ha
      simp_rw [hinner, ← Finset.sum_mul]
      rw [sq]
    have hac_bd : (∑ a : J, ∑ b : J, ∑ c : J, ∑ d : J, lam a * lam b * lam c * lam d * (δ a c * δ b d)) = S2 ^ 2 := by
      rw [← hab_cd]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ =>
        Finset.sum_congr rfl fun d _ => by ring
    have had_bc : (∑ a : J, ∑ b : J, ∑ c : J, ∑ d : J, lam a * lam b * lam c * lam d * (δ a d * δ b c)) = S2 ^ 2 := by
      rw [← hac_bd]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring
    have habc : (∑ a : J, ∑ b : J, ∑ c : J, ∑ d : J, lam a * lam b * lam c * lam d * (δ a b * δ b c)) = S1 * S3 := by
      have hinner : ∀ a : J, (∑ b : J, ∑ c : J, ∑ d : J, lam a * lam b * lam c * lam d * (δ a b * δ b c)) =
          lam a ^ 3 * S1 := by
        intro a; rw [Finset.sum_eq_single a]
        · rw [Finset.sum_eq_single a]
          · simp only [δ, ↓reduceIte, mul_one, S1, Finset.mul_sum]
            refine Finset.sum_congr rfl fun d _ => by ring
          · intro c _ hc; simp [δ, Ne.symm hc]
          · intro ha; exact absurd (Finset.mem_univ a) ha
        · intro b _ hb; simp [δ, Ne.symm hb]
        · intro ha; exact absurd (Finset.mem_univ a) ha
      simp_rw [hinner, ← Finset.sum_mul, mul_comm]; rfl
    have habd : (∑ a : J, ∑ b : J, ∑ c : J, ∑ d : J, lam a * lam b * lam c * lam d * (δ a b * δ b d)) = S1 * S3 := by
      rw [← habc]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring
    have hacd : (∑ a : J, ∑ b : J, ∑ c : J, ∑ d : J, lam a * lam b * lam c * lam d * (δ a c * δ c d)) = S1 * S3 := by
      rw [← habd]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ =>
        Finset.sum_congr rfl fun d _ => by ring
    have hbcd : (∑ a : J, ∑ b : J, ∑ c : J, ∑ d : J, lam a * lam b * lam c * lam d * (δ b c * δ c d)) = S1 * S3 := by
      rw [← hacd, Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ =>
        Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring
    have habcd : (∑ a : J, ∑ b : J, ∑ c : J, ∑ d : J, lam a * lam b * lam c * lam d * (δ a b * δ b c * δ c d)) = S4 := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single a]
        · rw [Finset.sum_eq_single a]
          · simp [δ]; ring
          · intro d _ hd; simp [δ, Ne.symm hd]
          · intro ha; exact absurd (Finset.mem_univ a) ha
        · intro c _ hc; simp [δ, Ne.symm hc]
        · intro ha; exact absurd (Finset.mem_univ a) ha
      · intro b _ hb; simp [δ, Ne.symm hb]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    rw [h1, hab, hac, had, hbc, hbd, hcd, hab_cd, hac_bd, had_bc, habc, habd, hacd, hbcd, habcd]
    have hs1 : S1 = M.trace.re := by simpa [S1, hM1] using hsum_lam 1
    have hs2 : S2 = (M ^ 2).trace.re := hsum_lam 2
    have hs3 : S3 = (M ^ 3).trace.re := hsum_lam 3
    have hs4 : S4 = (M ^ 4).trace.re := hsum_lam 4
    rw [hs1, hs2, hs3, hs4]; ring

/-- Exact radial norm moments `E[‖z‖^{2r}]` (`r = 1, 2, 3, 4`) under `vecGaussian J`. -/
theorem vecGaussian_norm_moments {J : Type*} [Fintype J] [DecidableEq J] :
    let m : ℝ := (Fintype.card J : ℝ)
    (∫ z : EuclideanSpace ℂ J, ‖z‖ ^ 2 ∂vecGaussian J) = m ∧
    (∫ z : EuclideanSpace ℂ J, ‖z‖ ^ 4 ∂vecGaussian J) = m * (m + 1) ∧
    (∫ z : EuclideanSpace ℂ J, ‖z‖ ^ 6 ∂vecGaussian J) = m * (m + 1) * (m + 2) ∧
    (∫ z : EuclideanSpace ℂ J, ‖z‖ ^ 8 ∂vecGaussian J) = m * (m + 1) * (m + 2) * (m + 3) := by
  dsimp only
  have h1 : ∀ z : EuclideanSpace ℂ J, hermQuadForm (1 : Matrix J J ℂ) z = ‖z‖ ^ 2 := by
    intro z
    unfold hermQuadForm
    rw [Matrix.one_mulVec, dotProduct, Complex.re_sum, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Pi.star_apply, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hm := vecGaussian_hermQuadForm_moments (J := J) (1 : Matrix J J ℂ) Matrix.isHermitian_one
  have htr : ((1 : Matrix J J ℂ).trace).re = (Fintype.card J : ℝ) := by simp [Matrix.trace_one]
  simp only [one_pow, htr, h1, ← pow_mul] at hm
  refine ⟨by simpa using hm.1, by linarith [hm.2.1], by linarith [hm.2.2.1], by linarith [hm.2.2.2]⟩

/-- Helper: given any unit vector `v ∈ EuclideanSpace ℂ J`, there exists `V ∈ U(J)` whose
`j₀`-th column equals `v`. -/
private theorem exists_unitary_with_column {J : Type*} [Fintype J] [DecidableEq J]
    (j₀ : J) (v : EuclideanSpace ℂ J) (hv : ‖v‖ = 1) :
    ∃ V : Matrix.unitaryGroup J ℂ, ∀ i, V.val i j₀ = v i := by
  let e : Unit ↪ J := ⟨fun _ => j₀, fun _ _ _ => Subsingleton.elim _ _⟩
  have ho : Orthonormal ℂ (fun _ : Unit => v) := by
    rw [orthonormal_iff_ite]
    intro a b; have : a = b := Subsingleton.elim _ _; simp [this, hv]
  obtain ⟨basis, hbasis⟩ := bohr_extend_register_basis e (fun _ => v) ho
  let M : Matrix J J ℂ := fun i l => basis l i
  have hm : Mᴴ * M = 1 := by
    ext i l
    have h := (orthonormal_iff_ite.mp basis.orthonormal) i l
    rw [Matrix.mul_apply, Matrix.one_apply]
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct] at h
    convert h using 1
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Matrix.conjTranspose_apply, mul_comm]; rfl
  exact ⟨⟨M, Matrix.mem_unitaryGroup_iff'.mpr hm⟩, fun i =>
    congrArg (fun x : EuclideanSpace ℂ J => x i) (hbasis ())⟩

local instance {J : Type*} [Fintype J] [DecidableEq J] :
    MeasurableSpace (Matrix J J ℂ) := borel _
local instance {J : Type*} [Fintype J] [DecidableEq J] :
    BorelSpace (Matrix J J ℂ) := ⟨rfl⟩
local instance {J : Type*} [Fintype J] [DecidableEq J] :
    CompactSpace (Matrix.unitaryGroup J ℂ) := matrixUnitary_compact
local instance {J : Type*} [Fintype J] [DecidableEq J] :
    IsProbabilityMeasure (frameHaar (I := J)) := isProbabilityMeasure_frameHaar
local instance {J : Type*} [Fintype J] [DecidableEq J] :
    Measure.IsHaarMeasure (frameHaar (I := J)) := by unfold frameHaar; infer_instance

/-- Right-invariance of `frameHaar (I := J)` for Bochner integrals. -/
theorem frameHaar_integral_mul_right {J : Type*} [Fintype J] [DecidableEq J]
    (f : Matrix.unitaryGroup J ℂ → ℝ) (V : Matrix.unitaryGroup J ℂ) :
    (∫ U, f (U * V) ∂frameHaar (I := J)) = ∫ U, f U ∂frameHaar (I := J) := by
  let μ := frameHaar (I := J)
  let ν := μ.map (fun U : Matrix.unitaryGroup J ℂ => U * V)
  haveI : Measure.IsHaarMeasure ν := Measure.isHaarMeasure_map_mul_right μ V
  haveI : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map (measurable_mul_const V).aemeasurable
  have hm : ν = μ := Measure.isHaarMeasure_eq_of_isProbabilityMeasure ν μ
  exact (⟨(MeasurableEquiv.mulRight V).measurable, hm⟩ :
    MeasurePreserving (MeasurableEquiv.mulRight V) μ μ).integral_comp' f

/-- Left-invariance of `frameHaar (I := J)` for Bochner integrals. -/
theorem frameHaar_integral_mul_left {J : Type*} [Fintype J] [DecidableEq J]
    (f : Matrix.unitaryGroup J ℂ → ℝ) (V : Matrix.unitaryGroup J ℂ) :
    (∫ U, f (V * U) ∂frameHaar (I := J)) = ∫ U, f U ∂frameHaar (I := J) :=
  MeasureTheory.integral_mul_left_eq_self f V

/-- **Fubini Polar-Ratio Lemma** connecting `vecGaussian J` and `frameHaar (I := J)`:
for ANY continuous homogeneous degree-`2r` (`r ≥ 1`) function `P : EuclideanSpace ℂ J → ℝ`
with `|P z| ≤ C * ‖z‖^(2r)`,
`∫ z, P z ∂vecGaussian J = (∫ z, ‖z‖^(2r) ∂vecGaussian J) * (∫ U, P (U e_{j₀}) ∂frameHaar)`. -/
theorem vecGaussian_eq_radial_mul_frameHaar
    {J : Type*} [Fintype J] [DecidableEq J]
    (j₀ : J) (r : ℕ) (hr : 1 ≤ r) (C : ℝ) (P : EuclideanSpace ℂ J → ℝ)
    (hP_cont : Continuous P)
    (hP_hom : ∀ (c : ℝ), 0 ≤ c → ∀ z, P (c • z) = c ^ (2 * r) * P z)
    (hP_bound : ∀ z, |P z| ≤ C * ‖z‖ ^ (2 * r)) :
    (∫ z, P z ∂vecGaussian J) =
      (∫ z : EuclideanSpace ℂ J, ‖z‖ ^ (2 * r) ∂vecGaussian J) *
      (∫ U : Matrix.unitaryGroup J ℂ,
        P (vecUnitaryIsometry U (EuclideanSpace.single j₀ (1 : ℂ))) ∂frameHaar (I := J)) := by
  let μ := vecGaussian J
  let ν := frameHaar (I := J)
  have hP_int_prod : Integrable (fun p : Matrix.unitaryGroup J ℂ × EuclideanSpace ℂ J =>
      P (vecUnitaryIsometry p.1 p.2)) (ν.prod μ) := by
    have hcont : Continuous (fun p : Matrix.unitaryGroup J ℂ × EuclideanSpace ℂ J =>
        P (vecUnitaryIsometry p.1 p.2)) := by
      refine hP_cont.comp ?_
      apply (PiLp.continuous_toLp 2 _).comp
      apply continuous_pi; intro i
      change Continuous (fun p : Matrix.unitaryGroup J ℂ × EuclideanSpace ℂ J =>
        ∑ j : J, p.1.val i j * p.2 j)
      refine continuous_finset_sum _ fun j _ => ?_
      exact ((continuous_subtype_val.comp continuous_fst).matrix_elem i j).mul
        ((PiLp.continuous_apply 2 _ j).comp continuous_snd)
    have hdom : Integrable (fun p : Matrix.unitaryGroup J ℂ × EuclideanSpace ℂ J =>
        |C| * ‖p.2‖ ^ (2 * r)) (ν.prod μ) := by
      have h1 : Integrable (fun _ : Matrix.unitaryGroup J ℂ => (1 : ℝ)) ν := integrable_const 1
      have h2 : Integrable (fun z : EuclideanSpace ℂ J => |C| * ‖z‖ ^ (2 * r)) μ :=
        (integrable_vecGaussian_norm_pow (J := J) r).const_mul |C|
      simpa using h1.mul_prod h2
    refine hdom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs]
    have hb := hP_bound (vecUnitaryIsometry p.1 p.2)
    rw [(vecUnitaryIsometry p.1).norm_map] at hb
    exact hb.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
  have h1 : (∫ z, P z ∂μ) = ∫ U, (∫ z, P (vecUnitaryIsometry U z) ∂μ) ∂ν := by
    have hconst : ∀ U : Matrix.unitaryGroup J ℂ,
        (∫ z, P (vecUnitaryIsometry U z) ∂μ) = ∫ z, P z ∂μ := fun U =>
      (measurePreserving_vecUnitaryIsometry U).integral_comp
        (vecUnitaryIsometry U).toHomeomorph.measurableEmbedding P
    simp_rw [hconst, integral_const, probReal_univ, one_smul]
  rw [h1, MeasureTheory.integral_integral_swap hP_int_prod]
  have hinner : ∀ z : EuclideanSpace ℂ J,
      (∫ U, P (vecUnitaryIsometry U z) ∂ν) =
        ‖z‖ ^ (2 * r) * (∫ U, P (vecUnitaryIsometry U (EuclideanSpace.single j₀ (1 : ℂ))) ∂ν) := by
    intro z
    by_cases hz : z = 0
    · subst hz
      have h0 : P 0 = 0 := by
        have h := hP_hom 0 le_rfl 0
        rw [zero_smul, zero_pow (by omega : 2 * r ≠ 0), zero_mul] at h
        exact h
      have hz0 : ∀ U : Matrix.unitaryGroup J ℂ, vecUnitaryIsometry U 0 = 0 := fun U =>
        (vecUnitaryIsometry U).map_zero
      simp only [hz0, h0, integral_zero, norm_zero, zero_pow (by omega : 2 * r ≠ 0), zero_mul]
    · have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz
      let v : EuclideanSpace ℂ J := ‖z‖⁻¹ • z
      have hv : ‖v‖ = 1 := by
        dsimp [v]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hzn), inv_mul_cancel₀ hzn.ne']
      obtain ⟨V, hV⟩ := exists_unitary_with_column j₀ v hv
      have hVe : vecUnitaryIsometry V (EuclideanSpace.single j₀ (1 : ℂ)) = v := by
        ext i
        change (V.val *ᵥ (EuclideanSpace.single j₀ (1 : ℂ)).ofLp) i = v i
        rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single j₀]
        · simp [EuclideanSpace.single_apply, hV]
        · intro k _ hk; simp [hk]
        · intro h; exact absurd (Finset.mem_univ j₀) h
      have hUz : ∀ U : Matrix.unitaryGroup J ℂ,
          vecUnitaryIsometry U z = ‖z‖ • vecUnitaryIsometry (U * V) (EuclideanSpace.single j₀ (1 : ℂ)) := by
        intro U
        have hz_eq : z = ‖z‖ • v := by
          dsimp [v]; rw [smul_smul, mul_inv_cancel₀ hzn.ne', one_smul]
        conv_lhs => rw [hz_eq, map_smul, ← hVe]
        congr 1
        ext i
        change (U.val *ᵥ (V.val *ᵥ (EuclideanSpace.single j₀ (1 : ℂ)).ofLp)) i =
          ((U * V).val *ᵥ (EuclideanSpace.single j₀ (1 : ℂ)).ofLp) i
        rw [Matrix.mulVec_mulVec]; rfl
      simp_rw [hUz, hP_hom ‖z‖ (norm_nonneg z), integral_const_mul]
      rw [frameHaar_integral_mul_right (fun U => P (vecUnitaryIsometry U (EuclideanSpace.single j₀ (1 : ℂ)))) V]
  rw [integral_congr_ae (Filter.Eventually.of_forall hinner), integral_mul_const]

/-- **Exact 1-Column Haar Moments (`r = 1, 2, 3, 4`) on `frameHaar (I := J)`**:
for ANY nonempty finite `J`, ANY index `j₀ : J`, and ANY Hermitian matrix `M : Matrix J J ℂ`,
the moments of `U ↦ Re((Uᴴ M U)_{j₀, j₀})` under `frameHaar (I := J)` equal the exact Weingarten
rational functions of `t_k = Re(Tr(M^k))` and `m = |J|`. -/
theorem frameHaar_col_hermitian_moments
    {J : Type*} [Fintype J] [DecidableEq J] [Nonempty J]
    (j₀ : J) (M : Matrix J J ℂ) (hM : M.IsHermitian) :
    let m : ℝ := (Fintype.card J : ℝ)
    let t1 : ℝ := M.trace.re
    let t2 : ℝ := (M ^ 2).trace.re
    let t3 : ℝ := (M ^ 3).trace.re
    let t4 : ℝ := (M ^ 4).trace.re
    (∫ U : Matrix.unitaryGroup J ℂ, ((U.valᴴ * M * U.val) j₀ j₀).re ^ 1 ∂frameHaar (I := J)) =
      t1 / m ∧
    (∫ U : Matrix.unitaryGroup J ℂ, ((U.valᴴ * M * U.val) j₀ j₀).re ^ 2 ∂frameHaar (I := J)) =
      (t1 ^ 2 + t2) / (m * (m + 1)) ∧
    (∫ U : Matrix.unitaryGroup J ℂ, ((U.valᴴ * M * U.val) j₀ j₀).re ^ 3 ∂frameHaar (I := J)) =
      (t1 ^ 3 + 3 * t1 * t2 + 2 * t3) / (m * (m + 1) * (m + 2)) ∧
    (∫ U : Matrix.unitaryGroup J ℂ, ((U.valᴴ * M * U.val) j₀ j₀).re ^ 4 ∂frameHaar (I := J)) =
      (t1 ^ 4 + 6 * t1 ^ 2 * t2 + 3 * t2 ^ 2 + 8 * t1 * t3 + 6 * t4) /
        (m * (m + 1) * (m + 2) * (m + 3)) := by
  dsimp only
  have hm_pos : (0 : ℝ) < (Fintype.card J : ℝ) := by exact_mod_cast Fintype.card_pos (α := J)
  have hcol : ∀ U : Matrix.unitaryGroup J ℂ,
      hermQuadForm M (vecUnitaryIsometry U (EuclideanSpace.single j₀ (1 : ℂ))) =
        ((U.valᴴ * M * U.val) j₀ j₀).re := by
    intro U
    unfold hermQuadForm
    congr 1
    change star (U.val *ᵥ (EuclideanSpace.single j₀ (1 : ℂ)).ofLp) ⬝ᵥ
      (M *ᵥ (U.val *ᵥ (EuclideanSpace.single j₀ (1 : ℂ)).ofLp)) = (U.valᴴ * M * U.val) j₀ j₀
    rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
      Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul]
    rw [dotProduct, Finset.sum_eq_single j₀]
    · rw [Matrix.vecMul, dotProduct, Finset.sum_eq_single j₀]
      · simp [EuclideanSpace.single_apply]
      · intro k _ hk; simp [hk]
      · intro h; exact absurd (Finset.mem_univ j₀) h
    · intro k _ hk; simp [EuclideanSpace.single_apply, hk]
    · intro h; exact absurd (Finset.mem_univ j₀) h
  have hhom : ∀ (r : ℕ) (c : ℝ), 0 ≤ c → ∀ z : EuclideanSpace ℂ J,
      (hermQuadForm M (c • z)) ^ r = c ^ (2 * r) * (hermQuadForm M z) ^ r := by
    intro r c _ z
    have h1 : hermQuadForm M (c • z) = c ^ 2 * hermQuadForm M z := by
      unfold hermQuadForm
      have hsm : (c • z).ofLp = (c : ℂ) • z.ofLp := by ext i; simp [Complex.real_smul]
      rw [hsm, star_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        smul_eq_mul, Complex.star_def, Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul,
        ← sq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [h1, mul_pow, ← pow_mul]
  have hbd : ∀ (r : ℕ) (z : EuclideanSpace ℂ J), |(hermQuadForm M z) ^ r| ≤ ‖M‖ ^ r * ‖z‖ ^ (2 * r) := by
    intro r z
    rw [abs_pow, pow_mul, ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hermQuadForm_norm_le M z) r
  have hg := vecGaussian_hermQuadForm_moments M hM
  have hr := vecGaussian_norm_moments (J := J)
  have hratio : ∀ (r : ℕ), 1 ≤ r →
      (∫ z, (hermQuadForm M z) ^ r ∂vecGaussian J) =
        (∫ z : EuclideanSpace ℂ J, ‖z‖ ^ (2 * r) ∂vecGaussian J) *
        (∫ U : Matrix.unitaryGroup J ℂ, ((U.valᴴ * M * U.val) j₀ j₀).re ^ r ∂frameHaar (I := J)) := by
    intro r hr1
    have h := vecGaussian_eq_radial_mul_frameHaar j₀ r hr1 (‖M‖ ^ r)
      (fun z => (hermQuadForm M z) ^ r) ((hermQuadForm_continuous M).pow r) (hhom r) (hbd r)
    simpa only [hcol] using h
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := hratio 1 (by decide)
    rw [hg.1, hr.1] at h
    exact (eq_div_iff hm_pos.ne').mpr (by linarith)
  · have h := hratio 2 (by decide)
    rw [hg.2.1, hr.2.1] at h
    have hd : (Fintype.card J : ℝ) * ((Fintype.card J : ℝ) + 1) ≠ 0 := by positivity
    exact (eq_div_iff hd).mpr (by linarith)
  · have h := hratio 3 (by decide)
    rw [hg.2.2.1, hr.2.2.1] at h
    have hd : (Fintype.card J : ℝ) * ((Fintype.card J : ℝ) + 1) * ((Fintype.card J : ℝ) + 2) ≠ 0 := by positivity
    exact (eq_div_iff hd).mpr (by linarith)
  · have h := hratio 4 (by decide)
    rw [hg.2.2.2, hr.2.2.2] at h
    have hd : (Fintype.card J : ℝ) * ((Fintype.card J : ℝ) + 1) * ((Fintype.card J : ℝ) + 2) *
        ((Fintype.card J : ℝ) + 3) ≠ 0 := by positivity
    exact (eq_div_iff hd).mpr (by linarith)

/-- Degree-0 Fubini polar identity: for ANY continuous bounded function `f : EuclideanSpace ℂ J → ℝ`
that is positively homogeneous of degree 0 on `z ≠ 0` (`f (c • z) = f z` for `c > 0`), its
`vecGaussian J` expectation equals its `frameHaar (I := J)` expectation on `U e_{j₀}`. -/
theorem vecGaussian_eq_frameHaar_of_degree_zero
    {J : Type*} [Fintype J] [DecidableEq J] [Nonempty J]
    (j₀ : J) (B : ℝ) (f : EuclideanSpace ℂ J → ℝ)
    (hf_meas : AEStronglyMeasurable (fun p : Matrix.unitaryGroup J ℂ × EuclideanSpace ℂ J =>
      f (vecUnitaryIsometry p.1 p.2)) ((frameHaar (I := J)).prod (vecGaussian J)))
    (hf_hom : ∀ (c : ℝ), 0 < c → ∀ z, z ≠ 0 → f (c • z) = f z)
    (hf_bound : ∀ z, |f z| ≤ B) :
    (∫ z, f z ∂vecGaussian J) =
      ∫ U : Matrix.unitaryGroup J ℂ,
        f (vecUnitaryIsometry U (EuclideanSpace.single j₀ (1 : ℂ))) ∂frameHaar (I := J) := by
  let μ := vecGaussian J
  let ν := frameHaar (I := J)
  have hf_int_prod : Integrable (fun p : Matrix.unitaryGroup J ℂ × EuclideanSpace ℂ J =>
      f (vecUnitaryIsometry p.1 p.2)) (ν.prod μ) := by
    refine (integrable_const |B|).mono' hf_meas (Filter.Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs]; exact (hf_bound _).trans (le_abs_self B)
  have h1 : (∫ z, f z ∂μ) = ∫ U, (∫ z, f (vecUnitaryIsometry U z) ∂μ) ∂ν := by
    have hconst : ∀ U : Matrix.unitaryGroup J ℂ,
        (∫ z, f (vecUnitaryIsometry U z) ∂μ) = ∫ z, f z ∂μ := fun U =>
      (measurePreserving_vecUnitaryIsometry U).integral_comp
        (vecUnitaryIsometry U).toHomeomorph.measurableEmbedding f
    simp_rw [hconst, integral_const, probReal_univ, one_smul]
  rw [h1, MeasureTheory.integral_integral_swap hf_int_prod]
  have hzero_null : μ ({(0 : EuclideanSpace ℂ J)} : Set (EuclideanSpace ℂ J)) = 0 := by
    unfold μ vecGaussian
    rw [withDensity_apply _ (measurableSet_singleton 0), Measure.restrict_singleton,
      lintegral_smul_measure, measure_singleton, zero_smul]
  have hae : ∀ᵐ z ∂μ, z ≠ (0 : EuclideanSpace ℂ J) := by
    rw [ae_iff]; simpa using hzero_null
  have hconst_ae : (fun z : EuclideanSpace ℂ J => ∫ U, f (vecUnitaryIsometry U z) ∂ν) =ᵐ[μ]
      fun _ => ∫ U, f (vecUnitaryIsometry U (EuclideanSpace.single j₀ (1 : ℂ))) ∂ν := by
    filter_upwards [hae] with z hz
    have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz
    let v : EuclideanSpace ℂ J := ‖z‖⁻¹ • z
    have hv : ‖v‖ = 1 := by
      dsimp [v]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hzn), inv_mul_cancel₀ hzn.ne']
    obtain ⟨V, hV⟩ := exists_unitary_with_column j₀ v hv
    have hVe : vecUnitaryIsometry V (EuclideanSpace.single j₀ (1 : ℂ)) = v := by
      ext i
      change (V.val *ᵥ (EuclideanSpace.single j₀ (1 : ℂ)).ofLp) i = v i
      simp [Matrix.mulVec, dotProduct, EuclideanSpace.single_apply, hV]
    have hUz : ∀ U : Matrix.unitaryGroup J ℂ,
        f (vecUnitaryIsometry U z) = f (vecUnitaryIsometry (U * V) (EuclideanSpace.single j₀ (1 : ℂ))) := by
      intro U
      have hz_eq : z = ‖z‖ • v := by dsimp [v]; rw [smul_smul, mul_inv_cancel₀ hzn.ne', one_smul]
      have hne : vecUnitaryIsometry (U * V) (EuclideanSpace.single j₀ (1 : ℂ)) ≠ 0 := by
        intro h0
        have hn := congrArg norm h0
        rw [(vecUnitaryIsometry (U * V)).norm_map, norm_zero] at hn
        simp at hn
      have hmap : vecUnitaryIsometry U z =
          ‖z‖ • vecUnitaryIsometry (U * V) (EuclideanSpace.single j₀ (1 : ℂ)) := by
        conv_lhs => rw [hz_eq, map_smul, ← hVe]
        congr 1; ext i
        change (U.val *ᵥ (V.val *ᵥ (EuclideanSpace.single j₀ (1 : ℂ)).ofLp)) i =
          ((U * V).val *ᵥ (EuclideanSpace.single j₀ (1 : ℂ)).ofLp) i
        rw [Matrix.mulVec_mulVec]; rfl
      rw [hmap, hf_hom ‖z‖ hzn _ hne]
    simp_rw [hUz]
    exact frameHaar_integral_mul_right (fun U => f (vecUnitaryIsometry U (EuclideanSpace.single j₀ (1 : ℂ)))) V
  rw [integral_congr_ae hconst_ae, integral_const, probReal_univ, one_smul]

end GaussianAndHaarMoments

/-! ## Section 4 (Part B — Haar & Unwhitened Gaussian): Exact Probability-Measure Integrations for `D = 8, K = 2, r = 2, b = 4` -/

section HaarAndGaussianPurity

open scoped ENNReal

local instance {J : Type*} [Fintype J] [DecidableEq J] :
    MeasurableSpace (Matrix J J ℂ) := borel _
local instance {J : Type*} [Fintype J] [DecidableEq J] :
    BorelSpace (Matrix J J ℂ) := ⟨rfl⟩
local instance {J : Type*} [Fintype J] [DecidableEq J] :
    CompactSpace (Matrix.unitaryGroup J ℂ) := matrixUnitary_compact
local instance {J : Type*} [Fintype J] [DecidableEq J] :
    IsProbabilityMeasure (frameHaar (I := J)) := isProbabilityMeasure_frameHaar
local instance {J : Type*} [Fintype J] [DecidableEq J] :
    Measure.IsHaarMeasure (frameHaar (I := J)) := by unfold frameHaar; infer_instance
local instance (J : Type*) [Fintype J] : IsProbabilityMeasure (vecGaussian J) :=
  isProbabilityMeasure_vecGaussian J

/-- Qubit Bloch components `(v1, v2, v3)` of a `2 × 2` matrix `M`. -/
def qubitBloch1 (M : Matrix (Fin 2) (Fin 2) ℂ) : ℝ := 2 * (M 0 1).re
def qubitBloch2 (M : Matrix (Fin 2) (Fin 2) ℂ) : ℝ := 2 * (M 1 0).im
def qubitBloch3 (M : Matrix (Fin 2) (Fin 2) ℂ) : ℝ := (M 0 0 - M 1 1).re

/-- Universal qubit Bloch moment formulas for ANY `ρ : Density (Fin 2)`:
with `x = v1² + v2² + v3²`, `p_2 = (1 + x)/2`, `p_3 = (1 + 3x)/4`, `p_4 = (1 + 6x + x²)/8`,
and `c2FredholmQubit p_2 p_4 = x (x - 1) / 2`. -/
theorem qubit_bloch_moment_identities (ρ : Density (Fin 2)) :
    let v1 := qubitBloch1 ρ.matrix
    let v2 := qubitBloch2 ρ.matrix
    let v3 := qubitBloch3 ρ.matrix
    let x := v1 ^ 2 + v2 ^ 2 + v3 ^ 2
    powerMoment 2 ρ.matrix = (1 + x) / 2 ∧
    powerMoment 3 ρ.matrix = (1 + 3 * x) / 4 ∧
    powerMoment 4 ρ.matrix = (1 + 6 * x + x ^ 2) / 8 ∧
    c2FredholmQubit (powerMoment 2 ρ.matrix) (powerMoment 4 ρ.matrix) = x * (x - 1) / 2 := by
  dsimp only
  have hH : ρ.matrixᴴ = ρ.matrix := ρ.positive.isHermitian.eq
  have h00_im : (ρ.matrix 0 0).im = 0 := by
    have h := congrArg Complex.im (congrFun (congrFun hH 0) 0)
    simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im] at h; linarith
  have h11_im : (ρ.matrix 1 1).im = 0 := by
    have h := congrArg Complex.im (congrFun (congrFun hH 1) 1)
    simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im] at h; linarith
  have h10_eq : ρ.matrix 1 0 = star (ρ.matrix 0 1) := by
    simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hH 1) 0).symm
  have htr : (ρ.matrix 0 0).re + (ρ.matrix 1 1).re = 1 := by
    have h := congrArg Complex.re ρ.trace_one
    simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_two] using h
  have hp2 : powerMoment 2 ρ.matrix =
      (1 + (qubitBloch1 ρ.matrix ^ 2 + qubitBloch2 ρ.matrix ^ 2 + qubitBloch3 ρ.matrix ^ 2)) / 2 := by
    rw [SixBirdsBH.Evaporation.powerMoment_two_eq_purity]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two, Complex.add_re,
      Complex.mul_re, h00_im, h11_im, h10_eq, Complex.star_def, Complex.conj_re, Complex.conj_im,
      qubitBloch1, qubitBloch2, qubitBloch3, Complex.sub_re]
    nlinarith
  have hc2 := qubit_c2_fredholm_bloch_identity_and_separation ρ
  dsimp only at hc2
  have hx_eq : 2 * powerMoment 2 ρ.matrix - 1 =
      qubitBloch1 ρ.matrix ^ 2 + qubitBloch2 ρ.matrix ^ 2 + qubitBloch3 ρ.matrix ^ 2 := by
    rw [hp2]; ring
  have hc2_eq : c2FredholmQubit (powerMoment 2 ρ.matrix) (powerMoment 4 ρ.matrix) =
      (qubitBloch1 ρ.matrix ^ 2 + qubitBloch2 ρ.matrix ^ 2 + qubitBloch3 ρ.matrix ^ 2) *
      ((qubitBloch1 ρ.matrix ^ 2 + qubitBloch2 ρ.matrix ^ 2 + qubitBloch3 ρ.matrix ^ 2) - 1) / 2 := by
    rw [← hx_eq]; exact hc2.2.1
  have hp4 : powerMoment 4 ρ.matrix =
      (1 + 6 * (qubitBloch1 ρ.matrix ^ 2 + qubitBloch2 ρ.matrix ^ 2 + qubitBloch3 ρ.matrix ^ 2) +
        (qubitBloch1 ρ.matrix ^ 2 + qubitBloch2 ρ.matrix ^ 2 + qubitBloch3 ρ.matrix ^ 2) ^ 2) / 8 := by
    have h := hc2_eq
    unfold c2FredholmQubit at h
    rw [hp2] at h
    linarith
  have hp3 : powerMoment 3 ρ.matrix =
      (1 + 3 * (qubitBloch1 ρ.matrix ^ 2 + qubitBloch2 ρ.matrix ^ 2 + qubitBloch3 ρ.matrix ^ 2)) / 4 := by
    let l := ρ.positive.isHermitian.eigenvalues
    have hsum : l 0 + l 1 = 1 := by simpa [Fin.sum_univ_two] using density_eigenvalues_sum_one ρ
    have hl2 : powerMoment 2 ρ.matrix = l 0 ^ 2 + l 1 ^ 2 := by
      rw [powerMoment_spectral 2 ρ.matrix ρ.positive.isHermitian, Fin.sum_univ_two]; norm_cast
    have hl3 : powerMoment 3 ρ.matrix = l 0 ^ 3 + l 1 ^ 3 := by
      rw [powerMoment_spectral 3 ρ.matrix ρ.positive.isHermitian, Fin.sum_univ_two]; norm_cast
    rw [hl3, ← hx_eq, hl2]
    have h1 : l 1 = 1 - l 0 := by linarith
    rw [h1]; ring
  exact ⟨hp2, hp3, hp4, hc2_eq⟩

/-- Four explicit `2 × 2` unitary gates generating the octahedral + `π/4` Bloch symmetries:
`W_X` (Pauli X), `W_S` (phase gate), `W_H` (Hadamard), and `W_T` (`diag(1, e^{i π/4})`). -/
def gateX2 : Matrix.unitaryGroup (Fin 2) ℂ :=
  ⟨!![0, 1; 1, 0], by
    rw [Matrix.mem_unitaryGroup_iff']
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]⟩

def gateS2 : Matrix.unitaryGroup (Fin 2) ℂ :=
  ⟨!![1, 0; 0, Complex.I], by
    rw [Matrix.mem_unitaryGroup_iff']
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]⟩

def gateH2 : Matrix.unitaryGroup (Fin 2) ℂ :=
  ⟨((Real.sqrt 2 / 2 : ℝ) : ℂ) • !![1, 1; 1, -1], by
    rw [Matrix.mem_unitaryGroup_iff']
    have hsq : ((Real.sqrt 2 / 2 : ℝ) : ℂ) * ((Real.sqrt 2 / 2 : ℝ) : ℂ) = 1 / 2 := by
      rw [← Complex.ofReal_mul]
      have h : (Real.sqrt 2 / 2 : ℝ) * (Real.sqrt 2 / 2 : ℝ) = 1 / 2 := by
        nlinarith [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      rw [h]; norm_num
    change (((Real.sqrt 2 / 2 : ℝ) : ℂ) • !![1, 1; 1, -1])ᴴ * (((Real.sqrt 2 / 2 : ℝ) : ℂ) • !![1, 1; 1, -1]) = 1
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Complex.star_def, Complex.conj_ofReal, hsq]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] <;> norm_num⟩

def gateT2 : Matrix.unitaryGroup (Fin 2) ℂ :=
  ⟨!![1, 0; 0, (⟨Real.sqrt 2 / 2, Real.sqrt 2 / 2⟩ : ℂ)], by
    rw [Matrix.mem_unitaryGroup_iff']
    have hsq : (Real.sqrt 2 / 2 : ℝ) * (Real.sqrt 2 / 2 : ℝ) = 1 / 2 := by
      nlinarith [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    ext i j; fin_cases i <;> fin_cases j
    · simp [Matrix.mul_apply, Fin.sum_univ_two]
    · simp [Matrix.mul_apply, Fin.sum_univ_two]
    · simp [Matrix.mul_apply, Fin.sum_univ_two]
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply_eq]
      apply Complex.ext
      · simp [hsq]; norm_num
      · simp⟩

private theorem bloch_conj_gateX2 (ρ : Density (Fin 2)) :
    let M := gateX2.val * ρ.matrix * gateX2.valᴴ
    qubitBloch1 M = qubitBloch1 ρ.matrix ∧
    qubitBloch2 M = -qubitBloch2 ρ.matrix ∧
    qubitBloch3 M = -qubitBloch3 ρ.matrix := by
  have h10 : ρ.matrix 1 0 = star (ρ.matrix 0 1) := by
    simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun ρ.positive.isHermitian.eq 1) 0).symm
  refine ⟨?_, ?_, ?_⟩
  · simp [qubitBloch1, gateX2, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, h10]
  · simp [qubitBloch2, gateX2, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, h10]
  · simp [qubitBloch3, gateX2, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, h10]

private theorem bloch_conj_gateS2 (ρ : Density (Fin 2)) :
    let M := gateS2.val * ρ.matrix * gateS2.valᴴ
    qubitBloch1 M = -qubitBloch2 ρ.matrix ∧
    qubitBloch2 M = qubitBloch1 ρ.matrix ∧
    qubitBloch3 M = qubitBloch3 ρ.matrix := by
  have h10 : ρ.matrix 1 0 = star (ρ.matrix 0 1) := by
    simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun ρ.positive.isHermitian.eq 1) 0).symm
  refine ⟨?_, ?_, ?_⟩
  · simp [qubitBloch1, qubitBloch2, gateS2, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, h10]
  · simp [qubitBloch1, qubitBloch2, gateS2, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, h10]
  · simp [qubitBloch3, gateS2, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, h10]; ring

private theorem bloch_conj_gateH2 (ρ : Density (Fin 2)) :
    let M := gateH2.val * ρ.matrix * gateH2.valᴴ
    qubitBloch1 M = qubitBloch3 ρ.matrix ∧
    qubitBloch2 M = -qubitBloch2 ρ.matrix ∧
    qubitBloch3 M = qubitBloch1 ρ.matrix := by
  have hH : ρ.matrixᴴ = ρ.matrix := ρ.positive.isHermitian.eq
  have h00_im : (ρ.matrix 0 0).im = 0 := by
    have h := congrArg Complex.im (congrFun (congrFun hH 0) 0)
    simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im] at h; linarith
  have h11_im : (ρ.matrix 1 1).im = 0 := by
    have h := congrArg Complex.im (congrFun (congrFun hH 1) 1)
    simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im] at h; linarith
  have h10 : ρ.matrix 1 0 = star (ρ.matrix 0 1) := by
    simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hH 1) 0).symm
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  dsimp only [qubitBloch1, qubitBloch2, qubitBloch3, gateH2]
  simp only [Matrix.conjTranspose_smul, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.smul_apply, smul_eq_mul,
    Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Complex.star_def, Complex.conj_ofReal, map_one, map_neg,
    mul_one, neg_mul, mul_neg, Complex.add_re, Complex.add_im, Complex.sub_re,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re, Complex.neg_im,
    h00_im, h11_im, h10, Complex.conj_re, Complex.conj_im]
  refine ⟨?_, ?_, ?_⟩ <;> (ring_nf; rw [hsq]; ring)

private theorem bloch_conj_gateT2 (ρ : Density (Fin 2)) :
    let M := gateT2.val * ρ.matrix * gateT2.valᴴ
    qubitBloch1 M = (Real.sqrt 2 / 2) * (qubitBloch1 ρ.matrix - qubitBloch2 ρ.matrix) := by
  have h10 : ρ.matrix 1 0 = star (ρ.matrix 0 1) := by
    simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun ρ.positive.isHermitian.eq 1) 0).symm
  dsimp only [qubitBloch1, qubitBloch2, gateT2]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    map_zero, Complex.star_def, zero_mul, one_mul, mul_zero,
    zero_add, add_zero, Complex.mul_re, Complex.conj_re, Complex.conj_im, h10]
  ring

/-- Universal `SO(3)`-invariant qubit moment reduction: for ANY probability measure `μ` and
measurable family `ρ : Ω → Density (Fin 2)` whose distribution of `(v1, v2, v3)` is invariant under
conjugation by `{W_X, W_S, W_H, W_T}`, `E[x] = 3 E[v3²]`, `E[x²] = 5 E[v3⁴]`, and all purity
moments `(p_2, p_3, p_4, C_2)` reduce directly to `E[v3²]` and `E[v3⁴]`. -/
theorem qubit_so3_invariant_moments
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ρ : Ω → Density (Fin 2))
    (hmeas : ∀ i j : Fin 2, AEStronglyMeasurable (fun ω => (ρ ω).matrix i j) μ)
    (hinv : ∀ (W : Matrix.unitaryGroup (Fin 2) ℂ),
      W = gateX2 ∨ W = gateS2 ∨ W = gateH2 ∨ W = gateT2 →
      ∀ (F : Matrix (Fin 2) (Fin 2) ℂ → ℝ), Continuous F →
      (∫ ω, F (W.val * (ρ ω).matrix * W.valᴴ) ∂μ) = ∫ ω, F (ρ ω).matrix ∂μ) :
    let m2 := ∫ ω, qubitBloch3 (ρ ω).matrix ^ 2 ∂μ
    let m4 := ∫ ω, qubitBloch3 (ρ ω).matrix ^ 4 ∂μ
    (∫ ω, powerMoment 2 (ρ ω).matrix ∂μ) = (1 + 3 * m2) / 2 ∧
    (∫ ω, powerMoment 3 (ρ ω).matrix ∂μ) = (1 + 9 * m2) / 4 ∧
    (∫ ω, powerMoment 4 (ρ ω).matrix ∂μ) = (1 + 18 * m2 + 5 * m4) / 8 ∧
    c2FredholmQubit (∫ ω, powerMoment 2 (ρ ω).matrix ∂μ) (∫ ω, powerMoment 4 (ρ ω).matrix ∂μ) =
      (5 * m4 - 3 * m2) / 2 := by
  dsimp only
  have hv_le : ∀ ω, |qubitBloch1 (ρ ω).matrix| ≤ 1 ∧ |qubitBloch2 (ρ ω).matrix| ≤ 1 ∧
      |qubitBloch3 (ρ ω).matrix| ≤ 1 := by
    intro ω
    have hid := qubit_bloch_moment_identities (ρ ω)
    have hc2 := qubit_c2_fredholm_bloch_identity_and_separation (ρ ω)
    have hx : qubitBloch1 (ρ ω).matrix ^ 2 + qubitBloch2 (ρ ω).matrix ^ 2 +
        qubitBloch3 (ρ ω).matrix ^ 2 ≤ 1 := by linarith [hid.1, hc2.1.2]
    refine ⟨?_, ?_, ?_⟩
    · rw [abs_le]; constructor <;> nlinarith [sq_nonneg (qubitBloch2 (ρ ω).matrix), sq_nonneg (qubitBloch3 (ρ ω).matrix)]
    · rw [abs_le]; constructor <;> nlinarith [sq_nonneg (qubitBloch1 (ρ ω).matrix), sq_nonneg (qubitBloch3 (ρ ω).matrix)]
    · rw [abs_le]; constructor <;> nlinarith [sq_nonneg (qubitBloch1 (ρ ω).matrix), sq_nonneg (qubitBloch2 (ρ ω).matrix)]
  have hv1_m : AEStronglyMeasurable (fun ω => qubitBloch1 (ρ ω).matrix) μ :=
    (Complex.continuous_re.comp_aestronglyMeasurable (hmeas 0 1)).const_mul 2
  have hv2_m : AEStronglyMeasurable (fun ω => qubitBloch2 (ρ ω).matrix) μ :=
    (Complex.continuous_im.comp_aestronglyMeasurable (hmeas 1 0)).const_mul 2
  have hv3_m : AEStronglyMeasurable (fun ω => qubitBloch3 (ρ ω).matrix) μ :=
    Complex.continuous_re.comp_aestronglyMeasurable ((hmeas 0 0).sub (hmeas 1 1))
  have hint_poly : ∀ (a b c : ℕ), Integrable (fun ω =>
      qubitBloch1 (ρ ω).matrix ^ a * qubitBloch2 (ρ ω).matrix ^ b * qubitBloch3 (ρ ω).matrix ^ c) μ := by
    intro a b c
    refine (integrable_const (1 : ℝ)).mono' (((hv1_m.pow a).mul (hv2_m.pow b)).mul (hv3_m.pow c))
      (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_pow, abs_pow]
    have h1 := pow_le_one₀ (abs_nonneg _) (hv_le ω).1 (n := a)
    have h2 := pow_le_one₀ (abs_nonneg _) (hv_le ω).2.1 (n := b)
    have h3 := pow_le_one₀ (abs_nonneg _) (hv_le ω).2.2 (n := c)
    exact mul_le_one₀ (mul_le_one₀ h1 (by positivity) h2) (by positivity) h3
  have hc1 : Continuous qubitBloch1 := continuous_const.mul (Complex.continuous_re.comp (continuous_apply_apply 0 1))
  have hc2 : Continuous qubitBloch2 := continuous_const.mul (Complex.continuous_im.comp (continuous_apply_apply 1 0))
  have hc3 : Continuous qubitBloch3 :=
    Complex.continuous_re.comp ((continuous_apply_apply 0 0).sub (continuous_apply_apply 1 1))
  -- Symmetries of quadratic & quartic Bloch moments:
  have hv1_sq : (∫ ω, qubitBloch1 (ρ ω).matrix ^ 2 ∂μ) = ∫ ω, qubitBloch3 (ρ ω).matrix ^ 2 ∂μ := by
    have h := hinv gateH2 (Or.inr (Or.inr (Or.inl rfl))) (fun M => qubitBloch1 M ^ 2) (hc1.pow 2)
    simpa only [(bloch_conj_gateH2 _).1] using h.symm
  have hv2_sq : (∫ ω, qubitBloch2 (ρ ω).matrix ^ 2 ∂μ) = ∫ ω, qubitBloch1 (ρ ω).matrix ^ 2 ∂μ := by
    have h := hinv gateS2 (Or.inr (Or.inl rfl)) (fun M => qubitBloch1 M ^ 2) (hc1.pow 2)
    simpa only [(bloch_conj_gateS2 _).1, neg_sq] using h
  have hv1_4 : (∫ ω, qubitBloch1 (ρ ω).matrix ^ 4 ∂μ) = ∫ ω, qubitBloch3 (ρ ω).matrix ^ 4 ∂μ := by
    have h := hinv gateH2 (Or.inr (Or.inr (Or.inl rfl))) (fun M => qubitBloch1 M ^ 4) (hc1.pow 4)
    simpa only [(bloch_conj_gateH2 _).1] using h.symm
  have hv2_4 : (∫ ω, qubitBloch2 (ρ ω).matrix ^ 4 ∂μ) = ∫ ω, qubitBloch1 (ρ ω).matrix ^ 4 ∂μ := by
    have h := hinv gateS2 (Or.inr (Or.inl rfl)) (fun M => qubitBloch1 M ^ 4) (hc1.pow 4)
    have hev : ∀ x : ℝ, (-x) ^ 4 = x ^ 4 := fun x => by ring
    simpa only [(bloch_conj_gateS2 _).1, hev] using h
  have hv12_23 : (∫ ω, qubitBloch1 (ρ ω).matrix ^ 2 * qubitBloch2 (ρ ω).matrix ^ 2 ∂μ) =
      ∫ ω, qubitBloch3 (ρ ω).matrix ^ 2 * qubitBloch2 (ρ ω).matrix ^ 2 ∂μ := by
    have h := hinv gateH2 (Or.inr (Or.inr (Or.inl rfl)))
      (fun M => qubitBloch1 M ^ 2 * qubitBloch2 M ^ 2) ((hc1.pow 2).mul (hc2.pow 2))
    simpa only [(bloch_conj_gateH2 _).1, (bloch_conj_gateH2 _).2.1, neg_sq] using h.symm
  have hv13_23 : (∫ ω, qubitBloch1 (ρ ω).matrix ^ 2 * qubitBloch3 (ρ ω).matrix ^ 2 ∂μ) =
      ∫ ω, qubitBloch2 (ρ ω).matrix ^ 2 * qubitBloch3 (ρ ω).matrix ^ 2 ∂μ := by
    have h := hinv gateS2 (Or.inr (Or.inl rfl))
      (fun M => qubitBloch1 M ^ 2 * qubitBloch3 M ^ 2) ((hc1.pow 2).mul (hc3.pow 2))
    simpa only [(bloch_conj_gateS2 _).1, (bloch_conj_gateS2 _).2.2, neg_sq] using h.symm
  have hodd1 : (∫ ω, qubitBloch1 (ρ ω).matrix ^ 3 * qubitBloch2 (ρ ω).matrix ∂μ) = 0 := by
    have h := hinv gateX2 (Or.inl rfl)
      (fun M => qubitBloch1 M ^ 3 * qubitBloch2 M) ((hc1.pow 3).mul hc2)
    have hneg : (fun ω => qubitBloch1 (gateX2.val * (ρ ω).matrix * gateX2.valᴴ) ^ 3 *
        qubitBloch2 (gateX2.val * (ρ ω).matrix * gateX2.valᴴ)) =
        fun ω => -(qubitBloch1 (ρ ω).matrix ^ 3 * qubitBloch2 (ρ ω).matrix) := by
      ext ω; rw [(bloch_conj_gateX2 (ρ ω)).1, (bloch_conj_gateX2 (ρ ω)).2.1]; ring
    rw [hneg, integral_neg] at h; linarith
  have hodd2 : (∫ ω, qubitBloch1 (ρ ω).matrix * qubitBloch2 (ρ ω).matrix ^ 3 ∂μ) = 0 := by
    have h := hinv gateX2 (Or.inl rfl)
      (fun M => qubitBloch1 M * qubitBloch2 M ^ 3) (hc1.mul (hc2.pow 3))
    have hneg : (fun ω => qubitBloch1 (gateX2.val * (ρ ω).matrix * gateX2.valᴴ) *
        qubitBloch2 (gateX2.val * (ρ ω).matrix * gateX2.valᴴ) ^ 3) =
        fun ω => -(qubitBloch1 (ρ ω).matrix * qubitBloch2 (ρ ω).matrix ^ 3) := by
      ext ω; rw [(bloch_conj_gateX2 (ρ ω)).1, (bloch_conj_gateX2 (ρ ω)).2.1]; ring
    rw [hneg, integral_neg] at h; linarith
  have hcross : (∫ ω, qubitBloch1 (ρ ω).matrix ^ 2 * qubitBloch2 (ρ ω).matrix ^ 2 ∂μ) =
      (1 / 3 : ℝ) * (∫ ω, qubitBloch3 (ρ ω).matrix ^ 4 ∂μ) := by
    have h := hinv gateT2 (Or.inr (Or.inr (Or.inr rfl))) (fun M => qubitBloch1 M ^ 4) (hc1.pow 4)
    have hsq : (Real.sqrt 2 / 2 : ℝ) ^ 4 = 1 / 4 := by
      have h2 : (Real.sqrt 2 / 2 : ℝ) ^ 2 = 1 / 2 := by
        rw [sq]; nlinarith [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, h2]; norm_num
    have hexp : (fun ω => qubitBloch1 (gateT2.val * (ρ ω).matrix * gateT2.valᴴ) ^ 4) =
        fun ω => (1 / 4 : ℝ) * (qubitBloch1 (ρ ω).matrix ^ 4 + qubitBloch2 (ρ ω).matrix ^ 4 +
          6 * (qubitBloch1 (ρ ω).matrix ^ 2 * qubitBloch2 (ρ ω).matrix ^ 2) -
          4 * (qubitBloch1 (ρ ω).matrix ^ 3 * qubitBloch2 (ρ ω).matrix) -
          4 * (qubitBloch1 (ρ ω).matrix * qubitBloch2 (ρ ω).matrix ^ 3)) := by
      ext ω; rw [bloch_conj_gateT2 (ρ ω), mul_pow, hsq]; ring
    rw [hexp, integral_const_mul] at h
    have hi1 : Integrable (fun ω => qubitBloch1 (ρ ω).matrix ^ 4) μ := by simpa using hint_poly 4 0 0
    have hi2 : Integrable (fun ω => qubitBloch2 (ρ ω).matrix ^ 4) μ := by simpa using hint_poly 0 4 0
    have hi30 : Integrable (fun ω => qubitBloch1 (ρ ω).matrix ^ 2 * qubitBloch2 (ρ ω).matrix ^ 2) μ := by
      simpa using hint_poly 2 2 0
    have hi40 : Integrable (fun ω => qubitBloch1 (ρ ω).matrix ^ 3 * qubitBloch2 (ρ ω).matrix) μ := by
      simpa using hint_poly 3 1 0
    have hi50 : Integrable (fun ω => qubitBloch1 (ρ ω).matrix * qubitBloch2 (ρ ω).matrix ^ 3) μ := by
      simpa using hint_poly 1 3 0
    have hi3 : Integrable (fun ω => 6 * (qubitBloch1 (ρ ω).matrix ^ 2 * qubitBloch2 (ρ ω).matrix ^ 2)) μ :=
      hi30.const_mul 6
    have hi4 : Integrable (fun ω => 4 * (qubitBloch1 (ρ ω).matrix ^ 3 * qubitBloch2 (ρ ω).matrix)) μ :=
      hi40.const_mul 4
    have hi5 : Integrable (fun ω => 4 * (qubitBloch1 (ρ ω).matrix * qubitBloch2 (ρ ω).matrix ^ 3)) μ :=
      hi50.const_mul 4
    have h12 : Integrable (fun ω => qubitBloch1 (ρ ω).matrix ^ 4 + qubitBloch2 (ρ ω).matrix ^ 4) μ := hi1.add hi2
    have h123 : Integrable (fun ω => qubitBloch1 (ρ ω).matrix ^ 4 + qubitBloch2 (ρ ω).matrix ^ 4 +
        6 * (qubitBloch1 (ρ ω).matrix ^ 2 * qubitBloch2 (ρ ω).matrix ^ 2)) μ := h12.add hi3
    have h1234 : Integrable (fun ω => qubitBloch1 (ρ ω).matrix ^ 4 + qubitBloch2 (ρ ω).matrix ^ 4 +
        6 * (qubitBloch1 (ρ ω).matrix ^ 2 * qubitBloch2 (ρ ω).matrix ^ 2) -
        4 * (qubitBloch1 (ρ ω).matrix ^ 3 * qubitBloch2 (ρ ω).matrix)) μ := h123.sub hi4
    rw [integral_sub h1234 hi5, integral_sub h123 hi4, integral_add h12 hi3, integral_add hi1 hi2,
      integral_const_mul, integral_const_mul, integral_const_mul,
      hodd1, hodd2, hv2_4, hv1_4] at h
    linarith
  have hEx : (∫ ω, (qubitBloch1 (ρ ω).matrix ^ 2 + qubitBloch2 (ρ ω).matrix ^ 2 +
      qubitBloch3 (ρ ω).matrix ^ 2) ∂μ) = 3 * ∫ ω, qubitBloch3 (ρ ω).matrix ^ 2 ∂μ := by
    have hi1 : Integrable (fun ω => qubitBloch1 (ρ ω).matrix ^ 2) μ := by simpa using hint_poly 2 0 0
    have hi2 : Integrable (fun ω => qubitBloch2 (ρ ω).matrix ^ 2) μ := by simpa using hint_poly 0 2 0
    have hi3 : Integrable (fun ω => qubitBloch3 (ρ ω).matrix ^ 2) μ := by simpa using hint_poly 0 0 2
    have h12 : Integrable (fun ω => qubitBloch1 (ρ ω).matrix ^ 2 + qubitBloch2 (ρ ω).matrix ^ 2) μ := hi1.add hi2
    rw [integral_add h12 hi3, integral_add hi1 hi2, hv2_sq, hv1_sq]; ring
  have hEx2 : (∫ ω, (qubitBloch1 (ρ ω).matrix ^ 2 + qubitBloch2 (ρ ω).matrix ^ 2 +
      qubitBloch3 (ρ ω).matrix ^ 2) ^ 2 ∂μ) = 5 * ∫ ω, qubitBloch3 (ρ ω).matrix ^ 4 ∂μ := by
    have hexp : (fun ω => (qubitBloch1 (ρ ω).matrix ^ 2 + qubitBloch2 (ρ ω).matrix ^ 2 +
        qubitBloch3 (ρ ω).matrix ^ 2) ^ 2) =
        fun ω => qubitBloch1 (ρ ω).matrix ^ 4 + qubitBloch2 (ρ ω).matrix ^ 4 +
          qubitBloch3 (ρ ω).matrix ^ 4 +
          2 * (qubitBloch1 (ρ ω).matrix ^ 2 * qubitBloch2 (ρ ω).matrix ^ 2) +
          2 * (qubitBloch1 (ρ ω).matrix ^ 2 * qubitBloch3 (ρ ω).matrix ^ 2) +
          2 * (qubitBloch2 (ρ ω).matrix ^ 2 * qubitBloch3 (ρ ω).matrix ^ 2) := by ext ω; ring
    rw [hexp]
    have hi1 : Integrable (fun ω => qubitBloch1 (ρ ω).matrix ^ 4) μ := by simpa using hint_poly 4 0 0
    have hi2 : Integrable (fun ω => qubitBloch2 (ρ ω).matrix ^ 4) μ := by simpa using hint_poly 0 4 0
    have hi3 : Integrable (fun ω => qubitBloch3 (ρ ω).matrix ^ 4) μ := by simpa using hint_poly 0 0 4
    have hi120 : Integrable (fun ω => qubitBloch1 (ρ ω).matrix ^ 2 * qubitBloch2 (ρ ω).matrix ^ 2) μ := by
      simpa using hint_poly 2 2 0
    have hi130 : Integrable (fun ω => qubitBloch1 (ρ ω).matrix ^ 2 * qubitBloch3 (ρ ω).matrix ^ 2) μ := by
      simpa using hint_poly 2 0 2
    have hi230 : Integrable (fun ω => qubitBloch2 (ρ ω).matrix ^ 2 * qubitBloch3 (ρ ω).matrix ^ 2) μ := by
      simpa using hint_poly 0 2 2
    have hi12 : Integrable (fun ω => 2 * (qubitBloch1 (ρ ω).matrix ^ 2 * qubitBloch2 (ρ ω).matrix ^ 2)) μ :=
      hi120.const_mul 2
    have hi13 : Integrable (fun ω => 2 * (qubitBloch1 (ρ ω).matrix ^ 2 * qubitBloch3 (ρ ω).matrix ^ 2)) μ :=
      hi130.const_mul 2
    have hi23 : Integrable (fun ω => 2 * (qubitBloch2 (ρ ω).matrix ^ 2 * qubitBloch3 (ρ ω).matrix ^ 2)) μ :=
      hi230.const_mul 2
    have s1 : Integrable (fun ω => qubitBloch1 (ρ ω).matrix ^ 4 + qubitBloch2 (ρ ω).matrix ^ 4) μ := hi1.add hi2
    have s2 : Integrable (fun ω => qubitBloch1 (ρ ω).matrix ^ 4 + qubitBloch2 (ρ ω).matrix ^ 4 +
        qubitBloch3 (ρ ω).matrix ^ 4) μ := s1.add hi3
    have s3 : Integrable (fun ω => qubitBloch1 (ρ ω).matrix ^ 4 + qubitBloch2 (ρ ω).matrix ^ 4 +
        qubitBloch3 (ρ ω).matrix ^ 4 + 2 * (qubitBloch1 (ρ ω).matrix ^ 2 * qubitBloch2 (ρ ω).matrix ^ 2)) μ :=
      s2.add hi12
    have s4 : Integrable (fun ω => qubitBloch1 (ρ ω).matrix ^ 4 + qubitBloch2 (ρ ω).matrix ^ 4 +
        qubitBloch3 (ρ ω).matrix ^ 4 + 2 * (qubitBloch1 (ρ ω).matrix ^ 2 * qubitBloch2 (ρ ω).matrix ^ 2) +
        2 * (qubitBloch1 (ρ ω).matrix ^ 2 * qubitBloch3 (ρ ω).matrix ^ 2)) μ := s3.add hi13
    rw [integral_add s4 hi23, integral_add s3 hi13, integral_add s2 hi12,
      integral_add s1 hi3, integral_add hi1 hi2,
      integral_const_mul, integral_const_mul, integral_const_mul]
    have h23_eq : (∫ ω, qubitBloch2 (ρ ω).matrix ^ 2 * qubitBloch3 (ρ ω).matrix ^ 2 ∂μ) =
        ∫ ω, qubitBloch3 (ρ ω).matrix ^ 2 * qubitBloch2 (ρ ω).matrix ^ 2 ∂μ := by
      congr 1; ext ω; ring
    rw [hv2_4, hv1_4, hv13_23, h23_eq, ← hv12_23, hcross]; ring
  have hix : Integrable (fun ω => qubitBloch1 (ρ ω).matrix ^ 2 + qubitBloch2 (ρ ω).matrix ^ 2 +
      qubitBloch3 (ρ ω).matrix ^ 2) μ := by
    have h1 : Integrable (fun ω => qubitBloch1 (ρ ω).matrix ^ 2) μ := by simpa using hint_poly 2 0 0
    have h2 : Integrable (fun ω => qubitBloch2 (ρ ω).matrix ^ 2) μ := by simpa using hint_poly 0 2 0
    have h3 : Integrable (fun ω => qubitBloch3 (ρ ω).matrix ^ 2) μ := by simpa using hint_poly 0 0 2
    exact (h1.add h2).add h3
  have hix2 : Integrable (fun ω => (qubitBloch1 (ρ ω).matrix ^ 2 + qubitBloch2 (ρ ω).matrix ^ 2 +
      qubitBloch3 (ρ ω).matrix ^ 2) ^ 2) μ := by
    have hexp : (fun ω => (qubitBloch1 (ρ ω).matrix ^ 2 + qubitBloch2 (ρ ω).matrix ^ 2 +
        qubitBloch3 (ρ ω).matrix ^ 2) ^ 2) =
        fun ω => qubitBloch1 (ρ ω).matrix ^ 4 + qubitBloch2 (ρ ω).matrix ^ 4 +
          qubitBloch3 (ρ ω).matrix ^ 4 +
          2 * (qubitBloch1 (ρ ω).matrix ^ 2 * qubitBloch2 (ρ ω).matrix ^ 2) +
          2 * (qubitBloch1 (ρ ω).matrix ^ 2 * qubitBloch3 (ρ ω).matrix ^ 2) +
          2 * (qubitBloch2 (ρ ω).matrix ^ 2 * qubitBloch3 (ρ ω).matrix ^ 2) := by ext ω; ring
    rw [hexp]
    have h1 : Integrable (fun ω => qubitBloch1 (ρ ω).matrix ^ 4) μ := by simpa using hint_poly 4 0 0
    have h2 : Integrable (fun ω => qubitBloch2 (ρ ω).matrix ^ 4) μ := by simpa using hint_poly 0 4 0
    have h3 : Integrable (fun ω => qubitBloch3 (ρ ω).matrix ^ 4) μ := by simpa using hint_poly 0 0 4
    have h12 : Integrable (fun ω => qubitBloch1 (ρ ω).matrix ^ 2 * qubitBloch2 (ρ ω).matrix ^ 2) μ := by
      simpa using hint_poly 2 2 0
    have h13 : Integrable (fun ω => qubitBloch1 (ρ ω).matrix ^ 2 * qubitBloch3 (ρ ω).matrix ^ 2) μ := by
      simpa using hint_poly 2 0 2
    have h23 : Integrable (fun ω => qubitBloch2 (ρ ω).matrix ^ 2 * qubitBloch3 (ρ ω).matrix ^ 2) μ := by
      simpa using hint_poly 0 2 2
    exact ((((h1.add h2).add h3).add (h12.const_mul 2)).add (h13.const_mul 2)).add (h23.const_mul 2)
  have hp2_int : (∫ ω, powerMoment 2 (ρ ω).matrix ∂μ) =
      (1 + 3 * ∫ ω, qubitBloch3 (ρ ω).matrix ^ 2 ∂μ) / 2 := by
    simp_rw [(qubit_bloch_moment_identities _).1]
    rw [integral_div, integral_add (integrable_const 1) hix, integral_const, probReal_univ, one_smul, hEx]
  have hp3_int : (∫ ω, powerMoment 3 (ρ ω).matrix ∂μ) =
      (1 + 9 * ∫ ω, qubitBloch3 (ρ ω).matrix ^ 2 ∂μ) / 4 := by
    simp_rw [(qubit_bloch_moment_identities _).2.1]
    rw [integral_div, integral_add (integrable_const 1) (hix.const_mul 3), integral_const,
      integral_const_mul, probReal_univ, one_smul, hEx]; ring
  have hp4_int : (∫ ω, powerMoment 4 (ρ ω).matrix ∂μ) =
      (1 + 18 * ∫ ω, qubitBloch3 (ρ ω).matrix ^ 2 ∂μ + 5 * ∫ ω, qubitBloch3 (ρ ω).matrix ^ 4 ∂μ) / 8 := by
    simp_rw [(qubit_bloch_moment_identities _).2.2.1]
    have h16 : Integrable (fun ω => 1 + 6 * (qubitBloch1 (ρ ω).matrix ^ 2 +
        qubitBloch2 (ρ ω).matrix ^ 2 + qubitBloch3 (ρ ω).matrix ^ 2)) μ :=
      (integrable_const 1).add (hix.const_mul 6)
    rw [integral_div, integral_add h16 hix2,
      integral_add (integrable_const 1) (hix.const_mul 6), integral_const, integral_const_mul,
      probReal_univ, one_smul, hEx, hEx2]; ring
  refine ⟨hp2_int, hp3_int, hp4_int, ?_⟩
  unfold c2FredholmQubit; rw [hp2_int, hp4_int]; ring

/-! ### Part B.1: Genuine `D = 8, K = 2, r = 2, b = 4` Haar Integration on `frameHaar (I := Fin 2 × Fin 4)` -/

/-- Exact 1-qubit reduced density `ρ_R(U) = Tr_{Fin 4}(U ρ_0 Uᴴ)` for `U ∈ U(Fin 2 × Fin 4)`
and the rank-2 microcanonical projector `ρ_0 = (1/2) (|(0,0)⟩⟨(0,0)| + |(0,1)⟩⟨(0,1)|)`. -/
def haarRank2ReducedDensity (U : Matrix.unitaryGroup (Fin 2 × Fin 4) ℂ) : Density (Fin 2) where
  matrix := fun a b =>
    (1 / 2 : ℂ) * ∑ k : Fin 4,
      (U.val (a, k) (0, 0) * star (U.val (b, k) (0, 0)) +
       U.val (a, k) (0, 1) * star (U.val (b, k) (0, 1)))
  positive := by
    -- Express as `(1/2) • (M * Mᴴ)` where `M : Matrix (Fin 2) (Fin 4 × Fin 2) ℂ`
    let M : Matrix (Fin 2) (Fin 4 × Fin 2) ℂ := fun a p =>
      if p.2 = 0 then U.val (a, p.1) (0, 0) else U.val (a, p.1) (0, 1)
    have hEq : (fun a b : Fin 2 =>
        (1 / 2 : ℂ) * ∑ k : Fin 4,
          (U.val (a, k) (0, 0) * star (U.val (b, k) (0, 0)) +
           U.val (a, k) (0, 1) * star (U.val (b, k) (0, 1)))) =
        (1 / 2 : ℝ) • (M * Mᴴ) := by
      ext a b
      simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.real_smul,
        Fintype.sum_prod_type, Fin.sum_univ_two, M]
      push_cast; simp
    rw [hEq]
    exact (Matrix.posSemidef_self_mul_conjTranspose M).smul (by norm_num : (0 : ℝ) ≤ 1 / 2)
  trace_one := by
    simp only [Matrix.trace, Matrix.diag, ← Finset.mul_sum, Finset.sum_add_distrib]
    have hcol : ∀ j : Fin 2 × Fin 4,
        (∑ a : Fin 2, ∑ k : Fin 4, U.val (a, k) j * star (U.val (a, k) j)) = 1 := by
      intro j
      have h := congrFun (congrFun (show U.valᴴ * U.val = 1 from U.property.1) j) j
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
        Fintype.sum_prod_type] at h
      rw [← h]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun k _ => mul_comm _ _
    rw [hcol (0, 0), hcol (0, 1)]; norm_num

private theorem haarRank2ReducedDensity_left_local
    (W : Matrix.unitaryGroup (Fin 2) ℂ) (U : Matrix.unitaryGroup (Fin 2 × Fin 4) ℂ) :
    let Wkron : Matrix.unitaryGroup (Fin 2 × Fin 4) ℂ :=
      ⟨Matrix.kroneckerMap (· * ·) W.val (1 : Matrix (Fin 4) (Fin 4) ℂ), by
        rw [Matrix.mem_unitaryGroup_iff']
        change (Matrix.kroneckerMap (· * ·) W.val (1 : Matrix (Fin 4) (Fin 4) ℂ))ᴴ *
          Matrix.kroneckerMap (· * ·) W.val 1 = 1
        rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
          show W.valᴴ * W.val = 1 from W.property.1, Matrix.mul_one, Matrix.one_kronecker_one]⟩
    (haarRank2ReducedDensity (Wkron * U)).matrix =
      W.val * (haarRank2ReducedDensity U).matrix * W.valᴴ := by
  dsimp only [haarRank2ReducedDensity]
  ext a b
  have hWU : ∀ (c : Fin 2) (k : Fin 4) (j : Fin 2 × Fin 4),
      ((Matrix.kroneckerMap (· * ·) W.val (1 : Matrix (Fin 4) (Fin 4) ℂ)) * U.val) (c, k) j =
      ∑ x : Fin 2, W.val c x * U.val (x, k) j := by
    intro c k j
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single k]
    · simp [Matrix.kroneckerMap_apply]
    · intro k' _ hk'; simp [Matrix.kroneckerMap_apply, Ne.symm hk']
    · intro hk; exact absurd (Finset.mem_univ k) hk
  change (1 / 2 : ℂ) * ∑ k : Fin 4,
      (((Matrix.kroneckerMap (· * ·) W.val (1 : Matrix (Fin 4) (Fin 4) ℂ)) * U.val) (a, k) (0, 0) *
        star (((Matrix.kroneckerMap (· * ·) W.val (1 : Matrix (Fin 4) (Fin 4) ℂ)) * U.val) (b, k) (0, 0)) +
       ((Matrix.kroneckerMap (· * ·) W.val (1 : Matrix (Fin 4) (Fin 4) ℂ)) * U.val) (a, k) (0, 1) *
        star (((Matrix.kroneckerMap (· * ·) W.val (1 : Matrix (Fin 4) (Fin 4) ℂ)) * U.val) (b, k) (0, 1))) = _
  simp_rw [hWU, star_sum, star_mul']
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
  have h1 : ∀ y : Fin 2, (∑ x : Fin 2, W.val a x *
      ((1 / 2 : ℂ) * ∑ k : Fin 4, (U.val (x, k) (0, 0) * star (U.val (y, k) (0, 0)) +
        U.val (x, k) (0, 1) * star (U.val (y, k) (0, 1))))) * star (W.val b y) =
      ∑ k : Fin 4, ∑ x : Fin 2, (1 / 2 : ℂ) *
        (W.val a x * U.val (x, k) (0, 0) * (star (U.val (y, k) (0, 0)) * star (W.val b y)) +
         W.val a x * U.val (x, k) (0, 1) * (star (U.val (y, k) (0, 1)) * star (W.val b y))) := by
    intro y
    rw [Finset.sum_mul]
    have h1' : ∀ x : Fin 2, W.val a x * ((1 / 2 : ℂ) * ∑ k : Fin 4,
        (U.val (x, k) (0, 0) * star (U.val (y, k) (0, 0)) +
         U.val (x, k) (0, 1) * star (U.val (y, k) (0, 1)))) * star (W.val b y) =
        ∑ k : Fin 4, (1 / 2 : ℂ) *
          (W.val a x * U.val (x, k) (0, 0) * (star (U.val (y, k) (0, 0)) * star (W.val b y)) +
           W.val a x * U.val (x, k) (0, 1) * (star (U.val (y, k) (0, 1)) * star (W.val b y))) := by
      intro x
      simp only [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => by ring
    simp_rw [h1']
    rw [Finset.sum_comm]
  simp_rw [h1]
  conv_rhs => rw [Finset.sum_comm]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hr : (∑ y : Fin 2, ∑ x : Fin 2, (1 / 2 : ℂ) *
      (W.val a x * U.val (x, k) (0, 0) * (star (U.val (y, k) (0, 0)) * star (W.val b y)) +
       W.val a x * U.val (x, k) (0, 1) * (star (U.val (y, k) (0, 1)) * star (W.val b y)))) =
      (1 / 2 : ℂ) * (∑ y : Fin 2, ∑ x : Fin 2,
        W.val a x * U.val (x, k) (0, 0) * (star (U.val (y, k) (0, 0)) * star (W.val b y))) +
      (1 / 2 : ℂ) * (∑ y : Fin 2, ∑ x : Fin 2,
        W.val a x * U.val (x, k) (0, 1) * (star (U.val (y, k) (0, 1)) * star (W.val b y))) := by
    simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  rw [hr, mul_add]
  congr 1
  · congr 1
    simp only [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by ring
  · congr 1
    simp only [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by ring

set_option maxHeartbeats 600000 in
/-- Exact `D = 8, K = 2, r = 2, b = 4` Haar-averaged qubit purity moments `(4/7, 5/14, 291/1232)`
and `C2` value `-17/308` derived directly by Bochner integration over compact-group Haar measure
`frameHaar (I := Fin 2 × Fin 4)` on `U(8)`, wired into `CanonicalJtSourceReturn.qubit_c2_fredholm_bloch_identity_and_separation`. -/
theorem haar_d8_k2_r2_exact_moments_and_c2 :
    let μ := frameHaar (I := Fin 2 × Fin 4)
    let p2_mean := ∫ U, powerMoment 2 (haarRank2ReducedDensity U).matrix ∂μ
    let p3_mean := ∫ U, powerMoment 3 (haarRank2ReducedDensity U).matrix ∂μ
    let p4_mean := ∫ U, powerMoment 4 (haarRank2ReducedDensity U).matrix ∂μ
    p2_mean = 4 / 7 ∧
    p3_mean = 5 / 14 ∧
    p4_mean = 291 / 1232 ∧
    c2FredholmQubit p2_mean p4_mean = -17 / 308 ∧
    (∫ U, c2FredholmQubit (powerMoment 2 (haarRank2ReducedDensity U).matrix)
        (powerMoment 4 (haarRank2ReducedDensity U).matrix) ∂μ) = -17 / 308 := by
  dsimp only
  let I := Fin 2 × Fin 4
  let μ := frameHaar (I := I)
  let e0 : I := (0, 0)
  let e1 : I := (0, 1)
  have he01 : e1 ≠ e0 := by decide
  let D : Matrix I I ℂ := Matrix.diagonal fun p : I => if p.1 = 0 then (1 : ℂ) else -1
  have hD_herm : D.IsHermitian := by
    ext p q
    simp only [D, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
    by_cases hpq : p = q
    · subst hpq; split_ifs <;> simp
    · simp [hpq, Ne.symm hpq]
  have hD_sq : D * D = 1 := by
    ext p q
    simp only [D, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
    by_cases hpq : p = q
    · subst hpq; split_ifs <;> simp
    · simp [hpq]
  have hD_tr0 : D.trace = 0 := by
    dsimp [D, I]
    rw [Matrix.trace_diagonal, Fintype.sum_prod_type]
    simp [Fin.sum_univ_two, Fin.sum_univ_four]
    norm_num
  have hD_tr : D.trace.re = 0 := by rw [hD_tr0, Complex.zero_re]
  have hD_pow : ∀ k : ℕ, D ^ (2 * k) = 1 ∧ D ^ (2 * k + 1) = D := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      refine ⟨?_, ?_⟩
      · rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, pow_succ, ih.2, hD_sq]
      · rw [show 2 * (k + 1) + 1 = 2 * (k + 1) + 1 by rfl, pow_succ,
          show 2 * (k + 1) = (2 * k + 1) + 1 by omega, pow_succ, ih.2, hD_sq, Matrix.one_mul]
  -- Exact identity `qubitBloch3 (haarRank2ReducedDensity U).matrix = (a U + b U) / 2`
  let a (U : Matrix.unitaryGroup I ℂ) : ℝ := ((U.valᴴ * D * U.val) e0 e0).re
  let b (U : Matrix.unitaryGroup I ℂ) : ℝ := ((U.valᴴ * D * U.val) e1 e1).re
  have hv3_eq : ∀ U : Matrix.unitaryGroup I ℂ,
      qubitBloch3 (haarRank2ReducedDensity U).matrix = (a U + b U) / 2 := by
    intro U
    have hdiag : ∀ j : I, ((U.valᴴ * D * U.val) j j).re =
        (∑ k : Fin 4, U.val (0, k) j * star (U.val (0, k) j) -
         ∑ k : Fin 4, U.val (1, k) j * star (U.val (1, k) j)).re := by
      intro j
      congr 1
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
      have hterm : ∀ (c : Fin 2) (k : Fin 4),
          (U.valᴴ * D) j (c, k) * U.val (c, k) j =
          (if c = 0 then (1 : ℂ) else -1) * (U.val (c, k) j * star (U.val (c, k) j)) := by
        intro c k
        rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
        dsimp [D]; ring
      simp_rw [hterm]
      simp [Finset.sum_neg_distrib, sub_eq_add_neg]
    dsimp only [qubitBloch3, haarRank2ReducedDensity, a, b]
    rw [hdiag e0, hdiag e1]
    simp only [Finset.sum_add_distrib, ← mul_sub, Complex.mul_re, Complex.add_re, Complex.sub_re]
    norm_num; ring
  -- Step 1: Moments of `a U` directly from `frameHaar_col_hermitian_moments` on `U(8)`!
  have ha_mom := frameHaar_col_hermitian_moments (J := I) e0 D hD_herm
  have hcardI : (Fintype.card I : ℝ) = 8 := by norm_num [I]
  have hD2_tr : (D ^ 2).trace.re = 8 := by rw [(hD_pow 1).1]; simp [Matrix.trace_one, I]
  have hD3_tr : (D ^ 3).trace.re = 0 := by rw [(hD_pow 1).2]; exact hD_tr
  have hD4_tr : (D ^ 4).trace.re = 8 := by rw [(hD_pow 2).1]; simp [Matrix.trace_one, I]
  have ha2 : (∫ U, a U ^ 2 ∂μ) = 1 / 9 := by
    have h := ha_mom.2.1; rw [hD_tr, hD2_tr, hcardI] at h; linarith
  have ha4 : (∫ U, a U ^ 4 ∂μ) = 1 / 33 := by
    have h := ha_mom.2.2.2; rw [hD_tr, hD2_tr, hD3_tr, hD4_tr, hcardI] at h; linarith
  -- Step 2: Condition on column `e0` via right-multiplication by `extV : U(J7) → U(I)` fixing `e0`!
  let J7 := {p : I // p ≠ e0}
  have hcardJ7 : (Fintype.card J7 : ℝ) = 7 := by
    have h := Fintype.card_subtype_compl (fun p : I => p = e0)
    have hc : Fintype.card I = 8 := by decide
    have h1 : Fintype.card {p : I // p = e0} = 1 := Fintype.card_unique
    have h7 : Fintype.card J7 = 7 := by dsimp [J7]; omega
    exact_mod_cast h7
  let e1' : J7 := ⟨e1, he01⟩
  letI : Nonempty J7 := ⟨e1'⟩
  let ν7 := frameHaar (I := J7)
  let extMat (V : Matrix.unitaryGroup J7 ℂ) : Matrix I I ℂ :=
    fun p q =>
      if hp : p = e0 then (if q = e0 then 1 else 0)
      else if hq : q = e0 then 0
      else V.val ⟨p, hp⟩ ⟨q, hq⟩
  let extV (V : Matrix.unitaryGroup J7 ℂ) : Matrix.unitaryGroup I ℂ :=
    ⟨extMat V, by
      rw [Matrix.mem_unitaryGroup_iff']
      ext p q
      simp only [Matrix.mul_apply, Matrix.one_apply, extMat]
      by_cases hp : p = e0 <;> by_cases hq : q = e0
      · subst hp; subst hq
        rw [Finset.sum_eq_single e0]
        · simp
        · intro r _ hr; simp [hr]
        · intro h; exact absurd (Finset.mem_univ e0) h
      · subst hp
        simp only [Ne.symm hq, ↓reduceIte]
        refine Finset.sum_eq_zero fun r _ => ?_
        by_cases hr : r = e0 <;> simp [hr, hq]
      · subst hq
        simp only [hp, ↓reduceIte]
        refine Finset.sum_eq_zero fun r _ => ?_
        by_cases hr : r = e0 <;> simp [hr, hp]
      · have hV := congrFun (congrFun (show V.valᴴ * V.val = 1 from V.property.1) ⟨p, hp⟩) ⟨q, hq⟩
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Subtype.mk.injEq] at hV
        rw [← hV]
        have hsplit : ∀ f : I → ℂ, ∑ r : I, f r = f e0 + ∑ r : J7, f r.val := by
          intro f
          let e : {r : I // r = e0} ⊕ J7 ≃ I := Equiv.sumCompl (· = e0)
          rw [← e.sum_comp, Fintype.sum_sum_type, Fintype.sum_unique]; rfl
        rw [hsplit]
        simp only [↓reduceDIte, hq, ↓reduceIte, mul_zero, zero_add]
        refine Finset.sum_congr rfl fun r _ => by simp [r.property, hp]⟩
  have hext_cont : Continuous extV := by
    apply continuous_induced_rng.2
    apply continuous_matrix; intro p q
    change Continuous (fun V : Matrix.unitaryGroup J7 ℂ => extMat V p q)
    dsimp [extMat]
    by_cases hp : p = e0
    · simp only [hp, ↓reduceDIte]; exact continuous_const
    · simp only [hp, ↓reduceDIte]
      by_cases hq : q = e0
      · simp only [hq, ↓reduceDIte]; exact continuous_const
      · simp only [hq, ↓reduceDIte]
        exact continuous_subtype_val.matrix_elem (⟨p, hp⟩ : J7) (⟨q, hq⟩ : J7)
  -- For any `U`, `a (U * extV V) = a U`, and `b (U * extV V) = ((Vᴴ * M_U * V) e1' e1').re`!
  let subM (U : Matrix.unitaryGroup I ℂ) : Matrix J7 J7 ℂ :=
    fun r s => (U.valᴴ * D * U.val) r.val s.val
  have ha_ext : ∀ (U : Matrix.unitaryGroup I ℂ) (V : Matrix.unitaryGroup J7 ℂ),
      a (U * extV V) = a U := by
    intro U V
    dsimp only [a]; congr 1
    have hmul : (U * extV V).valᴴ * D * (U * extV V).val =
        (extV V).valᴴ * (U.valᴴ * D * U.val) * (extV V).val := by
      change (U.val * (extV V).val)ᴴ * D * (U.val * (extV V).val) = _
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [hmul, Matrix.mul_apply, Finset.sum_eq_single e0]
    · rw [Matrix.mul_apply, Finset.sum_eq_single e0]
      · simp [extV, extMat]
      · intro r _ hr; simp [extV, extMat, hr]
      · intro h; exact absurd (Finset.mem_univ e0) h
    · intro r _ hr; simp [extV, extMat, hr]
    · intro h; exact absurd (Finset.mem_univ e0) h
  have hb_ext : ∀ (U : Matrix.unitaryGroup I ℂ) (V : Matrix.unitaryGroup J7 ℂ),
      b (U * extV V) = ((V.valᴴ * subM U * V.val) e1' e1').re := by
    intro U V
    dsimp only [b]; congr 1
    have hmul : (U * extV V).valᴴ * D * (U * extV V).val =
        (extV V).valᴴ * (U.valᴴ * D * U.val) * (extV V).val := by
      change (U.val * (extV V).val)ᴴ * D * (U.val * (extV V).val) = _
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [hmul]
    have hsplit : ∀ f : I → ℂ, ∑ r : I, f r = f e0 + ∑ r : J7, f r.val := by
      intro f
      let e : {r : I // r = e0} ⊕ J7 ≃ I := Equiv.sumCompl (· = e0)
      rw [← e.sum_comp, Fintype.sum_sum_type, Fintype.sum_unique]; rfl
    rw [Matrix.mul_apply, hsplit]
    have h0 : (extV V).val e0 e1 = 0 := by simp [extV, extMat, he01]
    rw [h0, mul_zero, zero_add, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hs_val : (extV V).val s.val e1 = V.val s e1' := by simp [extV, extMat, s.property, he01, e1']
    rw [hs_val]
    congr 1
    conv_lhs => rw [Matrix.mul_apply, hsplit]
    conv_rhs => rw [Matrix.mul_apply]
    have h0' : (extV V).valᴴ e1 e0 = 0 := by simp [Matrix.conjTranspose_apply, extV, extMat, he01]
    rw [h0', zero_mul, zero_add]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hr_val : (extV V).valᴴ e1 r.val = V.valᴴ e1' r := by
      simp [Matrix.conjTranspose_apply, extV, extMat, r.property, he01, e1']
    rw [hr_val]
  -- Exact traces of `subM U` (`t1 = -a`, `t2 = 6 + a^2`, `t3 = -a^3`, `t4 = 6 + a^4`)!
  have hsub_traces : ∀ U : Matrix.unitaryGroup I ℂ,
      (subM U).IsHermitian ∧
      (subM U).trace.re = -a U ∧
      ((subM U) ^ 2).trace.re = 6 + a U ^ 2 ∧
      ((subM U) ^ 3).trace.re = -(a U ^ 3) ∧
      ((subM U) ^ 4).trace.re = 6 + a U ^ 4 := by
    intro U
    set A : Matrix I I ℂ := U.valᴴ * D * U.val
    have hA_herm : A.IsHermitian := by
      change (U.valᴴ * D * U.val)ᴴ = U.valᴴ * D * U.val
      simp [Matrix.conjTranspose_mul, Matrix.mul_assoc, hD_herm.eq]
    have hA_sq : A * A = 1 := by
      calc (U.valᴴ * D * U.val) * (U.valᴴ * D * U.val)
          = U.valᴴ * D * (U.val * U.valᴴ) * D * U.val := by simp only [Matrix.mul_assoc]
        _ = U.valᴴ * (D * D) * U.val := by
            rw [show U.val * U.valᴴ = 1 from U.property.2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hD_sq, Matrix.mul_one, show U.valᴴ * U.val = 1 from U.property.1]
    have hA_tr : A.trace.re = 0 := by
      have htr : A.trace = D.trace := by
        dsimp [A]; rw [Matrix.trace_mul_cycle, show U.val * U.valᴴ = 1 from U.property.2, Matrix.one_mul]
      rw [htr, hD_tr]
    have hA00_im : (A e0 e0).im = 0 := by
      have h := congrArg Complex.im (congrFun (congrFun hA_herm.eq e0) e0)
      simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im] at h; linarith
    have hA00_eq : A e0 e0 = (a U : ℂ) := Complex.ext rfl hA00_im
    have hsplit : ∀ f : I → ℂ, ∑ r : I, f r = f e0 + ∑ r : J7, f r.val := by
      intro f
      let e : {r : I // r = e0} ⊕ J7 ≃ I := Equiv.sumCompl (· = e0)
      rw [← e.sum_comp, Fintype.sum_sum_type, Fintype.sum_unique]; rfl
    have hM_herm : (subM U).IsHermitian := by
      ext r s
      simpa [subM, A, Matrix.conjTranspose_apply] using congrFun (congrFun hA_herm.eq r.val) s.val
    let g : J7 → ℂ := fun r => A r.val e0
    have hM_tr : (subM U).trace = -((a U : ℂ)) := by
      have h1 : A.trace = A e0 e0 + (subM U).trace := by
        simp only [Matrix.trace, Matrix.diag]; exact hsplit _
      have htr0 : A.trace = 0 := by
        have h : A.trace = D.trace := by
          dsimp [A]; rw [Matrix.trace_mul_cycle, show U.val * U.valᴴ = 1 from U.property.2, Matrix.one_mul]
        rw [h, hD_tr0]
      rw [htr0, hA00_eq] at h1
      exact eq_neg_of_add_eq_zero_right h1.symm
    -- Rank-1 identity `M^2 = 1 - g gᴴ`, `M g = -a g`, `gᴴ g = 1 - a^2`!
    have hgnorm : (∑ r : J7, star (g r) * g r) = (1 - a U ^ 2 : ℝ) := by
      have h := congrFun (congrFun hA_sq e0) e0
      rw [Matrix.mul_apply, Matrix.one_apply_eq, hsplit] at h
      have hterm : ∀ r : J7, A e0 r.val * A r.val e0 = star (g r) * g r := fun r => by
        dsimp [g]; congr 1
        simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hA_herm.eq e0) r.val).symm
      simp_rw [hterm] at h
      rw [hA00_eq] at h
      push_cast; linear_combination h
    have hM2 : subM U * subM U = 1 - Matrix.of (fun r s : J7 => g r * star (g s)) := by
      ext r s
      have h := congrFun (congrFun hA_sq r.val) s.val
      rw [Matrix.mul_apply, hsplit] at h
      have h1 : A r.val e0 * A e0 s.val = g r * star (g s) := by
        dsimp [g]; congr 1
        simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hA_herm.eq e0) s.val).symm
      have h2 : (1 : Matrix I I ℂ) r.val s.val = (1 : Matrix J7 J7 ℂ) r s := by
        simp [Matrix.one_apply, Subtype.val_injective.eq_iff]
      simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.of_apply, subM]
      rw [h1, h2] at h
      exact eq_sub_of_add_eq' h
    have hMg : ∀ r : J7, (∑ k : J7, subM U r k * g k) = -(a U : ℂ) * g r := by
      intro r
      have h := congrFun (congrFun hA_sq r.val) e0
      rw [Matrix.mul_apply, hsplit, Matrix.one_apply_ne r.property, hA00_eq] at h
      change (∑ k : J7, A r.val k.val * A k.val e0) = -(a U : ℂ) * A r.val e0
      linear_combination h
    have hM3 : subM U ^ 3 = subM U + (a U : ℂ) • Matrix.of (fun r s : J7 => g r * star (g s)) := by
      rw [pow_succ', sq, hM2, Matrix.mul_sub, Matrix.mul_one]
      ext r s
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.mul_apply, Matrix.of_apply]
      have h1 : (∑ k : J7, subM U r k * (g k * star (g s))) = -(a U : ℂ) * (g r * star (g s)) := by
        rw [show (∑ k : J7, subM U r k * (g k * star (g s))) =
          (∑ k : J7, subM U r k * g k) * star (g s) by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by ring, hMg r]
        ring
      rw [h1]; ring
    have hM4 : subM U ^ 4 =
        (1 : Matrix J7 J7 ℂ) - ((1 + a U ^ 2 : ℝ) : ℂ) • Matrix.of (fun r s : J7 => g r * star (g s)) := by
      rw [pow_succ, hM3, Matrix.add_mul, hM2, Matrix.smul_mul]
      ext r s
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.mul_apply, Matrix.of_apply]
      have h1 : (∑ k : J7, g r * star (g k) * subM U k s) = -(a U : ℂ) * (g r * star (g s)) := by
        have hgs : (∑ k : J7, star (g k) * subM U k s) = -(a U : ℂ) * star (g s) := by
          have hstar := congrArg star (hMg s)
          rw [star_sum, star_mul', star_neg, Complex.star_def, Complex.conj_ofReal] at hstar
          simp only [Complex.star_def]
          rw [← hstar]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [map_mul, show (starRingEnd ℂ) (subM U s k) = subM U k s from by
            simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hM_herm.eq k) s]
          ring
        rw [show (∑ k : J7, g r * star (g k) * subM U k s) =
          g r * ∑ k : J7, star (g k) * subM U k s by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring, hgs]
        ring
      rw [h1]; push_cast; ring
    have hG_tr : (Matrix.of (fun r s : J7 => g r * star (g s))).trace = ((1 - a U ^ 2 : ℝ) : ℂ) := by
      simp only [Matrix.trace, Matrix.diag, Matrix.of_apply]
      rw [← hgnorm]
      exact Finset.sum_congr rfl fun r _ => mul_comm _ _
    have h1_tr : (1 : Matrix J7 J7 ℂ).trace = (7 : ℂ) := by
      rw [Matrix.trace_one]; exact_mod_cast (by exact_mod_cast hcardJ7 : Fintype.card J7 = 7)
    refine ⟨hM_herm, by rw [hM_tr]; simp, ?_, ?_, ?_⟩
    · rw [sq, hM2, Matrix.trace_sub, h1_tr, hG_tr]
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.re_ofNat]; ring
    · rw [hM3, Matrix.trace_add, Matrix.trace_smul, hM_tr, hG_tr, smul_eq_mul]
      simp only [Complex.add_re, Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring
    · rw [hM4, Matrix.trace_sub, Matrix.trace_smul, h1_tr, hG_tr, smul_eq_mul]
      simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat]; ring
  -- Step 3: Compute `E[a^p * b^q]` by Fubini with `U ↦ U * extV V` and `frameHaar_col_hermitian_moments` on `U(7)`!
  have hcond : ∀ (p q : ℕ),
      (∫ U, a U ^ p * b U ^ q ∂μ) =
        ∫ U, a U ^ p * (∫ V, ((V.valᴴ * subM U * V.val) e1' e1').re ^ q ∂ν7) ∂μ := by
    intro p q
    have ha_cont : Continuous a :=
      Complex.continuous_re.comp (((continuous_subtype_val.matrix_conjTranspose.mul continuous_const).mul
        continuous_subtype_val).matrix_elem e0 e0)
    have hb_cont : Continuous b :=
      Complex.continuous_re.comp (((continuous_subtype_val.matrix_conjTranspose.mul continuous_const).mul
        continuous_subtype_val).matrix_elem e1 e1)
    have hprod_cont : Continuous (fun w : Matrix.unitaryGroup I ℂ × Matrix.unitaryGroup J7 ℂ =>
        a (w.1 * extV w.2) ^ p * b (w.1 * extV w.2) ^ q) :=
      ((ha_cont.comp (continuous_fst.mul (hext_cont.comp continuous_snd))).pow p).mul
        ((hb_cont.comp (continuous_fst.mul (hext_cont.comp continuous_snd))).pow q)
    have hprod_int : Integrable (fun w : Matrix.unitaryGroup I ℂ × Matrix.unitaryGroup J7 ℂ =>
        a (w.1 * extV w.2) ^ p * b (w.1 * extV w.2) ^ q) (μ.prod ν7) :=
      hprod_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have h1 : (∫ U, a U ^ p * b U ^ q ∂μ) =
        ∫ V, (∫ U, a (U * extV V) ^ p * b (U * extV V) ^ q ∂μ) ∂ν7 := by
      have hinv : ∀ V : Matrix.unitaryGroup J7 ℂ,
          (∫ U, a (U * extV V) ^ p * b (U * extV V) ^ q ∂μ) = ∫ U, a U ^ p * b U ^ q ∂μ :=
        fun V => frameHaar_integral_mul_right (fun U => a U ^ p * b U ^ q) (extV V)
      simp_rw [hinv, integral_const, probReal_univ, one_smul]
    rw [h1, ← MeasureTheory.integral_integral_swap hprod_int]
    refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
    simp_rw [ha_ext U, hb_ext U, integral_const_mul]
  have hinner_b : ∀ U : Matrix.unitaryGroup I ℂ,
      (∫ V, ((V.valᴴ * subM U * V.val) e1' e1').re ^ 1 ∂ν7) = -a U / 7 ∧
      (∫ V, ((V.valᴴ * subM U * V.val) e1' e1').re ^ 2 ∂ν7) = (3 + a U ^ 2) / 28 ∧
      (∫ V, ((V.valᴴ * subM U * V.val) e1' e1').re ^ 3 ∂ν7) = -(3 * a U + a U ^ 3) / 84 ∧
      (∫ V, ((V.valᴴ * subM U * V.val) e1' e1').re ^ 4 ∂ν7) = (a U ^ 4 + 3 * a U ^ 2 + 6) / 210 := by
    intro U
    obtain ⟨hMh, ht1, ht2, ht3, ht4⟩ := hsub_traces U
    have hm := frameHaar_col_hermitian_moments (J := J7) e1' (subM U) hMh
    dsimp only at hm
    rw [hcardJ7, ht1, ht2, ht3, ht4] at hm
    exact ⟨by linarith [hm.1], by linarith [hm.2.1], by linarith [hm.2.2.1], by linarith [hm.2.2.2]⟩
  have ha_cont : Continuous a :=
    Complex.continuous_re.comp (((continuous_subtype_val.matrix_conjTranspose.mul continuous_const).mul
      continuous_subtype_val).matrix_elem e0 e0)
  have hb_cont : Continuous b :=
    Complex.continuous_re.comp (((continuous_subtype_val.matrix_conjTranspose.mul continuous_const).mul
      continuous_subtype_val).matrix_elem e1 e1)
  have hint_a : ∀ k : ℕ, Integrable (fun U => a U ^ k) μ := fun k =>
    (ha_cont.pow k).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_ab : ∀ p q : ℕ, Integrable (fun U => a U ^ p * b U ^ q) μ := fun p q =>
    ((ha_cont.pow p).mul (hb_cont.pow q)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hab11 : (∫ U, a U * b U ∂μ) = -1 / 63 := by
    have h := hcond 1 1; simp_rw [(hinner_b _).1, pow_one] at h
    have hrew : (fun U => a U * (-a U / 7)) = fun U => -(1 / 7 : ℝ) * a U ^ 2 := by ext U; ring
    rw [hrew, integral_const_mul, ha2] at h; linarith
  have hb2 : (∫ U, b U ^ 2 ∂μ) = 1 / 9 := by
    have h := hcond 0 2; simp_rw [(hinner_b _).2.1, pow_zero, one_mul] at h
    rw [integral_div, integral_add (integrable_const 3) (hint_a 2), integral_const,
      probReal_univ, one_smul, ha2] at h; linarith
  have hab31 : (∫ U, a U ^ 3 * b U ∂μ) = -1 / 231 := by
    have h := hcond 3 1; simp_rw [(hinner_b _).1, pow_one] at h
    have hrew : (fun U => a U ^ 3 * (-a U / 7)) = fun U => -(1 / 7 : ℝ) * a U ^ 4 := by ext U; ring
    rw [hrew, integral_const_mul, ha4] at h; linarith
  have hab22 : (∫ U, a U ^ 2 * b U ^ 2 ∂μ) = 1 / 77 := by
    have h := hcond 2 2; simp_rw [(hinner_b _).2.1] at h
    have hrew : (fun U => a U ^ 2 * ((3 + a U ^ 2) / 28)) =
        fun U => (3 / 28 : ℝ) * a U ^ 2 + (1 / 28 : ℝ) * a U ^ 4 := by ext U; ring
    rw [hrew, integral_add ((hint_a 2).const_mul _) ((hint_a 4).const_mul _),
      integral_const_mul, integral_const_mul, ha2, ha4] at h; linarith
  have hab13 : (∫ U, a U * b U ^ 3 ∂μ) = -1 / 231 := by
    have h := hcond 1 3; simp_rw [(hinner_b _).2.2.1, pow_one] at h
    have hrew : (fun U => a U * (-(3 * a U + a U ^ 3) / 84)) =
        fun U => -(3 / 84 : ℝ) * a U ^ 2 + (-(1 / 84 : ℝ)) * a U ^ 4 := by ext U; ring
    rw [hrew, integral_add ((hint_a 2).const_mul _) ((hint_a 4).const_mul _),
      integral_const_mul, integral_const_mul, ha2, ha4] at h; linarith
  have hb4 : (∫ U, b U ^ 4 ∂μ) = 1 / 33 := by
    have h := hcond 0 4; simp_rw [(hinner_b _).2.2.2, pow_zero, one_mul] at h
    have hrew : (fun U => (a U ^ 4 + 3 * a U ^ 2 + 6) / 210) =
        fun U => (1 / 210 : ℝ) * a U ^ 4 + (3 / 210 : ℝ) * a U ^ 2 + (6 / 210 : ℝ) := by ext U; ring
    have hi12 : Integrable (fun U => (1 / 210 : ℝ) * a U ^ 4 + (3 / 210 : ℝ) * a U ^ 2) μ :=
      ((hint_a 4).const_mul _).add ((hint_a 2).const_mul _)
    rw [hrew, integral_add hi12 (integrable_const _),
      integral_add ((hint_a 4).const_mul _) ((hint_a 2).const_mul _),
      integral_const_mul, integral_const_mul, integral_const, probReal_univ,
      one_smul, ha2, ha4] at h; linarith
  -- Step 4: Exact `E[v3^2] = 1/21` and `E[v3^4] = 1/154`!
  have hv3_2 : (∫ U, qubitBloch3 (haarRank2ReducedDensity U).matrix ^ 2 ∂μ) = 1 / 21 := by
    simp_rw [hv3_eq]
    have hrew : (fun U => ((a U + b U) / 2) ^ 2) =
        fun U => (1 / 4 : ℝ) * (a U ^ 2 + 2 * (a U * b U) + b U ^ 2) := by ext U; ring
    have hi1 : Integrable (fun U => a U ^ 2) μ := hint_a 2
    have hi2 : Integrable (fun U => 2 * (a U * b U)) μ := by
      have h : Integrable (fun U => a U * b U) μ := by simpa using hint_ab 1 1
      exact h.const_mul 2
    have hi3 : Integrable (fun U => b U ^ 2) μ := by simpa using hint_ab 0 2
    have hi12 : Integrable (fun U => a U ^ 2 + 2 * (a U * b U)) μ := hi1.add hi2
    rw [hrew, integral_const_mul, integral_add hi12 hi3, integral_add hi1 hi2,
      integral_const_mul, ha2, hab11, hb2]
    norm_num
  have hv3_4 : (∫ U, qubitBloch3 (haarRank2ReducedDensity U).matrix ^ 4 ∂μ) = 1 / 154 := by
    simp_rw [hv3_eq]
    have hrew : (fun U => ((a U + b U) / 2) ^ 4) =
        fun U => (1 / 16 : ℝ) * (a U ^ 4 + 4 * (a U ^ 3 * b U) + 6 * (a U ^ 2 * b U ^ 2) +
          4 * (a U * b U ^ 3) + b U ^ 4) := by ext U; ring
    rw [hrew, integral_const_mul]
    have hi1 : Integrable (fun U => a U ^ 4) μ := hint_a 4
    have hi2 : Integrable (fun U => 4 * (a U ^ 3 * b U)) μ := by
      have h : Integrable (fun U => a U ^ 3 * b U) μ := by simpa using hint_ab 3 1
      exact h.const_mul 4
    have hi3 : Integrable (fun U => 6 * (a U ^ 2 * b U ^ 2)) μ := (hint_ab 2 2).const_mul 6
    have hi4 : Integrable (fun U => 4 * (a U * b U ^ 3)) μ := by
      have h : Integrable (fun U => a U * b U ^ 3) μ := by simpa using hint_ab 1 3
      exact h.const_mul 4
    have hi5 : Integrable (fun U => b U ^ 4) μ := by simpa using hint_ab 0 4
    have hi12 : Integrable (fun U => a U ^ 4 + 4 * (a U ^ 3 * b U)) μ := hi1.add hi2
    have hi123 : Integrable (fun U => a U ^ 4 + 4 * (a U ^ 3 * b U) + 6 * (a U ^ 2 * b U ^ 2)) μ := hi12.add hi3
    have hi1234 : Integrable (fun U => a U ^ 4 + 4 * (a U ^ 3 * b U) + 6 * (a U ^ 2 * b U ^ 2) +
        4 * (a U * b U ^ 3)) μ := hi123.add hi4
    rw [integral_add hi1234 hi5, integral_add hi123 hi4, integral_add hi12 hi3, integral_add hi1 hi2,
      integral_const_mul, integral_const_mul, integral_const_mul, ha4, hab31, hab22, hab13, hb4]
    norm_num
  -- Step 5: Apply `qubit_so3_invariant_moments` using left-invariance of `frameHaar`!
  have hρ_cont : ∀ i j : Fin 2, Continuous (fun U : Matrix.unitaryGroup I ℂ => (haarRank2ReducedDensity U).matrix i j) := by
    intro i j
    dsimp [haarRank2ReducedDensity]
    refine continuous_const.mul (continuous_finset_sum _ fun k _ => ?_)
    exact ((continuous_subtype_val.matrix_elem (i, k) (0, 0)).mul
        (continuous_star.comp (continuous_subtype_val.matrix_elem (j, k) (0, 0)))).add
      ((continuous_subtype_val.matrix_elem (i, k) (0, 1)).mul
        (continuous_star.comp (continuous_subtype_val.matrix_elem (j, k) (0, 1))))
  have hso3 := qubit_so3_invariant_moments μ haarRank2ReducedDensity
    (fun i j => (hρ_cont i j).aestronglyMeasurable)
    (fun W _ F _ => by
      let Wkron : Matrix.unitaryGroup I ℂ :=
        ⟨Matrix.kroneckerMap (· * ·) W.val (1 : Matrix (Fin 4) (Fin 4) ℂ), by
          rw [Matrix.mem_unitaryGroup_iff']
          change (Matrix.kroneckerMap (· * ·) W.val (1 : Matrix (Fin 4) (Fin 4) ℂ))ᴴ *
            Matrix.kroneckerMap (· * ·) W.val 1 = 1
          rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
            show W.valᴴ * W.val = 1 from W.property.1, Matrix.mul_one, Matrix.one_kronecker_one]⟩
      have hrew : ∀ U : Matrix.unitaryGroup I ℂ,
          F (W.val * (haarRank2ReducedDensity U).matrix * W.valᴴ) =
            F (haarRank2ReducedDensity (Wkron * U)).matrix := fun U =>
        congrArg F (haarRank2ReducedDensity_left_local W U).symm
      simp_rw [hrew]
      exact frameHaar_integral_mul_left (fun U => F (haarRank2ReducedDensity U).matrix) Wkron)
  dsimp only at hso3
  rw [hv3_2, hv3_4] at hso3
  have hp2 : (∫ U, powerMoment 2 (haarRank2ReducedDensity U).matrix ∂μ) = 4 / 7 := by linarith [hso3.1]
  have hp3 : (∫ U, powerMoment 3 (haarRank2ReducedDensity U).matrix ∂μ) = 5 / 14 := by linarith [hso3.2.1]
  have hp4 : (∫ U, powerMoment 4 (haarRank2ReducedDensity U).matrix ∂μ) = 291 / 1232 := by linarith [hso3.2.2.1]
  have hc2_m : c2FredholmQubit (∫ U, powerMoment 2 (haarRank2ReducedDensity U).matrix ∂μ)
      (∫ U, powerMoment 4 (haarRank2ReducedDensity U).matrix ∂μ) = -17 / 308 := by linarith [hso3.2.2.2]
  -- Also express `∫ c2` directly as the integral of `c2FredholmQubit` over `μ`
  have hp2_int : Integrable (fun U => powerMoment 2 (haarRank2ReducedDensity U).matrix) μ := by
    have hc : Continuous (fun U => powerMoment 2 (haarRank2ReducedDensity U).matrix) := by
      simp_rw [SixBirdsBH.Evaporation.powerMoment_two_eq_purity, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      refine Complex.continuous_re.comp (continuous_finset_sum _ fun a _ =>
        continuous_finset_sum _ fun b _ => (hρ_cont a b).mul (hρ_cont b a))
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hp4_int : Integrable (fun U => powerMoment 4 (haarRank2ReducedDensity U).matrix) μ := by
    have hc : Continuous (fun U => powerMoment 4 (haarRank2ReducedDensity U).matrix) := by
      simp_rw [(qubit_bloch_moment_identities _).2.2.1]
      have hb1 : Continuous (fun U => qubitBloch1 (haarRank2ReducedDensity U).matrix) :=
        continuous_const.mul (Complex.continuous_re.comp (hρ_cont 0 1))
      have hb2 : Continuous (fun U => qubitBloch2 (haarRank2ReducedDensity U).matrix) :=
        continuous_const.mul (Complex.continuous_im.comp (hρ_cont 1 0))
      have hb3 : Continuous (fun U => qubitBloch3 (haarRank2ReducedDensity U).matrix) :=
        Complex.continuous_re.comp ((hρ_cont 0 0).sub (hρ_cont 1 1))
      fun_prop
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hc2_int : (∫ U, c2FredholmQubit (powerMoment 2 (haarRank2ReducedDensity U).matrix)
      (powerMoment 4 (haarRank2ReducedDensity U).matrix) ∂μ) = -17 / 308 := by
    unfold c2FredholmQubit
    have hsub : Integrable (fun U => (3 : ℝ) - 7 * powerMoment 2 (haarRank2ReducedDensity U).matrix) μ :=
      (integrable_const (3 : ℝ)).sub (hp2_int.const_mul 7)
    rw [integral_add hsub (hp4_int.const_mul 4),
      integral_sub (integrable_const (3 : ℝ)) (hp2_int.const_mul 7),
      integral_const, integral_const_mul, integral_const_mul, probReal_univ,
      one_smul, hp2, hp4]
    norm_num
  exact ⟨hp2, hp3, hp4, hc2_m, hc2_int⟩

/-! ### Part B.2: Genuine Unwhitened Complex Gaussian Integration on `ℂ^{(Fin 2 × Fin 4) × Fin 2}` -/

/-- Unwhitened normalized 1-qubit reduced density `ρ_R^{unw}(G) = Tr_{Fin 4 × Fin 2}(G Gᴴ) / ‖G‖²`
for `G ∈ EuclideanSpace ℂ (Fin 2 × (Fin 4 × Fin 2))` (defaulting to `I_2 / 2` on the null point `G = 0`). -/
def unwhitenedGaussianQubitDensity (G : EuclideanSpace ℂ (Fin 2 × (Fin 4 × Fin 2))) : Density (Fin 2) :=
  if hG : G = 0 then
    { matrix := (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
      positive := Matrix.PosSemidef.one.smul (by norm_num : (0 : ℝ) ≤ 1 / 2)
      trace_one := by simp [Matrix.trace_one, Complex.real_smul] }
  else
    { matrix := fun a b =>
        ((‖G‖ ^ 2 : ℝ)⁻¹ : ℂ) * ∑ p : Fin 4 × Fin 2, G (a, p) * star (G (b, p))
      positive := by
        let M : Matrix (Fin 2) (Fin 4 × Fin 2) ℂ := fun a p => G (a, p)
        have hEq : (fun a b : Fin 2 =>
            ((‖G‖ ^ 2 : ℝ)⁻¹ : ℂ) * ∑ p : Fin 4 × Fin 2, G (a, p) * star (G (b, p))) =
            ((‖G‖ ^ 2)⁻¹ : ℝ) • (M * Mᴴ) := by
          ext a b; simp [M, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.real_smul]
        rw [hEq]
        exact (Matrix.posSemidef_self_mul_conjTranspose M).smul (inv_nonneg.mpr (sq_nonneg _))
      trace_one := by
        have hpos : (0 : ℝ) < ‖G‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hG)
        simp only [Matrix.trace, Matrix.diag, ← Finset.mul_sum]
        have hsum : (∑ a : Fin 2, ∑ p : Fin 4 × Fin 2, G (a, p) * star (G (a, p))) = ((‖G‖ ^ 2 : ℝ) : ℂ) := by
          rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
          push_cast
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun p _ => ?_
          rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
        rw [hsum, ← Complex.ofReal_inv, ← Complex.ofReal_mul, inv_mul_cancel₀ hpos.ne', Complex.ofReal_one] }

/-- Exact unwhitened complex Gaussian moments on `ℂ^{8 × 2} ≃ ℂ^{2 × 8}`:
`E[p_2] = 10/17 ≠ 4/7`, `E[p_3] = 13/34`, `E[p_4] = 5/19`, and `C_2 = -21/323`, derived
directly by Bochner integration over `vecGaussian (Fin 2 × (Fin 4 × Fin 2))`. -/
theorem unwhitened_gaussian_d8_k2_r2_exact_moments_and_c2 :
    let μ := vecGaussian (Fin 2 × (Fin 4 × Fin 2))
    let p2_mean := ∫ G, powerMoment 2 (unwhitenedGaussianQubitDensity G).matrix ∂μ
    let p3_mean := ∫ G, powerMoment 3 (unwhitenedGaussianQubitDensity G).matrix ∂μ
    let p4_mean := ∫ G, powerMoment 4 (unwhitenedGaussianQubitDensity G).matrix ∂μ
    p2_mean = 10 / 17 ∧
    p2_mean ≠ 4 / 7 ∧
    p3_mean = 13 / 34 ∧
    p4_mean = 5 / 19 ∧
    c2FredholmQubit p2_mean p4_mean = -21 / 323 := by
  dsimp only
  let J := Fin 2 × (Fin 4 × Fin 2)
  let μ := vecGaussian J
  let j0 : J := (0, (0, 0))
  let D : Matrix J J ℂ := Matrix.diagonal fun p : J => if p.1 = 0 then (1 : ℂ) else -1
  have hD_herm : D.IsHermitian := by
    ext p q
    simp only [D, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
    by_cases hpq : p = q
    · subst hpq; split_ifs <;> simp
    · simp [hpq, Ne.symm hpq]
  have hD_sq : D * D = 1 := by
    ext p q
    simp only [D, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
    by_cases hpq : p = q
    · subst hpq; split_ifs <;> simp
    · simp [hpq]
  have hD_tr : D.trace.re = 0 := by
    have h0 : D.trace = 0 := by
      dsimp [D, J]
      rw [Matrix.trace_diagonal, Fintype.sum_prod_type]
      simp [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_four]
      norm_num
    rw [h0, Complex.zero_re]
  have hD_pow : ∀ k : ℕ, D ^ (2 * k) = 1 ∧ D ^ (2 * k + 1) = D := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      refine ⟨?_, ?_⟩
      · rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, pow_succ, ih.2, hD_sq]
      · rw [pow_succ, show 2 * (k + 1) = (2 * k + 1) + 1 by omega, pow_succ, ih.2, hD_sq, Matrix.one_mul]
  -- Left unitary action of `W ∈ U(2)` on `J = Fin 2 × (Fin 4 × Fin 2)`
  let Wlift (W : Matrix.unitaryGroup (Fin 2) ℂ) : Matrix.unitaryGroup J ℂ :=
    ⟨Matrix.kroneckerMap (· * ·) W.val (1 : Matrix (Fin 4 × Fin 2) (Fin 4 × Fin 2) ℂ), by
      rw [Matrix.mem_unitaryGroup_iff']
      change (Matrix.kroneckerMap (· * ·) W.val (1 : Matrix (Fin 4 × Fin 2) (Fin 4 × Fin 2) ℂ))ᴴ *
        Matrix.kroneckerMap (· * ·) W.val 1 = 1
      rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
        show W.valᴴ * W.val = 1 from W.property.1, Matrix.mul_one, Matrix.one_kronecker_one]⟩
  have hleft_cov : ∀ (W : Matrix.unitaryGroup (Fin 2) ℂ) (G : EuclideanSpace ℂ J),
      (unwhitenedGaussianQubitDensity (vecUnitaryIsometry (Wlift W) G)).matrix =
        W.val * (unwhitenedGaussianQubitDensity G).matrix * W.valᴴ := by
    intro W G
    by_cases hG : G = 0
    · subst hG
      have h0 : vecUnitaryIsometry (Wlift W) 0 = 0 := (vecUnitaryIsometry (Wlift W)).map_zero
      rw [h0]
      simp only [unwhitenedGaussianQubitDensity, ↓reduceDIte, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one, show W.val * W.valᴴ = 1 from W.property.2]
    · have hWG : vecUnitaryIsometry (Wlift W) G ≠ 0 := by
        intro h0; apply hG; exact (vecUnitaryIsometry (Wlift W)).injective (h0.trans (vecUnitaryIsometry (Wlift W)).map_zero.symm)
      have hnorm : ‖vecUnitaryIsometry (Wlift W) G‖ = ‖G‖ := (vecUnitaryIsometry (Wlift W)).norm_map G
      simp only [unwhitenedGaussianQubitDensity, hG, hWG, ↓reduceDIte, hnorm]
      ext a b
      have hact : ∀ (c : Fin 2) (p : Fin 4 × Fin 2),
          (vecUnitaryIsometry (Wlift W) G) (c, p) = ∑ x : Fin 2, W.val c x * G (x, p) := by
        intro c p
        change ((Wlift W).val *ᵥ G.ofLp) (c, p) = _
        rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_eq_single p]
        · simp [Wlift, Matrix.kroneckerMap_apply]
        · intro p' _ hp'; simp [Wlift, Matrix.kroneckerMap_apply, Ne.symm hp']
        · intro hp; exact absurd (Finset.mem_univ p) hp
      simp_rw [hact, star_sum, star_mul']
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
      have hrew : ∀ y : Fin 2, (∑ x : Fin 2, W.val a x *
          (((‖G‖ ^ 2 : ℝ)⁻¹ : ℂ) * ∑ p : Fin 4 × Fin 2, G (x, p) * star (G (y, p)))) * star (W.val b y) =
          ∑ p : Fin 4 × Fin 2, ∑ x : Fin 2, ((‖G‖ ^ 2 : ℝ)⁻¹ : ℂ) *
            (W.val a x * G (x, p) * (star (G (y, p)) * star (W.val b y))) := by
        intro y
        rw [Finset.sum_mul]
        have hrew' : ∀ x : Fin 2, W.val a x *
            (((‖G‖ ^ 2 : ℝ)⁻¹ : ℂ) * ∑ p : Fin 4 × Fin 2, G (x, p) * star (G (y, p))) * star (W.val b y) =
            ∑ p : Fin 4 × Fin 2, ((‖G‖ ^ 2 : ℝ)⁻¹ : ℂ) *
              (W.val a x * G (x, p) * (star (G (y, p)) * star (W.val b y))) := by
          intro x
          simp only [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun p _ => by ring
        simp_rw [hrew']
        rw [Finset.sum_comm]
      simp_rw [hrew]
      conv_rhs => rw [Finset.sum_comm]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp only [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by ring
  -- Exact identity for `v3 G` on `G ≠ 0`: `qubitBloch3 (ρ G) = hermQuadForm D G / ‖G‖^2`!
  have hv3_eq : ∀ G : EuclideanSpace ℂ J, G ≠ 0 →
      qubitBloch3 (unwhitenedGaussianQubitDensity G).matrix = hermQuadForm D G / ‖G‖ ^ 2 := by
    intro G hG
    simp only [qubitBloch3, unwhitenedGaussianQubitDensity, hG, ↓reduceDIte, hermQuadForm]
    have hnum : (∑ p : Fin 4 × Fin 2, G (0, p) * star (G (0, p)) -
        ∑ p : Fin 4 × Fin 2, G (1, p) * star (G (1, p))) =
        star G.ofLp ⬝ᵥ (D *ᵥ G.ofLp) := by
      conv_rhs => rw [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]
      have hterm : ∀ (c : Fin 2) (p : Fin 4 × Fin 2),
          star G.ofLp (c, p) * (D *ᵥ G.ofLp) (c, p) =
          (if c = 0 then (1 : ℂ) else -1) * (G (c, p) * star (G (c, p))) := by
        intro c p
        rw [Matrix.mulVec_diagonal]; dsimp [D]; ring
      simp_rw [hterm]
      simp [Finset.sum_neg_distrib, sub_eq_add_neg]
    rw [← mul_sub, hnum, ← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, inv_mul_eq_div]
  have hmeas_entry : ∀ i j : Fin 2, Measurable (fun G : EuclideanSpace ℂ J =>
      (unwhitenedGaussianQubitDensity G).matrix i j) := by
    intro i j
    have heq : (fun G : EuclideanSpace ℂ J => (unwhitenedGaussianQubitDensity G).matrix i j) =
        fun G => if G = 0 then ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) i j
          else ((‖G‖ ^ 2 : ℝ)⁻¹ : ℂ) * ∑ p : Fin 4 × Fin 2, G (i, p) * star (G (j, p)) := by
      ext G; by_cases hG : G = 0 <;> simp [unwhitenedGaussianQubitDensity, hG]
    rw [heq]
    refine Measurable.ite (measurableSet_singleton 0) measurable_const ?_
    exact Measurable.mul
      (Complex.continuous_ofReal.measurable.comp (continuous_norm.pow 2).measurable).inv
      (Finset.measurable_sum _ fun p _ =>
        (PiLp.continuous_apply 2 _ (i, p)).measurable.mul
          (continuous_star.comp (PiLp.continuous_apply 2 _ (j, p))).measurable)
  -- Compute `E_μ[v3^2] = 1/17` and `E_μ[v3^4] = 3/323` via `vecGaussian_eq_frameHaar_of_degree_zero`!
  have hv3_meas : Measurable (fun G : EuclideanSpace ℂ J =>
      qubitBloch3 (unwhitenedGaussianQubitDensity G).matrix) :=
    Complex.continuous_re.measurable.comp ((hmeas_entry 0 0).sub (hmeas_entry 1 1))
  have hcardJ : (Fintype.card J : ℝ) = 16 := by norm_num [J]
  have hD2_tr : (D ^ 2).trace.re = 16 := by rw [(hD_pow 1).1]; simp [Matrix.trace_one, J]
  have hD3_tr : (D ^ 3).trace.re = 0 := by rw [(hD_pow 1).2]; exact hD_tr
  have hD4_tr : (D ^ 4).trace.re = 16 := by rw [(hD_pow 2).1]; simp [Matrix.trace_one, J]
  have hv3_hom : ∀ (r : ℕ) (c : ℝ), 0 < c → ∀ G : EuclideanSpace ℂ J, G ≠ 0 →
      qubitBloch3 (unwhitenedGaussianQubitDensity (c • G)).matrix ^ r =
      qubitBloch3 (unwhitenedGaussianQubitDensity G).matrix ^ r := by
    intro r c hc G hG
    have hcG : c • G ≠ 0 := smul_ne_zero hc.ne' hG
    rw [hv3_eq (c • G) hcG, hv3_eq G hG]
    congr 1
    have hq : hermQuadForm D (c • G) = c ^ 2 * hermQuadForm D G := by
      unfold hermQuadForm
      have hsm : (c • G).ofLp = (c : ℂ) • G.ofLp := by ext p; simp [Complex.real_smul]
      rw [hsm, star_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        smul_eq_mul, Complex.star_def, Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul,
        ← sq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [hq, norm_smul, Real.norm_eq_abs, abs_of_pos hc, mul_pow,
      mul_div_mul_left _ _ (sq_pos_of_pos hc).ne']
  have hv3_bd : ∀ (r : ℕ) (G : EuclideanSpace ℂ J),
      |qubitBloch3 (unwhitenedGaussianQubitDensity G).matrix ^ r| ≤ 1 := by
    intro r G
    have hid := qubit_bloch_moment_identities (unwhitenedGaussianQubitDensity G)
    have hc2 := qubit_c2_fredholm_bloch_identity_and_separation (unwhitenedGaussianQubitDensity G)
    have hv3_le : |qubitBloch3 (unwhitenedGaussianQubitDensity G).matrix| ≤ 1 := by
      have hx : qubitBloch1 (unwhitenedGaussianQubitDensity G).matrix ^ 2 +
          qubitBloch2 (unwhitenedGaussianQubitDensity G).matrix ^ 2 +
          qubitBloch3 (unwhitenedGaussianQubitDensity G).matrix ^ 2 ≤ 1 := by linarith [hid.1, hc2.1.2]
      rw [abs_le]; constructor <;>
        nlinarith [sq_nonneg (qubitBloch1 (unwhitenedGaussianQubitDensity G).matrix),
          sq_nonneg (qubitBloch2 (unwhitenedGaussianQubitDensity G).matrix)]
    rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hv3_le
  have hact_cont : Continuous (fun p : Matrix.unitaryGroup J ℂ × EuclideanSpace ℂ J =>
      vecUnitaryIsometry p.1 p.2) := by
    apply (PiLp.continuous_toLp 2 _).comp
    apply continuous_pi; intro i
    change Continuous (fun p : Matrix.unitaryGroup J ℂ × EuclideanSpace ℂ J => ∑ j : J, p.1.val i j * p.2 j)
    exact continuous_finset_sum _ fun j _ =>
      ((continuous_subtype_val.comp continuous_fst).matrix_elem i j).mul
        ((PiLp.continuous_apply 2 _ j).comp continuous_snd)
  have hv3_unit : ∀ U : Matrix.unitaryGroup J ℂ,
      qubitBloch3 (unwhitenedGaussianQubitDensity (vecUnitaryIsometry U (EuclideanSpace.single j0 (1 : ℂ)))).matrix =
        ((U.valᴴ * D * U.val) j0 j0).re := by
    intro U
    have hne : vecUnitaryIsometry U (EuclideanSpace.single j0 (1 : ℂ)) ≠ 0 := by
      intro h0
      have hn := congrArg norm h0
      rw [(vecUnitaryIsometry U).norm_map, norm_zero] at hn; simp at hn
    rw [hv3_eq _ hne, (vecUnitaryIsometry U).norm_map]
    simp only [EuclideanSpace.norm_single, norm_one, one_pow, div_one]
    unfold hermQuadForm; congr 1
    change star (U.val *ᵥ (EuclideanSpace.single j0 (1 : ℂ)).ofLp) ⬝ᵥ
      (D *ᵥ (U.val *ᵥ (EuclideanSpace.single j0 (1 : ℂ)).ofLp)) = (U.valᴴ * D * U.val) j0 j0
    rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
      Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul]
    rw [dotProduct, Finset.sum_eq_single j0]
    · rw [Matrix.vecMul, dotProduct, Finset.sum_eq_single j0]
      · simp [EuclideanSpace.single_apply]
      · intro k _ hk; simp [hk]
      · intro h; exact absurd (Finset.mem_univ j0) h
    · intro k _ hk; simp [EuclideanSpace.single_apply, hk]
    · intro h; exact absurd (Finset.mem_univ j0) h
  have hhaar16 := frameHaar_col_hermitian_moments (J := J) j0 D hD_herm
  have hv3_2 : (∫ G, qubitBloch3 (unwhitenedGaussianQubitDensity G).matrix ^ 2 ∂μ) = 1 / 17 := by
    have hred := vecGaussian_eq_frameHaar_of_degree_zero (J := J) j0 1
      (fun G => qubitBloch3 (unwhitenedGaussianQubitDensity G).matrix ^ 2)
      ((hv3_meas.pow_const 2).comp hact_cont.measurable).aestronglyMeasurable
      (hv3_hom 2) (hv3_bd 2)
    simp_rw [hv3_unit] at hred
    rw [hred]
    have h := hhaar16.2.1; rw [hcardJ, hD_tr, hD2_tr] at h; linarith
  have hv3_4 : (∫ G, qubitBloch3 (unwhitenedGaussianQubitDensity G).matrix ^ 4 ∂μ) = 3 / 323 := by
    have hred := vecGaussian_eq_frameHaar_of_degree_zero (J := J) j0 1
      (fun G => qubitBloch3 (unwhitenedGaussianQubitDensity G).matrix ^ 4)
      ((hv3_meas.pow_const 4).comp hact_cont.measurable).aestronglyMeasurable
      (hv3_hom 4) (hv3_bd 4)
    simp_rw [hv3_unit] at hred
    rw [hred]
    have h := hhaar16.2.2.2; rw [hcardJ, hD_tr, hD2_tr, hD3_tr, hD4_tr] at h; linarith
  have hso3 := qubit_so3_invariant_moments μ unwhitenedGaussianQubitDensity
    (fun i j => (hmeas_entry i j).aestronglyMeasurable)
    (fun W _ F _ => by
      simp_rw [← hleft_cov W]
      exact (measurePreserving_vecUnitaryIsometry (Wlift W)).integral_comp
        (vecUnitaryIsometry (Wlift W)).toHomeomorph.measurableEmbedding
        (fun G => F (unwhitenedGaussianQubitDensity G).matrix))
  dsimp only at hso3
  rw [hv3_2, hv3_4] at hso3
  refine ⟨by linarith [hso3.1], by linarith [hso3.1], by linarith [hso3.2.1],
    by linarith [hso3.2.2.1], by linarith [hso3.2.2.2]⟩

end HaarAndGaussianPurity

/-! ## Section 5 (Part B — Uniform 3-Qubit Clifford Integration): Genuine Finite-Law Integration over `PhysicalNormalizerChannel (Fin 3)` -/

section UniformCliffordPurity

open SixBirdsBH.Evaporation SixBirdsBH.Evaporation.UniformNormalizerChannels
open SixBirdsBH.Limits.UniformPurity

/-- Standard 1-vs-2 qubit cut on 3 physical wires `Fin 3 ≃ Fin 1 ⊕ Fin 2`. -/
def cut3Qubit : Fin 3 ≃ Fin 1 ⊕ Fin 2 where
  toFun
    | ⟨0, _⟩ => .inl 0
    | ⟨1, _⟩ => .inr 0
    | ⟨2, _⟩ => .inr 1
  invFun
    | .inl _ => 0
    | .inr ⟨0, _⟩ => 1
    | .inr ⟨1, _⟩ => 2
  left_inv i := by fin_cases i <;> rfl
  right_inv x := by
    rcases x with a | b
    · fin_cases a; rfl
    · fin_cases b <;> rfl

/-- Rank-2 stabilizer input state `ρ_0 = (1/2) (I ⊗ |00⟩⟨00|)` on 3 qubits (`Basis (Fin 3)`). -/
def stabilizerRank2Input3 : Density (Basis (Fin 3)) where
  matrix := fun a b => if a = b ∧ a 1 = 0 ∧ a 2 = 0 then ((1 / 2 : ℝ) : ℂ) else 0
  positive := by
    have hdiag : (fun a b : Basis (Fin 3) =>
        if a = b ∧ a 1 = 0 ∧ a 2 = 0 then ((1 / 2 : ℝ) : ℂ) else 0) =
        Matrix.diagonal (fun a : Basis (Fin 3) => if a 1 = 0 ∧ a 2 = 0 then ((1 / 2 : ℝ) : ℂ) else 0) := by
      ext a b
      by_cases hab : a = b <;> simp [hab]
    rw [hdiag]
    exact Matrix.PosSemidef.diagonal fun a => by
      split_ifs
      · exact RCLike.nonneg_iff.mpr ⟨by norm_num, rfl⟩
      · exact le_rfl
  trace_one := by
    simp only [Matrix.trace, Matrix.diag]
    let e : Basis (Fin 3) ≃ Fin 2 × Fin 2 × Fin 2 :=
      ⟨fun a => (a 0, a 1, a 2), fun p i => match i with | 0 => p.1 | 1 => p.2.1 | 2 => p.2.2,
       fun a => by ext i; fin_cases i <;> rfl, fun ⟨x, y, z⟩ => rfl⟩
    rw [← e.symm.sum_comp]
    simp only [e, Equiv.coe_fn_symm_mk, Fintype.sum_prod_type, Fin.sum_univ_two]
    norm_num

private theorem stabilizerRank2Input3_purity : purity stabilizerRank2Input3 = 1 / 2 := by
  unfold purity
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, stabilizerRank2Input3]
  have hdiag : ∀ a : Basis (Fin 3),
      (∑ b : Basis (Fin 3),
        (if a = b ∧ a 1 = 0 ∧ a 2 = 0 then ((1 / 2 : ℝ) : ℂ) else 0) *
        (if b = a ∧ b 1 = 0 ∧ b 2 = 0 then ((1 / 2 : ℝ) : ℂ) else 0)) =
      if a 1 = 0 ∧ a 2 = 0 then ((1 / 4 : ℝ) : ℂ) else 0 := by
    intro a
    rw [Finset.sum_eq_single a]
    · by_cases h : a 1 = 0 ∧ a 2 = 0 <;> simp [h]; norm_num
    · intro b _ hb; simp [Ne.symm hb]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  simp_rw [hdiag]
  let e : Basis (Fin 3) ≃ Fin 2 × Fin 2 × Fin 2 :=
    ⟨fun a => (a 0, a 1, a 2), fun p i => match i with | 0 => p.1 | 1 => p.2.1 | 2 => p.2.2,
     fun a => by ext i; fin_cases i <;> rfl, fun ⟨x, y, z⟩ => rfl⟩
  rw [← e.symm.sum_comp]
  simp only [e, Equiv.coe_fn_symm_mk, Fintype.sum_prod_type, Fin.sum_univ_two, Complex.add_re]
  norm_num

/-- Helper: trace orthogonality of any two Hermitian 3-qubit Paulis `P, Q : Pauli (Fin 3)`. -/
private theorem pauli3_hermitian_trace_dichotomy (P Q : Pauli (Fin 3))
    (hP : P.matrixᴴ = P.matrix) (hQ : Q.matrixᴴ = Q.matrix) :
    ((P.x = Q.x ∧ P.z = Q.z) → Matrix.trace (P.matrix * Q.matrix) = 8 ∨
      Matrix.trace (P.matrix * Q.matrix) = -8) ∧
    (¬ (P.x = Q.x ∧ P.z = Q.z) → Matrix.trace (P.matrix * Q.matrix) = 0) := by
  have hcard : (Fintype.card (Basis (Fin 3)) : ℂ) = 8 := by
    have : Fintype.card (Basis (Fin 3)) = 8 := by decide
    exact_mod_cast this
  have hP2 : P.matrix * P.matrix = 1 := by
    have h := P.isometry; change P.matrixᴴ * P.matrix = 1 at h; rwa [hP] at h
  constructor
  · rintro ⟨hx, hz⟩
    let c : ℂ := phase Q.phaseIndex * star (phase P.phaseIndex)
    have hQeq : Q.matrix = c • P.matrix := by
      ext a b
      simp only [Pauli.matrix, Matrix.smul_apply, smul_eq_mul, hx, hz, c]
      have hu := phase_unit P.phaseIndex
      calc phase Q.phaseIndex * FiniteTensor.matrix (fun w => qubitPauli (Q.x w) (Q.z w)) a b
          = phase Q.phaseIndex * (star (phase P.phaseIndex) * phase P.phaseIndex) *
              FiniteTensor.matrix (fun w => qubitPauli (Q.x w) (Q.z w)) a b := by rw [hu, mul_one]
        _ = _ := by ring
    have hc_real : star c = c := by
      have h1 : Q.matrixᴴ = star c • P.matrix := by
        rw [hQeq, Matrix.conjTranspose_smul, hP]
      rw [hQ, hQeq] at h1
      have htr := congrArg (fun M => Matrix.trace (M * P.matrix)) h1
      simp only [Matrix.smul_mul, Matrix.trace_smul, hP2, Matrix.trace_one, hcard, smul_eq_mul] at htr
      have h8 : (8 : ℂ) ≠ 0 := by norm_num
      exact (mul_right_cancel₀ h8 htr).symm
    have hc_sq : c ^ 2 = 1 := by
      have hcc : star c * c = 1 := by
        dsimp [c]
        have hu1 := phase_unit Q.phaseIndex
        have hu2 := phase_unit P.phaseIndex
        calc star (phase Q.phaseIndex * star (phase P.phaseIndex)) * (phase Q.phaseIndex * star (phase P.phaseIndex))
            = (star (phase Q.phaseIndex) * phase Q.phaseIndex) * (star (phase P.phaseIndex) * phase P.phaseIndex) := by
              rw [star_mul', star_star]; ring
          _ = 1 := by rw [hu1, hu2, mul_one]
      rw [hc_real, ← sq] at hcc; exact hcc
    have hc_pm : c = 1 ∨ c = -1 := by
      have h0 : (c - 1) * (c + 1) = 0 := by linear_combination hc_sq
      rcases mul_eq_zero.mp h0 with h1 | h2
      · left; linear_combination h1
      · right; linear_combination h2
    rw [hQeq, Matrix.mul_smul, Matrix.trace_smul, hP2, Matrix.trace_one, hcard, smul_eq_mul]
    rcases hc_pm with hc | hc <;> rw [hc]
    · left; norm_num
    · right; norm_num
  · intro hne
    have htr_prod : Matrix.trace (P.matrix * Q.matrix) =
        (phase P.phaseIndex * phase Q.phaseIndex) *
        ∏ w : Fin 3, Matrix.trace (qubitPauli (P.x w) (P.z w) * qubitPauli (Q.x w) (Q.z w)) := by
      simp only [Pauli.matrix, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
      rw [← mul_assoc, mul_comm (phase Q.phaseIndex)]
      congr 1
      -- Trace of product of tensor matrices factors over `Fin 3`
      change (∑ a : Basis (Fin 3), ∑ b : Basis (Fin 3),
          FiniteTensor.matrix (fun w => qubitPauli (P.x w) (P.z w)) a b *
          FiniteTensor.matrix (fun w => qubitPauli (Q.x w) (Q.z w)) b a) =
        ∏ w : Fin 3, ∑ a : Qubit, ∑ b : Qubit,
          qubitPauli (P.x w) (P.z w) a b * qubitPauli (Q.x w) (Q.z w) b a
      dsimp only [FiniteTensor.matrix]
      have hprod_mul : ∀ a b : Basis (Fin 3),
          (∏ w : Fin 3, qubitPauli (P.x w) (P.z w) (a w) (b w)) *
          (∏ w : Fin 3, qubitPauli (Q.x w) (Q.z w) (b w) (a w)) =
          ∏ w : Fin 3, qubitPauli (P.x w) (P.z w) (a w) (b w) * qubitPauli (Q.x w) (Q.z w) (b w) (a w) :=
        fun a b => (Finset.prod_mul_distrib).symm
      simp_rw [hprod_mul]
      let e : Basis (Fin 3) ≃ Fin 2 × Fin 2 × Fin 2 :=
        ⟨fun a => (a 0, a 1, a 2), fun p i => match i with | 0 => p.1 | 1 => p.2.1 | 2 => p.2.2,
         fun a => by ext i; fin_cases i <;> rfl, fun ⟨x, y, z⟩ => rfl⟩
      rw [← e.symm.sum_comp]
      simp_rw [← e.symm.sum_comp]
      simp only [e, Equiv.coe_fn_symm_mk, Fintype.sum_prod_type, Fin.prod_univ_three, Fin.sum_univ_two]
      ring
    rw [htr_prod]
    have hex : ∃ w : Fin 3, P.x w ≠ Q.x w ∨ P.z w ≠ Q.z w := by
      by_contra hall; push_neg at hall
      exact hne ⟨funext fun w => (hall w).1, funext fun w => (hall w).2⟩
    obtain ⟨w0, hw0⟩ := hex
    have hzero_w0 : Matrix.trace (qubitPauli (P.x w0) (P.z w0) * qubitPauli (Q.x w0) (Q.z w0)) = 0 := by
      have hq : ∀ (x1 z1 x2 z2 : Bool), (x1 ≠ x2 ∨ z1 ≠ z2) →
          Matrix.trace (qubitPauli x1 z1 * qubitPauli x2 z2) = 0 := by
        intro x1 z1 x2 z2 hne
        cases x1 <;> cases z1 <;> cases x2 <;> cases z2
        all_goals
          try (exfalso; rcases hne with h | h <;> exact h rfl)
        all_goals
          simp [qubitPauli, xMatrix, zMatrix, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]
      exact hq _ _ _ _ hw0
    rw [Finset.prod_eq_zero (Finset.mem_univ w0) hzero_w0, mul_zero]

/-- Reindex 1-qubit radiation density `Density (Basis (Fin 1))` to `Density (Fin 2)`. -/
def basisFin1ToFin2Equiv : Basis (Fin 1) ≃ Fin 2 where
  toFun a := a 0
  invFun b _ := b
  left_inv a := by ext i; fin_cases i; rfl
  right_inv _ := rfl

def cliffordCutQubitDensity (C : PhysicalNormalizerChannel (Fin 3)) : Density (Fin 2) :=
  (cutRadiation cut3Qubit C stabilizerRank2Input3).reindex basisFin1ToFin2Equiv

/-- Pointwise 3-qubit stabilizer purity dichotomy: for EVERY Clifford channel
`C : PhysicalNormalizerChannel (Fin 3)`, the emitted 1-qubit density `ρ_R(C)` has purity
strictly in `{1/2, 1}`, hence `c2FredholmQubit (p_2 C) (p_4 C) = 0` pointwise! -/
theorem clifford_d8_k2_r2_pointwise_dichotomy (C : PhysicalNormalizerChannel (Fin 3)) :
    let ρ := cliffordCutQubitDensity C
    (powerMoment 2 ρ.matrix = 1 / 2 ∨ powerMoment 2 ρ.matrix = 1) ∧
    c2FredholmQubit (powerMoment 2 ρ.matrix) (powerMoment 4 ρ.matrix) = 0 ∧
    ¬ ((47 / 64 : ℝ) ≤ powerMoment 2 ρ.matrix ∧ powerMoment 2 ρ.matrix ≤ 53 / 64) := by
  dsimp only
  let ρ_raw := cutRadiation cut3Qubit C stabilizerRank2Input3
  -- Express `stabilizerRank2Input3` as `(1/8) • ∑_{b1,b2} (pStab b1 b2).matrix`
  let pStab (b1 b2 : Bool) : Pauli (Fin 3) :=
    ⟨0, fun _ => false, fun i => if i = 0 then false else if i = 1 then b1 else b2⟩
  have hqz : ∀ (z : Bool) (u v : Qubit),
      qubitPauli false z u v = if u = v then (if z && (u == 1) then (-1 : ℂ) else 1) else 0 := by
    intro z u v; cases z <;> fin_cases u <;> fin_cases v <;> simp [qubitPauli, zMatrix]
  have hpStab_herm : ∀ b1 b2 : Bool, (pStab b1 b2).matrixᴴ = (pStab b1 b2).matrix := by
    intro b1 b2
    ext a b
    simp only [Matrix.conjTranspose_apply, Pauli.matrix, Matrix.smul_apply, smul_eq_mul,
      FiniteTensor.matrix, pStab, phase, Fin.prod_univ_three, hqz]
    by_cases h0 : b 0 = a 0 <;> by_cases h1 : b 1 = a 1 <;> by_cases h2 : b 2 = a 2
    · rw [h0, h1, h2]
      simp only [↓reduceIte]
      cases b1 <;> cases b2 <;> simp [apply_ite star]
    · simp [h0, h1, h2, Ne.symm h2]
    · simp [h0, h1, h2, Ne.symm h1]
    · simp [h0, h1, h2, Ne.symm h1]
    · simp [h0, h1, h2, Ne.symm h0]
    · simp [h0, h1, h2, Ne.symm h0]
    · simp [h0, h1, h2, Ne.symm h0]
    · simp [h0, h1, h2, Ne.symm h0]
  have hρ0_decomp : stabilizerRank2Input3.matrix =
      ((1 / 8 : ℝ) : ℂ) • ((pStab false false).matrix + (pStab false true).matrix +
        (pStab true false).matrix + (pStab true true).matrix) := by
    ext a b
    simp only [stabilizerRank2Input3, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
      Pauli.matrix, FiniteTensor.matrix, pStab, phase, Fin.prod_univ_three, hqz]
    by_cases hab : a = b
    · subst hab
      simp only [↓reduceIte, Bool.false_and]
      have ha1 : a 1 = 0 ∨ a 1 = 1 := by generalize a 1 = t; fin_cases t <;> simp
      have ha2 : a 2 = 0 ∨ a 2 = 1 := by generalize a 2 = t; fin_cases t <;> simp
      rcases ha1 with h1 | h1 <;> rcases ha2 with h2 | h2
      · simp [h1, h2]; norm_num
      · simp [h1, h2]
      · simp [h1, h2]
      · simp [h1, h2]
    · rw [if_neg (fun h => hab h.1)]
      have hne : a 0 ≠ b 0 ∨ a 1 ≠ b 1 ∨ a 2 ≠ b 2 := by
        by_contra hall; push_neg at hall
        exact hab (funext fun i => by fin_cases i <;> [exact hall.1; exact hall.2.1; exact hall.2.2])
      rcases hne with h | h | h <;> simp [h]
  -- Conjugate each of the 4 stabilizer Paulis by the Clifford unitary `U` of `C`
  obtain ⟨⟨U, hU_cliff⟩, hC_eq⟩ := C.property
  obtain ⟨q00, hq00⟩ := hU_cliff.2 (pStab false false)
  obtain ⟨q01, hq01⟩ := hU_cliff.2 (pStab false true)
  obtain ⟨q10, hq10⟩ := hU_cliff.2 (pStab true false)
  obtain ⟨q11, hq11⟩ := hU_cliff.2 (pStab true true)
  have hq_herm : ∀ (p q : Pauli (Fin 3)), p.matrixᴴ = p.matrix → U * p.matrix * Uᴴ = q.matrix →
      q.matrixᴴ = q.matrix := by
    intro p q hp hq; rw [← hq]; simp [Matrix.conjTranspose_mul, Matrix.mul_assoc, hp]
  have hq00_h := hq_herm _ _ (hpStab_herm false false) hq00
  have hq01_h := hq_herm _ _ (hpStab_herm false true) hq01
  have hq10_h := hq_herm _ _ (hpStab_herm true false) hq10
  have hq11_h := hq_herm _ _ (hpStab_herm true true) hq11
  have hq_distinct : ∀ (b1 b2 c1 c2 : Bool) (q1 q2 : Pauli (Fin 3)),
      (b1, b2) ≠ (c1, c2) →
      U * (pStab b1 b2).matrix * Uᴴ = q1.matrix →
      U * (pStab c1 c2).matrix * Uᴴ = q2.matrix →
      q1.matrixᴴ = q1.matrix → q2.matrixᴴ = q2.matrix →
      ¬ (q1.x = q2.x ∧ q1.z = q2.z) := by
    intro b1 b2 c1 c2 q1 q2 hne h1 h2 hq1h hq2h heq
    have htr_q := (pauli3_hermitian_trace_dichotomy q1 q2 hq1h hq2h).1 heq
    have htr_eq : Matrix.trace (q1.matrix * q2.matrix) =
        Matrix.trace ((pStab b1 b2).matrix * (pStab c1 c2).matrix) := by
      rw [← h1, ← h2]
      calc Matrix.trace ((U * (pStab b1 b2).matrix * Uᴴ) * (U * (pStab c1 c2).matrix * Uᴴ))
          = Matrix.trace (U * (pStab b1 b2).matrix * (Uᴴ * U) * (pStab c1 c2).matrix * Uᴴ) := by
            simp only [Matrix.mul_assoc]
        _ = Matrix.trace (U * ((pStab b1 b2).matrix * (pStab c1 c2).matrix) * Uᴴ) := by
            rw [show Uᴴ * U = 1 from hU_cliff.1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = Matrix.trace ((pStab b1 b2).matrix * (pStab c1 c2).matrix) := by
            rw [Matrix.trace_mul_cycle, show Uᴴ * U = 1 from hU_cliff.1, Matrix.one_mul]
    have hp_ne : ¬ ((pStab b1 b2).x = (pStab c1 c2).x ∧ (pStab b1 b2).z = (pStab c1 c2).z) := by
      rintro ⟨_, hz⟩
      apply hne; ext
      · simpa [pStab] using congrFun hz 1
      · simpa [pStab] using congrFun hz 2
    have htr_p := (pauli3_hermitian_trace_dichotomy (pStab b1 b2) (pStab c1 c2)
      (hpStab_herm b1 b2) (hpStab_herm c1 c2)).2 hp_ne
    rw [htr_eq, htr_p] at htr_q
    rcases htr_q with h | h <;> norm_num at h
  -- For every 1-qubit Pauli `s : Fin 1 → Fin 4`, `(Tr(Access.pauliTensor s * ρ_raw)).re ^ 2 ∈ {0, 1}`!
  have hcoeff_bit : ∀ s : Fin 1 → Fin 4,
      (Matrix.trace (Access.pauliTensor s * ρ_raw.matrix)).re ^ 2 = 0 ∨
      (Matrix.trace (Access.pauliTensor s * ρ_raw.matrix)).re ^ 2 = 1 := by
    intro s
    rw [cut_coefficient_return cut3Qubit C stabilizerRank2Input3 s]
    have hC_mat : C.val stabilizerRank2Input3.matrix =
        ((1 / 8 : ℝ) : ℂ) • (q00.matrix + q01.matrix + q10.matrix + q11.matrix) := by
      rw [hC_eq]
      change U * stabilizerRank2Input3.matrix * Uᴴ = _
      rw [hρ0_decomp]
      simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
        hq00, hq01, hq10, hq11]
    rw [hC_mat, Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_add, Matrix.mul_add, Matrix.mul_add,
      Matrix.trace_add, Matrix.trace_add, Matrix.trace_add]
    let Q := cutObservablePauli cut3Qubit s
    have hQh : Q.matrixᴴ = Q.matrix := cutObservable_hermitian cut3Qubit s
    have htr_each : ∀ q : Pauli (Fin 3), q.matrixᴴ = q.matrix →
        (Q.x = q.x ∧ Q.z = q.z → Matrix.trace (Q.matrix * q.matrix) = 8 ∨
          Matrix.trace (Q.matrix * q.matrix) = -8) ∧
        (¬ (Q.x = q.x ∧ Q.z = q.z) → Matrix.trace (Q.matrix * q.matrix) = 0) :=
      fun q hq => pauli3_hermitian_trace_dichotomy Q q hQh hq
    -- At most one of `q00, q01, q10, q11` can match `(Q.x, Q.z)`!
    by_cases m00 : Q.x = q00.x ∧ Q.z = q00.z
    · have n01 : ¬ (Q.x = q01.x ∧ Q.z = q01.z) := fun h =>
        hq_distinct false false false true q00 q01 (by decide) hq00 hq01 hq00_h hq01_h
          ⟨m00.1.symm.trans h.1, m00.2.symm.trans h.2⟩
      have n10 : ¬ (Q.x = q10.x ∧ Q.z = q10.z) := fun h =>
        hq_distinct false false true false q00 q10 (by decide) hq00 hq10 hq00_h hq10_h
          ⟨m00.1.symm.trans h.1, m00.2.symm.trans h.2⟩
      have n11 : ¬ (Q.x = q11.x ∧ Q.z = q11.z) := fun h =>
        hq_distinct false false true true q00 q11 (by decide) hq00 hq11 hq00_h hq11_h
          ⟨m00.1.symm.trans h.1, m00.2.symm.trans h.2⟩
      rw [(htr_each q01 hq01_h).2 n01, (htr_each q10 hq10_h).2 n10, (htr_each q11 hq11_h).2 n11]
      rcases (htr_each q00 hq00_h).1 m00 with h | h <;> rw [h] <;> (right; simp)
    · by_cases m01 : Q.x = q01.x ∧ Q.z = q01.z
      · have n10 : ¬ (Q.x = q10.x ∧ Q.z = q10.z) := fun h =>
          hq_distinct false true true false q01 q10 (by decide) hq01 hq10 hq01_h hq10_h
            ⟨m01.1.symm.trans h.1, m01.2.symm.trans h.2⟩
        have n11 : ¬ (Q.x = q11.x ∧ Q.z = q11.z) := fun h =>
          hq_distinct false true true true q01 q11 (by decide) hq01 hq11 hq01_h hq11_h
            ⟨m01.1.symm.trans h.1, m01.2.symm.trans h.2⟩
        rw [(htr_each q00 hq00_h).2 m00, (htr_each q10 hq10_h).2 n10, (htr_each q11 hq11_h).2 n11]
        rcases (htr_each q01 hq01_h).1 m01 with h | h <;> rw [h] <;> (right; simp)
      · by_cases m10 : Q.x = q10.x ∧ Q.z = q10.z
        · have n11 : ¬ (Q.x = q11.x ∧ Q.z = q11.z) := fun h =>
            hq_distinct true false true true q10 q11 (by decide) hq10 hq11 hq10_h hq11_h
              ⟨m10.1.symm.trans h.1, m10.2.symm.trans h.2⟩
          rw [(htr_each q00 hq00_h).2 m00, (htr_each q01 hq01_h).2 m01, (htr_each q11 hq11_h).2 n11]
          rcases (htr_each q10 hq10_h).1 m10 with h | h <;> rw [h] <;> (right; simp)
        · by_cases m11 : Q.x = q11.x ∧ Q.z = q11.z
          · rw [(htr_each q00 hq00_h).2 m00, (htr_each q01 hq01_h).2 m01, (htr_each q10 hq10_h).2 m10]
            rcases (htr_each q11 hq11_h).1 m11 with h | h <;> rw [h] <;> (right; simp)
          · rw [(htr_each q00 hq00_h).2 m00, (htr_each q01 hq01_h).2 m01,
              (htr_each q10 hq10_h).2 m10, (htr_each q11 hq11_h).2 m11]
            left; simp
  -- Parseval on `Fin 1`: `2 * purity ρ_raw = 1 + c_1^2 + c_2^2 + c_3^2 ≤ 2` with each `c_k^2 ∈ {0, 1}`!
  have hparseval := density_pauli_parseval ρ_raw
  have hcard1 : (Fintype.card (Basis (Fin 1)) : ℝ) = 2 := by
    have : Fintype.card (Basis (Fin 1)) = 2 := by decide
    exact_mod_cast this
  rw [hcard1] at hparseval
  let e4 : (Fin 1 → Fin 4) ≃ Fin 4 := ⟨fun f => f 0, fun k _ => k, fun f => by ext i; fin_cases i; rfl, fun _ => rfl⟩
  rw [← e4.symm.sum_comp, Fin.sum_univ_four] at hparseval
  have hc0 : (Matrix.trace (Access.pauliTensor (e4.symm 0) * ρ_raw.matrix)).re ^ 2 = 1 := by
    have h0 : e4.symm 0 = fun _ => 0 := rfl
    rw [h0, pauli_tensor_zero, Matrix.one_mul, ρ_raw.trace_one]; norm_num
  have hple : purity ρ_raw ≤ 1 := purity_le_one ρ_raw
  have hraw_dich : purity ρ_raw = 1 / 2 ∨ purity ρ_raw = 1 := by
    rcases hcoeff_bit (e4.symm 1) with h1 | h1 <;>
      rcases hcoeff_bit (e4.symm 2) with h2 | h2 <;>
      rcases hcoeff_bit (e4.symm 3) with h3 | h3
    all_goals
      try (left; linarith)
      try (right; linarith)
  have hp2_eq : powerMoment 2 (cliffordCutQubitDensity C).matrix = purity ρ_raw := by
    rw [SixBirdsBH.Evaporation.powerMoment_two_eq_purity]
    unfold cliffordCutQubitDensity purity
    change (Matrix.trace (relocate basisFin1ToFin2Equiv ρ_raw.matrix *
      relocate basisFin1ToFin2Equiv ρ_raw.matrix)).re = _
    rw [← relocate_mul, relocate_trace]
  rw [hp2_eq]
  have hc2 := (qubit_c2_fredholm_bloch_identity_and_separation (cliffordCutQubitDensity C)).2.2.2.1
  rw [hp2_eq] at hc2
  refine ⟨hraw_dich, hc2.mpr hraw_dich, ?_⟩
  rintro ⟨hlo, hhi⟩
  rcases hraw_dich with h | h <;> linarith

/-- Exact uniform 3-qubit Clifford integration over `uniformChannelLaw (W := Fin 3)` on
`PhysicalNormalizerChannel (Fin 3)`:
derives `E[p_2] = 4/7`, `E[p_3] = 5/14`, `E[p_4] = 1/4`, `E[C_2] = 0`, pure weight `1/7`,
mixed weight `6/7`, zero mass in `[47/64, 53/64]`, and exact fourth-moment/C2 separation against
Haar `U(8)` (`1/4 - 291/1232 = 17/1232`, `-17/308` vs `0`). -/
theorem uniform_clifford_d8_k2_r2_exact_moments_and_separation :
    let law := uniformChannelLaw (W := Fin 3)
    let p2 (C : PhysicalNormalizerChannel (Fin 3)) := powerMoment 2 (cliffordCutQubitDensity C).matrix
    let p3 (C : PhysicalNormalizerChannel (Fin 3)) := powerMoment 3 (cliffordCutQubitDensity C).matrix
    let p4 (C : PhysicalNormalizerChannel (Fin 3)) := powerMoment 4 (cliffordCutQubitDensity C).matrix
    let p2_mean := ∑ C, law.mass C * p2 C
    let p3_mean := ∑ C, law.mass C * p3 C
    let p4_mean := ∑ C, law.mass C * p4 C
    p2_mean = 4 / 7 ∧
    p3_mean = 5 / 14 ∧
    p4_mean = 1 / 4 ∧
    c2FredholmQubit p2_mean p4_mean = 0 ∧
    (∑ C, law.mass C * c2FredholmQubit (p2 C) (p4 C)) = 0 ∧
    (∑ C ∈ Finset.univ.filter (fun C => p2 C = 1), law.mass C) = 1 / 7 ∧
    (∑ C ∈ Finset.univ.filter (fun C => p2 C = 1 / 2), law.mass C) = 6 / 7 ∧
    (∑ C ∈ Finset.univ.filter (fun C => (47 / 64 : ℝ) ≤ p2 C ∧ p2 C ≤ 53 / 64), law.mass C) = 0 := by
  dsimp only
  let law := uniformChannelLaw (W := Fin 3)
  have hp2_raw : ∀ C : PhysicalNormalizerChannel (Fin 3),
      powerMoment 2 (cliffordCutQubitDensity C).matrix =
        purity (cutRadiation cut3Qubit C stabilizerRank2Input3) := by
    intro C
    rw [powerMoment_two_eq_purity]
    unfold cliffordCutQubitDensity purity
    change (Matrix.trace (relocate basisFin1ToFin2Equiv _ * relocate basisFin1ToFin2Equiv _)).re = _
    rw [← relocate_mul, relocate_trace]
  have hp2_mean : (∑ C : PhysicalNormalizerChannel (Fin 3),
      law.mass C * powerMoment 2 (cliffordCutQubitDensity C).matrix) = 4 / 7 := by
    simp_rw [hp2_raw]
    rw [radiation_mean_purity cut3Qubit stabilizerRank2Input3, stabilizerRank2Input3_purity]
    have hcardR : (Fintype.card (Basis (Fin 1)) : ℝ) = 2 := by
      have : Fintype.card (Basis (Fin 1)) = 2 := by decide
      exact_mod_cast this
    have hcardP : (Fintype.card (Basis (Fin 3)) : ℝ) = 8 := by
      have : Fintype.card (Basis (Fin 3)) = 8 := by decide
      exact_mod_cast this
    rw [hcardR, hcardP]; norm_num
  have hc2_pt : ∀ C : PhysicalNormalizerChannel (Fin 3),
      c2FredholmQubit (powerMoment 2 (cliffordCutQubitDensity C).matrix)
        (powerMoment 4 (cliffordCutQubitDensity C).matrix) = 0 :=
    fun C => (clifford_d8_k2_r2_pointwise_dichotomy C).2.1
  have hp4_pt : ∀ C : PhysicalNormalizerChannel (Fin 3),
      powerMoment 4 (cliffordCutQubitDensity C).matrix =
        (7 * powerMoment 2 (cliffordCutQubitDensity C).matrix - 3) / 4 := by
    intro C; have h := hc2_pt C; unfold c2FredholmQubit at h; linarith
  have hp3_pt : ∀ C : PhysicalNormalizerChannel (Fin 3),
      powerMoment 3 (cliffordCutQubitDensity C).matrix =
        (3 * powerMoment 2 (cliffordCutQubitDensity C).matrix - 1) / 2 := by
    intro C
    have hid := qubit_bloch_moment_identities (cliffordCutQubitDensity C)
    linarith [hid.1, hid.2.1]
  have htot : (∑ C : PhysicalNormalizerChannel (Fin 3), law.mass C) = 1 := law.total
  have hp3_mean : (∑ C : PhysicalNormalizerChannel (Fin 3),
      law.mass C * powerMoment 3 (cliffordCutQubitDensity C).matrix) = 5 / 14 := by
    simp_rw [hp3_pt]
    have hrew : (∑ C : PhysicalNormalizerChannel (Fin 3),
        law.mass C * ((3 * powerMoment 2 (cliffordCutQubitDensity C).matrix - 1) / 2)) =
        (3 * (∑ C, law.mass C * powerMoment 2 (cliffordCutQubitDensity C).matrix) -
          ∑ C, law.mass C) / 2 := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun C _ => by ring
    rw [hrew, hp2_mean, htot]; norm_num
  have hp4_mean : (∑ C : PhysicalNormalizerChannel (Fin 3),
      law.mass C * powerMoment 4 (cliffordCutQubitDensity C).matrix) = 1 / 4 := by
    simp_rw [hp4_pt]
    have hrew : (∑ C : PhysicalNormalizerChannel (Fin 3),
        law.mass C * ((7 * powerMoment 2 (cliffordCutQubitDensity C).matrix - 3) / 4)) =
        (7 * (∑ C, law.mass C * powerMoment 2 (cliffordCutQubitDensity C).matrix) -
          3 * ∑ C, law.mass C) / 4 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun C _ => by ring
    rw [hrew, hp2_mean, htot]; norm_num
  have hpure_mass : (∑ C ∈ Finset.univ.filter (fun C : PhysicalNormalizerChannel (Fin 3) =>
      powerMoment 2 (cliffordCutQubitDensity C).matrix = 1), law.mass C) = 1 / 7 := by
    have h1 : ∀ C : PhysicalNormalizerChannel (Fin 3),
        law.mass C * powerMoment 2 (cliffordCutQubitDensity C).matrix =
          (1 / 2 : ℝ) * law.mass C +
          (1 / 2 : ℝ) * (if powerMoment 2 (cliffordCutQubitDensity C).matrix = 1 then law.mass C else 0) := by
      intro C
      rcases (clifford_d8_k2_r2_pointwise_dichotomy C).1 with h | h
      · rw [h, if_neg (by norm_num)]; ring
      · rw [h, if_pos rfl]; ring
    have hsum := hp2_mean
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, htot, Finset.sum_ite, Finset.sum_const_zero,
      add_zero] at hsum
    linarith
  have hmix_mass : (∑ C ∈ Finset.univ.filter (fun C : PhysicalNormalizerChannel (Fin 3) =>
      powerMoment 2 (cliffordCutQubitDensity C).matrix = 1 / 2), law.mass C) = 6 / 7 := by
    have hdisj : Disjoint
        (Finset.univ.filter (fun C : PhysicalNormalizerChannel (Fin 3) =>
          powerMoment 2 (cliffordCutQubitDensity C).matrix = 1))
        (Finset.univ.filter (fun C : PhysicalNormalizerChannel (Fin 3) =>
          powerMoment 2 (cliffordCutQubitDensity C).matrix = 1 / 2)) := by
      rw [Finset.disjoint_filter]
      intro C _ h1 h2; linarith
    have hunion :
        (Finset.univ.filter (fun C : PhysicalNormalizerChannel (Fin 3) =>
          powerMoment 2 (cliffordCutQubitDensity C).matrix = 1)) ∪
        (Finset.univ.filter (fun C : PhysicalNormalizerChannel (Fin 3) =>
          powerMoment 2 (cliffordCutQubitDensity C).matrix = 1 / 2)) = Finset.univ := by
      ext C; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact (clifford_d8_k2_r2_pointwise_dichotomy C).1.symm
    have hadd : (∑ C ∈ Finset.univ.filter (fun C : PhysicalNormalizerChannel (Fin 3) =>
          powerMoment 2 (cliffordCutQubitDensity C).matrix = 1), law.mass C) +
        (∑ C ∈ Finset.univ.filter (fun C : PhysicalNormalizerChannel (Fin 3) =>
          powerMoment 2 (cliffordCutQubitDensity C).matrix = 1 / 2), law.mass C) = 1 := by
      rw [← Finset.sum_union hdisj, hunion, htot]
    linarith
  have hmid_zero : (∑ C ∈ Finset.univ.filter (fun C : PhysicalNormalizerChannel (Fin 3) =>
      (47 / 64 : ℝ) ≤ powerMoment 2 (cliffordCutQubitDensity C).matrix ∧
      powerMoment 2 (cliffordCutQubitDensity C).matrix ≤ 53 / 64), law.mass C) = 0 := by
    have hempty : Finset.univ.filter (fun C : PhysicalNormalizerChannel (Fin 3) =>
        (47 / 64 : ℝ) ≤ powerMoment 2 (cliffordCutQubitDensity C).matrix ∧
        powerMoment 2 (cliffordCutQubitDensity C).matrix ≤ 53 / 64) = ∅ := by
      ext C; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      exact (clifford_d8_k2_r2_pointwise_dichotomy C).2.2
    rw [hempty, Finset.sum_empty]
  refine ⟨hp2_mean, hp3_mean, hp4_mean, by unfold c2FredholmQubit; rw [hp2_mean, hp4_mean]; norm_num,
    by simp [hc2_pt], hpure_mass, hmix_mass, hmid_zero⟩

end UniformCliffordPurity

/-! ## Section 6 (Part B — Gaussian Polar-Ball Window Theorem & Concrete `FiniteLaw` Ensemble Separation) -/

section GaussianPolarBallAndConcreteEnsemble

open scoped ENNReal

local instance (J : Type*) [Fintype J] : IsProbabilityMeasure (vecGaussian J) :=
  isProbabilityMeasure_vecGaussian J

/-- Explicit closed-form positive square root of a `2 × 2` positive-definite matrix `A`:
`sqrt2x2 A = (1 / √(Re(Tr A) + 2 √(Re(det A)))) • (A + √(Re(det A)) • I_2)`. -/
def sqrt2x2 (A : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let t := A.trace.re
  let d := Real.sqrt A.det.re
  let s := Real.sqrt (t + 2 * d)
  ((s⁻¹ : ℝ) : ℂ) • (A + (d : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))

private theorem det_trace_real_of_posDef2x2 (A : Matrix (Fin 2) (Fin 2) ℂ) (hA : A.PosDef) :
    A.trace = (A.trace.re : ℂ) ∧ A.det = (A.det.re : ℂ) ∧ 0 < A.trace.re ∧ 0 < A.det.re := by
  have hH := hA.isHermitian
  have h00_im : (A 0 0).im = 0 := by
    have h := congrArg Complex.im (congrFun (congrFun hH.eq 0) 0)
    simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im] at h; linarith
  have h11_im : (A 1 1).im = 0 := by
    have h := congrArg Complex.im (congrFun (congrFun hH.eq 1) 1)
    simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im] at h; linarith
  have h10 : A 1 0 = star (A 0 1) := by
    simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hH.eq 1) 0).symm
  have htr_im : A.trace.im = 0 := by
    simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two, h00_im, h11_im]
  have hdet_im : A.det.im = 0 := by
    rw [Matrix.det_fin_two, h10]
    simp [h00_im, h11_im]; ring
  -- Eigenvalues `l 0, l 1 > 0`, `Tr A = l 0 + l 1 > 0`, `det A = l 0 * l 1 > 0`
  let l := hH.eigenvalues
  have hl0 : 0 < l 0 := hA.eigenvalues_pos 0
  have hl1 : 0 < l 1 := hA.eigenvalues_pos 1
  let U := hH.eigenvectorUnitary
  have hspec : U.valᴴ * A * U.val = Matrix.diagonal (fun i => (l i : ℂ)) := by
    have h := congrArg (fun X => U.valᴴ * X * U.val) hH.spectral_theorem
    have hUU1 : U.valᴴ * U.val = 1 := U.property.1
    rw [Unitary.conjStarAlgAut_apply] at h
    dsimp only at h
    calc U.valᴴ * A * U.val
        = (U.valᴴ * U.val) * Matrix.diagonal (Complex.ofReal ∘ l) * (U.valᴴ * U.val) := by
          rw [h]; simp only [Matrix.mul_assoc]; rfl
      _ = Matrix.diagonal (fun i => (l i : ℂ)) := by
          rw [hUU1, Matrix.one_mul, Matrix.mul_one]; rfl
  have htr_eq : A.trace = ((l 0 + l 1 : ℝ) : ℂ) := by
    have h : A.trace = (U.valᴴ * A * U.val).trace := by
      rw [Matrix.trace_mul_cycle, show U.val * U.valᴴ = 1 from U.property.2, Matrix.one_mul]
    rw [h, hspec, Matrix.trace_diagonal, Fin.sum_univ_two]; push_cast; rfl
  have hdet_eq : A.det = ((l 0 * l 1 : ℝ) : ℂ) := by
    have h1 : (U.valᴴ * A * U.val).det = A.det := by
      rw [Matrix.det_mul, Matrix.det_mul, mul_comm (U.valᴴ.det * A.det), ← mul_assoc,
        ← Matrix.det_mul, show U.val * U.valᴴ = 1 from U.property.2, Matrix.det_one, one_mul]
    rw [← h1, hspec, Matrix.det_diagonal, Fin.prod_univ_two]; push_cast; rfl
  refine ⟨Complex.ext rfl htr_im, Complex.ext rfl hdet_im, ?_, ?_⟩
  · rw [htr_eq, Complex.ofReal_re]; linarith
  · rw [hdet_eq, Complex.ofReal_re]; positivity

private theorem sqrt2x2_spec (A : Matrix (Fin 2) (Fin 2) ℂ) (hA : A.PosDef) :
    sqrt2x2 A * sqrt2x2 A = A ∧
    (sqrt2x2 A).PosDef ∧
    sqrt2x2 A = CFC.sqrt A ∧
    (sqrt2x2 A)ᴴ = sqrt2x2 A ∧
    (sqrt2x2 A).det = ((Real.sqrt A.det.re : ℝ) : ℂ) := by
  obtain ⟨htr_c, hdet_c, htr_pos, hdet_pos⟩ := det_trace_real_of_posDef2x2 A hA
  set t := A.trace.re
  set d := Real.sqrt A.det.re
  set s := Real.sqrt (t + 2 * d)
  have hd_pos : 0 < d := Real.sqrt_pos.mpr hdet_pos
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hd_sq : d ^ 2 = A.det.re := Real.sq_sqrt hdet_pos.le
  have hs_sq : s ^ 2 = t + 2 * d := Real.sq_sqrt (by linarith)
  -- Cayley–Hamilton for `2 × 2`: `A * A = t • A - d^2 • 1`
  have hch : A * A = (t : ℂ) • A - ((d ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j
    have htr' : A 0 0 + A 1 1 = (t : ℂ) := by
      rw [← htr_c]; simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two]
    have hdet' : A 0 0 * A 1 1 - A 0 1 * A 1 0 = ((d ^ 2 : ℝ) : ℂ) := by
      rw [hd_sq, ← hdet_c, Matrix.det_fin_two]
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.one_apply, Fin.sum_univ_two, ↓reduceIte, Fin.zero_eta, Fin.mk_one,
        show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide, mul_one, mul_zero, sub_zero]
    · linear_combination A 0 0 * htr' - hdet'
    · linear_combination A 0 1 * htr'
    · linear_combination A 1 0 * htr'
    · linear_combination A 1 1 * htr' - hdet'
  have hdef : sqrt2x2 A = ((s⁻¹ : ℝ) : ℂ) • (A + ((d : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := rfl
  have hsq : sqrt2x2 A * sqrt2x2 A = A := by
    rw [hdef, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul]
    simp only [Matrix.one_mul, Matrix.mul_one]
    rw [hch]
    ext i j
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]
    have hinv : ((s⁻¹ : ℝ) : ℂ) * ((s⁻¹ : ℝ) : ℂ) * ((t : ℂ) + (d : ℂ) + (d : ℂ)) = 1 := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_add, ← Complex.ofReal_add, ← Complex.ofReal_mul]
      have h1 : s⁻¹ * s⁻¹ * (t + d + d) = 1 := by
        rw [show s⁻¹ * s⁻¹ = (s ^ 2)⁻¹ by rw [sq, mul_inv], hs_sq]
        have hpos : 0 < t + 2 * d := by linarith
        field_simp [hpos.ne']; ring
      rw [h1, Complex.ofReal_one]
    have hd2 : ((d ^ 2 : ℝ) : ℂ) = (d : ℂ) * (d : ℂ) := by push_cast; rw [sq]
    rw [hd2]
    calc ((s⁻¹ : ℝ) : ℂ) * ((s⁻¹ : ℝ) : ℂ) *
          (((t : ℂ) * A i j - (d : ℂ) * (d : ℂ) * (1 : Matrix (Fin 2) (Fin 2) ℂ) i j + (d : ℂ) * A i j) +
           ((d : ℂ) * A i j + (d : ℂ) * ((d : ℂ) * (1 : Matrix (Fin 2) (Fin 2) ℂ) i j)))
        = (((s⁻¹ : ℝ) : ℂ) * ((s⁻¹ : ℝ) : ℂ) * ((t : ℂ) + (d : ℂ) + (d : ℂ))) * A i j := by ring
      _ = A i j := by rw [hinv, one_mul]
  have hpd : (sqrt2x2 A).PosDef := by
    have hdefR : sqrt2x2 A = s⁻¹ • (A + d • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
      rw [hdef]; ext i j; simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, Complex.real_smul]
    rw [hdefR]
    have hadd : (A + d • (1 : Matrix (Fin 2) (Fin 2) ℂ)).PosDef :=
      hA.add_posSemidef (Matrix.PosSemidef.one.smul hd_pos.le)
    exact hadd.smul (inv_pos.mpr hs_pos)
  have hcfc : sqrt2x2 A = CFC.sqrt A := by
    letI : CStarAlgebra (Matrix (Fin 2) (Fin 2) ℂ) := {}
    exact ((CFC.sqrt_eq_iff A (sqrt2x2 A) (Matrix.nonneg_iff_posSemidef.mpr hA.posSemidef)
      (Matrix.nonneg_iff_posSemidef.mpr hpd.posSemidef)).mpr hsq).symm
  have hdet_s : (sqrt2x2 A).det = (d : ℂ) := by
    have h2 : (sqrt2x2 A).det ^ 2 = ((d : ℂ) ^ 2) := by
      rw [sq, ← Matrix.det_mul, hsq, hdet_c, ← hd_sq]; push_cast; rfl
    have hre_pos : 0 < (sqrt2x2 A).det.re := (det_trace_real_of_posDef2x2 _ hpd).2.2.2
    have hdet_r : (sqrt2x2 A).det = ((sqrt2x2 A).det.re : ℂ) := (det_trace_real_of_posDef2x2 _ hpd).2.1
    rw [hdet_r] at h2 ⊢
    have hsq_r : (sqrt2x2 A).det.re ^ 2 = d ^ 2 := by
      have := congrArg Complex.re h2; simpa [sq] using this
    congr 1; nlinarith
  exact ⟨hsq, hpd, hcfc, hpd.isHermitian.eq, hdet_s⟩

/-- Polar-whitened `8 × 2` isometry `Q(Z) = Z (Zᴴ Z)^{-1/2}` on the full-rank open set
`{(Zᴴ Z).PosDef}` (defaulting to `canonicalIsometryQ0` on the measure-zero rank-deficient set). -/
def polarIsometry8x2 (Z : EuclideanSpace ℂ (Fin 8 × Fin 2)) : Matrix (Fin 8) (Fin 2) ℂ :=
  open Classical in
  let M := ofHsVec Z
  if (Mᴴ * M).PosDef then M * (sqrt2x2 (Mᴴ * M))⁻¹ else canonicalIsometryQ0

private theorem polarIsometry8x2_isometry (Z : EuclideanSpace ℂ (Fin 8 × Fin 2)) :
    (polarIsometry8x2 Z)ᴴ * polarIsometry8x2 Z = 1 := by
  unfold polarIsometry8x2
  dsimp only
  split_ifs with h
  · obtain ⟨hsq, hpd, _, hherm, hdet⟩ := sqrt2x2_spec _ h
    set S := sqrt2x2 ((ofHsVec Z)ᴴ * ofHsVec Z)
    have hunit : IsUnit S.det := by
      rw [hdet, isUnit_iff_ne_zero]
      exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (det_trace_real_of_posDef2x2 _ h).2.2.2).ne'
    have hSSi : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S hunit
    have hSiS : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S hunit
    have hSi_herm : (S⁻¹)ᴴ = S⁻¹ := by
      have h1 : (S⁻¹)ᴴ * S = 1 := by
        have := congrArg Matrix.conjTranspose hSSi
        rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_one, hherm] at this
      calc (S⁻¹)ᴴ = (S⁻¹)ᴴ * (S * S⁻¹) := by rw [hSSi, Matrix.mul_one]
        _ = ((S⁻¹)ᴴ * S) * S⁻¹ := by rw [Matrix.mul_assoc]
        _ = S⁻¹ := by rw [h1, Matrix.one_mul]
    rw [Matrix.conjTranspose_mul, hSi_herm]
    calc S⁻¹ * (ofHsVec Z)ᴴ * (ofHsVec Z * S⁻¹)
        = S⁻¹ * ((ofHsVec Z)ᴴ * ofHsVec Z) * S⁻¹ := by simp only [Matrix.mul_assoc]
      _ = S⁻¹ * (S * S) * S⁻¹ := by rw [hsq]
      _ = (S⁻¹ * S) * (S * S⁻¹) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hSiS, hSSi, Matrix.mul_one]
  · exact canonical_eow_middle_bin_isometry_and_stability.1

/-- Emitted 1-qubit radiation density `ρ_R(Q(Z)) = Tr_{Fin 4}((1/2) Q(Z) Q(Z)ᴴ)` associated with
the polar-whitened `8 × 2` Gaussian frame `Z ∈ ℂ^{8 × 2}`. -/
def polarEmittedQubitDensity (Z : EuclideanSpace ℂ (Fin 8 × Fin 2)) : Density (Fin 2) where
  matrix := fun a b =>
    let Q := polarIsometry8x2 Z
    ((1 / 2 : ℝ) : ℂ) * ∑ k : Fin 4, ∑ r : Fin 2,
      Q ⟨a.val * 4 + k.val, by omega⟩ r * star (Q ⟨b.val * 4 + k.val, by omega⟩ r)
  positive := by
    let Q := polarIsometry8x2 Z
    let M : Matrix (Fin 2) (Fin 4 × Fin 2) ℂ := fun a p => Q ⟨a.val * 4 + p.1.val, by omega⟩ p.2
    have hEq : (fun a b : Fin 2 =>
        ((1 / 2 : ℝ) : ℂ) * ∑ k : Fin 4, ∑ r : Fin 2,
          Q ⟨a.val * 4 + k.val, by omega⟩ r * star (Q ⟨b.val * 4 + k.val, by omega⟩ r)) =
        (1 / 2 : ℝ) • (M * Mᴴ) := by
      ext a b
      simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.real_smul,
        Fintype.sum_prod_type, M]
    rw [hEq]
    exact (Matrix.posSemidef_self_mul_conjTranspose M).smul (by norm_num : (0 : ℝ) ≤ 1 / 2)
  trace_one := by
    let Q := polarIsometry8x2 Z
    have hiso := polarIsometry8x2_isometry Z
    simp only [Matrix.trace, Matrix.diag, ← Finset.mul_sum]
    have hsum : (∑ a : Fin 2, ∑ k : Fin 4, ∑ r : Fin 2,
        Q ⟨a.val * 4 + k.val, by omega⟩ r * star (Q ⟨a.val * 4 + k.val, by omega⟩ r)) = 2 := by
      let e : Fin 2 × Fin 4 ≃ Fin 8 :=
        ⟨fun p => ⟨p.1.val * 4 + p.2.val, by omega⟩,
         fun j => (⟨j.val / 4, by omega⟩, ⟨j.val % 4, by omega⟩),
         fun ⟨a, k⟩ => by ext <;> dsimp <;> have := a.isLt <;> have := k.isLt <;> omega,
         fun j => by ext; dsimp; omega⟩
      have h1 : (∑ a : Fin 2, ∑ k : Fin 4, ∑ r : Fin 2,
          Q ⟨a.val * 4 + k.val, by omega⟩ r * star (Q ⟨a.val * 4 + k.val, by omega⟩ r)) =
          ∑ r : Fin 2, ∑ j : Fin 8, star (Q j r) * Q j r := by
        have h0 : (∑ a : Fin 2, ∑ k : Fin 4, ∑ r : Fin 2,
            Q ⟨a.val * 4 + k.val, by omega⟩ r * star (Q ⟨a.val * 4 + k.val, by omega⟩ r)) =
            ∑ p : Fin 2 × Fin 4, ∑ r : Fin 2, Q (e p) r * star (Q (e p) r) :=
          (Fintype.sum_prod_type (fun p : Fin 2 × Fin 4 => ∑ r : Fin 2, Q (e p) r * star (Q (e p) r))).symm
        rw [h0, Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [← e.sum_comp]
        refine Finset.sum_congr rfl fun p _ => mul_comm _ _
      rw [h1]
      have hcol : ∀ r : Fin 2, (∑ j : Fin 8, star (Q j r) * Q j r) = 1 := fun r => by
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] using
          congrFun (congrFun hiso r) r
      rw [Fin.sum_univ_two, hcol 0, hcol 1]; norm_num
    rw [hsum]; norm_num

set_option maxHeartbeats 600000 in
/-- **Genuine 16-Complex-Dimensional Standard Gaussian Polar-Ball Theorem**:
on `E = EuclideanSpace ℂ (Fin 8 × Fin 2)` with the standard complex Gaussian probability measure
`γ = vecGaussian (Fin 8 × Fin 2)`:
1. The radius-`1/512` closed ball `B` around `canonicalIsometryQ0` has exact Gaussian probability
   at least `canonicalMiddleBinPStar = e^{-3} (1/512)^{32} / 16! > 0` (via `volume_closedBall_of_dim_even`);
2. Every `Z ∈ B` has positive-definite Gram `Zᴴ Z`, polar-whitened isometry `Q(Z) = Z (Zᴴ Z)^{-1/2}`,
   and emitted 1-qubit purity `powerMoment 2 (polarEmittedQubitDensity Z).matrix ∈ [47/64, 53/64]`;
3. Hence the narrower purity window has genuine Gaussian probability
   `≥ canonicalMiddleBinPStar ≥ canonicalMiddleBinPStar / 2`, and integrating
   `CanonicalJtSourceReturn.qubit_c2_fredholm_bloch_identity_and_separation` returns the strict
   negative `C2` separation `≤ -(231/2048) p_* ≤ -(231/4096) p_* < 0`! -/
theorem gaussian_polar_middle_bin_mass_and_c2 :
    let γ := vecGaussian (Fin 8 × Fin 2)
    let p2 (Z : EuclideanSpace ℂ (Fin 8 × Fin 2)) := powerMoment 2 (polarEmittedQubitDensity Z).matrix
    let p4 (Z : EuclideanSpace ℂ (Fin 8 × Fin 2)) := powerMoment 4 (polarEmittedQubitDensity Z).matrix
    let W := {Z : EuclideanSpace ℂ (Fin 8 × Fin 2) | (47 / 64 : ℝ) ≤ p2 Z ∧ p2 Z ≤ 53 / 64}
    canonicalMiddleBinPStar ≤ (γ W).toReal ∧
    canonicalMiddleBinPStar / 2 ≤ (γ W).toReal ∧
    c2FredholmQubit (∫ Z, p2 Z ∂γ) (∫ Z, p4 Z ∂γ) ≤ -(231 / 2048 : ℝ) * canonicalMiddleBinPStar ∧
    c2FredholmQubit (∫ Z, p2 Z ∂γ) (∫ Z, p4 Z ∂γ) ≤ -(231 / 4096 : ℝ) * canonicalMiddleBinPStar ∧
    c2FredholmQubit (∫ Z, p2 Z ∂γ) (∫ Z, p4 Z ∂γ) < 0 := by
  dsimp only
  let E := EuclideanSpace ℂ (Fin 8 × Fin 2)
  let γ := vecGaussian (Fin 8 × Fin 2)
  let Z0 : E := hsVec canonicalIsometryQ0
  let δ : ℝ := 1 / 512
  let B : Set E := Metric.closedBall Z0 δ
  have hQ0_iso : canonicalIsometryQ0ᴴ * canonicalIsometryQ0 = 1 :=
    canonical_eow_middle_bin_isometry_and_stability.1
  have hZ0_norm_sq : ‖Z0‖ ^ 2 = 2 := by
    have h1 : ‖Z0‖ = hsNorm canonicalIsometryQ0 := rfl
    rw [h1, hsNorm_eq_sqrt_trace, Real.sq_sqrt]
    · have htr : (canonicalIsometryQ0 * canonicalIsometryQ0ᴴ).trace =
          (canonicalIsometryQ0ᴴ * canonicalIsometryQ0).trace := Matrix.trace_mul_comm _ _
      rw [htr, hQ0_iso, Matrix.trace_one]; simp
    · have h := (Matrix.posSemidef_self_mul_conjTranspose canonicalIsometryQ0).trace_nonneg
      exact (RCLike.nonneg_iff.mp h).1
  have hZ0_norm : ‖Z0‖ = Real.sqrt 2 := by
    have h := congrArg Real.sqrt hZ0_norm_sq
    rwa [Real.sqrt_sq (norm_nonneg Z0)] at h
  -- Step 1: Exact lower bound `canonicalMiddleBinPStar ≤ (γ B).toReal` via `volume_closedBall_of_dim_even`!
  have hfinrank : Module.finrank ℝ E = 2 * 16 := by
    have h1 : Module.finrank ℝ E = Module.finrank ℝ (EuclideanSpace ℝ ((Fin 8 × Fin 2) × Fin 2)) :=
      (realPairToComplexVec (Fin 8 × Fin 2)).symm.toLinearEquiv.finrank_eq
    rw [h1, finrank_euclideanSpace]; norm_num
  have hvolB : volume B =
      ENNReal.ofReal δ ^ (32 : ℕ) * ENNReal.ofReal (Real.pi ^ (16 : ℕ) / (Nat.factorial 16 : ℝ)) := by
    have h := InnerProductSpace.volume_closedBall_of_dim_even (E := E) hfinrank Z0 δ
    simpa only [B, hfinrank] using h
  have hB_norm_le : ∀ Z ∈ B, ‖Z‖ ^ 2 ≤ 3 := by
    intro Z hZ
    have hd : ‖Z - Z0‖ ≤ δ := by simpa [B, Metric.mem_closedBall, dist_eq_norm] using hZ
    have htri : ‖Z‖ ≤ Real.sqrt 2 + δ := by
      have h1 : ‖Z‖ ≤ ‖Z0‖ + ‖Z - Z0‖ := by
        simpa [add_comm] using norm_add_le (Z - Z0) Z0
      linarith [hZ0_norm]
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsq2_lt : Real.sqrt 2 < 2 := by
      nlinarith [Real.sqrt_nonneg 2]
    dsimp only [δ] at htri
    nlinarith [norm_nonneg Z, htri, hsq2, hsq2_lt]
  have hγB : canonicalMiddleBinPStar ≤ (γ B).toReal := by
    have hB_meas : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
    have hcard16 : Fintype.card (Fin 8 × Fin 2) = 16 := by decide
    have hle_enn : ENNReal.ofReal canonicalMiddleBinPStar ≤ γ B := by
      rw [show γ B = ∫⁻ Z in B, ENNReal.ofReal (Real.exp (-‖Z‖ ^ 2) / Real.pi ^ (16 : ℕ)) ∂volume by
        unfold γ vecGaussian; rw [withDensity_apply _ hB_meas, hcard16]]
      have hconst_le : ∫⁻ _ in B, ENNReal.ofReal (Real.exp (-3) / Real.pi ^ (16 : ℕ)) ∂volume ≤
          ∫⁻ Z in B, ENNReal.ofReal (Real.exp (-‖Z‖ ^ 2) / Real.pi ^ (16 : ℕ)) ∂volume := by
        refine setLIntegral_mono' hB_meas fun Z hZ => ENNReal.ofReal_le_ofReal ?_
        exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (by linarith [hB_norm_le Z hZ])) (by positivity)
      refine le_trans ?_ hconst_le
      rw [setLIntegral_const, hvolB]
      have hpi16 : (0 : ℝ) < Real.pi ^ (16 : ℕ) := pow_pos Real.pi_pos 16
      have hfac16 : (0 : ℝ) < (Nat.factorial 16 : ℝ) := by exact_mod_cast Nat.factorial_pos 16
      rw [← ENNReal.ofReal_pow (by positivity : (0 : ℝ) ≤ δ),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
      unfold canonicalMiddleBinPStar
      dsimp only [δ]
      field_simp [hpi16.ne', hfac16.ne']
    have hfin : γ B ≠ ⊤ := measure_ne_top γ B
    have h := ENNReal.toReal_mono hfin hle_enn
    rwa [ENNReal.toReal_ofReal canonicalMiddleBinPStar_pos.le] at h
  -- Step 2: Every `Z ∈ B` lands inside `[47/64, 53/64]`!
  have hB_sub : B ⊆ {Z : E | (47 / 64 : ℝ) ≤ powerMoment 2 (polarEmittedQubitDensity Z).matrix ∧
      powerMoment 2 (polarEmittedQubitDensity Z).matrix ≤ 53 / 64} := by
    intro Z hZ
    set M : Matrix (Fin 8) (Fin 2) ℂ := ofHsVec Z
    have hM_diff : hsNorm (M - canonicalIsometryQ0) ≤ δ := by
      have hd : ‖Z - Z0‖ ≤ δ := by simpa [B, Metric.mem_closedBall, dist_eq_norm] using hZ
      exact hd
    -- Cauchy–Schwarz for `8 × 2` matrix-vector product: `‖X *ᵥ v‖ ≤ hsNorm X * ‖v‖`
    have hmv_le : ∀ (X : Matrix (Fin 8) (Fin 2) ℂ) (v : Fin 2 → ℂ),
        ∑ i : Fin 8, Complex.normSq ((X *ᵥ v) i) ≤
          hsNorm X ^ 2 * ∑ j : Fin 2, Complex.normSq (v j) := by
      intro X v
      rw [hsNorm_sq]
      calc ∑ i : Fin 8, Complex.normSq ((X *ᵥ v) i)
          ≤ ∑ i : Fin 8, (∑ j : Fin 2, Complex.normSq (X i j)) * (∑ j : Fin 2, Complex.normSq (v j)) := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [Matrix.mulVec, dotProduct, ← Complex.sq_norm]
            have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
              (fun j : Fin 2 => ‖X i j‖) (fun j : Fin 2 => ‖v j‖)
            have htri : ‖∑ j : Fin 2, X i j * v j‖ ≤ ∑ j : Fin 2, ‖X i j‖ * ‖v j‖ := by
              calc ‖∑ j : Fin 2, X i j * v j‖
                  ≤ ∑ j : Fin 2, ‖X i j * v j‖ := norm_sum_le _ _
                _ = ∑ j : Fin 2, ‖X i j‖ * ‖v j‖ := Finset.sum_congr rfl fun j _ => norm_mul _ _
            have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
            refine hsq.trans (hcs.trans_eq ?_)
            congr 1 <;> refine Finset.sum_congr rfl fun j _ => Complex.sq_norm _
        _ = (∑ i : Fin 8, ∑ j : Fin 2, Complex.normSq (X i j)) * (∑ j : Fin 2, Complex.normSq (v j)) :=
            (Finset.sum_mul _ _ _).symm
    have hQ0_mv : ∀ v : Fin 2 → ℂ,
        ∑ i : Fin 8, Complex.normSq ((canonicalIsometryQ0 *ᵥ v) i) = ∑ j : Fin 2, Complex.normSq (v j) := by
      intro v
      have h1 : (star (canonicalIsometryQ0 *ᵥ v) ⬝ᵥ (canonicalIsometryQ0 *ᵥ v)).re =
          (star v ⬝ᵥ v).re := by
        rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hQ0_iso, Matrix.vecMul_one]
      have hnorm : ∀ {K : Type} [Fintype K] (w : K → ℂ),
          (star w ⬝ᵥ w).re = ∑ k : K, Complex.normSq (w k) := fun w => by
        rw [dotProduct, Complex.re_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Pi.star_apply, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
          Complex.ofReal_re, Complex.sq_norm]
      rw [← hnorm (canonicalIsometryQ0 *ᵥ v), ← hnorm v, h1]
    have hquad_bounds : ∀ v : Fin 2 → ℂ,
        (1 - δ) ^ 2 * (∑ j : Fin 2, Complex.normSq (v j)) ≤
          (star v ⬝ᵥ ((Mᴴ * M) *ᵥ v)).re ∧
        (star v ⬝ᵥ ((Mᴴ * M) *ᵥ v)).re ≤
          (1 + δ) ^ 2 * (∑ j : Fin 2, Complex.normSq (v j)) := by
      intro v
      have hM_re : (star v ⬝ᵥ ((Mᴴ * M) *ᵥ v)).re = ∑ i : Fin 8, Complex.normSq ((M *ᵥ v) i) := by
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec, dotProduct, Complex.re_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Pi.star_apply, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
          Complex.ofReal_re, Complex.sq_norm]
      rw [hM_re]
      let u1 : EuclideanSpace ℂ (Fin 8) := WithLp.toLp 2 (M *ᵥ v)
      let u0 : EuclideanSpace ℂ (Fin 8) := WithLp.toLp 2 (canonicalIsometryQ0 *ᵥ v)
      let ud : EuclideanSpace ℂ (Fin 8) := WithLp.toLp 2 ((M - canonicalIsometryQ0) *ᵥ v)
      have hu_eq : u1 = u0 + ud := by
        ext i; change (M *ᵥ v) i = (canonicalIsometryQ0 *ᵥ v) i + ((M - canonicalIsometryQ0) *ᵥ v) i
        simp [Matrix.sub_mulVec]
      have hnorm_u : ∀ w : Fin 8 → ℂ, ‖WithLp.toLp 2 w‖ ^ 2 = ∑ i : Fin 8, Complex.normSq (w i) := fun w => by
        rw [EuclideanSpace.norm_sq_eq]; exact Finset.sum_congr rfl fun i _ => Complex.sq_norm _
      have hv_n : ‖u0‖ ^ 2 = ∑ j : Fin 2, Complex.normSq (v j) := by rw [hnorm_u, hQ0_mv]
      have hud_le : ‖ud‖ ≤ δ * ‖u0‖ := by
        have h1 : ‖ud‖ ^ 2 ≤ (δ * ‖u0‖) ^ 2 := by
          rw [hnorm_u, mul_pow, hv_n]
          exact (hmv_le (M - canonicalIsometryQ0) v).trans
            (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hsNorm_nonneg _) hM_diff 2)
              (Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _))
        exact (sq_le_sq₀ (norm_nonneg ud) (mul_nonneg (by dsimp [δ]; norm_num) (norm_nonneg u0))).mp h1
      have hlo : (1 - δ) * ‖u0‖ ≤ ‖u1‖ := by
        have htri : ‖u0‖ ≤ ‖u1‖ + ‖ud‖ := by
          have : u0 = u1 - ud := by rw [hu_eq, add_sub_cancel_right]
          rw [this]; exact norm_sub_le u1 ud
        linarith
      have hhi : ‖u1‖ ≤ (1 + δ) * ‖u0‖ := by
        have htri : ‖u1‖ ≤ ‖u0‖ + ‖ud‖ := by rw [hu_eq]; exact norm_add_le u0 ud
        linarith
      rw [← hnorm_u (M *ᵥ v), ← hv_n]
      have h1d_nn : 0 ≤ (1 - δ) * ‖u0‖ := mul_nonneg (by dsimp [δ]; norm_num) (norm_nonneg u0)
      have h1d_p : 0 ≤ (1 + δ) * ‖u0‖ := mul_nonneg (by dsimp [δ]; norm_num) (norm_nonneg u0)
      exact ⟨by rw [← mul_pow]; exact pow_le_pow_left₀ h1d_nn hlo 2,
             by rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg u1) hhi 2⟩
    -- Deduce `(Mᴴ * M).PosDef`!
    have hA_pd : (Mᴴ * M).PosDef := by
      refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨Matrix.isHermitian_conjTranspose_mul_self M, fun v hv => ?_⟩
      have hv_pos : 0 < ∑ j : Fin 2, Complex.normSq (v j) := by
        have hex : ∃ j : Fin 2, v j ≠ 0 := by
          by_contra hall; push_neg at hall; exact hv (funext hall)
        obtain ⟨j0, hj0⟩ := hex
        exact Finset.sum_pos' (fun j _ => Complex.normSq_nonneg _)
          ⟨j0, Finset.mem_univ j0, Complex.normSq_pos.mpr hj0⟩
      have hlo := (hquad_bounds v).1
      have h1d : (0 : ℝ) < (1 - δ) ^ 2 := by dsimp [δ]; norm_num
      have hpos_re : 0 < (star v ⬝ᵥ ((Mᴴ * M) *ᵥ v)).re := lt_of_lt_of_le (mul_pos h1d hv_pos) hlo
      have him : (star v ⬝ᵥ ((Mᴴ * M) *ᵥ v)).im = 0 := by
        have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp (Matrix.posSemidef_conjTranspose_mul_self M)).2 v
        exact (RCLike.nonneg_iff.mp h).2
      rw [RCLike.pos_iff]; exact ⟨hpos_re, him⟩
    -- Spectral bounds on `S = sqrt2x2 (Mᴴ * M)`: eigenvalues in `[1 - δ, 1 + δ]`!
    set A := Mᴴ * M
    set S := sqrt2x2 A
    obtain ⟨hS_sq, hS_pd, hS_cfc, hS_herm, hS_det⟩ := sqrt2x2_spec A hA_pd
    have hS_eig : ∀ i : Fin 2, 1 - δ ≤ hS_pd.isHermitian.eigenvalues i ∧
        hS_pd.isHermitian.eigenvalues i ≤ 1 + δ := by
      intro i
      let v : Fin 2 → ℂ := (hS_pd.isHermitian.eigenvectorBasis i).ofLp
      have hv_norm : ∑ j : Fin 2, Complex.normSq (v j) = 1 := by
        have h1 := hS_pd.isHermitian.eigenvectorBasis.orthonormal.1 i
        rw [EuclideanSpace.norm_eq] at h1
        have h2 := congrArg (· ^ 2) h1
        dsimp only at h2
        rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), one_pow] at h2
        simpa [v, Complex.sq_norm] using h2
      have hSv : S *ᵥ v = ((hS_pd.isHermitian.eigenvalues i : ℝ) : ℂ) • v :=
        hS_pd.isHermitian.mulVec_eigenvectorBasis i
      have hAv : A *ᵥ v = ((hS_pd.isHermitian.eigenvalues i ^ 2 : ℝ) : ℂ) • v := by
        calc A *ᵥ v = (S * S) *ᵥ v := by rw [hS_sq]
          _ = S *ᵥ (S *ᵥ v) := (Matrix.mulVec_mulVec _ _ _).symm
          _ = S *ᵥ (((hS_pd.isHermitian.eigenvalues i : ℝ) : ℂ) • v) := by rw [hSv]
          _ = ((hS_pd.isHermitian.eigenvalues i : ℝ) : ℂ) • (S *ᵥ v) := Matrix.mulVec_smul _ _ _
          _ = ((hS_pd.isHermitian.eigenvalues i ^ 2 : ℝ) : ℂ) • v := by
            rw [hSv, smul_smul]; congr 1; push_cast; rw [sq]
      have hq : (star v ⬝ᵥ (A *ᵥ v)).re = hS_pd.isHermitian.eigenvalues i ^ 2 := by
        rw [hAv, dotProduct_smul, smul_eq_mul]
        have hv1 : star v ⬝ᵥ v = 1 := by
          rw [dotProduct]
          have h : (∑ j : Fin 2, star v j * v j) = ((∑ j : Fin 2, Complex.normSq (v j) : ℝ) : ℂ) := by
            push_cast; refine Finset.sum_congr rfl fun j _ => ?_
            rw [Pi.star_apply, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.sq_norm]
          rw [h, hv_norm, Complex.ofReal_one]
        rw [hv1, mul_one, Complex.ofReal_re]
      have hbd := hquad_bounds v
      rw [hq, hv_norm, mul_one, mul_one] at hbd
      have hpos := hS_pd.eigenvalues_pos i
      dsimp only [δ] at hbd ⊢
      exact ⟨by nlinarith, by nlinarith⟩
    -- Bound `hsNorm (S - 1) ≤ √2 * δ` and `‖S⁻¹‖ ≤ (1 - δ)⁻¹`!
    have hS_sub_hs : hsNorm (S - 1) ≤ Real.sqrt 2 * δ := by
      let U := hS_pd.isHermitian.eigenvectorUnitary
      have hdiag : U.valᴴ * (S - 1) * U.val =
          Matrix.diagonal (fun i : Fin 2 => ((hS_pd.isHermitian.eigenvalues i - 1 : ℝ) : ℂ)) := by
        have h1 : U.valᴴ * S * U.val = Matrix.diagonal (fun i => (hS_pd.isHermitian.eigenvalues i : ℂ)) := by
          have h := congrArg (fun X => U.valᴴ * X * U.val) hS_pd.isHermitian.spectral_theorem
          have hUU1 : U.valᴴ * U.val = 1 := U.property.1
          rw [Unitary.conjStarAlgAut_apply] at h
          dsimp only at h
          calc U.valᴴ * S * U.val
              = (U.valᴴ * U.val) * Matrix.diagonal (Complex.ofReal ∘ hS_pd.isHermitian.eigenvalues) *
                  (U.valᴴ * U.val) := by
                rw [h]; simp only [Matrix.mul_assoc]; rfl
            _ = Matrix.diagonal (fun i => (hS_pd.isHermitian.eigenvalues i : ℂ)) := by
                rw [hUU1, Matrix.one_mul, Matrix.mul_one]; rfl
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, show U.valᴴ * U.val = 1 from U.property.1,
          h1, ← Matrix.diagonal_one]
        ext i j; by_cases hij : i = j <;> simp [hij]
      have hhs_inv : hsNorm (S - 1) ^ 2 = ∑ i : Fin 2, (hS_pd.isHermitian.eigenvalues i - 1) ^ 2 := by
        have htr : ((S - 1) * (S - 1)ᴴ).trace =
            ((U.valᴴ * (S - 1) * U.val) * (U.valᴴ * (S - 1) * U.val)ᴴ).trace := by
          have h1 : (U.valᴴ * (S - 1) * U.val) * (U.valᴴ * (S - 1) * U.val)ᴴ =
              U.valᴴ * ((S - 1) * (S - 1)ᴴ) * U.val := by
            rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
            calc U.valᴴ * (S - 1) * U.val * (U.valᴴ * ((S - 1)ᴴ * U.val))
                = U.valᴴ * (S - 1) * (U.val * U.valᴴ) * (S - 1)ᴴ * U.val := by simp only [Matrix.mul_assoc]
              _ = U.valᴴ * ((S - 1) * (S - 1)ᴴ) * U.val := by
                rw [show U.val * U.valᴴ = 1 from U.property.2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          rw [h1, Matrix.trace_mul_cycle, show U.val * U.valᴴ = 1 from U.property.2, Matrix.one_mul]
        have hnn : 0 ≤ ((S - 1) * (S - 1)ᴴ).trace.re :=
          (Complex.nonneg_iff.mp (Matrix.posSemidef_self_mul_conjTranspose (S - 1)).trace_nonneg).1
        rw [hsNorm_eq_sqrt_trace, Real.sq_sqrt hnn, htr, hdiag]
        simp only [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal,
          Fin.sum_univ_two, Pi.star_apply, Complex.star_def, Complex.conj_ofReal,
          ← Complex.ofReal_mul, Complex.add_re, Complex.ofReal_re, sq]
      have hsq_le : hsNorm (S - 1) ^ 2 ≤ (Real.sqrt 2 * δ) ^ 2 := by
        rw [hhs_inv, Fin.sum_univ_two, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        have h0 := hS_eig 0; have h1 := hS_eig 1
        nlinarith
      exact (sq_le_sq₀ (hsNorm_nonneg (S - 1)) (mul_nonneg (Real.sqrt_nonneg 2) (by dsimp [δ]; norm_num))).mp hsq_le
    have hS_unit : IsUnit S.det := by
      rw [hS_det, isUnit_iff_ne_zero]
      exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (det_trace_real_of_posDef2x2 A hA_pd).2.2.2).ne'
    have hSi_op : ‖S⁻¹‖ ≤ (1 - δ)⁻¹ := by
      -- `S⁻¹` is Hermitian with eigenvalues `(hS_pd.isHermitian.eigenvalues i)⁻¹ ≤ (1 - δ)⁻¹`!
      rw [Matrix.l2_opNorm_def]
      refine ContinuousLinearMap.opNorm_le_bound _ (by dsimp [δ]; norm_num) fun x => ?_
      let y : EuclideanSpace ℂ (Fin 2) := (Matrix.toEuclideanLin S⁻¹) x
      have hSy : (Matrix.toEuclideanLin S) y = x := by
        ext i; change (S *ᵥ (S⁻¹ *ᵥ x.ofLp)) i = x i
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv S hS_unit, Matrix.one_mulVec]
      have hlo : (1 - δ) * ‖y‖ ≤ ‖x‖ := by
        have h1 : (1 - δ) ^ 2 * ‖y‖ ^ 2 ≤ ‖x‖ ^ 2 := by
          have hnorm_x : ‖x‖ ^ 2 = (star y.ofLp ⬝ᵥ (A *ᵥ y.ofLp)).re := by
            rw [← hSy]
            change ‖WithLp.toLp 2 (S *ᵥ y.ofLp)‖ ^ 2 = _
            rw [EuclideanSpace.norm_sq_eq, ← hS_sq, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
            have hS_t : star y.ofLp ᵥ* S = star (S *ᵥ y.ofLp) := by
              rw [Matrix.star_mulVec, hS_herm]
            rw [hS_t, dotProduct, Complex.re_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Pi.star_apply, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
          rw [hnorm_x]
          have hy_n : ‖y‖ ^ 2 = ∑ j : Fin 2, Complex.normSq (y.ofLp j) := by
            rw [EuclideanSpace.norm_sq_eq]; exact Finset.sum_congr rfl fun j _ => Complex.sq_norm _
          rw [hy_n]
          exact (hquad_bounds y.ofLp).1
        rw [← mul_pow] at h1
        exact (sq_le_sq₀ (mul_nonneg (by dsimp [δ]; norm_num) (norm_nonneg y)) (norm_nonneg x)).mp h1
      have hpos : 0 < 1 - δ := by dsimp [δ]; norm_num
      exact (le_inv_mul_iff₀ hpos).mpr hlo
    -- Bound `hsNorm (Q - Q_0) < 1 / 200`!
    set Q := polarIsometry8x2 Z
    have hQ_eq : Q = M * S⁻¹ := by
      dsimp only [Q, polarIsometry8x2, M, S, A]; rw [if_pos hA_pd]
    have hQ_diff : Q - canonicalIsometryQ0 = ((M - canonicalIsometryQ0) - canonicalIsometryQ0 * (S - 1)) * S⁻¹ := by
      rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_assoc, Matrix.sub_mul, Matrix.one_mul,
        Matrix.mul_sub, Matrix.mul_nonsing_inv S hS_unit, Matrix.mul_one, hQ_eq]
      abel
    have hQ0_S_hs : hsNorm (canonicalIsometryQ0 * (S - 1)) = hsNorm (S - 1) := by
      rw [hsNorm_eq_sqrt_trace, hsNorm_eq_sqrt_trace]
      congr 1; congr 1
      calc (canonicalIsometryQ0 * (S - 1) * (canonicalIsometryQ0 * (S - 1))ᴴ).trace
          = (canonicalIsometryQ0 * (S - 1) * (S - 1)ᴴ * canonicalIsometryQ0ᴴ).trace := by
            simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = (canonicalIsometryQ0ᴴ * canonicalIsometryQ0 * (S - 1) * (S - 1)ᴴ).trace := by
            rw [Matrix.trace_mul_cycle]; simp only [Matrix.mul_assoc]
        _ = ((S - 1) * (S - 1)ᴴ).trace := by rw [hQ0_iso, Matrix.one_mul]
    have hQ_diff_hs : hsNorm (Q - canonicalIsometryQ0) < 1 / 200 := by
      rw [hQ_diff]
      have h1 := hsNorm_mul_right_le ((M - canonicalIsometryQ0) - canonicalIsometryQ0 * (S - 1)) S⁻¹
      have hsub_vec : ∀ X Y : Matrix (Fin 8) (Fin 2) ℂ, hsVec (X - Y) = hsVec X - hsVec Y := fun X Y => by
        ext p; rfl
      have h2 : hsNorm ((M - canonicalIsometryQ0) - canonicalIsometryQ0 * (S - 1)) ≤
          hsNorm (M - canonicalIsometryQ0) + hsNorm (canonicalIsometryQ0 * (S - 1)) := by
        unfold hsNorm; rw [hsub_vec]; exact norm_sub_le _ _
      rw [hQ0_S_hs] at h2
      have h3 : hsNorm (((M - canonicalIsometryQ0) - canonicalIsometryQ0 * (S - 1)) * S⁻¹) ≤
          (δ + Real.sqrt 2 * δ) * (1 - δ)⁻¹ :=
        h1.trans (mul_le_mul (h2.trans (add_le_add hM_diff hS_sub_hs)) hSi_op (norm_nonneg _)
          (by positivity))
      have hsq2_lt : Real.sqrt 2 < 3 / 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
      have h4 : (δ + Real.sqrt 2 * δ) * (1 - δ)⁻¹ < 1 / 200 := by
        dsimp [δ]; nlinarith
      exact lt_of_le_of_lt h3 h4
    -- Bound `hsNorm (ρ_R(Q) - ρ_R(Q_0)) < 3 / 200` and `|p_2(ρ_R(Q)) - 25/32| < 3 / 100 < 3 / 64`!
    let ρQ := (polarEmittedQubitDensity Z).matrix
    let ρ0 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![((7 / 8 : ℝ) : ℂ), ((1 / 8 : ℝ) : ℂ)]
    have hρ0_eq : ∀ a b : Fin 2, ρ0 a b =
        ((1 / 2 : ℝ) : ℂ) * ∑ k : Fin 4, ∑ r : Fin 2,
          canonicalIsometryQ0 ⟨a.val * 4 + k.val, by omega⟩ r *
          star (canonicalIsometryQ0 ⟨b.val * 4 + k.val, by omega⟩ r) := by
      have h := canonical_eow_middle_bin_isometry_and_stability.2.1.1
      intro a b
      have hab := congrFun (congrFun h.symm a) b
      simpa [ρ0, Matrix.smul_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, smul_eq_mul,
        Finset.mul_sum] using hab
    have hQ_hs : hsNorm Q = Real.sqrt 2 := by
      rw [hsNorm_eq_sqrt_trace]
      have htr : (Q * Qᴴ).trace = (Qᴴ * Q).trace := Matrix.trace_mul_comm _ _
      rw [htr, polarIsometry8x2_isometry Z, Matrix.trace_one]; simp
    have hQ0_hs : hsNorm canonicalIsometryQ0 = Real.sqrt 2 := hZ0_norm
    have hentry_le : ∀ a b : Fin 2, ‖ρQ a b - ρ0 a b‖ ≤ Real.sqrt 2 * hsNorm (Q - canonicalIsometryQ0) := by
      intro a b
      rw [hρ0_eq a b]
      change ‖((1 / 2 : ℝ) : ℂ) * ∑ k : Fin 4, ∑ r : Fin 2,
          Q ⟨a.val * 4 + k.val, by omega⟩ r * star (Q ⟨b.val * 4 + k.val, by omega⟩ r) -
          ((1 / 2 : ℝ) : ℂ) * ∑ k : Fin 4, ∑ r : Fin 2,
          canonicalIsometryQ0 ⟨a.val * 4 + k.val, by omega⟩ r *
          star (canonicalIsometryQ0 ⟨b.val * 4 + k.val, by omega⟩ r)‖ ≤ _
      have hsplit : ((1 / 2 : ℝ) : ℂ) * (∑ k : Fin 4, ∑ r : Fin 2,
            Q ⟨a.val * 4 + k.val, by omega⟩ r * star (Q ⟨b.val * 4 + k.val, by omega⟩ r)) -
          ((1 / 2 : ℝ) : ℂ) * (∑ k : Fin 4, ∑ r : Fin 2,
            canonicalIsometryQ0 ⟨a.val * 4 + k.val, by omega⟩ r *
            star (canonicalIsometryQ0 ⟨b.val * 4 + k.val, by omega⟩ r)) =
          ((1 / 2 : ℝ) : ℂ) * (∑ p : Fin 4 × Fin 2,
            ((Q - canonicalIsometryQ0) ⟨a.val * 4 + p.1.val, by omega⟩ p.2 *
              star (Q ⟨b.val * 4 + p.1.val, by omega⟩ p.2) +
             canonicalIsometryQ0 ⟨a.val * 4 + p.1.val, by omega⟩ p.2 *
              star ((Q - canonicalIsometryQ0) ⟨b.val * 4 + p.1.val, by omega⟩ p.2))) := by
        rw [← mul_sub, ← Finset.sum_sub_distrib, Fintype.sum_prod_type]
        congr 1; refine Finset.sum_congr rfl fun k _ => ?_
        rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun r _ => ?_
        simp only [Matrix.sub_apply, star_sub]; ring
      rw [hsplit, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      have hcs_pair : ∀ (X Y : Matrix (Fin 8) (Fin 2) ℂ) (c d : Fin 2),
          ‖∑ p : Fin 4 × Fin 2, X ⟨c.val * 4 + p.1.val, by omega⟩ p.2 *
              star (Y ⟨d.val * 4 + p.1.val, by omega⟩ p.2)‖ ≤ hsNorm X * hsNorm Y := by
        intro X Y c d
        have htri : ‖∑ p : Fin 4 × Fin 2, X ⟨c.val * 4 + p.1.val, by omega⟩ p.2 *
              star (Y ⟨d.val * 4 + p.1.val, by omega⟩ p.2)‖ ≤
            ∑ p : Fin 4 × Fin 2, ‖X ⟨c.val * 4 + p.1.val, by omega⟩ p.2‖ *
              ‖Y ⟨d.val * 4 + p.1.val, by omega⟩ p.2‖ := by
          calc _ ≤ ∑ p : Fin 4 × Fin 2, ‖X ⟨c.val * 4 + p.1.val, by omega⟩ p.2 *
                star (Y ⟨d.val * 4 + p.1.val, by omega⟩ p.2)‖ := norm_sum_le _ _
            _ = _ := Finset.sum_congr rfl fun p _ => by rw [norm_mul, norm_star]
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
          (fun p : Fin 4 × Fin 2 => ‖X ⟨c.val * 4 + p.1.val, by omega⟩ p.2‖)
          (fun p : Fin 4 × Fin 2 => ‖Y ⟨d.val * 4 + p.1.val, by omega⟩ p.2‖)
        have hsub_le : ∀ (W : Matrix (Fin 8) (Fin 2) ℂ) (e : Fin 2),
            (∑ p : Fin 4 × Fin 2, ‖W ⟨e.val * 4 + p.1.val, by omega⟩ p.2‖ ^ 2) ≤ hsNorm W ^ 2 := by
          intro W e
          rw [hsNorm_sq, Fintype.sum_prod_type]
          have h1 : ∀ k : Fin 4, (∑ r : Fin 2, ‖W ⟨e.val * 4 + k.val, by omega⟩ r‖ ^ 2) =
              ∑ r : Fin 2, Complex.normSq (W ⟨e.val * 4 + k.val, by omega⟩ r) :=
            fun k => Finset.sum_congr rfl fun r _ => Complex.sq_norm _
          simp_rw [h1]
          let f : Fin 4 ↪ Fin 8 := ⟨fun k => ⟨e.val * 4 + k.val, by omega⟩, fun k1 k2 h => by
            ext; have := congrArg Fin.val h; dsimp at this; omega⟩
          change (∑ x : Fin 4, ∑ r : Fin 2, Complex.normSq (W (f x) r)) ≤ _
          rw [← Finset.sum_map Finset.univ f (fun j => ∑ r : Fin 2, Complex.normSq (W j r))]
          exact Finset.sum_le_univ_sum_of_nonneg fun j => Finset.sum_nonneg fun r _ => Complex.normSq_nonneg _
        have hsq : (∑ p : Fin 4 × Fin 2, ‖X ⟨c.val * 4 + p.1.val, by omega⟩ p.2‖ *
              ‖Y ⟨d.val * 4 + p.1.val, by omega⟩ p.2‖) ^ 2 ≤ (hsNorm X * hsNorm Y) ^ 2 := by
          rw [mul_pow]
          exact hcs.trans (mul_le_mul (hsub_le X c) (hsub_le Y d)
            (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))
        have hrt : ∑ p : Fin 4 × Fin 2, ‖X ⟨c.val * 4 + p.1.val, by omega⟩ p.2‖ *
              ‖Y ⟨d.val * 4 + p.1.val, by omega⟩ p.2‖ ≤ hsNorm X * hsNorm Y :=
          (sq_le_sq₀ (Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
            (mul_nonneg (hsNorm_nonneg X) (hsNorm_nonneg Y))).mp hsq
        exact htri.trans hrt
      rw [Finset.sum_add_distrib]
      have htri := norm_add_le
        (∑ p : Fin 4 × Fin 2, (Q - canonicalIsometryQ0) ⟨a.val * 4 + p.1.val, by omega⟩ p.2 *
          star (Q ⟨b.val * 4 + p.1.val, by omega⟩ p.2))
        (∑ p : Fin 4 × Fin 2, canonicalIsometryQ0 ⟨a.val * 4 + p.1.val, by omega⟩ p.2 *
          star ((Q - canonicalIsometryQ0) ⟨b.val * 4 + p.1.val, by omega⟩ p.2))
      have hb1 := hcs_pair (Q - canonicalIsometryQ0) Q a b
      have hb2 := hcs_pair canonicalIsometryQ0 (Q - canonicalIsometryQ0) a b
      rw [hQ_hs] at hb1; rw [hQ0_hs] at hb2
      linarith
    have hρ_diff_hs : hsNorm (ρQ - ρ0) ≤ 2 * Real.sqrt 2 * hsNorm (Q - canonicalIsometryQ0) := by
      have hsq : hsNorm (ρQ - ρ0) ^ 2 ≤ (2 * Real.sqrt 2 * hsNorm (Q - canonicalIsometryQ0)) ^ 2 := by
        rw [hsNorm_sq]
        have h4 : ∑ a : Fin 2, ∑ b : Fin 2, Complex.normSq ((ρQ - ρ0) a b) ≤
            ∑ _a : Fin 2, ∑ _b : Fin 2, (Real.sqrt 2 * hsNorm (Q - canonicalIsometryQ0)) ^ 2 := by
          refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
          rw [← Complex.sq_norm]
          exact pow_le_pow_left₀ (norm_nonneg _) (hentry_le a b) 2
        refine h4.trans_eq ?_
        simp; ring
      exact (sq_le_sq₀ (hsNorm_nonneg _) (mul_nonneg (by positivity) (hsNorm_nonneg _))).mp hsq
    have hpQ_eq : powerMoment 2 ρQ = hsNorm ρQ ^ 2 := by
      have hnn : 0 ≤ (ρQ * ρQᴴ).trace.re :=
        (Complex.nonneg_iff.mp (Matrix.posSemidef_self_mul_conjTranspose ρQ).trace_nonneg).1
      rw [SixBirdsBH.Evaporation.powerMoment_two_eq_purity, hsNorm_eq_sqrt_trace, Real.sq_sqrt hnn,
        (polarEmittedQubitDensity Z).positive.isHermitian.eq]
    have hp0_eq : hsNorm ρ0 ^ 2 = 25 / 32 := by
      rw [hsNorm_sq, Fin.sum_univ_two]
      simp [ρ0, Fin.sum_univ_two]; norm_num
    have hρQ_le1 : hsNorm ρQ ≤ 1 := by
      have h := (qubit_c2_fredholm_bloch_identity_and_separation (polarEmittedQubitDensity Z)).1.2
      have hp1 : powerMoment 2 ρQ ≤ 1 := by linarith
      rw [hpQ_eq] at hp1
      exact (sq_le_sq₀ (hsNorm_nonneg ρQ) zero_le_one).mp (by simpa using hp1)
    have hρ0_le1 : hsNorm ρ0 ≤ 1 := by nlinarith [hp0_eq, hsNorm_nonneg ρ0]
    have hp_diff : |powerMoment 2 ρQ - 25 / 32| < 3 / 64 := by
      rw [hpQ_eq, ← hp0_eq]
      have htri : |hsNorm ρQ - hsNorm ρ0| ≤ hsNorm (ρQ - ρ0) := by
        simpa [hsNorm] using abs_norm_sub_norm_le (hsVec ρQ) (hsVec ρ0)
      have hfac : |hsNorm ρQ ^ 2 - hsNorm ρ0 ^ 2| = (hsNorm ρQ + hsNorm ρ0) * |hsNorm ρQ - hsNorm ρ0| := by
        rw [show hsNorm ρQ ^ 2 - hsNorm ρ0 ^ 2 = (hsNorm ρQ + hsNorm ρ0) * (hsNorm ρQ - hsNorm ρ0) by ring,
          abs_mul, abs_of_nonneg (add_nonneg (hsNorm_nonneg _) (hsNorm_nonneg _))]
      rw [hfac]
      have hsq2_lt : Real.sqrt 2 < 3 / 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
      have hle : (hsNorm ρQ + hsNorm ρ0) * |hsNorm ρQ - hsNorm ρ0| ≤
          2 * (2 * Real.sqrt 2 * hsNorm (Q - canonicalIsometryQ0)) :=
        mul_le_mul (by linarith) (htri.trans hρ_diff_hs) (abs_nonneg _) (by norm_num)
      nlinarith [hsNorm_nonneg (Q - canonicalIsometryQ0), hQ_diff_hs, hsq2_lt]
    rw [abs_lt] at hp_diff
    exact ⟨by linarith, by linarith⟩
  -- Step 3: Measurability & integrability of `p2, p4, c2` on `γ` via the closed-form `sqrt2x2`!
  have hposdef_meas : MeasurableSet {Z : E | ((ofHsVec Z)ᴴ * ofHsVec Z).PosDef} := by
    have heq : {Z : E | ((ofHsVec Z)ᴴ * ofHsVec Z).PosDef} =
        {Z : E | ((ofHsVec Z)ᴴ * ofHsVec Z).det ≠ 0} := by
      ext Z
      constructor
      · intro hpd
        have hpos := (det_trace_real_of_posDef2x2 _ hpd).2.2.2
        intro h0; rw [h0, Complex.zero_re] at hpos; linarith
      · intro hdet
        have hpsd := Matrix.posSemidef_conjTranspose_mul_self (ofHsVec Z)
        refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hpsd.isHermitian, fun v hv => ?_⟩
        -- Since `det ≠ 0`, `Mᴴ M` is invertible, so all eigenvalues are strictly positive!
        have hunit : IsUnit ((ofHsVec Z)ᴴ * ofHsVec Z).det := isUnit_iff_ne_zero.mpr hdet
        have hnz : ((ofHsVec Z)ᴴ * ofHsVec Z) *ᵥ v ≠ 0 := by
          intro h0
          have h1 := congrArg (((ofHsVec Z)ᴴ * ofHsVec Z)⁻¹ *ᵥ ·) h0
          dsimp only at h1
          rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec, Matrix.mulVec_zero] at h1
          exact hv h1
        have hMv : ofHsVec Z *ᵥ v ≠ 0 := fun h0 => hnz (by rw [← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero])
        have hpos : 0 < ∑ i : Fin 8, Complex.normSq ((ofHsVec Z *ᵥ v) i) := by
          have hex : ∃ i : Fin 8, (ofHsVec Z *ᵥ v) i ≠ 0 := by
            by_contra hall; push_neg at hall; exact hMv (funext hall)
          obtain ⟨i0, hi0⟩ := hex
          exact Finset.sum_pos' (fun i _ => Complex.normSq_nonneg _)
            ⟨i0, Finset.mem_univ i0, Complex.normSq_pos.mpr hi0⟩
        have hre : (star v ⬝ᵥ (((ofHsVec Z)ᴴ * ofHsVec Z) *ᵥ v)).re =
            ∑ i : Fin 8, Complex.normSq ((ofHsVec Z *ᵥ v) i) := by
          rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec, dotProduct, Complex.re_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Pi.star_apply, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
            Complex.ofReal_re, Complex.sq_norm]
        rw [RCLike.pos_iff]
        refine ⟨?_, (RCLike.nonneg_iff.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 v)).2⟩
        change 0 < (star v ⬝ᵥ (((ofHsVec Z)ᴴ * ofHsVec Z) *ᵥ v)).re
        linarith [hre, hpos]
    rw [heq]
    have hcont_det : Continuous (fun Z : E => ((ofHsVec Z)ᴴ * ofHsVec Z).det) := by
      have hM : Continuous (fun Z : E => ofHsVec Z) := by
        apply continuous_matrix; intro i j; exact PiLp.continuous_apply 2 _ (i, j)
      exact (hM.matrix_conjTranspose.matrix_mul hM).matrix_det
    exact (isClosed_singleton.preimage hcont_det).measurableSet.compl
  have hQ_meas : ∀ (i : Fin 8) (j : Fin 2), Measurable (fun Z : E => polarIsometry8x2 Z i j) := by
    open Classical in
    intro i j
    have heq : (fun Z : E => polarIsometry8x2 Z i j) =
        fun Z => if ((ofHsVec Z)ᴴ * ofHsVec Z).PosDef
          then (ofHsVec Z * (sqrt2x2 ((ofHsVec Z)ᴴ * ofHsVec Z))⁻¹) i j
          else canonicalIsometryQ0 i j := by
      ext Z; unfold polarIsometry8x2; split_ifs <;> rfl
    rw [heq]
    refine Measurable.ite hposdef_meas ?_ measurable_const
    have hM_elem : ∀ (a : Fin 8) (b : Fin 2), Measurable (fun Z : E => ofHsVec Z a b) :=
      fun a b => (PiLp.continuous_apply 2 _ (a, b)).measurable
    have hA_elem : ∀ (a b : Fin 2), Measurable (fun Z : E => ((ofHsVec Z)ᴴ * ofHsVec Z) a b) := by
      intro a b
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
      exact Finset.measurable_sum _ fun r _ =>
        (continuous_star.measurable.comp (hM_elem r a)).mul (hM_elem r b)
    have hS_elem : ∀ (a b : Fin 2), Measurable (fun Z : E => sqrt2x2 ((ofHsVec Z)ᴴ * ofHsVec Z) a b) := by
      intro a b
      unfold sqrt2x2
      have htr : Measurable (fun Z : E => (((ofHsVec Z)ᴴ * ofHsVec Z).trace).re) :=
        Complex.continuous_re.measurable.comp (Finset.measurable_sum _ fun k _ => hA_elem k k)
      have hdet : Measurable (fun Z : E => (((ofHsVec Z)ᴴ * ofHsVec Z).det).re) := by
        simp_rw [Matrix.det_fin_two]
        exact Complex.continuous_re.measurable.comp
          (((hA_elem 0 0).mul (hA_elem 1 1)).sub ((hA_elem 0 1).mul (hA_elem 1 0)))
      have hd : Measurable (fun Z : E => Real.sqrt (((ofHsVec Z)ᴴ * ofHsVec Z).det).re) :=
        Real.continuous_sqrt.measurable.comp hdet
      have hs : Measurable (fun Z : E => Real.sqrt ((((ofHsVec Z)ᴴ * ofHsVec Z).trace).re +
          2 * Real.sqrt (((ofHsVec Z)ᴴ * ofHsVec Z).det).re)) :=
        Real.continuous_sqrt.measurable.comp (htr.add (measurable_const.mul hd))
      exact (Complex.continuous_ofReal.measurable.comp (hs.inv)).mul
        ((hA_elem a b).add ((Complex.continuous_ofReal.measurable.comp hd).mul measurable_const))
    -- Explicit `2 × 2` inverse entries `S⁻¹ = (det S)⁻¹ • adjugate S`!
    have hSi_elem : ∀ (a b : Fin 2), Measurable (fun Z : E => (sqrt2x2 ((ofHsVec Z)ᴴ * ofHsVec Z))⁻¹ a b) := by
      intro a b
      have hdetS : Measurable (fun Z : E => (sqrt2x2 ((ofHsVec Z)ᴴ * ofHsVec Z)).det) := by
        have h : (fun Z : E => (sqrt2x2 ((ofHsVec Z)ᴴ * ofHsVec Z)).det) =
            fun Z => sqrt2x2 ((ofHsVec Z)ᴴ * ofHsVec Z) 0 0 * sqrt2x2 ((ofHsVec Z)ᴴ * ofHsVec Z) 1 1 -
              sqrt2x2 ((ofHsVec Z)ᴴ * ofHsVec Z) 0 1 * sqrt2x2 ((ofHsVec Z)ᴴ * ofHsVec Z) 1 0 := by
          ext Z; exact Matrix.det_fin_two _
        rw [h]; exact ((hS_elem 0 0).mul (hS_elem 1 1)).sub ((hS_elem 0 1).mul (hS_elem 1 0))
      have hrew : (fun Z : E => (sqrt2x2 ((ofHsVec Z)ᴴ * ofHsVec Z))⁻¹ a b) =
          fun Z => (Ring.inverse (sqrt2x2 ((ofHsVec Z)ᴴ * ofHsVec Z)).det) *
            (Matrix.adjugate (sqrt2x2 ((ofHsVec Z)ᴴ * ofHsVec Z)) a b) := by
        ext Z; simp [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul]
      rw [hrew]
      have hinv : Measurable (fun Z : E => Ring.inverse (sqrt2x2 ((ofHsVec Z)ᴴ * ofHsVec Z)).det) := by
        have h1 : (fun z : ℂ => Ring.inverse z) = fun z => z⁻¹ := funext fun z => Ring.inverse_eq_inv z
        rw [show (fun Z : E => Ring.inverse (sqrt2x2 ((ofHsVec Z)ᴴ * ofHsVec Z)).det) =
          fun Z => ((sqrt2x2 ((ofHsVec Z)ᴴ * ofHsVec Z)).det)⁻¹ by ext Z; exact Ring.inverse_eq_inv _]
        exact hdetS.inv
      have hadj : Measurable (fun Z : E => Matrix.adjugate (sqrt2x2 ((ofHsVec Z)ᴴ * ofHsVec Z)) a b) := by
        fin_cases a <;> fin_cases b <;> simp only [Matrix.adjugate_fin_two, Matrix.of_apply,
          Matrix.cons_val']
        · exact hS_elem 1 1
        · exact (hS_elem 0 1).neg
        · exact (hS_elem 1 0).neg
        · exact hS_elem 0 0
      exact hinv.mul hadj
    simp only [Matrix.mul_apply]
    exact Finset.measurable_sum _ fun k _ => (hM_elem i k).mul (hSi_elem k j)
  have hρ_meas : ∀ a b : Fin 2, Measurable (fun Z : E => (polarEmittedQubitDensity Z).matrix a b) := by
    intro a b
    dsimp [polarEmittedQubitDensity]
    refine measurable_const.mul (Finset.measurable_sum _ fun k _ => Finset.measurable_sum _ fun r _ => ?_)
    exact (hQ_meas _ r).mul (continuous_star.measurable.comp (hQ_meas _ r))
  have hp2_meas : Measurable (fun Z : E => powerMoment 2 (polarEmittedQubitDensity Z).matrix) := by
    simp_rw [SixBirdsBH.Evaporation.powerMoment_two_eq_purity, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    exact Complex.continuous_re.measurable.comp
      (Finset.measurable_sum _ fun a _ => Finset.measurable_sum _ fun b _ => (hρ_meas a b).mul (hρ_meas b a))
  have hp4_meas : Measurable (fun Z : E => powerMoment 4 (polarEmittedQubitDensity Z).matrix) := by
    simp_rw [(qubit_bloch_moment_identities _).2.2.1]
    have hb1 : Measurable (fun Z : E => qubitBloch1 (polarEmittedQubitDensity Z).matrix) :=
      measurable_const.mul (Complex.continuous_re.measurable.comp (hρ_meas 0 1))
    have hb2 : Measurable (fun Z : E => qubitBloch2 (polarEmittedQubitDensity Z).matrix) :=
      measurable_const.mul (Complex.continuous_im.measurable.comp (hρ_meas 1 0))
    have hb3 : Measurable (fun Z : E => qubitBloch3 (polarEmittedQubitDensity Z).matrix) :=
      Complex.continuous_re.measurable.comp ((hρ_meas 0 0).sub (hρ_meas 1 1))
    have hx := ((hb1.pow_const 2).add (hb2.pow_const 2)).add (hb3.pow_const 2)
    exact ((measurable_const.add (measurable_const.mul hx)).add (hx.pow_const 2)).div_const 8
  have hp2_bd : ∀ Z : E, ‖powerMoment 2 (polarEmittedQubitDensity Z).matrix‖ ≤ 1 := by
    intro Z
    have hc := qubit_c2_fredholm_bloch_identity_and_separation (polarEmittedQubitDensity Z)
    rw [Real.norm_eq_abs, abs_le]; exact ⟨by linarith [hc.1.1], by linarith [hc.1.2]⟩
  have hp4_bd : ∀ Z : E, ‖powerMoment 4 (polarEmittedQubitDensity Z).matrix‖ ≤ 1 := by
    intro Z
    have hid := qubit_bloch_moment_identities (polarEmittedQubitDensity Z)
    have hc := qubit_c2_fredholm_bloch_identity_and_separation (polarEmittedQubitDensity Z)
    rw [Real.norm_eq_abs, abs_le]
    have hx0 : 0 ≤ qubitBloch1 (polarEmittedQubitDensity Z).matrix ^ 2 +
        qubitBloch2 (polarEmittedQubitDensity Z).matrix ^ 2 +
        qubitBloch3 (polarEmittedQubitDensity Z).matrix ^ 2 := by linarith [hid.1, hc.1.1]
    have hx1 : qubitBloch1 (polarEmittedQubitDensity Z).matrix ^ 2 +
        qubitBloch2 (polarEmittedQubitDensity Z).matrix ^ 2 +
        qubitBloch3 (polarEmittedQubitDensity Z).matrix ^ 2 ≤ 1 := by linarith [hid.1, hc.1.2]
    exact ⟨by nlinarith [hid.2.2.1], by nlinarith [hid.2.2.1]⟩
  have hp2_int : Integrable (fun Z : E => powerMoment 2 (polarEmittedQubitDensity Z).matrix) γ :=
    (integrable_const (1 : ℝ)).mono' hp2_meas.aestronglyMeasurable (Filter.Eventually.of_forall hp2_bd)
  have hp4_int : Integrable (fun Z : E => powerMoment 4 (polarEmittedQubitDensity Z).matrix) γ :=
    (integrable_const (1 : ℝ)).mono' hp4_meas.aestronglyMeasurable (Filter.Eventually.of_forall hp4_bd)
  -- Step 4: Return the window probability lower bound and strict negative `C2` separation!
  have hW_mass : canonicalMiddleBinPStar ≤
      (γ {Z : E | (47 / 64 : ℝ) ≤ powerMoment 2 (polarEmittedQubitDensity Z).matrix ∧
        powerMoment 2 (polarEmittedQubitDensity Z).matrix ≤ 53 / 64}).toReal :=
    hγB.trans (ENNReal.toReal_mono (measure_ne_top γ _) (measure_mono hB_sub))
  have hc2_lin : c2FredholmQubit (∫ Z, powerMoment 2 (polarEmittedQubitDensity Z).matrix ∂γ)
      (∫ Z, powerMoment 4 (polarEmittedQubitDensity Z).matrix ∂γ) =
      ∫ Z, c2FredholmQubit (powerMoment 2 (polarEmittedQubitDensity Z).matrix)
        (powerMoment 4 (polarEmittedQubitDensity Z).matrix) ∂γ := by
    unfold c2FredholmQubit
    have hsub : Integrable (fun Z : E => (3 : ℝ) - 7 * powerMoment 2 (polarEmittedQubitDensity Z).matrix) γ :=
      (integrable_const (3 : ℝ)).sub (hp2_int.const_mul 7)
    rw [integral_add hsub (hp4_int.const_mul 4),
      integral_sub (integrable_const (3 : ℝ)) (hp2_int.const_mul 7),
      integral_const, integral_const_mul, integral_const_mul, probReal_univ, one_smul]
  have hc2_int : Integrable (fun Z : E => c2FredholmQubit (powerMoment 2 (polarEmittedQubitDensity Z).matrix)
      (powerMoment 4 (polarEmittedQubitDensity Z).matrix)) γ := by
    unfold c2FredholmQubit
    exact ((integrable_const (3 : ℝ)).sub (hp2_int.const_mul 7)).add (hp4_int.const_mul 4)
  have hc2_le : c2FredholmQubit (∫ Z, powerMoment 2 (polarEmittedQubitDensity Z).matrix ∂γ)
      (∫ Z, powerMoment 4 (polarEmittedQubitDensity Z).matrix ∂γ) ≤
      -(231 / 2048 : ℝ) * canonicalMiddleBinPStar := by
    rw [hc2_lin]
    have hB_meas : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
    rw [← integral_add_compl hB_meas hc2_int]
    have hcompl : (∫ Z in Bᶜ, c2FredholmQubit (powerMoment 2 (polarEmittedQubitDensity Z).matrix)
        (powerMoment 4 (polarEmittedQubitDensity Z).matrix) ∂γ) ≤ 0 :=
      integral_nonpos fun Z => (qubit_c2_fredholm_bloch_identity_and_separation _).2.2.1
    have honB : (∫ Z in B, c2FredholmQubit (powerMoment 2 (polarEmittedQubitDensity Z).matrix)
        (powerMoment 4 (polarEmittedQubitDensity Z).matrix) ∂γ) ≤
        ∫ _ in B, (-231 / 2048 : ℝ) ∂γ := by
      refine setIntegral_mono_on hc2_int.integrableOn (integrableOn_const (by simp)) hB_meas fun Z hZ => ?_
      have hmem := hB_sub hZ
      exact (qubit_c2_fredholm_bloch_identity_and_separation _).2.2.2.2 hmem.1 hmem.2
    rw [setIntegral_const, smul_eq_mul, Measure.real_def] at honB
    have hbound : (γ B).toReal * (-231 / 2048 : ℝ) ≤ -(231 / 2048 : ℝ) * canonicalMiddleBinPStar := by
      linarith [hγB]
    linarith
  have hp_pos := canonicalMiddleBinPStar_pos
  exact ⟨hW_mass, by linarith, hc2_le, by linarith, by linarith⟩

/-- Explicit concrete `FiniteLaw` on `Fin 2` placing mass `p_star / 2` on `diag(7/8, 1/8)`
(emitted by `canonicalIsometryQ0`, purity `25/32 ∈ [47/64, 53/64]`) and mass `1 - p_star / 2`
on `I_2 / 2` (purity `1/2`), instantiated at `p_star = canonicalMiddleBinPStar` and wired
directly into `CanonicalJtSourceReturn.canonical_jt_c2_ensemble_separation_and_haar_controls`. -/
def canonicalMiddleBinQubitDensity : Density (Fin 2) where
  matrix := Matrix.diagonal ![((7 / 8 : ℝ) : ℂ), ((1 / 8 : ℝ) : ℂ)]
  positive := Matrix.PosSemidef.diagonal fun i => by
    fin_cases i <;> exact RCLike.nonneg_iff.mpr ⟨by norm_num, rfl⟩
  trace_one := by simp [Matrix.trace_diagonal, Fin.sum_univ_two]; norm_num

def maximallyMixedQubitDensity : Density (Fin 2) where
  matrix := Matrix.diagonal ![((1 / 2 : ℝ) : ℂ), ((1 / 2 : ℝ) : ℂ)]
  positive := Matrix.PosSemidef.diagonal fun i => by
    fin_cases i <;> exact RCLike.nonneg_iff.mpr ⟨by norm_num, rfl⟩
  trace_one := by simp [Matrix.trace_diagonal, Fin.sum_univ_two]; norm_num

def canonicalConcreteWindowLaw : FiniteLaw (Fin 2) where
  mass := ![canonicalMiddleBinPStar / 2, 1 - canonicalMiddleBinPStar / 2]
  nonneg := fun i => by
    have hpos := canonicalMiddleBinPStar_pos
    have hle1 : canonicalMiddleBinPStar ≤ 1 := by
      unfold canonicalMiddleBinPStar
      have hexp : Real.exp (-3) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
      have hpow : (1 / 512 : ℝ) ^ (32 : ℕ) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have hfac : (1 : ℝ) ≤ (Nat.factorial 16 : ℝ) := by exact_mod_cast Nat.factorial_pos 16
      have hnum : Real.exp (-3) * (1 / 512 : ℝ) ^ (32 : ℕ) ≤ 1 := by nlinarith [Real.exp_pos (-3)]
      exact div_le_one_of_le₀ (hnum.trans hfac) (by positivity)
    fin_cases i
    · change 0 ≤ canonicalMiddleBinPStar / 2; linarith
    · change 0 ≤ 1 - canonicalMiddleBinPStar / 2; linarith
  total := by simp [Fin.sum_univ_two]

def canonicalConcreteWindowFamily : Fin 2 → Density (Fin 2) :=
  ![canonicalMiddleBinQubitDensity, maximallyMixedQubitDensity]

/-- Concrete `FiniteLaw` instantiation wired directly into
`CanonicalJtSourceReturn.canonical_jt_c2_ensemble_separation_and_haar_controls`, together with
all three genuine probability-measure derivations (Haar `U(8)`, uniform 3-qubit Clifford,
unwhitened Gaussian `ℂ^{16}`) and the 16-complex-dimensional Gaussian polar-ball theorem. -/
theorem canonical_concrete_window_ensemble_and_all_measures_return :
    -- 1. Concrete `FiniteLaw` wired into `CanonicalJtSourceReturn.canonical_jt_c2_ensemble_separation_and_haar_controls`
    (c2FredholmQubit
        (∑ ω, canonicalConcreteWindowLaw.mass ω * powerMoment 2 (canonicalConcreteWindowFamily ω).matrix)
        (∑ ω, canonicalConcreteWindowLaw.mass ω * powerMoment 4 (canonicalConcreteWindowFamily ω).matrix) ≤
          -(231 / 4096 : ℝ) * canonicalMiddleBinPStar ∧
      c2FredholmQubit
        (∑ ω, canonicalConcreteWindowLaw.mass ω * powerMoment 2 (canonicalConcreteWindowFamily ω).matrix)
        (∑ ω, canonicalConcreteWindowLaw.mass ω * powerMoment 4 (canonicalConcreteWindowFamily ω).matrix) < 0) ∧
    -- 2. Genuine Haar `U(8)` integration (`(4/7, 5/14, 291/1232)`, `C_2 = -17/308`)
    ((∫ U, powerMoment 2 (haarRank2ReducedDensity U).matrix ∂frameHaar (I := Fin 2 × Fin 4)) = 4 / 7 ∧
     (∫ U, powerMoment 4 (haarRank2ReducedDensity U).matrix ∂frameHaar (I := Fin 2 × Fin 4)) = 291 / 1232 ∧
     (∫ U, c2FredholmQubit (powerMoment 2 (haarRank2ReducedDensity U).matrix)
        (powerMoment 4 (haarRank2ReducedDensity U).matrix) ∂frameHaar (I := Fin 2 × Fin 4)) = -17 / 308) ∧
    -- 3. Genuine uniform 3-qubit Clifford integration (`(4/7, 5/14, 1/4)`, `C_2 = 0`, zero window mass)
    ((∑ C, (SixBirdsBH.Evaporation.UniformNormalizerChannels.uniformChannelLaw (W := Fin 3)).mass C *
        powerMoment 2 (cliffordCutQubitDensity C).matrix) = 4 / 7 ∧
     (∑ C, (SixBirdsBH.Evaporation.UniformNormalizerChannels.uniformChannelLaw (W := Fin 3)).mass C *
        powerMoment 4 (cliffordCutQubitDensity C).matrix) = 1 / 4 ∧
     (∑ C, (SixBirdsBH.Evaporation.UniformNormalizerChannels.uniformChannelLaw (W := Fin 3)).mass C *
        c2FredholmQubit (powerMoment 2 (cliffordCutQubitDensity C).matrix)
          (powerMoment 4 (cliffordCutQubitDensity C).matrix)) = 0) ∧
    -- 4. Genuine unwhitened Gaussian integration on `ℂ^{16}` (`10/17 ≠ 4/7`, `p_4 = 5/19`, `C_2 = -21/323`)
    ((∫ G, powerMoment 2 (unwhitenedGaussianQubitDensity G).matrix ∂vecGaussian (Fin 2 × (Fin 4 × Fin 2))) = 10 / 17 ∧
     (∫ G, powerMoment 4 (unwhitenedGaussianQubitDensity G).matrix ∂vecGaussian (Fin 2 × (Fin 4 × Fin 2))) = 5 / 19) ∧
    -- 5. Genuine 16-complex-dim Gaussian polar-ball separation (`μ(W) ≥ p_* ≥ p_*/2`, `C_2 ≤ -(231/4096) p_* < 0`)
    (canonicalMiddleBinPStar / 2 ≤
      (vecGaussian (Fin 8 × Fin 2) {Z | (47 / 64 : ℝ) ≤ powerMoment 2 (polarEmittedQubitDensity Z).matrix ∧
        powerMoment 2 (polarEmittedQubitDensity Z).matrix ≤ 53 / 64}).toReal ∧
     c2FredholmQubit
        (∫ Z, powerMoment 2 (polarEmittedQubitDensity Z).matrix ∂vecGaussian (Fin 8 × Fin 2))
        (∫ Z, powerMoment 4 (polarEmittedQubitDensity Z).matrix ∂vecGaussian (Fin 8 × Fin 2)) ≤
          -(231 / 4096 : ℝ) * canonicalMiddleBinPStar) := by
  have hp2_0 : powerMoment 2 (canonicalConcreteWindowFamily 0).matrix = 25 / 32 := by
    rw [SixBirdsBH.Evaporation.powerMoment_two_eq_purity]
    change (Matrix.trace (canonicalMiddleBinQubitDensity.matrix * canonicalMiddleBinQubitDensity.matrix)).re = 25 / 32
    dsimp [canonicalMiddleBinQubitDensity]
    rw [Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
    simp [Fin.sum_univ_two]; norm_num
  have hmass : canonicalMiddleBinPStar / 2 ≤
      ∑ ω ∈ Finset.univ.filter (fun ω : Fin 2 =>
        (47 / 64 : ℝ) ≤ powerMoment 2 (canonicalConcreteWindowFamily ω).matrix ∧
        powerMoment 2 (canonicalConcreteWindowFamily ω).matrix ≤ 53 / 64),
        canonicalConcreteWindowLaw.mass ω := by
    have h0 : (0 : Fin 2) ∈ Finset.univ.filter (fun ω : Fin 2 =>
        (47 / 64 : ℝ) ≤ powerMoment 2 (canonicalConcreteWindowFamily ω).matrix ∧
        powerMoment 2 (canonicalConcreteWindowFamily ω).matrix ≤ 53 / 64) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hp2_0]; norm_num
    have hle := Finset.single_le_sum (fun ω _ => canonicalConcreteWindowLaw.nonneg ω) h0
    exact le_trans le_rfl hle
  have hwire := (canonical_jt_c2_ensemble_separation_and_haar_controls
    canonicalConcreteWindowLaw canonicalConcreteWindowFamily canonicalMiddleBinPStar
    canonicalMiddleBinPStar_pos hmass).1
  obtain ⟨hh2, _, hh4, _, hhc2⟩ := haar_d8_k2_r2_exact_moments_and_c2
  obtain ⟨hc2, _, hc4, _, hcc2, _⟩ := uniform_clifford_d8_k2_r2_exact_moments_and_separation
  obtain ⟨hg2, _, _, hg4, _⟩ := unwhitened_gaussian_d8_k2_r2_exact_moments_and_c2
  obtain ⟨_, hb_mass, _, hb_c2, _⟩ := gaussian_polar_middle_bin_mass_and_c2
  exact ⟨hwire, ⟨hh2, hh4, hhc2⟩, ⟨hc2, hc4, hcc2⟩, ⟨hg2, hg4⟩, ⟨hb_mass, hb_c2⟩⟩

end GaussianPolarBallAndConcreteEnsemble

/-! ## Axiom Verification (`#print axioms` on EVERY exported theorem) -/

#print axioms hsNorm_nonneg
#print axioms hsNorm_sq
#print axioms hsNorm_eq_sqrt_trace
#print axioms hsNorm_add_le
#print axioms hsNorm_smul
#print axioms hsNorm_conjTranspose
#print axioms hsNorm_mul_left_le
#print axioms hsNorm_mul_right_le
#print axioms hsNorm_mul_le_hsNorm
#print axioms norm_trace_mul_le_hsNorm
#print axioms hsNorm_eq_sqrt_physicalTFDNormSq
#print axioms rectNuclearNorm_eq_sqrt_trace
#print axioms rectNuclearNorm_nonneg
#print axioms rectNuclearNorm_add_le
#print axioms rectNuclearNorm_smul
#print axioms rectNuclearNorm_sum_le
#print axioms rectNuclearNorm_physicalVectorizedCut_eq
#print axioms rectNuclearNorm_physicalVectorizedCut_kronecker
#print axioms rectNuclearNorm_le_sqrt_card_mul_hsNorm
#print axioms continuous_rectNuclearNorm
#print axioms rectNuclearNorm_intervalIntegral_le
#print axioms l2_opNorm_kronecker_le
#print axioms hermitian_posSemidef_sandwich_of_opNorm_le
#print axioms hermitian_exp_unitary_of_re_zero
#print axioms hermitian_exp_l2_opNorm_le
#print axioms hsNorm_exp_hermitian_eq
#print axioms gibbs_trace_re_pos
#print axioms multilinear_thermal_hs_bound
#print axioms productInteraction_opNorm_and_sandwich
#print axioms exp_coupledFreeHam_eq_kronecker
#print axioms coupledFreeHam_isHermitian
#print axioms gibbs_trace_coupledFreeHam
#print axioms matrix_duhamel_step
#print axioms continuous_dysonTermAt
#print axioms continuous_dysonRemAt
#print axioms dyson_expansion_identity
#print axioms coupled_dyson_rem_hsNorm_bound
#print axioms coupled_dyson_term_realigned_nuclear_bound
#print axioms coupled_tfd_derived_realigned_nuclear_bound
#print axioms jt_tfd_product_coupled_disk_cycle_entropy_return
#print axioms f22CycleMultilinear_opNorm_le_one
#print axioms f22CycleMultilinear_eq_purity_product
#print axioms jt_tfd_coupled_dyson_remainder_and_f22_wiring
#print axioms isProbabilityMeasure_realStdGauss
#print axioms toComplexVec_measurePreserving_gauss
#print axioms isProbabilityMeasure_vecGaussian
#print axioms measurePreserving_vecUnitaryIsometry
#print axioms vecGaussian_hermQuadForm_moments
#print axioms vecGaussian_norm_moments
#print axioms frameHaar_integral_mul_right
#print axioms frameHaar_integral_mul_left
#print axioms vecGaussian_eq_radial_mul_frameHaar
#print axioms frameHaar_col_hermitian_moments
#print axioms vecGaussian_eq_frameHaar_of_degree_zero
#print axioms qubit_bloch_moment_identities
#print axioms qubit_so3_invariant_moments
#print axioms haar_d8_k2_r2_exact_moments_and_c2
#print axioms unwhitened_gaussian_d8_k2_r2_exact_moments_and_c2
#print axioms clifford_d8_k2_r2_pointwise_dichotomy
#print axioms uniform_clifford_d8_k2_r2_exact_moments_and_separation
#print axioms gaussian_polar_middle_bin_mass_and_c2
#print axioms canonical_concrete_window_ensemble_and_all_measures_return

end SixBirdsBH.Replica.Gravitational.JtDysonAndEnsembleReturn
