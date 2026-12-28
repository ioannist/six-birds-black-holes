import SixBirdsQGGR.Foundation.HilbertSchmidt
import SixBirdsBH.Limits.NativeWordSource
import SixBirdsBH.Limits.NativeMomentContraction

/-!
Actual native two-copy action on the vendored real Hilbert--Schmidt
Hermitian carrier. Source candidate only: no compiler receipt is asserted.

The contraction rate and projection are the actual constructions from the
native letters. The equalizer premise is earned from the checked exact
S = T^2 relation and injectivity; no gap, moment, convergence, invariant-space
identification, or desired projection is a hypothesis.
-/

noncomputable section
open scoped BigOperators Matrix Kronecker RealInnerProductSpace

namespace SixBirdsBH.Limits.NativeMomentRepresentation

open SixBirdsQGGR
open SixBirdsBH.Evaporation
open NativeWordSource

section SquareUnitary

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Use the existing Hermitian/HS equivalence; do not install a matrix norm. -/
def ofMatrix (M : CMatrix I I) (hM : Mᴴ = M) : HS.HermitianSpace I :=
  HS.hermitianEquiv I ⟨M, hM⟩

@[simp] theorem toMatrix_ofMatrix (M : CMatrix I I) (hM : Mᴴ = M) :
    HS.toMatrix (ofMatrix M hM) = M := rfl

/-- Square isometries have the reverse unitary identity as well. -/
theorem square_isometry_adjoint (U : CMatrix I I) (hU : IsEncoding U) :
    IsEncoding Uᴴ := by
  unfold IsEncoding
  rw [Matrix.conjTranspose_conjTranspose]
  exact mul_eq_one_comm.mp hU

theorem square_isometry_mul (U V : CMatrix I I)
    (hU : IsEncoding U) (hV : IsEncoding V) : IsEncoding (U * V) := by
  change (U * V)ᴴ * (U * V) = 1
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc Uᴴ, hU, Matrix.one_mul]
  exact hV

/-- Actual square-matrix conjugation, transported to the owned HS carrier. -/
def conjugateLinear (U : CMatrix I I) :
    HS.HermitianSpace I →ₗ[ℝ] HS.HermitianSpace I where
  toFun v := ofMatrix (U * HS.toMatrix v * Uᴴ) (by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      HS.toMatrix_hermitian, Matrix.mul_assoc])
  map_add' v w := by
    apply HS.toMatrix_injective
    change U * HS.toMatrix (v + w) * Uᴴ =
      U * HS.toMatrix v * Uᴴ + U * HS.toMatrix w * Uᴴ
    rw [HS.toMatrix_add, Matrix.mul_add, Matrix.add_mul]
  map_smul' c v := by
    apply HS.toMatrix_injective
    change U * HS.toMatrix (c • v) * Uᴴ =
      c • (U * HS.toMatrix v * Uᴴ)
    rw [HS.toMatrix_smul, Matrix.mul_smul, Matrix.smul_mul]

@[simp] theorem toMatrix_conjugateLinear (U : CMatrix I I)
    (v : HS.HermitianSpace I) :
    HS.toMatrix (conjugateLinear U v) = U * HS.toMatrix v * Uᴴ := rfl

theorem conjugateLinear_one_apply (v : HS.HermitianSpace I) :
    conjugateLinear (1 : CMatrix I I) v = v := by
  apply HS.toMatrix_injective
  simp only [toMatrix_conjugateLinear, Matrix.conjTranspose_one,
    Matrix.one_mul, Matrix.mul_one]

/-- Exact composition, before taking norms or finite averages. -/
theorem conjugateLinear_mul_apply (U V : CMatrix I I)
    (v : HS.HermitianSpace I) :
    conjugateLinear (U * V) v = conjugateLinear U (conjugateLinear V v) := by
  apply HS.toMatrix_injective
  simp only [toMatrix_conjugateLinear, Matrix.conjTranspose_mul, Matrix.mul_assoc]

theorem conjugateLinear_adjoint_apply (U : CMatrix I I) (hU : IsEncoding U)
    (v : HS.HermitianSpace I) :
    conjugateLinear Uᴴ (conjugateLinear U v) = v := by
  apply HS.toMatrix_injective
  simp only [toMatrix_conjugateLinear, Matrix.conjTranspose_conjTranspose]
  calc
    Uᴴ * (U * HS.toMatrix v * Uᴴ) * U =
        (Uᴴ * U) * HS.toMatrix v * (Uᴴ * U) := by
      simp only [Matrix.mul_assoc]
    _ = HS.toMatrix v := by rw [hU, Matrix.one_mul, Matrix.mul_one]

/-- Trace cyclicity and the actual unitary identity earn preservation of
the HS pairing, rather than assuming a Frobenius-norm estimate. -/
theorem conjugate_pair_trace (U : CMatrix I I) (hU : IsEncoding U)
    (M N : CMatrix I I) :
    Matrix.trace ((U * M * Uᴴ) * (U * N * Uᴴ)) = Matrix.trace (M * N) := by
  have hprod : (U * M * Uᴴ) * (U * N * Uᴴ) = U * (M * N) * Uᴴ := by
    calc
      _ = U * M * (Uᴴ * U) * N * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * (M * N) * Uᴴ := by
        rw [hU, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
  rw [hprod, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul]

theorem conjugateLinear_inner (U : CMatrix I I) (hU : IsEncoding U)
    (v w : HS.HermitianSpace I) :
    inner ℝ (conjugateLinear U v) (conjugateLinear U w) = inner ℝ v w := by
  rw [HS.inner_eq_trace, HS.inner_eq_trace,
    toMatrix_conjugateLinear, toMatrix_conjugateLinear, conjugate_pair_trace U hU]

def conjugateLinearEquiv (U : CMatrix I I) (hU : IsEncoding U) :
    HS.HermitianSpace I ≃ₗ[ℝ] HS.HermitianSpace I where
  toLinearMap := conjugateLinear U
  invFun := conjugateLinear Uᴴ
  left_inv := conjugateLinear_adjoint_apply U hU
  right_inv v := by
    simpa only [Matrix.conjTranspose_conjTranspose] using
      conjugateLinear_adjoint_apply Uᴴ (square_isometry_adjoint U hU) v

/-- Actual square-unitary conjugation as an HS linear isometry equivalence. -/
def conjugateIsometry (U : CMatrix I I) (hU : IsEncoding U) :
    HS.HermitianSpace I ≃ₗᵢ[ℝ] HS.HermitianSpace I :=
  (conjugateLinearEquiv U hU).isometryOfInner (conjugateLinear_inner U hU)

@[simp] theorem toMatrix_conjugateIsometry (U : CMatrix I I) (hU : IsEncoding U)
    (v : HS.HermitianSpace I) :
    HS.toMatrix (conjugateIsometry U hU v) = U * HS.toMatrix v * Uᴴ := rfl

theorem conjugateIsometry_inner (U : CMatrix I I) (hU : IsEncoding U)
    (v w : HS.HermitianSpace I) :
    inner ℝ (conjugateIsometry U hU v) (conjugateIsometry U hU w) = inner ℝ v w :=
  (conjugateIsometry U hU).inner_map_map v w

theorem conjugateIsometry_mul_apply (U V : CMatrix I I)
    (hU : IsEncoding U) (hV : IsEncoding V) (v : HS.HermitianSpace I) :
    conjugateIsometry (U * V) (square_isometry_mul U V hU hV) v =
      conjugateIsometry U hU (conjugateIsometry V hV v) :=
  conjugateLinear_mul_apply U V v

/-- The inverse is exactly conjugation by the adjoint physical matrix. -/
theorem conjugateIsometry_symm (U : CMatrix I I) (hU : IsEncoding U) :
    (conjugateIsometry U hU).symm =
      conjugateIsometry Uᴴ (square_isometry_adjoint U hU) := by
  ext v
  rfl

/-- Two-copy conjugation, using the same physical U on both copies. -/
def twoCopyAction (U : CMatrix I I) (hU : IsEncoding U) :
    HS.HermitianSpace (I × I) ≃ₗᵢ[ℝ] HS.HermitianSpace (I × I) :=
  conjugateIsometry (U ⊗ₖ U) (local_product_isometry U U hU hU)

@[simp] theorem toMatrix_twoCopyAction (U : CMatrix I I) (hU : IsEncoding U)
    (v : HS.HermitianSpace (I × I)) :
    HS.toMatrix (twoCopyAction U hU v) =
      (U ⊗ₖ U) * HS.toMatrix v * (Uᴴ ⊗ₖ Uᴴ) := by
  simp only [twoCopyAction, toMatrix_conjugateIsometry, Matrix.conjTranspose_kronecker]

theorem twoCopyAction_mul_apply (U V : CMatrix I I)
    (hU : IsEncoding U) (hV : IsEncoding V) (v : HS.HermitianSpace (I × I)) :
    twoCopyAction (U * V) (square_isometry_mul U V hU hV) v =
      twoCopyAction U hU (twoCopyAction V hV v) := by
  apply HS.toMatrix_injective
  simp only [toMatrix_twoCopyAction, Matrix.conjTranspose_mul,
    Matrix.mul_kronecker_mul, Matrix.mul_assoc]

theorem twoCopyAction_symm (U : CMatrix I I) (hU : IsEncoding U) :
    (twoCopyAction U hU).symm =
      twoCopyAction Uᴴ (square_isometry_adjoint U hU) := by
  ext v : 1
  apply HS.toMatrix_injective
  change HS.toMatrix (conjugateLinear (U ⊗ₖ U)ᴴ v) = _
  simp only [toMatrix_conjugateLinear, toMatrix_twoCopyAction,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_conjTranspose]

end SquareUnitary

section Native

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- The actual finite-dimensional real moment space on two physical copies. -/
abbrev MomentSpace (W : Type*) [Fintype W] [DecidableEq W] :=
  HS.HermitianSpace (Basis W × Basis W)

/-- Actual native letter action; syntax and all multiplicities are retained. -/
def letterAction (g : NativeLetter W) : MomentSpace W ≃ₗᵢ[ℝ] MomentSpace W :=
  twoCopyAction g.matrix g.isometry

@[simp] theorem toMatrix_letterAction (g : NativeLetter W) (v : MomentSpace W) :
    HS.toMatrix (letterAction g v) =
      (g.matrix ⊗ₖ g.matrix) * HS.toMatrix v * (g.matrixᴴ ⊗ₖ g.matrixᴴ) :=
  toMatrix_twoCopyAction g.matrix g.isometry v

/-- Consume the checked placed native identity S=T^2 inside the ACTUAL
two-copy HS representation. -/
theorem letterAction_t_square (q : W) (v : MomentSpace W) :
    letterAction (.single .s q) v =
      letterAction (.single .t q) (letterAction (.single .t q) v) := by
  have hs : (NativeLetter.single NativeSingle.s q).matrix =
      (NativeLetter.single NativeSingle.t q).matrix *
        (NativeLetter.single NativeSingle.t q).matrix := by
    simpa only [pow_two] using (native_placed_t_square q).symm
  apply HS.toMatrix_injective
  simp only [toMatrix_letterAction, hs, Matrix.conjTranspose_mul,
    Matrix.mul_kronecker_mul, Matrix.mul_assoc]

/-- No assumed equalizer: the actual native S/T relation pays it.
If T(v)=S(v)=T(T(v)), injectivity of T gives T(v)=v; equality of all
letter images then fixes every actual H/S/T/CX letter. -/
theorem letter_equalizer [Nonempty W] :
    NativeMomentContraction.Equalizer (letterAction (W := W)) := by
  intro v h
  let q : W := Classical.choice ‹Nonempty W›
  have htt : letterAction (.single .t q) (letterAction (.single .t q) v) =
      letterAction (.single .t q) v :=
    (letterAction_t_square q v).symm.trans (h (.single .s q) (.single .t q))
  have ht : letterAction (.single .t q) v = v :=
    (letterAction (.single .t q)).injective htt
  intro g
  exact (h g (.single .t q)).trans ht

/-- Actual native mean, fixed space, projector, and rate. -/
def nativeAverage : MomentSpace W →L[ℝ] MomentSpace W :=
  NativeMomentContraction.average (letterAction (W := W))

def nativeFixed : Submodule ℝ (MomentSpace W) :=
  NativeMomentContraction.fixed (letterAction (W := W))

def nativeProjection : MomentSpace W →L[ℝ] MomentSpace W :=
  NativeMomentContraction.projection (letterAction (W := W))

def nativeRate [Nonempty W] : ℝ :=
  NativeMomentContraction.rate (letterAction (W := W))

/-- The mean is exactly expectation under the OWNED native syntax law,
including its true placement multiplicities. -/
theorem nativeAverage_as_law [Nonempty W] (v : MomentSpace W) :
    nativeAverage (W := W) v =
      ∑ g : NativeLetter W, (nativeLetterLaw W).mass g • letterAction g v := by
  change NativeMomentContraction.average (letterAction (W := W)) v = _
  rw [NativeMomentContraction.average_apply]
  simp only [nativeLetterLaw, FiniteLaw.uniform]
  rw [Finset.smul_sum]

@[simp] theorem nativeAverage_toMatrix [Nonempty W] (v : MomentSpace W) :
    HS.toMatrix (nativeAverage (W := W) v) =
      (Fintype.card (NativeLetter W) : ℝ)⁻¹ •
        ∑ g : NativeLetter W,
          (g.matrix ⊗ₖ g.matrix) * HS.toMatrix v * (g.matrixᴴ ⊗ₖ g.matrixᴴ) := by
  change HS.toMatrix
    (NativeMomentContraction.average (letterAction (W := W)) v) = _
  have hs (s : Finset (NativeLetter W)) :
      HS.toMatrix (∑ g ∈ s, letterAction g v)=
        ∑ g ∈ s, HS.toMatrix (letterAction g v) := by
    induction s using Finset.induction_on with
    | empty => rfl
    | @insert g s hg ih =>
      simp only [Finset.sum_insert hg, HS.toMatrix_add, ih]
  rw [NativeMomentContraction.average_apply, HS.toMatrix_smul, hs]
  simp only [toMatrix_letterAction]

/-- First actual native moment applicability endpoint. The physical source
alphabet is the only parameter: no gap/equalizer/moment premise remains. -/
theorem native_moment_contraction [Nonempty W] :
    0 ≤ nativeRate (W := W) ∧ nativeRate (W := W) < 1 ∧
      ∀ L : ℕ,
        ‖nativeAverage (W := W) ^ L - nativeProjection (W := W)‖ ≤
          nativeRate (W := W) ^ L :=
  NativeMomentContraction.native_moment_contraction
    (letterAction (W := W)) letter_equalizer

end Native

#print axioms toMatrix_ofMatrix
#print axioms square_isometry_adjoint
#print axioms square_isometry_mul
#print axioms toMatrix_conjugateLinear
#print axioms conjugateLinear_one_apply
#print axioms conjugateLinear_mul_apply
#print axioms conjugateLinear_adjoint_apply
#print axioms conjugate_pair_trace
#print axioms conjugateLinear_inner
#print axioms toMatrix_conjugateIsometry
#print axioms conjugateIsometry_inner
#print axioms conjugateIsometry_mul_apply
#print axioms conjugateIsometry_symm
#print axioms toMatrix_twoCopyAction
#print axioms twoCopyAction_mul_apply
#print axioms twoCopyAction_symm
#print axioms toMatrix_letterAction
#print axioms letterAction_t_square
#print axioms letter_equalizer
#print axioms nativeAverage_as_law
#print axioms nativeAverage_toMatrix
#print axioms native_moment_contraction

end SixBirdsBH.Limits.NativeMomentRepresentation
