import SixBirdsBH.Limits.NativeMomentPurity

/-! A concrete necessary design test, independent of the black-hole target.

The comparison is the explicit Haar two-copy twirl on the full Hermitian
carrier. Its identification with the Haar integral is the independently
established two-copy integration law, not a field containing island rows or
successful recovery. Actual finite source expectations retain their weights.

Every deterministic unitary fails an HS two-copy error strictly below one:
the population-imbalance tensor identity has zero Haar twirl and nonzero
norm, while the actual unitary preserves that norm. The separate norm bridge
from full diamond error e2 to HS error N*e2 is written mathematics. This leaf
does not redefine the selected full-diamond source as a single scalar test.
-/
noncomputable section
open scoped BigOperators Matrix Kronecker RealInnerProductSpace

namespace SixBirdsBH.Closure.SourceIndependence.DesignFailure

open SixBirdsQGGR SixBirdsBH.Limits.NativeMomentRepresentation
open SixBirdsBH.Limits.NativeMomentPurity
attribute [local instance] Classical.propDecidable

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- An independently fixed raw population test, not an entropy/recovery key. -/
def populationDifference (a b : I) : CMatrix I I :=
  Matrix.single a a 1 - Matrix.single b b 1

theorem populationDifference_hermitian (a b : I) :
    (populationDifference a b)ᴴ = populationDifference a b := by
  simp [populationDifference, Matrix.conjTranspose_sub]

theorem populationDifference_trace (a b : I) :
    Matrix.trace (populationDifference a b) = 0 := by
  simp [populationDifference, Matrix.trace_sub]

def populationTest (a b : I) : HS.HermitianSpace (I × I) :=
  ofMatrix (populationDifference a b ⊗ₖ (1 : CMatrix I I)) (by
    simp only [Matrix.conjTranspose_kronecker,
      populationDifference_hermitian, Matrix.conjTranspose_one])

theorem populationTest_ne_zero (a b : I) (hab : a ≠ b) :
    populationTest a b ≠ 0 := by
  intro h
  have he := congrArg (fun v : HS.HermitianSpace (I × I) =>
    HS.toMatrix v (a,a) (a,a)) h
  change (populationDifference a b ⊗ₖ (1 : CMatrix I I)) (a,a) (a,a) = 0 at he
  simp [populationDifference, Matrix.kronecker_apply, Matrix.single_apply,
    hab, Ne.symm hab] at he

/-- The explicit independent Haar2 comparison, with actual trace/swap
coordinates. Distinct a,b below ensure the nontrivial physical dimension. -/
def haarTwo (v : HS.HermitianSpace (I × I)) : HS.HermitianSpace (I × I) :=
  let N : ℝ := Fintype.card I
  let t : ℝ := (Matrix.trace (HS.toMatrix v)).re
  let q : ℝ := inner ℝ (fullSwap (I:=I)) v
  ((N*t-q)/(N*(N^2-1))) • (identityObservable (I:=I)) +
    ((N*q-t)/(N*(N^2-1))) • (fullSwap (I:=I))

theorem populationTest_trace (a b : I) :
    Matrix.trace (HS.toMatrix (populationTest a b)) = 0 := by
  change Matrix.trace (populationDifference a b ⊗ₖ (1 : CMatrix I I)) = 0
  rw [Matrix.trace_kronecker, populationDifference_trace, zero_mul]

theorem populationTest_swap_pairing (a b : I) :
    inner ℝ (fullSwap (I:=I)) (populationTest a b) = 0 := by
  rw [HS.inner_eq_trace, toMatrix_fullSwap]
  change (Matrix.trace (fullSwapMatrix *
    (populationDifference a b ⊗ₖ (1 : CMatrix I I)))).re = 0
  have ht : Matrix.trace (fullSwapMatrix *
      (populationDifference a b ⊗ₖ (1 : CMatrix I I))) =
        Matrix.trace (populationDifference a b * (1 : CMatrix I I)) := by
    simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type,
      fullSwapMatrix_mul_apply]
    simp only [Matrix.kronecker_apply, Matrix.mul_apply]
    rw [Finset.sum_comm]
  rw [ht, Matrix.mul_one, populationDifference_trace]
  rfl

theorem haarTwo_populationTest (a b : I) :
    haarTwo (populationTest a b) = 0 := by
  dsimp only [haarTwo]
  rw [populationTest_trace, populationTest_swap_pairing]
  simp

variable {H : Type*} [Fintype H] [DecidableEq H]

/-- Actual finite unitary ensemble, not iid syntax or a uniform image law
unless those are the supplied finite law. -/
def moment (mu : SixBirdsBH.FiniteLaw H) (U : H → CMatrix I I)
    (hU : ∀ h, IsEncoding (U h)) (v : HS.HermitianSpace (I × I)) :=
  ∑ h, mu.mass h • twoCopyAction (U h) (hU h) v

def HSDesign (mu : SixBirdsBH.FiniteLaw H) (U : H → CMatrix I I)
    (hU : ∀ h, IsEncoding (U h)) (gamma : ℝ) : Prop :=
  0 ≤ gamma ∧ ∀ v : HS.HermitianSpace (I × I),
    ‖moment mu U hU v - haarTwo v‖ ≤ gamma * ‖v‖

theorem moment_point (h : H) (U : H → CMatrix I I)
    (hU : ∀ h, IsEncoding (U h)) (v : HS.HermitianSpace (I × I)) :
    moment (SixBirdsBH.FiniteLaw.point h) U hU v =
      twoCopyAction (U h) (hU h) v := by
  simp [moment, SixBirdsBH.FiniteLaw.point]

theorem point_test_error (h : H) (U : H → CMatrix I I)
    (hU : ∀ h, IsEncoding (U h)) (a b : I) :
    ‖moment (SixBirdsBH.FiniteLaw.point h) U hU (populationTest a b) -
      haarTwo (populationTest a b)‖ = ‖populationTest a b‖ := by
  rw [moment_point, haarTwo_populationTest, sub_zero]
  exact (twoCopyAction (U h) (hU h)).norm_map _

/-- A real raw moment witness rejects every deterministic unitary. The
statement has no target/island/recovery/smoothness hypothesis. -/
theorem point_not_HSDesign (h : H) (U : H → CMatrix I I)
    (hU : ∀ h, IsEncoding (U h)) (a b : I) (hab : a ≠ b)
    (gamma : ℝ) (hgamma : gamma < 1) :
    ¬ HSDesign (SixBirdsBH.FiniteLaw.point h) U hU gamma := by
  intro hd
  have hn : 0 < ‖populationTest a b‖ :=
    norm_pos_iff.mpr (populationTest_ne_zero a b hab)
  have he := hd.2 (populationTest a b)
  rw [point_test_error] at he
  nlinarith

/-- Explicit dimension-dependent full-diamond necessary signature used by
the selected source: e2<=1/(4N) entails HS error<=1/4. This arithmetic is
separate from the written trace/HS norm comparison. -/
theorem dimension_error_quarter (N e2 : ℝ) (hN : 0 < N)
    (he : e2 ≤ 1/(4*N)) : N*e2 ≤ 1/4 := by
  have h := mul_le_mul_of_nonneg_left he (le_of_lt hN)
  have h0 : N ≠ 0 := ne_of_gt hN
  have hn : N*(1/(4*N)) = (1/4 : ℝ) := by field_simp [h0]
  rwa [hn] at h

/-- The exact null-test rejection with the actual selected HS tolerance. -/
theorem point_not_quarter_design (h : H) (U : H → CMatrix I I)
    (hU : ∀ h, IsEncoding (U h)) (a b : I) (hab : a ≠ b) :
    ¬ HSDesign (SixBirdsBH.FiniteLaw.point h) U hU (1/4) :=
  point_not_HSDesign h U hU a b hab (1/4) (by norm_num)

#print axioms populationDifference
#print axioms populationDifference_hermitian
#print axioms populationDifference_trace
#print axioms populationTest
#print axioms populationTest_ne_zero
#print axioms haarTwo
#print axioms populationTest_trace
#print axioms populationTest_swap_pairing
#print axioms haarTwo_populationTest
#print axioms moment
#print axioms HSDesign
#print axioms moment_point
#print axioms point_test_error
#print axioms point_not_HSDesign
#print axioms dimension_error_quarter
#print axioms point_not_quarter_design

end SixBirdsBH.Closure.SourceIndependence.DesignFailure
