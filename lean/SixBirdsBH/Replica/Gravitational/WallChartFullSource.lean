import SixBirdsBH.Replica.Gravitational.WallChartPhysical
import SixBirdsBH.Replica.Gravitational.WallGramReturn
import SixBirdsBH.Replica.Gravitational.WallWidthField
import SixBirdsBH.Replica.Gravitational.SoftClockDiagonal
import SixBirdsBH.Replica.Gravitational.BohrSoftPerturbation
import SixBirdsBH.Replica.Gravitational.BohrSoftProbability

/-!
# Complete Physical Source Observable, Polynomial Continuation, and Product-Law Identification

Constructs the complete conditional four-cycle observable `g_D^full` on the full physical
source ensemble:
- uncut polynomial continuation `orthoQHermitePoly` of `orthoQHermite` evaluated at the literal
  transported coordinates `wSpec(X)` (bridged to clamped native evaluation on the native support);
- final occupied-cell Haar frames `V` (`blockFrameUnitary`) with exact cyclicity invariance at
  frozen cell representatives (`rawFourCycleObs4_cell_frame_invariant`);
- off-core operation `offDiagMat`, physical pair amplitude `pairAmp` (whose square is `placedSquare`),
  physical positive-`Σ` diagonal `fullDiagMat` (`SoftClock.diagonalVector`), and appended
  connectivity `e^{-D} ζ / (D G_{pq})` (in `fullPhysConst`, giving `+ e^{-D} ζ / D` off-diagonal after external `G_{pq}`, with `ζ ~ softBohrUniform`);
- exact affine `ξ`-differentiability (`hasFDerivAt_sampleFullFourCycle`, `Deriv1`), joint
  measurability for arbitrary measurable raw-dependent `X ↦ ξ(X)`, and product-law definitions
  (`condFullFourCycle`, `physFullMeanMap`).
-/

noncomputable section

namespace SixBirdsBH.Replica.Gravitational.WallChart

open Classical Matrix Filter MeasureTheory MeasureTheory.Measure Set Real ProbabilityTheory
open Polynomial Polynomial.Chebyshev
open SixBirdsBH.Replica.Scrambling SixBirdsBH.Replica.Gravitational
open SixBirdsBH.Replica.Gravitational.WallInverse
open SixBirdsBH.Replica.Gravitational.WallFactory
open SixBirdsBH.Replica.Gravitational.WallCoarse
open BohrSpectralQuantiles BohrBeyEquilibrium BohrThermalEmissionContinuumReturn
open scoped BigOperators ENNReal NNReal Topology ComplexConjugate Matrix Matrix.Norms.L2Operator

set_option maxHeartbeats 1500000

local instance {I : Type*} : MeasurableSpace (Matrix I I ℂ) := borel _
local instance {I : Type*} : BorelSpace (Matrix I I ℂ) := ⟨rfl⟩
local instance {I : Type*} [Fintype I] [DecidableEq I] :
    CompactSpace (Matrix.unitaryGroup I ℂ) := matrixUnitary_compact
local instance {I : Type*} [Fintype I] [DecidableEq I] :
    IsProbabilityMeasure (frameHaar (I := I)) := isProbabilityMeasure_frameHaar
local instance {D : ℕ} : MeasurableSpace (Equiv.Perm (Fin D)) := ⊤
local instance {D : ℕ} : MeasurableSingletonClass (Equiv.Perm (Fin D)) := ⟨fun _ => trivial⟩
local instance {s h : ℕ} : MeasurableSpace (HsHead s h) := borel _
local instance {s h : ℕ} : BorelSpace (HsHead s h) := ⟨rfl⟩
local instance {s h : ℕ} : MeasurableSpace (HsOp s h) := borel _
local instance {s h : ℕ} : BorelSpace (HsOp s h) := ⟨rfl⟩
local instance {s h : ℕ} : MeasurableSpace (HsHead s h →L[ℝ] HsOp s h) := borel _
local instance {s h : ℕ} : BorelSpace (HsHead s h →L[ℝ] HsOp s h) := ⟨rfl⟩
private abbrev instContinuousENormFullOp2 {s h : ℕ} :
    ContinuousENorm (HsHead s h →L[ℝ] HsOp s h) :=
  @SeminormedAddGroup.toContinuousENorm (HsHead s h →L[ℝ] HsOp s h) _
attribute [local instance] instContinuousENormFullOp2

/-! ### Section 1: Uncut Polynomial Continuation `orthoQHermitePoly` and `polyFourCycleObs4` -/

section PolyObservable

/-- Chamber Chebyshev radius `R_ch = exp(arcosh(chamber lam / bohrRawRadius lam))`. -/
def chamberChebR (lam : ℝ) : ℝ :=
  Real.exp (Real.arcosh (chamber lam / bohrRawRadius lam))

theorem bohrRawRadius_lt_chamber {lam : ℝ} (hl : 0 < lam) :
    bohrRawRadius lam < chamber lam :=
  (WallInverse.band_inside hl).trans (chamber_large hl)

theorem chamber_div_radius_ge_one {lam : ℝ} (hl : 0 < lam) :
    1 ≤ chamber lam / bohrRawRadius lam :=
  (one_le_div (WallInverse.radius_pos hl)).mpr (bohrRawRadius_lt_chamber hl).le

theorem chamberChebR_ge_one {lam : ℝ} (hl : 0 < lam) : 1 ≤ chamberChebR lam :=
  Real.one_le_exp (Real.arcosh_nonneg (chamber_div_radius_ge_one hl))

/-- Uncut degree-`n` polynomial continuation of `orthoQHermite lam n` on ALL of `ℝ`
(without clamping to `[-bohrRawRadius lam, bohrRawRadius lam]`). -/
def orthoQHermitePoly (lam : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  let q := canonicalHeatQ lam
  let s := Real.sqrt (canonicalQPochhammerPrefix q n) * (canonicalQPochhammerPrefix q n)⁻¹
  ∑ j ∈ Finset.range (n + 1),
    s * canonicalQChoose q n j *
      (T ℝ ((Int.natAbs ((n : ℤ) - 2 * (j : ℤ)) : ℕ) : ℤ)).eval (x / bohrRawRadius lam)

theorem continuous_orthoQHermitePoly (lam : ℝ) (n : ℕ) : Continuous (orthoQHermitePoly lam n) := by
  unfold orthoQHermitePoly
  exact continuous_finset_sum _ fun _ _ =>
    continuous_const.mul ((Polynomial.continuous _).comp (continuous_id.div_const _))

/-- Exact identity: `orthoQHermitePoly lam n x = orthoQHermite lam n x` on the native support
`[-bohrRawRadius lam, bohrRawRadius lam]`. -/
theorem orthoQHermitePoly_eq_orthoQHermite {lam : ℝ} (hl : 0 < lam) (n : ℕ) {x : ℝ}
    (hx : |x| ≤ bohrRawRadius lam) :
    orthoQHermitePoly lam n x = orthoQHermite lam n x := by
  have ha := WallInverse.radius_pos hl
  have hx1 : -1 ≤ x / bohrRawRadius lam ∧ x / bohrRawRadius lam ≤ 1 :=
    abs_le.mp (by rw [abs_div, abs_of_pos ha, div_le_one ha]; exact hx)
  unfold orthoQHermite orthoQHermitePoly realHermite canonicalQNormalizedHermite
    canonicalQInversePrefix canonicalCircleQHermite
  simp only [Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.re_sum, ← mul_assoc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  refine congrArg (fun t => Real.sqrt (canonicalQPochhammerPrefix (canonicalHeatQ lam) n) *
    (canonicalQPochhammerPrefix (canonicalHeatQ lam) n)⁻¹ *
    canonicalQChoose (canonicalHeatQ lam) n j * t) ?_
  conv_lhs => rw [← Real.cos_arccos hx1.1 hx1.2]
  rw [T_real_cos]
  have hml : (mehlerLift lam x : AddCircle (2 * Real.pi)) =
      (Real.arccos (x / bohrRawRadius lam) : AddCircle (2 * Real.pi)) := by
    unfold mehlerLift canonicalQEdgeAngle; rw [mul_div_cancel₀ _ hl.ne']
  have hfre : (fourier ((n : ℤ) - 2 * (j : ℤ)) (mehlerLift lam x)).re =
      Real.cos ((((n : ℤ) - 2 * (j : ℤ)) : ℝ) * Real.arccos (x / bohrRawRadius lam)) := by
    rw [hml, fourier_coe_apply]
    have hpi : (2 * Real.pi : ℂ) ≠ 0 := by
      exact_mod_cast (mul_pos two_pos Real.pi_pos).ne'
    have harg : (2 * Real.pi * Complex.I * (((n : ℤ) - 2 * (j : ℤ) : ℤ) : ℂ) *
        (Real.arccos (x / bohrRawRadius lam) : ℂ)) / ((2 * Real.pi : ℝ) : ℂ) =
        ((((((n : ℤ) - 2 * (j : ℤ)) : ℝ) * Real.arccos (x / bohrRawRadius lam)) : ℝ) : ℂ) * Complex.I := by
      push_cast; field_simp [hpi]
    simp only [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  rw [hfre]
  set m₀ : ℕ := Int.natAbs ((n : ℤ) - 2 * (j : ℤ))
  rcases le_or_gt (2 * (j : ℤ)) (n : ℤ) with hle | hgt
  · have h1 : (m₀ : ℤ) = (n : ℤ) - 2 * (j : ℤ) := Int.natAbs_of_nonneg (sub_nonneg.mpr hle)
    have h2 : ((m₀ : ℕ) : ℝ) = (((n : ℤ) - 2 * (j : ℤ)) : ℝ) := by
      have : ((m₀ : ℤ) : ℝ) = (((n : ℤ) - 2 * (j : ℤ)) : ℝ) := by exact_mod_cast h1
      simpa using this
    rw [Int.cast_natCast, h2]
  · have h1 : (m₀ : ℤ) = 2 * (j : ℤ) - (n : ℤ) := by
      dsimp only [m₀]; rw [show (n : ℤ) - 2 * (j : ℤ) = -(2 * (j : ℤ) - (n : ℤ)) by ring, Int.natAbs_neg]
      exact Int.natAbs_of_nonneg (sub_nonneg.mpr hgt.le)
    have h2 : ((m₀ : ℕ) : ℝ) = -(((n : ℤ) - 2 * (j : ℤ)) : ℝ) := by
      have : ((m₀ : ℤ) : ℝ) = ((2 * (j : ℤ) - (n : ℤ) : ℤ) : ℝ) := by exact_mod_cast h1
      push_cast at this ⊢; linarith
    rw [Int.cast_natCast, h2, neg_mul, Real.cos_neg]

/-- Uncut polynomial-continuation four-variable profile evaluation and four-cycle observable. -/
def polyProfileVal (lam : ℝ) {h : ℕ} (ξ : HeadIdx4 h → ℂ) (x₁ x₂ x₃ x₄ : ℝ) : ℂ :=
  ∑ m : HeadIdx4 h, ξ m *
    (((orthoQHermitePoly lam (m.val 0) x₁ * orthoQHermitePoly lam (m.val 1) x₂ *
       orthoQHermitePoly lam (m.val 2) x₃ * orthoQHermitePoly lam (m.val 3) x₄ : ℝ) : ℂ))

def polyProfileTensor (lam : ℝ) {D : ℕ} (w : Fin D → ℝ) {h : ℕ} (ξ : HeadIdx4 h → ℂ) :
    Fin D → Fin D → Fin D → Fin D → ℂ :=
  physicalEdgeTensor
    (fun p q => ((nativeGKernel lam (w p) (w q) : ℝ) : ℂ))
    (fun p q r t => polyProfileVal lam ξ (w p) (w q) (w r) (w t))

def polyFourCycleCoord4 (lam : ℝ) {D : ℕ} (w : Fin D → ℝ) {h : ℕ}
    (M₁ M₂ M₃ M₄ : Matrix (Fin D) (Fin D) ℂ) (m : HeadIdx4 h) : ℂ :=
  ((D : ℝ)⁻¹ : ℂ) * ∑ a : Fin D, ∑ b : Fin D, ∑ c : Fin D, ∑ e : Fin D,
    polyProfileTensor lam w (Pi.single m (1 : ℂ)) a b c e *
      M₁ b a * M₂ c b * M₃ e c * M₄ a e

def polyFourCycleObs4 (lam : ℝ) {D : ℕ} (w : Fin D → ℝ) (s h : ℕ)
    (M₁ M₂ M₃ M₄ : Matrix (Fin D) (Fin D) ℂ) : HsHead s h :=
  (HsHead.toSubEquiv s h).symm ⟨hermCyclicProj h (polyFourCycleCoord4 lam w M₁ M₂ M₃ M₄),
    hermCyclicProj_mem h _⟩

theorem polyFourCycleObs4_eq_rawFourCycleObs4 {lam : ℝ} (hl : 0 < lam) {D : ℕ} {w : Fin D → ℝ}
    (hw : ∀ p, |w p| ≤ bohrRawRadius lam) (s h : ℕ)
    (M₁ M₂ M₃ M₄ : Matrix (Fin D) (Fin D) ℂ) :
    polyFourCycleObs4 lam w s h M₁ M₂ M₃ M₄ = rawFourCycleObs4 lam w s h M₁ M₂ M₃ M₄ := by
  unfold polyFourCycleObs4 rawFourCycleObs4
  refine congrArg (HsHead.toSubEquiv s h).symm ?_
  apply Subtype.ext; refine congrArg (hermCyclicProj h) ?_
  funext m; unfold polyFourCycleCoord4 rawFourCycleCoord4
  refine congrArg (((D : ℝ)⁻¹ : ℂ) * ·) ?_
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun e _ => ?_
  congr 4; unfold polyProfileTensor rawProfileTensor physicalEdgeTensor polyProfileVal profileVal
  congr 1; refine Finset.sum_congr rfl fun n _ => ?_
  congr 1; unfold orthoBasis4; rw [Fin.prod_univ_four]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons, orthoQHermitePoly_eq_orthoQHermite hl _ (hw _)]

/-- 4-slot real linearity of `polyFourCycleObs4`. -/
theorem polyFourCycleObs4_add (lam : ℝ) {D : ℕ} (w : Fin D → ℝ) (s h : ℕ)
    (A₁ A₂ A₃ C₁ C₂ : Matrix (Fin D) (Fin D) ℂ) :
    (polyFourCycleObs4 lam w s h (C₁ + C₂) A₁ A₂ A₃ =
      polyFourCycleObs4 lam w s h C₁ A₁ A₂ A₃ + polyFourCycleObs4 lam w s h C₂ A₁ A₂ A₃) ∧
    (polyFourCycleObs4 lam w s h A₁ (C₁ + C₂) A₂ A₃ =
      polyFourCycleObs4 lam w s h A₁ C₁ A₂ A₃ + polyFourCycleObs4 lam w s h A₁ C₂ A₂ A₃) ∧
    (polyFourCycleObs4 lam w s h A₁ A₂ (C₁ + C₂) A₃ =
      polyFourCycleObs4 lam w s h A₁ A₂ C₁ A₃ + polyFourCycleObs4 lam w s h A₁ A₂ C₂ A₃) ∧
    (polyFourCycleObs4 lam w s h A₁ A₂ A₃ (C₁ + C₂) =
      polyFourCycleObs4 lam w s h A₁ A₂ A₃ C₁ + polyFourCycleObs4 lam w s h A₁ A₂ A₃ C₂) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (
    unfold polyFourCycleObs4; rw [← map_add]; refine congrArg (HsHead.toSubEquiv s h).symm ?_; apply Subtype.ext
    change hermCyclicProj h _ = hermCyclicProj h _ + hermCyclicProj h _
    rw [← map_add]; refine congrArg (hermCyclicProj h) ?_; funext m; unfold polyFourCycleCoord4
    simp only [Pi.add_apply, Matrix.add_apply]; rw [← mul_add]
    refine congrArg (((D : ℝ)⁻¹ : ℂ) * ·) ?_
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun e _ => by ring)

theorem polyFourCycleObs4_smul (lam : ℝ) {D : ℕ} (w : Fin D → ℝ) (s h : ℕ)
    (r : ℝ) (A₁ A₂ A₃ C : Matrix (Fin D) (Fin D) ℂ) :
    (polyFourCycleObs4 lam w s h (r • C) A₁ A₂ A₃ = r • polyFourCycleObs4 lam w s h C A₁ A₂ A₃) ∧
    (polyFourCycleObs4 lam w s h A₁ (r • C) A₂ A₃ = r • polyFourCycleObs4 lam w s h A₁ C A₂ A₃) ∧
    (polyFourCycleObs4 lam w s h A₁ A₂ (r • C) A₃ = r • polyFourCycleObs4 lam w s h A₁ A₂ C A₃) ∧
    (polyFourCycleObs4 lam w s h A₁ A₂ A₃ (r • C) = r • polyFourCycleObs4 lam w s h A₁ A₂ A₃ C) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (
    unfold polyFourCycleObs4; rw [← map_smul]; refine congrArg (HsHead.toSubEquiv s h).symm ?_; apply Subtype.ext
    change hermCyclicProj h _ = r • hermCyclicProj h _
    rw [← map_smul]; refine congrArg (hermCyclicProj h) ?_; funext m; unfold polyFourCycleCoord4
    simp only [Pi.smul_apply, Matrix.smul_apply, Complex.real_smul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun e _ => by ring)

theorem polyFourCycleObs4_zero (lam : ℝ) {D : ℕ} (w : Fin D → ℝ) (s h : ℕ)
    (A₁ A₂ A₃ : Matrix (Fin D) (Fin D) ℂ) :
    polyFourCycleObs4 lam w s h 0 A₁ A₂ A₃ = 0 ∧
    polyFourCycleObs4 lam w s h A₁ 0 A₂ A₃ = 0 ∧
    polyFourCycleObs4 lam w s h A₁ A₂ 0 A₃ = 0 ∧
    polyFourCycleObs4 lam w s h A₁ A₂ A₃ 0 = 0 := by
  have h0 := polyFourCycleObs4_smul lam w s h 0 A₁ A₂ A₃ 0
  simp only [zero_smul] at h0
  exact h0

/-- Exact cyclic-shift invariance of `polyFourCycleObs4` (since `hermCyclicProj` averages over the
4 cyclic shifts of `HeadIdx4 h`). Eliminates 4× repetition in slot bounds! -/
theorem polyFourCycleObs4_cycle (lam : ℝ) {D : ℕ} (w : Fin D → ℝ) (s h : ℕ)
    (M₁ M₂ M₃ M₄ : Matrix (Fin D) (Fin D) ℂ) :
    polyFourCycleObs4 lam w s h M₂ M₃ M₄ M₁ = polyFourCycleObs4 lam w s h M₁ M₂ M₃ M₄ := by
  have hshift : ∀ m : HeadIdx4 h,
      polyFourCycleCoord4 lam w M₂ M₃ M₄ M₁ m =
        polyFourCycleCoord4 lam w M₁ M₂ M₃ M₄ ((cycHead4 h).symm m) := fun m => by
    unfold polyFourCycleCoord4; refine congrArg (((D : ℝ)⁻¹ : ℂ) * ·) ?_
    conv_rhs =>
      rw [Finset.sum_comm]; arg 2; ext b; rw [Finset.sum_comm]; arg 2; ext c; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun e _ => ?_
    unfold polyProfileTensor physicalEdgeTensor polyProfileVal
    simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have h0 : ((cycHead4 h).symm m).val 0 = m.val 3 := rfl
    have h1 : ((cycHead4 h).symm m).val 1 = m.val 0 := rfl
    have h2 : ((cycHead4 h).symm m).val 2 = m.val 1 := rfl
    have h3 : ((cycHead4 h).symm m).val 3 = m.val 2 := rfl
    rw [h0, h1, h2, h3]; push_cast; ring
  have hsum4 : ∀ (g : HeadIdx4 h → ℂ) (x : HeadIdx4 h),
      ∑ k : Fin 4, g ((cycHead4 h).symm (cycPow4 h k x)) = ∑ k : Fin 4, g (cycPow4 h k x) := fun g x => by
    simp only [Fin.sum_univ_four]
    have h0 : (cycHead4 h).symm (cycPow4 h 0 x) = cycPow4 h 3 x := by
      apply Subtype.ext; funext i; fin_cases i <;> rfl
    have h1 : (cycHead4 h).symm (cycPow4 h 1 x) = cycPow4 h 0 x := by
      apply Subtype.ext; funext i; fin_cases i <;> rfl
    have h2 : (cycHead4 h).symm (cycPow4 h 2 x) = cycPow4 h 1 x := by
      apply Subtype.ext; funext i; fin_cases i <;> rfl
    have h3 : (cycHead4 h).symm (cycPow4 h 3 x) = cycPow4 h 2 x := by
      apply Subtype.ext; funext i; fin_cases i <;> rfl
    rw [h0, h1, h2, h3]; ring
  unfold polyFourCycleObs4; refine congrArg (HsHead.toSubEquiv s h).symm ?_; apply Subtype.ext
  funext m; unfold hermCyclicProj; simp only [LinearMap.coe_mk, AddHom.coe_mk, hshift]
  rw [hsum4 (fun y => polyFourCycleCoord4 lam w M₁ M₂ M₃ M₄ y),
      hsum4 (fun y => starRingEnd ℂ (polyFourCycleCoord4 lam w M₁ M₂ M₃ M₄ y))]

/-- Helper: `HasFDerivAt` for any 4-product of entrywise-differentiable matrix curves fed into `polyFourCycleObs4`. -/
theorem hasFDerivAt_polyFourCycleObs4_comp (lam : ℝ) {D : ℕ} (w : Fin D → ℝ) (s h : ℕ)
    (A₁ A₂ A₃ A₄ : HsHead s h → Matrix (Fin D) (Fin D) ℂ)
    (dA₁ dA₂ dA₃ dA₄ : HsHead s h →ₗ[ℝ] Matrix (Fin D) (Fin D) ℂ)
    (ξ : HsHead s h)
    (h1 : ∀ a b, HasFDerivAt (fun x => A₁ x a b)
      (LinearMap.toContinuousLinearMap { toFun := fun η => dA₁ η a b, map_add' := fun _ _ => by simp, map_smul' := fun _ _ => by rw [map_smul]; rfl }) ξ)
    (h2 : ∀ a b, HasFDerivAt (fun x => A₂ x a b)
      (LinearMap.toContinuousLinearMap { toFun := fun η => dA₂ η a b, map_add' := fun _ _ => by simp, map_smul' := fun _ _ => by rw [map_smul]; rfl }) ξ)
    (h3 : ∀ a b, HasFDerivAt (fun x => A₃ x a b)
      (LinearMap.toContinuousLinearMap { toFun := fun η => dA₃ η a b, map_add' := fun _ _ => by simp, map_smul' := fun _ _ => by rw [map_smul]; rfl }) ξ)
    (h4 : ∀ a b, HasFDerivAt (fun x => A₄ x a b)
      (LinearMap.toContinuousLinearMap { toFun := fun η => dA₄ η a b, map_add' := fun _ _ => by simp, map_smul' := fun _ _ => by rw [map_smul]; rfl }) ξ) :
    let F4 := polyFourCycleObs4 lam w s h
    HasFDerivAt (fun x => F4 (A₁ x) (A₂ x) (A₃ x) (A₄ x))
      (LinearMap.toContinuousLinearMap
        { toFun := fun η =>
            F4 (dA₁ η) (A₂ ξ) (A₃ ξ) (A₄ ξ) + F4 (A₁ ξ) (dA₂ η) (A₃ ξ) (A₄ ξ) +
            F4 (A₁ ξ) (A₂ ξ) (dA₃ η) (A₄ ξ) + F4 (A₁ ξ) (A₂ ξ) (A₃ ξ) (dA₄ η)
          map_add' := fun η₁ η₂ => by
            dsimp only [F4]; simp only [map_add]
            rw [(polyFourCycleObs4_add lam w s h _ _ _ _ _).1,
              (polyFourCycleObs4_add lam w s h _ _ _ _ _).2.1,
              (polyFourCycleObs4_add lam w s h _ _ _ _ _).2.2.1,
              (polyFourCycleObs4_add lam w s h _ _ _ _ _).2.2.2]; abel
          map_smul' := fun (c : ℝ) η => by
            dsimp only [F4]; simp only [RingHom.id_apply, map_smul]
            rw [(polyFourCycleObs4_smul lam w s h c _ _ _ _).1,
              (polyFourCycleObs4_smul lam w s h c _ _ _ _).2.1,
              (polyFourCycleObs4_smul lam w s h c _ _ _ _).2.2.1,
              (polyFourCycleObs4_smul lam w s h c _ _ _ _).2.2.2, smul_add, smul_add, smul_add] }) ξ := by
  let projCLM : (HeadIdx4 h → ℂ) →L[ℝ] HsHead s h :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v => (HsHead.toSubEquiv s h).symm ⟨hermCyclicProj h v, hermCyclicProj_mem h v⟩
        map_add' := fun u v => by ext1; ext1; exact map_add (hermCyclicProj h) u v
        map_smul' := fun c u => by ext1; ext1; exact map_smul (hermCyclicProj h) c u }
  let Lcoord (m : HeadIdx4 h) : HsHead s h →L[ℝ] ℂ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun η =>
          polyFourCycleCoord4 lam w (dA₁ η) (A₂ ξ) (A₃ ξ) (A₄ ξ) m +
          polyFourCycleCoord4 lam w (A₁ ξ) (dA₂ η) (A₃ ξ) (A₄ ξ) m +
          polyFourCycleCoord4 lam w (A₁ ξ) (A₂ ξ) (dA₃ η) (A₄ ξ) m +
          polyFourCycleCoord4 lam w (A₁ ξ) (A₂ ξ) (A₃ ξ) (dA₄ η) m
        map_add' := fun η₁ η₂ => by
          simp only [polyFourCycleCoord4, map_add, Matrix.add_apply, ← mul_add, ← Finset.sum_add_distrib]
          congr 1; exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
            Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun e _ => by ring
        map_smul' := fun (c : ℝ) η => by
          simp only [polyFourCycleCoord4, RingHom.id_apply, map_smul, Matrix.smul_apply,
            Complex.real_smul, ← mul_add, ← Finset.sum_add_distrib, smul_eq_mul]
          rw [mul_left_comm]; congr 1
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c' _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e _ => by ring }
  have hpi : HasFDerivAt (fun x m => polyFourCycleCoord4 lam w (A₁ x) (A₂ x) (A₃ x) (A₄ x) m)
      (ContinuousLinearMap.pi Lcoord) ξ := by
    refine hasFDerivAt_pi.mpr fun m => ?_
    have hterm : ∀ a b c e : Fin D, HasFDerivAt
        (fun x => polyProfileTensor lam w (Pi.single m (1 : ℂ)) a b c e *
          A₁ x b a * A₂ x c b * A₃ x e c * A₄ x a e)
        (((polyProfileTensor lam w (Pi.single m (1 : ℂ)) a b c e * A₂ ξ c b * A₃ ξ e c * A₄ ξ a e) •
            LinearMap.toContinuousLinearMap { toFun := fun η => dA₁ η b a, map_add' := fun _ _ => by simp, map_smul' := fun _ _ => by rw [map_smul]; rfl }) +
         ((polyProfileTensor lam w (Pi.single m (1 : ℂ)) a b c e * A₁ ξ b a * A₃ ξ e c * A₄ ξ a e) •
            LinearMap.toContinuousLinearMap { toFun := fun η => dA₂ η c b, map_add' := fun _ _ => by simp, map_smul' := fun _ _ => by rw [map_smul]; rfl }) +
         ((polyProfileTensor lam w (Pi.single m (1 : ℂ)) a b c e * A₁ ξ b a * A₂ ξ c b * A₄ ξ a e) •
            LinearMap.toContinuousLinearMap { toFun := fun η => dA₃ η e c, map_add' := fun _ _ => by simp, map_smul' := fun _ _ => by rw [map_smul]; rfl }) +
         ((polyProfileTensor lam w (Pi.single m (1 : ℂ)) a b c e * A₁ ξ b a * A₂ ξ c b * A₃ ξ e c) •
            LinearMap.toContinuousLinearMap { toFun := fun η => dA₄ η a e, map_add' := fun _ _ => by simp, map_smul' := fun _ _ => by rw [map_smul]; rfl })) ξ := by
      intro a b c e
      refine ((((h1 b a).const_mul (polyProfileTensor lam w (Pi.single m (1 : ℂ)) a b c e)).mul (h2 c b)).mul (h3 e c)).mul (h4 a e) |>.congr_fderiv ?_
      ext η; simp [smul_eq_mul]; ring
    have hmul := (HasFDerivAt.fun_sum (u := Finset.univ) fun a _ =>
      HasFDerivAt.fun_sum (u := Finset.univ) fun b _ =>
      HasFDerivAt.fun_sum (u := Finset.univ) fun c _ =>
      HasFDerivAt.fun_sum (u := Finset.univ) fun e _ => hterm a b c e).const_mul ((D : ℝ)⁻¹ : ℂ)
    refine hmul.congr_fderiv ?_
    ext η
    simp only [Lcoord, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply,
      ContinuousLinearMap.add_apply, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
      AddHom.coe_mk, smul_eq_mul, polyFourCycleCoord4, ← mul_add, ← Finset.sum_add_distrib]
    congr 1; exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun e _ => by ring
  refine (projCLM.hasFDerivAt.comp ξ hpi).congr_fderiv ?_
  apply ContinuousLinearMap.ext; intro η; ext1; ext1
  simp only [projCLM, Lcoord, ContinuousLinearMap.comp_apply, ContinuousLinearMap.pi_apply,
    LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
    polyFourCycleObs4, HsHead.add_toSub, Submodule.coe_add, HsHead.toSubEquiv, LinearEquiv.coe_symm_mk,
    ← map_add]
  rfl

end PolyObservable

/-! ### Section 2: Final Occupied-Cell Haar Frames `V`, Exact Cyclicity, and Full Physical Matrix -/

section FullPhysicalMatrix

/-- Public operator-norm entry and diagonal bounds on `Matrix (Fin D) (Fin D) ℂ`. -/
theorem opNorm_entry_le {D : ℕ} (A : Matrix (Fin D) (Fin D) ℂ) (i j : Fin D) :
    ‖A i j‖ ≤ ‖A‖ := by
  let ej : EuclideanSpace ℂ (Fin D) := WithLp.toLp 2 (Pi.single j (1 : ℂ))
  have hej : ‖ej‖ = 1 := by
    rw [← sq_eq_one_iff.mpr (Or.inl rfl)]
    · have hsq : ‖ej‖ ^ 2 = 1 := by
        simp [ej, EuclideanSpace.norm_sq_eq, Pi.single_apply]
      nlinarith [norm_nonneg ej]
  have h1 : ‖A i j‖ ≤ ‖A.toEuclideanLin ej‖ := by
    have hcomp : A.toEuclideanLin ej i = A i j := by
      simp [ej, Matrix.toEuclideanLin_apply, Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [← hcomp]; exact PiLp.norm_apply_le (A.toEuclideanLin ej) i
  have h2 : ‖A.toEuclideanLin ej‖ ≤ ‖A‖ * ‖ej‖ := by
    rw [Matrix.l2_opNorm_def]
    exact ContinuousLinearMap.le_opNorm (Matrix.toEuclideanLin A).toContinuousLinearMap ej
  rw [hej, mul_one] at h2; exact h1.trans h2

theorem opNorm_diagonal_le {D : ℕ} (f : Fin D → ℂ) {B : ℝ} (hB : 0 ≤ B) (hf : ∀ i, ‖f i‖ ≤ B) :
    ‖Matrix.diagonal f‖ ≤ B := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hB fun x => ?_
  rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (mul_nonneg hB (norm_nonneg x))]
  refine Real.sqrt_le_sqrt ?_
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hcomp : (((Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) (Matrix.diagonal f)) x).ofLp i =
      f i * x.ofLp i := by
    simp [Matrix.toEuclideanLin_apply, Matrix.mulVec, dotProduct, Matrix.diagonal_apply]
  rw [hcomp, norm_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hf i) 2) (sq_nonneg _)

/-- Block-diagonal unitary matrix on `Fin D` assembled from occupied-cell Haar frames `V`. -/
def blockFrameUnitary {D : ℕ} {C : Type*} [Fintype C] [DecidableEq C] (sl : Fin D → C)
    (V : Joint.Frames (FibreOf sl)) : Matrix (Fin D) (Fin D) ℂ :=
  unblocks sl fun p q => if h : p.1 = q.1 then (V p.1).val p.2 (h ▸ q.2) else 0

theorem rankEquiv_symm_eq {D : ℕ} {C : Type*} [Fintype C] [DecidableEq C]
    (sl : Fin D → C) (i : Fin D) :
    (rankEquiv sl).symm i = ⟨sl i, ⟨i, rfl⟩⟩ :=
  (rankEquiv sl).injective (by rw [Equiv.apply_symm_apply]; rfl)

theorem blockFrameUnitary_apply {D : ℕ} {C : Type*} [Fintype C] [DecidableEq C]
    (sl : Fin D → C) (V : Joint.Frames (FibreOf sl)) (i j : Fin D) :
    blockFrameUnitary sl V i j =
      if h : sl i = sl j then (V (sl i)).val ⟨i, rfl⟩ (h ▸ ⟨j, rfl⟩) else 0 := by
  unfold blockFrameUnitary unblocks; simp only [Matrix.submatrix_apply]
  generalize hp : (rankEquiv sl).symm i = p
  generalize hq : (rankEquiv sl).symm j = q
  rw [rankEquiv_symm_eq] at hp hq; subst hp hq; rfl

theorem blockFrameUnitary_eq_val {D : ℕ} {C : Type*} [Fintype C] [DecidableEq C]
    (sl : Fin D → C) (V : Joint.Frames (FibreOf sl)) {u : C} (a b : FibreOf sl u) :
    blockFrameUnitary sl V a.val b.val = (V u).val a b := by
  rw [blockFrameUnitary_apply]
  rcases a with ⟨i, hi⟩; rcases b with ⟨j, hj⟩; dsimp only
  subst hi; rw [dif_pos hj.symm]
  refine congrArg ((V (sl i)).val ⟨i, rfl⟩) (Subtype.ext ?_)
  have hcast : ∀ (v : C) (h : sl i = v) (x : FibreOf sl v), (h ▸ x : FibreOf sl (sl i)).val = x.val := by
    rintro _ rfl x; rfl
  exact hcast (sl j) hj.symm ⟨j, rfl⟩

theorem blockFrameUnitary_eq_zero {D : ℕ} {C : Type*} [Fintype C] [DecidableEq C]
    (sl : Fin D → C) (V : Joint.Frames (FibreOf sl)) {i j : Fin D} (h : sl i ≠ sl j) :
    blockFrameUnitary sl V i j = 0 := by
  rw [blockFrameUnitary_apply, dif_neg h]

theorem blockFrameUnitary_mem_unitaryGroup {D : ℕ} {C : Type*} [Fintype C] [DecidableEq C]
    (sl : Fin D → C) (V : Joint.Frames (FibreOf sl)) :
    blockFrameUnitary sl V ∈ Matrix.unitaryGroup (Fin D) ℂ := by
  refine Matrix.mem_unitaryGroup_iff.mpr ?_
  ext i j
  simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, Matrix.one_apply]
  rw [← (rankEquiv sl).sum_comp, Fintype.sum_sigma]
  have hrk : ∀ (u : C) (x : FibreOf sl u), rankEquiv sl ⟨u, x⟩ = x.val := fun _ _ => rfl
  simp only [hrk]
  by_cases hij : sl i = sl j
  · rw [Finset.sum_eq_single (sl i)]
    · have hji : sl j = sl i := hij.symm
      have hvu : (V (sl i)).val * (V (sl i)).valᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp (V (sl i)).prop
      have hent := congrFun (congrFun hvu ⟨i, rfl⟩) ⟨j, hji⟩
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Subtype.mk.injEq] at hent
      rw [← hent]; refine Finset.sum_congr rfl fun x _ => ?_
      rw [blockFrameUnitary_eq_val sl V ⟨i, rfl⟩ x, blockFrameUnitary_eq_val sl V ⟨j, hji⟩ x]
    · intro u _ hu; exact Finset.sum_eq_zero fun x _ => by
        rw [blockFrameUnitary_eq_zero sl V (fun h => hu (x.prop.symm.trans h.symm)), zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [if_neg (fun h => hij (congrArg sl h))]
    refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun x _ => ?_
    by_cases h1 : sl i = u
    · rw [blockFrameUnitary_eq_zero sl V (j := x.val) (fun h2 => hij (h1.trans (x.prop.symm.trans h2.symm))),
        star_zero, mul_zero]
    · rw [blockFrameUnitary_eq_zero sl V (fun h2 => h1 (h2.trans x.prop)), zero_mul]

/-- Conjugation by final occupied-cell Haar frames `V`: `B_rot = V_mat * Q * V_matᴴ`. -/
def blockFrameConj {D : ℕ} {C : Type*} [Fintype C] [DecidableEq C] (sl : Fin D → C)
    (V : Joint.Frames (FibreOf sl)) (Q : Matrix (Fin D) (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ :=
  blockFrameUnitary sl V * Q * (blockFrameUnitary sl V)ᴴ

theorem l2_opNorm_le_one_of_mem_unitaryGroup {D : ℕ} {U : Matrix (Fin D) (Fin D) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin D) ℂ) : ‖U‖ ≤ 1 := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul, ← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg x)]
  refine le_of_eq (congrArg Real.sqrt ?_)
  simp only [EuclideanSpace.norm_sq_eq, Matrix.toEuclideanLin_apply, Matrix.mulVec, dotProduct]
  have hL : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have hre : ((∑ i, ‖∑ j, U i j * x.ofLp j‖ ^ 2 : ℝ) : ℂ) = ((∑ j, ‖x.ofLp j‖ ^ 2 : ℝ) : ℂ) := by
    have hsq : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = star z * z := fun z => by
      push_cast; exact (Complex.conj_mul' z).symm
    simp only [Complex.ofReal_sum, hsq, star_sum, star_mul']
    trans ∑ j, ∑ k, (∑ i, star (U i j) * U i k) * (star (x.ofLp j) * x.ofLp k)
    · simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ =>
        Finset.sum_congr rfl fun i _ => by ring
    · have hkr : ∀ j k, (∑ i, star (U i j) * U i k) = if j = k then 1 else 0 := fun j k => by
        have := congrFun (congrFun hL j) k
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using this
      simp only [hkr, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  exact Complex.ofReal_injective hre

theorem blockFrameConj_norm {D : ℕ} {C : Type*} [Fintype C] [DecidableEq C]
    (sl : Fin D → C) (V : Joint.Frames (FibreOf sl)) (Q : Matrix (Fin D) (Fin D) ℂ) :
    ‖blockFrameConj sl V Q‖ = ‖Q‖ := by
  let U := blockFrameUnitary sl V
  have hU : U ∈ Matrix.unitaryGroup (Fin D) ℂ := blockFrameUnitary_mem_unitaryGroup sl V
  have hU' : Uᴴ ∈ Matrix.unitaryGroup (Fin D) ℂ :=
    Matrix.mem_unitaryGroup_iff.mpr (by rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]; exact Matrix.mem_unitaryGroup_iff'.mp hU)
  have h1 : ‖U‖ ≤ 1 := l2_opNorm_le_one_of_mem_unitaryGroup hU
  have h2 : ‖Uᴴ‖ ≤ 1 := l2_opNorm_le_one_of_mem_unitaryGroup hU'
  have hle : ‖blockFrameConj sl V Q‖ ≤ ‖Q‖ := by
    unfold blockFrameConj
    calc ‖U * Q * Uᴴ‖ ≤ ‖U * Q‖ * ‖Uᴴ‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ ‖U‖ * ‖Q‖ * ‖Uᴴ‖ := by gcongr; exact Matrix.l2_opNorm_mul _ _
      _ ≤ 1 * ‖Q‖ * 1 := by gcongr
      _ = ‖Q‖ := by ring
  have hge : ‖Q‖ ≤ ‖blockFrameConj sl V Q‖ := by
    have hL : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
    have hinv : Q = Uᴴ * blockFrameConj sl V Q * U := by
      unfold blockFrameConj; calc Q = 1 * Q * 1 := by simp
        _ = (Uᴴ * U) * Q * (Uᴴ * U) := by rw [hL]
        _ = Uᴴ * (U * Q * Uᴴ) * U := by simp [Matrix.mul_assoc]
    conv_lhs => rw [hinv]
    calc ‖Uᴴ * blockFrameConj sl V Q * U‖
        ≤ ‖Uᴴ * blockFrameConj sl V Q‖ * ‖U‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ ‖Uᴴ‖ * ‖blockFrameConj sl V Q‖ * ‖U‖ := by gcongr; exact Matrix.l2_opNorm_mul _ _
      _ ≤ 1 * ‖blockFrameConj sl V Q‖ * 1 := by gcongr
      _ = ‖blockFrameConj sl V Q‖ := by ring
  exact le_antisymm hle hge

theorem blockFrameConj_diag_eq {D : ℕ} {C : Type*} [Fintype C] [DecidableEq C]
    (sl : Fin D → C) (V : Joint.Frames (FibreOf sl)) (Q : Matrix (Fin D) (Fin D) ℂ) (i : Fin D) :
    blockFrameConj sl V Q i i =
      ((V (sl i)).val * Joint.rows (asBlocks sl Q) (sl i) (sl i) * (V (sl i)).valᴴ) ⟨i, rfl⟩ ⟨i, rfl⟩ := by
  unfold blockFrameConj
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
  have hrk : ∀ (u : C) (x : FibreOf sl u), rankEquiv sl ⟨u, x⟩ = x.val := fun _ _ => rfl
  rw [← (rankEquiv sl).sum_comp, Fintype.sum_sigma]; simp only [hrk]
  rw [Finset.sum_eq_single (sl i)]
  · refine Finset.sum_congr rfl fun b _ => ?_
    rw [blockFrameUnitary_eq_val sl V ⟨i, rfl⟩ b]
    refine congrArg (· * star ((V (sl i)).val ⟨i, rfl⟩ b)) ?_
    rw [← (rankEquiv sl).sum_comp, Fintype.sum_sigma]; simp only [hrk]
    rw [Finset.sum_eq_single (sl i)]
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [blockFrameUnitary_eq_val sl V ⟨i, rfl⟩ a]; rfl
    · intro u _ hu; exact Finset.sum_eq_zero fun a _ => by
        rw [blockFrameUnitary_eq_zero sl V (fun h => hu (a.prop.symm.trans h.symm)), zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro u _ hu; exact Finset.sum_eq_zero fun b _ => by
      rw [blockFrameUnitary_eq_zero sl V (fun h => hu (b.prop.symm.trans h.symm)), star_zero, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **Exact Cyclicity Invariance at Frozen Cell Arguments (No Weingarten Expansion):**
at `slotRep hl hJ₀ hJ perm`, every diagonal profile factor is constant on joint cells and every
frozen Schur multiplier `nativeGKernel` is constant on joint blocks, so `blockFrameConj sl V`
cancels identically in `rawFourCycleObs4` for EVERY `V` and EVERY `M₁, M₂, M₃, M₄` (including fallbacks). -/
theorem rawFourCycleObs4_cell_frame_invariant {lam : ℝ} (hl : 0 < lam) {D J₀ J : ℕ}
    (hJ₀ : 0 < J₀) (hJ : 0 < J) (perm : Equiv.Perm (Fin D)) (s h : ℕ)
    (V : Joint.Frames (FibreOf (jointSlot D J₀ J hJ₀ hJ perm)))
    (M₁ M₂ M₃ M₄ : Matrix (Fin D) (Fin D) ℂ) :
    let sl := jointSlot D J₀ J hJ₀ hJ perm
    rawFourCycleObs4 lam (slotRep hl hJ₀ hJ perm) s h
      (blockFrameConj sl V M₁) (blockFrameConj sl V M₂) (blockFrameConj sl V M₃) (blockFrameConj sl V M₄) =
    rawFourCycleObs4 lam (slotRep hl hJ₀ hJ perm) s h M₁ M₂ M₃ M₄ := by
  intro sl
  let U := blockFrameUnitary sl V
  have hU_mem : U ∈ Matrix.unitaryGroup (Fin D) ℂ := blockFrameUnitary_mem_unitaryGroup sl V
  have hU_L : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU_mem
  have hU_comm_diag : ∀ (f : Fin J₀ × Fin J → ℂ),
      Matrix.diagonal (fun p => f (sl p)) * U = U * Matrix.diagonal (fun p => f (sl p)) := fun f => by
    ext i j
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, U, blockFrameUnitary_apply]
    split_ifs with h1
    · rw [congrArg f h1, mul_comm]
    · simp
  have hU_schur : ∀ (g : (Fin J₀ × Fin J) → (Fin J₀ × Fin J) → ℂ) (M : Matrix (Fin D) (Fin D) ℂ),
      Matrix.of (fun i j => g (sl i) (sl j) * (U * M * Uᴴ) i j) =
        U * Matrix.of (fun i j => g (sl i) (sl j) * M i j) * Uᴴ := fun g M => by
    ext i j
    simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, U, blockFrameUnitary_apply]
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => ?_
    split_ifs with h1 h2
    · rw [show g (sl i) (sl j) = g (sl r) (sl k) by rw [h1, h2]]; ring
    · simp
    · simp
    · simp
  unfold rawFourCycleObs4; refine congrArg (HsHead.toSubEquiv s h).symm ?_; apply Subtype.ext
  refine congrArg (hermCyclicProj h) ?_; funext m; unfold rawFourCycleCoord4
  refine congrArg (((D : ℝ)⁻¹ : ℂ) * ·) ?_
  let Gf (u v : Fin J₀ × Fin J) : ℂ := ((nativeGKernel lam (newCellRep hl hJ v.2) (newCellRep hl hJ u.2) : ℝ) : ℂ)
  let D0 := Matrix.diagonal (fun p : Fin D => ((orthoQHermite lam (m.val 0) (newCellRep hl hJ (sl p).2) : ℝ) : ℂ))
  let D1 := Matrix.diagonal (fun p : Fin D => ((orthoQHermite lam (m.val 1) (newCellRep hl hJ (sl p).2) : ℝ) : ℂ))
  let D2 := Matrix.diagonal (fun p : Fin D => ((orthoQHermite lam (m.val 2) (newCellRep hl hJ (sl p).2) : ℝ) : ℂ))
  let D3 := Matrix.diagonal (fun p : Fin D => ((orthoQHermite lam (m.val 3) (newCellRep hl hJ (sl p).2) : ℝ) : ℂ))
  let S (M : Matrix (Fin D) (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ := fun i j => Gf (sl i) (sl j) * M i j
  have htr : ∀ (A₁ A₂ A₃ A₄ : Matrix (Fin D) (Fin D) ℂ),
      (∑ a : Fin D, ∑ b : Fin D, ∑ c : Fin D, ∑ e : Fin D,
        rawProfileTensor lam (slotRep hl hJ₀ hJ perm) (Pi.single m (1 : ℂ)) a b c e *
          A₁ b a * A₂ c b * A₃ e c * A₄ a e) =
      Matrix.trace (D0 * S A₄ * D3 * S A₃ * D2 * S A₂ * D1 * S A₁) := fun A₁ A₂ A₃ A₄ => by
    have hprod : D0 * S A₄ * D3 * S A₃ * D2 * S A₂ * D1 * S A₁ =
        (D0 * S A₄) * (D3 * S A₃) * (D2 * S A₂) * (D1 * S A₁) := by simp only [Matrix.mul_assoc]
    have h4 : ∀ (X₀ X₃ X₂ X₁ : Matrix (Fin D) (Fin D) ℂ),
        Matrix.trace (X₀ * X₃ * X₂ * X₁) =
          ∑ a, ∑ b, ∑ c, ∑ e, X₀ a e * X₃ e c * X₂ c b * X₁ b a := fun X₀ X₃ X₂ X₁ => by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
    rw [hprod, h4]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun e _ => ?_
    simp only [D0, D1, D2, D3, Matrix.diagonal_mul, S, Gf]
    unfold rawProfileTensor physicalEdgeTensor profileVal slotRep orthoBasis4
    simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons]
    push_cast; ring
  rw [htr, htr]
  have hS_conj : ∀ M, S (blockFrameConj sl V M) = U * S M * Uᴴ := fun M => hU_schur Gf M
  have hD0 : D0 * U = U * D0 := hU_comm_diag fun u => ((orthoQHermite lam (m.val 0) (newCellRep hl hJ u.2) : ℝ) : ℂ)
  have hD1' : Uᴴ * D1 * U = D1 := by
    dsimp only [D1]; rw [Matrix.mul_assoc, hU_comm_diag fun u => ((orthoQHermite lam (m.val 1) (newCellRep hl hJ u.2) : ℝ) : ℂ),
      ← Matrix.mul_assoc, hU_L, Matrix.one_mul]
  have hD2' : Uᴴ * D2 * U = D2 := by
    dsimp only [D2]; rw [Matrix.mul_assoc, hU_comm_diag fun u => ((orthoQHermite lam (m.val 2) (newCellRep hl hJ u.2) : ℝ) : ℂ),
      ← Matrix.mul_assoc, hU_L, Matrix.one_mul]
  have hD3' : Uᴴ * D3 * U = D3 := by
    dsimp only [D3]; rw [Matrix.mul_assoc, hU_comm_diag fun u => ((orthoQHermite lam (m.val 3) (newCellRep hl hJ u.2) : ℝ) : ℂ),
      ← Matrix.mul_assoc, hU_L, Matrix.one_mul]
  simp only [hS_conj]
  have hbig : D0 * (U * S M₄ * Uᴴ) * D3 * (U * S M₃ * Uᴴ) * D2 * (U * S M₂ * Uᴴ) * D1 * (U * S M₁ * Uᴴ) =
      U * (D0 * S M₄ * D3 * S M₃ * D2 * S M₂ * D1 * S M₁) * Uᴴ := by
    calc D0 * (U * S M₄ * Uᴴ) * D3 * (U * S M₃ * Uᴴ) * D2 * (U * S M₂ * Uᴴ) * D1 * (U * S M₁ * Uᴴ)
        = (D0 * U) * S M₄ * (Uᴴ * D3 * U) * S M₃ * (Uᴴ * D2 * U) * S M₂ * (Uᴴ * D1 * U) * S M₁ * Uᴴ := by
          simp only [Matrix.mul_assoc]
      _ = (U * D0) * S M₄ * D3 * S M₃ * D2 * S M₂ * D1 * S M₁ * Uᴴ := by rw [hD0, hD3', hD2', hD1']
      _ = U * (D0 * S M₄ * D3 * S M₃ * D2 * S M₂ * D1 * S M₁) * Uᴴ := by simp only [Matrix.mul_assoc]
  rw [hbig, Matrix.trace_mul_cycle, ← Matrix.mul_assoc, hU_L, Matrix.one_mul]

/-- Off-core matrix operation `off(M)_{pq} = 1_{p ≠ q} M_{pq}`. -/
def offDiagMat {D : ℕ} (M : Matrix (Fin D) (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ :=
  fun p q => if p = q then 0 else M p q

theorem offDiagMat_eq_sub_diag {D : ℕ} (M : Matrix (Fin D) (Fin D) ℂ) :
    offDiagMat M = M - Matrix.diagonal (Matrix.diag M) := by
  ext p q; unfold offDiagMat Matrix.diag; by_cases h : p = q <;> simp [h]

theorem norm_offDiagMat_le {D : ℕ} (M : Matrix (Fin D) (Fin D) ℂ) :
    ‖offDiagMat M‖ ≤ 2 * ‖M‖ := by
  rw [offDiagMat_eq_sub_diag]
  have hdiag : ‖Matrix.diagonal (Matrix.diag M)‖ ≤ ‖M‖ :=
    opNorm_diagonal_le (Matrix.diag M) (norm_nonneg M) fun p => opNorm_entry_le M p p
  linarith [norm_sub_le M (Matrix.diagonal (Matrix.diag M))]

/-- Physical pair-dressing real amplitude (whose square is literally `placedSquare` in `WallWidthSource.lean`),
retaining the functional polynomial `P`, variance renormalization, winding `wind`, and Gaussian pair field `sampleField`. -/
def pairAmp {lam b₀ : ℝ} (hl : 0 < lam) (h₀ : 0 < b₀) (P : ℕ → ℝ → ℝ → ℝ)
    {D : ℕ} (X w : Fin D → ℝ) (Z_pair : Fin D × Fin D → ℝ) (p q : Fin D) : ℝ :=
  Real.exp (P (pairHead D) (w p) (w q) / (2 * (D : ℝ) ^ 2)) *
    (Real.sqrt (1 + (sampleVariance hl h₀ (nativeLocations w) (p, q) : ℝ) / (D : ℝ) ^ 2))⁻¹ *
    (1 + wind lam (sourceImage lam b₀) X (w p) (w q) +
      sampleField hl h₀ (nativeLocations w) Z_pair (p, q) / (D : ℝ))

theorem pairAmp_sq_eq_placedSquare {lam b₀ : ℝ} (hl : 0 < lam) (h₀ : 0 < b₀)
    (P : ℕ → ℝ → ℝ → ℝ) {D : ℕ} (X w : Fin D → ℝ) (Z_pair : Fin D × Fin D → ℝ) (p q : Fin D) :
    pairAmp hl h₀ P X w Z_pair p q ^ 2 = placedSquare hl h₀ P X w p q Z_pair := rfl

/-- Cell normalization `d_p = D ∫_{I_p} K(x, x) dμ(x)` via `SoftClock.chartCell`. -/
def diagCellMass {lam : ℝ} (hl : 0 < lam) {D : ℕ} (hD : 0 < D) (p : Fin D) : ℝ :=
  ∫ u, SoftClock.chartCell hl hD p u ^ 2

/-- Physical positive-`Σ` diagonal matrix `η_p / √(D d_p)` (before external `G(w_p, w_p)`). -/
def fullDiagMat {lam b₀ : ℝ} (hl : 0 < lam) (h₀ : 0 < b₀) {D : ℕ} (hD : 0 < D)
    (Z_diag : Fin D → ℝ) : Matrix (Fin D) (Fin D) ℂ :=
  Matrix.diagonal fun p =>
    Complex.ofReal (SoftClock.draw (SoftClock.diagonalVector hl h₀ hD) Z_diag p /
      Real.sqrt ((D : ℝ) * diagCellMass hl hD p))

theorem unblocks_ofReal_smul {D : ℕ} {C : Type*} [Fintype C] [DecidableEq C]
    (sl : Fin D → C) (r : ℝ) (M : Matrix (Σ u, FibreOf sl u) (Σ u, FibreOf sl u) ℂ) :
    unblocks sl ((r : ℂ) • M) = r • unblocks sl M := by
  ext i j; simp [unblocks, Complex.real_smul]

/-- Linear physical dressing map `L_dress(M) = pairAmp ∘ off(V M Vᴴ)` (strictly `ℝ`-linear in `M`,
independent of `ξ`), packaged directly as a `ContinuousLinearMap`. -/
def fullPhysLin {lam b₀ : ℝ} (hl : 0 < lam) (h₀ : 0 < b₀) (P : ℕ → ℝ → ℝ → ℝ)
    {D : ℕ} {C : Type*} [Fintype C] [DecidableEq C] (sl : Fin D → C)
    (X w : Fin D → ℝ) (V : Joint.Frames (FibreOf sl)) (Z_pair : Fin D × Fin D → ℝ)
    (M : Matrix (Fin D) (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ :=
  fun p q => Complex.ofReal (pairAmp hl h₀ P X w Z_pair p q) * offDiagMat (blockFrameConj sl V M) p q

def fullPhysLinCLM {lam b₀ : ℝ} (hl : 0 < lam) (h₀ : 0 < b₀) (P : ℕ → ℝ → ℝ → ℝ)
    {D : ℕ} {C : Type*} [Fintype C] [DecidableEq C] (sl : Fin D → C)
    (X w : Fin D → ℝ) (V : Joint.Frames (FibreOf sl)) (Z_pair : Fin D × Fin D → ℝ) :
    Matrix (Fin D) (Fin D) ℂ →L[ℝ] Matrix (Fin D) (Fin D) ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fullPhysLin hl h₀ P sl X w V Z_pair
      map_add' := fun M₁ M₂ => by
        ext p q; unfold fullPhysLin offDiagMat blockFrameConj
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.add_apply]; split_ifs <;> ring
      map_smul' := fun r M => by
        ext p q; unfold fullPhysLin offDiagMat blockFrameConj
        simp only [RingHom.id_apply, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, Complex.real_smul]
        split_ifs <;> ring }

/-- Constant (chart-independent) additive term `fullDiagMat + e^{-D} ζ / (D G_{pq})` (so external `G_{pq}` gives `+ e^{-D} ζ / D`). -/
def fullPhysConst {lam b₀ : ℝ} (hl : 0 < lam) (h₀ : 0 < b₀) {D : ℕ} (hD : 0 < D)
    (w : Fin D → ℝ) (Z_diag : Fin D → ℝ) (ζ : ℝ) : Matrix (Fin D) (Fin D) ℂ :=
  fun p q => fullDiagMat hl h₀ hD Z_diag p q +
    if p = q then 0 else ((Real.exp (-(D : ℝ)) / (D : ℝ) * ζ / nativeGKernel lam (w p) (w q) : ℝ) : ℂ)

/-- Complete physical dressed matrix `fullPhysLin Q + fullPhysConst` (pre-external `G` convention). -/
def fullPhysMat {lam b₀ : ℝ} (hl : 0 < lam) (h₀ : 0 < b₀) (P : ℕ → ℝ → ℝ → ℝ)
    {D : ℕ} (hD : 0 < D) {C : Type*} [Fintype C] [DecidableEq C] (sl : Fin D → C)
    (X w : Fin D → ℝ) (V : Joint.Frames (FibreOf sl))
    (Z_pair : Fin D × Fin D → ℝ) (Z_diag : Fin D → ℝ) (ζ : ℝ)
    (Q : Matrix (Fin D) (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ :=
  fullPhysLin hl h₀ P sl X w V Z_pair Q + fullPhysConst hl h₀ hD w Z_diag ζ

theorem fullPhysMat_eq_affine {lam b₀ : ℝ} (hl : 0 < lam) (h₀ : 0 < b₀) (P : ℕ → ℝ → ℝ → ℝ)
    {D : ℕ} (hD : 0 < D) {C : Type*} [Fintype C] [DecidableEq C] (sl : Fin D → C)
    (X w : Fin D → ℝ) (V : Joint.Frames (FibreOf sl))
    (Z_pair : Fin D × Fin D → ℝ) (Z_diag : Fin D → ℝ) (ζ : ℝ)
    (Q : Matrix (Fin D) (Fin D) ℂ) :
    fullPhysMat hl h₀ P hD sl X w V Z_pair Z_diag ζ Q =
      fullPhysLinCLM hl h₀ P sl X w V Z_pair Q + fullPhysConst hl h₀ hD w Z_diag ζ := by
  ext p q; rfl

/-- Product probability space and measure for the independent field variables `(Z_pair, Z_diag, ζ)`. -/
abbrev FieldSpace (D : ℕ) := (Fin D × Fin D → ℝ) × (Fin D → ℝ) × ℝ

def fieldMeasure (D : ℕ) : Measure (FieldSpace D) :=
  (SoftClock.iid (Fin D × Fin D)).prod ((SoftClock.iid (Fin D)).prod softBohrUniform)

theorem fieldMeasure_isProbability (D : ℕ) : IsProbabilityMeasure (fieldMeasure D) := by
  haveI : IsProbabilityMeasure (SoftClock.iid (Fin D × Fin D)) := by unfold SoftClock.iid; infer_instance
  haveI : IsProbabilityMeasure (SoftClock.iid (Fin D)) := by unfold SoftClock.iid; infer_instance
  haveI : IsProbabilityMeasure softBohrUniform := soft_bohr_uniform_probability
  unfold fieldMeasure; infer_instance

end FullPhysicalMatrix

/-! ### Section 3: Complete Conditional Observable `g_D^full`, Derivatives, Measurability & Product Law -/

section FullConditionalObservable

/-- Sample-level full physical four-cycle observable at `(X, U₀, perm, V, fld, ξ)`,
evaluating `polyFourCycleObs4` at the uncut transported spectrum `wSpec X` and full dressed matrix `B_full`. -/
def sampleFullFourCycle {lam b₀ : ℝ} (hl : 0 < lam) (h₀ : 0 < b₀)
    (P : ℕ → ℝ → ℝ → ℝ) {d : ℕ} (wSpec : (Fin (2 ^ d) → ℝ) → Fin (2 ^ d) → ℝ)
    {J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J)
    (Mbar εH εOcc : ℝ) (nBar : Fin J₀ × Fin J → ℝ)
    (Q₀ : Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ)
    (s h : ℕ) (A_star G_star : ℝ)
    (w : FactorySpace (2 ^ d) J₀)
    (V : Joint.Frames (FibreOf (jointSlot (2 ^ d) J₀ J hJ₀ hJ w.2.2)))
    (fld : FieldSpace (2 ^ d)) (ξ : HsHead s h) : HsHead s h :=
  let sl := jointSlot (2 ^ d) J₀ J hJ₀ hJ w.2.2
  let Q := permChartMatrix hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star (fun _ => ξ.toSub.val) w
  let B := fullPhysMat hl h₀ P (Nat.two_pow_pos d) sl w.1 (wSpec w.1) V fld.1 fld.2.1 fld.2.2 Q
  polyFourCycleObs4 lam (wSpec w.1) s h B B B B

/-- Exact first Fréchet derivative of `sampleFullFourCycle` in `ξ`. -/
def sampleFullFourCycleDeriv1 {lam b₀ : ℝ} (hl : 0 < lam) (h₀ : 0 < b₀)
    (P : ℕ → ℝ → ℝ → ℝ) {d : ℕ} (wSpec : (Fin (2 ^ d) → ℝ) → Fin (2 ^ d) → ℝ)
    {J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J)
    (Mbar εH εOcc : ℝ) (nBar : Fin J₀ × Fin J → ℝ)
    (Q₀ : Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ)
    (s h : ℕ) (A_star G_star : ℝ)
    (w : FactorySpace (2 ^ d) J₀)
    (V : Joint.Frames (FibreOf (jointSlot (2 ^ d) J₀ J hJ₀ hJ w.2.2)))
    (fld : FieldSpace (2 ^ d)) (ξ : HsHead s h) : HsOp s h :=
  if goodAdmitted hJ₀ hJ Mbar εH εOcc nBar w.2.2 w.2.1 Q₀ ∧
      chartEventE hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star w.2.2 w.2.1 then
    let sl := jointSlot (2 ^ d) J₀ J hJ₀ hJ w.2.2
    let Q_base := factoryBaseBlocks hJ₀ hJ Mbar εH εOcc nBar w.2.2 w.2.1 Q₀
    let Z := chartZLin hl hJ₀ hJ w.2.2 (unblocks sl Q_base) s h
    let L := fullPhysLinCLM hl h₀ P sl w.1 (wSpec w.1) V fld.1
    let B := L (unblocks sl (chartBlocksMat (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z ξ)) +
      fullPhysConst hl h₀ (Nat.two_pow_pos d) (wSpec w.1) fld.2.1 fld.2.2
    let B' (η : HsHead s h) := L (unblocks sl (chartBlocksDeriv1 (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z ξ η))
    let F4 := polyFourCycleObs4 lam (wSpec w.1) s h
    LinearMap.toContinuousLinearMap
      { toFun := fun η => F4 (B' η) B B B + F4 B (B' η) B B + F4 B B (B' η) B + F4 B B B (B' η)
        map_add' := fun η₁ η₂ => by
          have hB' : B' (η₁ + η₂) = B' η₁ + B' η₂ := by
            dsimp only [B']; rw [chartBlocksDeriv1_add]; exact map_add L _ _
          have ha := polyFourCycleObs4_add lam (wSpec w.1) s h B B B (B' η₁) (B' η₂)
          dsimp only [F4]; rw [hB', ha.1, ha.2.1, ha.2.2.1, ha.2.2.2]; abel
        map_smul' := fun r η => by
          have hB' : B' (r • η) = r • B' η := by
            dsimp only [B']; rw [chartBlocksDeriv1_smul, unblocks_ofReal_smul, map_smul]
          have hs := polyFourCycleObs4_smul lam (wSpec w.1) s h r B B B (B' η)
          dsimp only [F4]; simp only [RingHom.id_apply, hB', hs.1, hs.2.1, hs.2.2.1, hs.2.2.2, smul_add] }
  else 0

/-- Exact second Fréchet derivative of `sampleFullFourCycle` in `ξ`. -/
def sampleFullFourCycleDeriv2 {lam b₀ : ℝ} (hl : 0 < lam) (h₀ : 0 < b₀)
    (P : ℕ → ℝ → ℝ → ℝ) {d : ℕ} (wSpec : (Fin (2 ^ d) → ℝ) → Fin (2 ^ d) → ℝ)
    {J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J)
    (Mbar εH εOcc : ℝ) (nBar : Fin J₀ × Fin J → ℝ)
    (Q₀ : Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ)
    (s h : ℕ) (A_star G_star : ℝ)
    (w : FactorySpace (2 ^ d) J₀)
    (V : Joint.Frames (FibreOf (jointSlot (2 ^ d) J₀ J hJ₀ hJ w.2.2)))
    (fld : FieldSpace (2 ^ d)) (ξ : HsHead s h) : HsHead s h →L[ℝ] HsOp s h :=
  if goodAdmitted hJ₀ hJ Mbar εH εOcc nBar w.2.2 w.2.1 Q₀ ∧
      chartEventE hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star w.2.2 w.2.1 then
    let sl := jointSlot (2 ^ d) J₀ J hJ₀ hJ w.2.2
    let Q_base := factoryBaseBlocks hJ₀ hJ Mbar εH εOcc nBar w.2.2 w.2.1 Q₀
    let Z := chartZLin hl hJ₀ hJ w.2.2 (unblocks sl Q_base) s h
    let L := fullPhysLinCLM hl h₀ P sl w.1 (wSpec w.1) V fld.1
    let B := L (unblocks sl (chartBlocksMat (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z ξ)) +
      fullPhysConst hl h₀ (Nat.two_pow_pos d) (wSpec w.1) fld.2.1 fld.2.2
    let B' (η : HsHead s h) := L (unblocks sl (chartBlocksDeriv1 (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z ξ η))
    let B'' (ζ η : HsHead s h) := L (unblocks sl (chartBlocksDeriv2 (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z ξ ζ η))
    let F4 := polyFourCycleObs4 lam (wSpec w.1) s h
    let bil (ζ η : HsHead s h) : HsHead s h :=
      (F4 (B'' η ζ) B B B + F4 B (B'' η ζ) B B + F4 B B (B'' η ζ) B + F4 B B B (B'' η ζ)) +
      (F4 (B' η) (B' ζ) B B + F4 (B' η) B (B' ζ) B + F4 (B' η) B B (B' ζ) +
       F4 (B' ζ) (B' η) B B + F4 B (B' η) (B' ζ) B + F4 B (B' η) B (B' ζ) +
       F4 (B' ζ) B (B' η) B + F4 B (B' ζ) (B' η) B + F4 B B (B' η) (B' ζ) +
       F4 (B' ζ) B B (B' η) + F4 B (B' ζ) B (B' η) + F4 B B (B' ζ) (B' η))
    have hB'add : ∀ u v, B' (u + v) = B' u + B' v := fun u v => by
      dsimp only [B']; rw [chartBlocksDeriv1_add]; exact map_add L _ _
    have hB'sm : ∀ (r : ℝ) u, B' (r • u) = r • B' u := fun r u => by
      dsimp only [B']; rw [chartBlocksDeriv1_smul, unblocks_ofReal_smul, map_smul]
    have hB''addL : ∀ u₁ u₂ v, B'' (u₁ + u₂) v = B'' u₁ v + B'' u₂ v := fun u₁ u₂ v => by
      dsimp only [B'']; rw [chartBlocksDeriv2_add_left]; exact map_add L _ _
    have hB''addR : ∀ u v₁ v₂, B'' u (v₁ + v₂) = B'' u v₁ + B'' u v₂ := fun u v₁ v₂ => by
      dsimp only [B'']; rw [chartBlocksDeriv2_add_right]; exact map_add L _ _
    have hB''smL : ∀ (r : ℝ) u v, B'' (r • u) v = r • B'' u v := fun r u v => by
      dsimp only [B'']; rw [chartBlocksDeriv2_smul_left, unblocks_ofReal_smul, map_smul]
    have hB''smR : ∀ (r : ℝ) u v, B'' u (r • v) = r • B'' u v := fun r u v => by
      dsimp only [B'']; rw [chartBlocksDeriv2_smul_right, unblocks_ofReal_smul, map_smul]
    let toOp (ζ : HsHead s h) : HsOp s h :=
      LinearMap.toContinuousLinearMap
        { toFun := bil ζ
          map_add' := fun η₁ η₂ => by
            dsimp only [bil, F4]; rw [hB''addL, hB'add]
            simp only [(polyFourCycleObs4_add lam (wSpec w.1) s h _ _ _ _ _).1,
              (polyFourCycleObs4_add lam (wSpec w.1) s h _ _ _ _ _).2.1,
              (polyFourCycleObs4_add lam (wSpec w.1) s h _ _ _ _ _).2.2.1,
              (polyFourCycleObs4_add lam (wSpec w.1) s h _ _ _ _ _).2.2.2]; abel
          map_smul' := fun r η => by
            dsimp only [bil, F4]; rw [hB''smL, hB'sm]
            simp only [RingHom.id_apply, (polyFourCycleObs4_smul lam (wSpec w.1) s h r _ _ _ _).1,
              (polyFourCycleObs4_smul lam (wSpec w.1) s h r _ _ _ _).2.1,
              (polyFourCycleObs4_smul lam (wSpec w.1) s h r _ _ _ _).2.2.1,
              (polyFourCycleObs4_smul lam (wSpec w.1) s h r _ _ _ _).2.2.2, smul_add] }
    LinearMap.toContinuousLinearMap
      { toFun := toOp
        map_add' := fun ζ₁ ζ₂ => by
          apply ContinuousLinearMap.ext; intro η
          dsimp only [toOp, bil, F4, ContinuousLinearMap.add_apply, LinearMap.coe_toContinuousLinearMap',
            LinearMap.coe_mk, AddHom.coe_mk]
          rw [hB''addR, hB'add]
          simp only [(polyFourCycleObs4_add lam (wSpec w.1) s h _ _ _ _ _).1,
            (polyFourCycleObs4_add lam (wSpec w.1) s h _ _ _ _ _).2.1,
            (polyFourCycleObs4_add lam (wSpec w.1) s h _ _ _ _ _).2.2.1,
            (polyFourCycleObs4_add lam (wSpec w.1) s h _ _ _ _ _).2.2.2]; abel
        map_smul' := fun r ζ => by
          apply ContinuousLinearMap.ext; intro η
          dsimp only [toOp, bil, F4, RingHom.id_apply, ContinuousLinearMap.smul_apply,
            LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
          rw [hB''smR, hB'sm]
          simp only [(polyFourCycleObs4_smul lam (wSpec w.1) s h r _ _ _ _).1,
            (polyFourCycleObs4_smul lam (wSpec w.1) s h r _ _ _ _).2.1,
            (polyFourCycleObs4_smul lam (wSpec w.1) s h r _ _ _ _).2.2.1,
            (polyFourCycleObs4_smul lam (wSpec w.1) s h r _ _ _ _).2.2.2, smul_add] }
  else 0

/-- Exact 1st Fréchet derivative of `sampleFullFourCycle` at EVERY `ξ : HsHead s h` and EVERY sample. -/
theorem hasFDerivAt_sampleFullFourCycle {lam b₀ : ℝ} (hl : 0 < lam) (h₀ : 0 < b₀)
    (P : ℕ → ℝ → ℝ → ℝ) {d : ℕ} (hd : 1 ≤ d) (wSpec : (Fin (2 ^ d) → ℝ) → Fin (2 ^ d) → ℝ)
    {J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J)
    (Mbar εH εOcc : ℝ) (nBar : Fin J₀ × Fin J → ℝ)
    (Q₀ : Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ)
    (s h : ℕ) (A_star G_star : ℝ)
    (w : FactorySpace (2 ^ d) J₀)
    (V : Joint.Frames (FibreOf (jointSlot (2 ^ d) J₀ J hJ₀ hJ w.2.2)))
    (fld : FieldSpace (2 ^ d)) (ξ : HsHead s h) :
    HasFDerivAt (sampleFullFourCycle hl h₀ P wSpec hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star w V fld)
      (sampleFullFourCycleDeriv1 hl h₀ P wSpec hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star w V fld ξ) ξ := by
  unfold sampleFullFourCycle sampleFullFourCycleDeriv1
  by_cases hcond : goodAdmitted hJ₀ hJ Mbar εH εOcc nBar w.2.2 w.2.1 Q₀ ∧
      chartEventE hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star w.2.2 w.2.1
  · rw [if_pos hcond]
    let sl := jointSlot (2 ^ d) J₀ J hJ₀ hJ w.2.2
    let Q_base := factoryBaseBlocks hJ₀ hJ Mbar εH εOcc nBar w.2.2 w.2.1 Q₀
    let Z := chartZLin hl hJ₀ hJ w.2.2 (unblocks sl Q_base) s h
    let L := fullPhysLinCLM hl h₀ P sl w.1 (wSpec w.1) V fld.1
    let C0 := fullPhysConst hl h₀ (Nat.two_pow_pos d) (wSpec w.1) fld.2.1 fld.2.2
    obtain ⟨hQcore, _⟩ := factoryBaseBlocks_core hd hJ₀ hJ Mbar εH εOcc nBar w.2.2 w.2.1 Q₀
    let B (x : HsHead s h) := L (unblocks sl (chartBlocksMat (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z x)) + C0
    have hfun : (fun x => polyFourCycleObs4 lam (wSpec w.1) s h
        (fullPhysMat hl h₀ P (Nat.two_pow_pos d) sl w.1 (wSpec w.1) V fld.1 fld.2.1 fld.2.2
          (permChartMatrix hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star (fun _ => x.toSub.val) w))
        (fullPhysMat hl h₀ P (Nat.two_pow_pos d) sl w.1 (wSpec w.1) V fld.1 fld.2.1 fld.2.2
          (permChartMatrix hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star (fun _ => x.toSub.val) w))
        (fullPhysMat hl h₀ P (Nat.two_pow_pos d) sl w.1 (wSpec w.1) V fld.1 fld.2.1 fld.2.2
          (permChartMatrix hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star (fun _ => x.toSub.val) w))
        (fullPhysMat hl h₀ P (Nat.two_pow_pos d) sl w.1 (wSpec w.1) V fld.1 fld.2.1 fld.2.2
          (permChartMatrix hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star (fun _ => x.toSub.val) w))) =
        fun x => polyFourCycleObs4 lam (wSpec w.1) s h (B x) (B x) (B x) (B x) := by
      funext x; rw [fullPhysMat_eq_affine]; dsimp only [B, L, C0]
      congr 2 <;> (unfold permChartMatrix; dsimp only; rw [if_pos hcond]; rfl)
    rw [hfun]
    let dB : HsHead s h →ₗ[ℝ] Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ :=
      { toFun := fun η => L (unblocks sl (chartBlocksDeriv1 (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z ξ η))
        map_add' := fun a b => by rw [chartBlocksDeriv1_add]; exact map_add L _ _
        map_smul' := fun c a => by rw [chartBlocksDeriv1_smul, unblocks_ofReal_smul, map_smul]; rfl }
    have hM_fderiv : HasFDerivAt (fun x => unblocks sl (chartBlocksMat (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z x))
        (LinearMap.toContinuousLinearMap
          { toFun := fun η => unblocks sl (chartBlocksDeriv1 (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z ξ η)
            map_add' := fun a b => by rw [chartBlocksDeriv1_add]; rfl
            map_smul' := fun c a => by rw [chartBlocksDeriv1_smul, unblocks_ofReal_smul]; rfl }) ξ := by
      have hpi : HasFDerivAt (fun x a b => unblocks sl (chartBlocksMat (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z x) a b)
          (ContinuousLinearMap.pi fun a => ContinuousLinearMap.pi fun b =>
            LinearMap.toContinuousLinearMap
              { toFun := fun η => unblocks sl (chartBlocksDeriv1 (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z ξ η) a b
                map_add' := fun u v => by rw [chartBlocksDeriv1_add]; rfl
                map_smul' := fun c u => by rw [chartBlocksDeriv1_smul, unblocks_ofReal_smul]; rfl }) ξ := by
        rw [hasFDerivAt_pi]; intro a; rw [hasFDerivAt_pi]; intro b
        simpa [unblocks, Matrix.submatrix_apply] using
          hasFDerivAt_chartBlocksMat_entry (FibreOf sl) ((2 ^ d : ℕ) : ℝ) hQcore Z
            ((rankEquiv sl).symm a) ((rankEquiv sl).symm b) ξ
      exact hpi.congr_fderiv (by apply ContinuousLinearMap.ext; intro η; ext a b; rfl)
    have hB_fderiv : HasFDerivAt B (LinearMap.toContinuousLinearMap dB) ξ :=
      ((L.hasFDerivAt.comp ξ hM_fderiv).add_const C0).congr_fderiv (by ext η; rfl)
    have hdB : ∀ a b : Fin (2 ^ d), HasFDerivAt (fun x => B x a b)
        (LinearMap.toContinuousLinearMap { toFun := fun η => dB η a b, map_add' := fun _ _ => by simp, map_smul' := fun _ _ => by rw [map_smul]; rfl }) ξ :=
      fun a b => by
        let ev : Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ →L[ℝ] ℂ :=
          LinearMap.toContinuousLinearMap { toFun := fun M => M a b, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
        exact (ev.hasFDerivAt.comp ξ hB_fderiv).congr_fderiv (by ext η; rfl)
    exact hasFDerivAt_polyFourCycleObs4_comp lam (wSpec w.1) s h B B B B dB dB dB dB ξ hdB hdB hdB hdB
  · rw [if_neg hcond]
    let B0 := fullPhysMat hl h₀ P (Nat.two_pow_pos d) (jointSlot (2 ^ d) J₀ J hJ₀ hJ w.2.2) w.1 (wSpec w.1) V fld.1 fld.2.1 fld.2.2
      (factoryBaseMat hJ₀ hJ Mbar εH εOcc nBar w.2.2 w.2.1 Q₀)
    have hconst : (fun (x : HsHead s h) => polyFourCycleObs4 lam (wSpec w.1) s h
        (fullPhysMat hl h₀ P (Nat.two_pow_pos d) (jointSlot (2 ^ d) J₀ J hJ₀ hJ w.2.2) w.1 (wSpec w.1) V fld.1 fld.2.1 fld.2.2
          (permChartMatrix hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star (fun _ => x.toSub.val) w))
        (fullPhysMat hl h₀ P (Nat.two_pow_pos d) (jointSlot (2 ^ d) J₀ J hJ₀ hJ w.2.2) w.1 (wSpec w.1) V fld.1 fld.2.1 fld.2.2
          (permChartMatrix hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star (fun _ => x.toSub.val) w))
        (fullPhysMat hl h₀ P (Nat.two_pow_pos d) (jointSlot (2 ^ d) J₀ J hJ₀ hJ w.2.2) w.1 (wSpec w.1) V fld.1 fld.2.1 fld.2.2
          (permChartMatrix hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star (fun _ => x.toSub.val) w))
        (fullPhysMat hl h₀ P (Nat.two_pow_pos d) (jointSlot (2 ^ d) J₀ J hJ₀ hJ w.2.2) w.1 (wSpec w.1) V fld.1 fld.2.1 fld.2.2
          (permChartMatrix hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star (fun _ => x.toSub.val) w))) =
        fun _ => polyFourCycleObs4 lam (wSpec w.1) s h B0 B0 B0 B0 := by
      funext x; dsimp only [B0]; congr 1 <;> (congr 1; unfold permChartMatrix factoryBaseMat; dsimp only; rw [if_neg hcond])
    rw [hconst]; exact hasFDerivAt_const _ ξ

private theorem hasFDerivAt_unblocks_chartBlocksDeriv1 {D : ℕ} {C : Type*} [Fintype C] [DecidableEq C]
    (sl : Fin D → C) {s h : ℕ} {M : ℝ}
    {Q_base : Matrix (Σ u, FibreOf sl u) (Σ u, FibreOf sl u) ℂ} (hQcore : Joint.Core Q_base (D : ℝ) M)
    (Z : HsHead s h →ₗ[ℝ] Matrix (Σ u, FibreOf sl u) (Σ u, FibreOf sl u) ℂ)
    (η ξ : HsHead s h) :
    HasFDerivAt (fun x => unblocks sl (chartBlocksDeriv1 (FibreOf sl) (D : ℝ) Q_base Z x η))
      (LinearMap.toContinuousLinearMap
        { toFun := fun ζ => unblocks sl (chartBlocksDeriv2 (FibreOf sl) (D : ℝ) Q_base Z ξ η ζ)
          map_add' := fun a b => by rw [chartBlocksDeriv2_add_right]; rfl
          map_smul' := fun c a => by rw [chartBlocksDeriv2_smul_right, unblocks_ofReal_smul]; rfl }) ξ := by
  have hpi : HasFDerivAt (fun x a b => unblocks sl (chartBlocksDeriv1 (FibreOf sl) (D : ℝ) Q_base Z x η) a b)
      (ContinuousLinearMap.pi fun a => ContinuousLinearMap.pi fun b =>
        LinearMap.toContinuousLinearMap
          { toFun := fun ζ => unblocks sl (chartBlocksDeriv2 (FibreOf sl) (D : ℝ) Q_base Z ξ η ζ) a b
            map_add' := fun u v => by rw [chartBlocksDeriv2_add_right]; rfl
            map_smul' := fun c u => by rw [chartBlocksDeriv2_smul_right, unblocks_ofReal_smul]; rfl }) ξ := by
    rw [hasFDerivAt_pi]; intro a; rw [hasFDerivAt_pi]; intro b
    exact (hasFDerivAt_chartBlocksDeriv1_entry (FibreOf sl) (D : ℝ) hQcore Z
      η ((rankEquiv sl).symm a) ((rankEquiv sl).symm b) ξ).congr_fderiv
      (by apply ContinuousLinearMap.ext; intro ζ; rfl)
  exact hpi.congr_fderiv (by apply ContinuousLinearMap.ext; intro ζ; ext a b; rfl)

/-- Exact 2nd Fréchet derivative of `sampleFullFourCycle` at EVERY `ξ : HsHead s h` and EVERY sample. -/
theorem hasFDerivAt_sampleFullFourCycleDeriv1 {lam b₀ : ℝ} (hl : 0 < lam) (h₀ : 0 < b₀)
    (P : ℕ → ℝ → ℝ → ℝ) {d : ℕ} (hd : 1 ≤ d) (wSpec : (Fin (2 ^ d) → ℝ) → Fin (2 ^ d) → ℝ)
    {J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J)
    (Mbar εH εOcc : ℝ) (nBar : Fin J₀ × Fin J → ℝ)
    (Q₀ : Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ)
    (s h : ℕ) (A_star G_star : ℝ)
    (w : FactorySpace (2 ^ d) J₀)
    (V : Joint.Frames (FibreOf (jointSlot (2 ^ d) J₀ J hJ₀ hJ w.2.2)))
    (fld : FieldSpace (2 ^ d)) (ξ : HsHead s h) :
    HasFDerivAt (sampleFullFourCycleDeriv1 hl h₀ P wSpec hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star w V fld)
      (sampleFullFourCycleDeriv2 hl h₀ P wSpec hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star w V fld ξ) ξ := by
  by_cases hcond : goodAdmitted hJ₀ hJ Mbar εH εOcc nBar w.2.2 w.2.1 Q₀ ∧
      chartEventE hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star w.2.2 w.2.1
  · let sl := jointSlot (2 ^ d) J₀ J hJ₀ hJ w.2.2
    let Q_base := factoryBaseBlocks hJ₀ hJ Mbar εH εOcc nBar w.2.2 w.2.1 Q₀
    let Z := chartZLin hl hJ₀ hJ w.2.2 (unblocks sl Q_base) s h
    let L := fullPhysLinCLM hl h₀ P sl w.1 (wSpec w.1) V fld.1
    let C0 := fullPhysConst hl h₀ (Nat.two_pow_pos d) (wSpec w.1) fld.2.1 fld.2.2
    obtain ⟨hQcore, _⟩ := factoryBaseBlocks_core hd hJ₀ hJ Mbar εH εOcc nBar w.2.2 w.2.1 Q₀
    let B (x : HsHead s h) := L (unblocks sl (chartBlocksMat (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z x)) + C0
    let dB : HsHead s h →ₗ[ℝ] Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ :=
      { toFun := fun η => L (unblocks sl (chartBlocksDeriv1 (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z ξ η))
        map_add' := fun a b => by rw [chartBlocksDeriv1_add]; exact map_add L _ _
        map_smul' := fun c a => by rw [chartBlocksDeriv1_smul, unblocks_ofReal_smul, map_smul]; rfl }
    have hM_fderiv : HasFDerivAt (fun x => unblocks sl (chartBlocksMat (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z x))
        (LinearMap.toContinuousLinearMap
          { toFun := fun η => unblocks sl (chartBlocksDeriv1 (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z ξ η)
            map_add' := fun a b => by rw [chartBlocksDeriv1_add]; rfl
            map_smul' := fun c a => by rw [chartBlocksDeriv1_smul, unblocks_ofReal_smul]; rfl }) ξ := by
      have hpi : HasFDerivAt (fun x a b => unblocks sl (chartBlocksMat (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z x) a b)
          (ContinuousLinearMap.pi fun a => ContinuousLinearMap.pi fun b =>
            LinearMap.toContinuousLinearMap
              { toFun := fun η => unblocks sl (chartBlocksDeriv1 (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z ξ η) a b
                map_add' := fun u v => by rw [chartBlocksDeriv1_add]; rfl
                map_smul' := fun c u => by rw [chartBlocksDeriv1_smul, unblocks_ofReal_smul]; rfl }) ξ := by
        rw [hasFDerivAt_pi]; intro a; rw [hasFDerivAt_pi]; intro b
        simpa [unblocks, Matrix.submatrix_apply] using
          hasFDerivAt_chartBlocksMat_entry (FibreOf sl) ((2 ^ d : ℕ) : ℝ) hQcore Z
            ((rankEquiv sl).symm a) ((rankEquiv sl).symm b) ξ
      exact hpi.congr_fderiv (by apply ContinuousLinearMap.ext; intro η; ext a b; rfl)
    have hB_fderiv : HasFDerivAt B (LinearMap.toContinuousLinearMap dB) ξ :=
      ((L.hasFDerivAt.comp ξ hM_fderiv).add_const C0).congr_fderiv (by ext η; rfl)
    have hdB : ∀ a b : Fin (2 ^ d), HasFDerivAt (fun x => B x a b)
        (LinearMap.toContinuousLinearMap { toFun := fun η => dB η a b, map_add' := fun _ _ => by simp, map_smul' := fun _ _ => by rw [map_smul]; rfl }) ξ :=
      fun a b => by
        let ev : Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ →L[ℝ] ℂ :=
          LinearMap.toContinuousLinearMap { toFun := fun M => M a b, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
        exact (ev.hasFDerivAt.comp ξ hB_fderiv).congr_fderiv (by ext η; rfl)
    have hpt : ∀ η : HsHead s h, HasFDerivAt
        (fun x => sampleFullFourCycleDeriv1 hl h₀ P wSpec hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star w V fld x η)
        ((sampleFullFourCycleDeriv2 hl h₀ P wSpec hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star w V fld ξ).flip η) ξ := fun η => by
      let B1 (x : HsHead s h) := L (unblocks sl (chartBlocksDeriv1 (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z x η))
      let d2B : HsHead s h →ₗ[ℝ] Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ :=
        { toFun := fun ζ => L (unblocks sl (chartBlocksDeriv2 (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z ξ η ζ))
          map_add' := fun a b => by rw [chartBlocksDeriv2_add_right]; exact map_add L _ _
          map_smul' := fun c a => by rw [chartBlocksDeriv2_smul_right, unblocks_ofReal_smul, map_smul]; rfl }
      have hM2_fderiv : HasFDerivAt (fun x => unblocks sl (chartBlocksDeriv1 (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z x η))
          (LinearMap.toContinuousLinearMap
            { toFun := fun ζ => unblocks sl (chartBlocksDeriv2 (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z ξ η ζ)
              map_add' := fun a b => by rw [chartBlocksDeriv2_add_right]; rfl
              map_smul' := fun c a => by rw [chartBlocksDeriv2_smul_right, unblocks_ofReal_smul]; rfl }) ξ :=
        hasFDerivAt_unblocks_chartBlocksDeriv1 sl hQcore Z η ξ
      have hB2_fderiv : HasFDerivAt B1 (LinearMap.toContinuousLinearMap d2B) ξ :=
        (L.hasFDerivAt.comp ξ hM2_fderiv).congr_fderiv (by ext ζ; rfl)
      have hd2B : ∀ a b : Fin (2 ^ d), HasFDerivAt (fun x => B1 x a b)
          (LinearMap.toContinuousLinearMap { toFun := fun ζ => d2B ζ a b, map_add' := fun _ _ => by simp, map_smul' := fun _ _ => by rw [map_smul]; rfl }) ξ :=
        fun a b => by
          let ev : Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ →L[ℝ] ℂ :=
            LinearMap.toContinuousLinearMap { toFun := fun M => M a b, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
          exact (ev.hasFDerivAt.comp ξ hB2_fderiv).congr_fderiv (by ext ζ; rfl)
      have hf_eq : (fun x => sampleFullFourCycleDeriv1 hl h₀ P wSpec hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star w V fld x η) =
          fun x =>
            polyFourCycleObs4 lam (wSpec w.1) s h (B1 x) (B x) (B x) (B x) +
            polyFourCycleObs4 lam (wSpec w.1) s h (B x) (B1 x) (B x) (B x) +
            polyFourCycleObs4 lam (wSpec w.1) s h (B x) (B x) (B1 x) (B x) +
            polyFourCycleObs4 lam (wSpec w.1) s h (B x) (B x) (B x) (B1 x) := by
        funext x; unfold sampleFullFourCycleDeriv1; rw [if_pos hcond]; rfl
      rw [hf_eq]
      have h1 := hasFDerivAt_polyFourCycleObs4_comp lam (wSpec w.1) s h B1 B B B d2B dB dB dB ξ hd2B hdB hdB hdB
      have h2 := hasFDerivAt_polyFourCycleObs4_comp lam (wSpec w.1) s h B B1 B B dB d2B dB dB ξ hdB hd2B hdB hdB
      have h3 := hasFDerivAt_polyFourCycleObs4_comp lam (wSpec w.1) s h B B B1 B dB dB d2B dB ξ hdB hdB hd2B hdB
      have h4 := hasFDerivAt_polyFourCycleObs4_comp lam (wSpec w.1) s h B B B B1 dB dB dB d2B ξ hdB hdB hdB hd2B
      refine (((h1.add h2).add h3).add h4).congr_fderiv ?_
      apply ContinuousLinearMap.ext; intro ζ; unfold sampleFullFourCycleDeriv2; rw [if_pos hcond]
      simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.add_apply,
        LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk, B, B1, dB, d2B]
      abel
    let b := Module.finBasis ℝ (HsHead s h)
    let evalCLM : (Fin (Module.finrank ℝ (HsHead s h)) → HsHead s h) →L[ℝ] HsOp s h :=
      LinearMap.toContinuousLinearMap
        { toFun := fun v => LinearMap.toContinuousLinearMap
            { toFun := fun x => ∑ i, (b.repr x i) • v i
              map_add' := fun x y => by simp [map_add, add_smul, Finset.sum_add_distrib]
              map_smul' := fun c x => by simp [map_smul, SemigroupAction.mul_smul, Finset.smul_sum] }
          map_add' := fun u v => by ext x; simp [smul_add, Finset.sum_add_distrib]
          map_smul' := fun c u => by ext x; simp [smul_comm _ c, Finset.smul_sum] }
    have heval_eq : ∀ T : HsOp s h, evalCLM (fun i => T (b i)) = T := fun T => by
      apply ContinuousLinearMap.ext; intro x
      simp only [evalCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
      conv_rhs => rw [← b.sum_repr x]
      rw [_root_.map_sum]; exact Finset.sum_congr rfl fun i _ => by rw [map_smul]
    have hpi : HasFDerivAt
        (fun x i => sampleFullFourCycleDeriv1 hl h₀ P wSpec hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star w V fld x (b i))
        (ContinuousLinearMap.pi fun i =>
          (sampleFullFourCycleDeriv2 hl h₀ P wSpec hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star w V fld ξ).flip (b i)) ξ :=
      hasFDerivAt_pi.mpr fun i => hpt (b i)
    have hfeq : sampleFullFourCycleDeriv1 hl h₀ P wSpec hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star w V fld =
        evalCLM ∘ fun x i => sampleFullFourCycleDeriv1 hl h₀ P wSpec hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star w V fld x (b i) := by
      funext x; exact (heval_eq _).symm
    have hLeq : sampleFullFourCycleDeriv2 hl h₀ P wSpec hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star w V fld ξ =
        evalCLM.comp (ContinuousLinearMap.pi fun i =>
          (sampleFullFourCycleDeriv2 hl h₀ P wSpec hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star w V fld ξ).flip (b i)) := by
      apply ContinuousLinearMap.ext; intro η₂; apply ContinuousLinearMap.ext; intro η₁
      have h1 := congrArg (fun T : HsOp s h => T η₁)
        (heval_eq (sampleFullFourCycleDeriv2 hl h₀ P wSpec hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star w V fld ξ η₂))
      simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.pi_apply,
        ContinuousLinearMap.flip_apply] using h1.symm
    rw [hfeq, hLeq]; exact evalCLM.hasFDerivAt.comp ξ hpi
  · unfold sampleFullFourCycleDeriv1 sampleFullFourCycleDeriv2
    simp_rw [if_neg hcond]; exact hasFDerivAt_const (0 : HsOp s h) ξ

/-- Complete conditional physical observable `g_D^full(X, ξ)`, integrating over `(U₀, perm, V, fld)`. -/
def condFullFourCycle {lam b₀ c : ℝ} (hl : 0 < lam) (h₀ : 0 < b₀)
    (P : ℕ → ℝ → ℝ → ℝ) (wSpec : ∀ D : ℕ, (Fin D → ℝ) → Fin D → ℝ)
    (L : ComplexLaboratory lam) (s : ℕ) (hSeq : ℕ → ℕ) (A_star G_star : ℝ) (i : ℕ)
    (X : Fin (2 ^ L.N i) → ℝ) (ξ : HsHead s (hSeq i)) : HsHead s (hSeq i) :=
  ∫ uv, (∫ V, (∫ fld, sampleFullFourCycle hl h₀ P (wSpec (2 ^ L.N i))
        (effJ0_pos hl c L i) (effJ_pos hl c L i)
        (selectedMbar lam) (factoryHaarTol L.N i) (factoryOccTol L.N i)
        (effMeanCount hl c L i) (effQ0 hl c L i) s (hSeq i) A_star G_star (X, uv) V fld ξ
      ∂fieldMeasure (2 ^ L.N i))
    ∂Joint.joint (FibreOf (jointSlot (2 ^ L.N i) (effJ0 hl c L i) (effJ hl c L i)
      (effJ0_pos hl c L i) (effJ_pos hl c L i) uv.2)))
  ∂effInnerMeasure hl c L i

def condFullFourCycleDeriv1 {lam b₀ c : ℝ} (hl : 0 < lam) (h₀ : 0 < b₀)
    (P : ℕ → ℝ → ℝ → ℝ) (wSpec : ∀ D : ℕ, (Fin D → ℝ) → Fin D → ℝ)
    (L : ComplexLaboratory lam) (s : ℕ) (hSeq : ℕ → ℕ) (A_star G_star : ℝ) (i : ℕ)
    (X : Fin (2 ^ L.N i) → ℝ) (ξ : HsHead s (hSeq i)) : HsOp s (hSeq i) :=
  ∫ uv, (∫ V, (∫ fld, sampleFullFourCycleDeriv1 hl h₀ P (wSpec (2 ^ L.N i))
        (effJ0_pos hl c L i) (effJ_pos hl c L i)
        (selectedMbar lam) (factoryHaarTol L.N i) (factoryOccTol L.N i)
        (effMeanCount hl c L i) (effQ0 hl c L i) s (hSeq i) A_star G_star (X, uv) V fld ξ
      ∂fieldMeasure (2 ^ L.N i))
    ∂Joint.joint (FibreOf (jointSlot (2 ^ L.N i) (effJ0 hl c L i) (effJ hl c L i)
      (effJ0_pos hl c L i) (effJ_pos hl c L i) uv.2)))
  ∂effInnerMeasure hl c L i

def condFullFourCycleDeriv2 {lam b₀ c : ℝ} (hl : 0 < lam) (h₀ : 0 < b₀)
    (P : ℕ → ℝ → ℝ → ℝ) (wSpec : ∀ D : ℕ, (Fin D → ℝ) → Fin D → ℝ)
    (L : ComplexLaboratory lam) (s : ℕ) (hSeq : ℕ → ℕ) (A_star G_star : ℝ) (i : ℕ)
    (X : Fin (2 ^ L.N i) → ℝ) (ξ : HsHead s (hSeq i)) : HsHead s (hSeq i) →L[ℝ] HsOp s (hSeq i) :=
  ∫ uv, (∫ V, (∫ fld, sampleFullFourCycleDeriv2 hl h₀ P (wSpec (2 ^ L.N i))
        (effJ0_pos hl c L i) (effJ_pos hl c L i)
        (selectedMbar lam) (factoryHaarTol L.N i) (factoryOccTol L.N i)
        (effMeanCount hl c L i) (effQ0 hl c L i) s (hSeq i) A_star G_star (X, uv) V fld ξ
      ∂fieldMeasure (2 ^ L.N i))
    ∂Joint.joint (FibreOf (jointSlot (2 ^ L.N i) (effJ0 hl c L i) (effJ hl c L i)
      (effJ0_pos hl c L i) (effJ_pos hl c L i) uv.2)))
  ∂effInnerMeasure hl c L i

/-- Complete physical centered mean map `F_D^full(ξ) = E[g_D^full(X, ξ)] - m_h - D⁻² c_target`. -/
def physFullMeanMap {lam b₀ c : ℝ} (hl : 0 < lam) (h₀ : 0 < b₀)
    (P : ℕ → ℝ → ℝ → ℝ) (wSpec : ∀ D : ℕ, (Fin D → ℝ) → Fin D → ℝ)
    (L : ComplexLaboratory lam) (s : ℕ) (hSeq : ℕ → ℕ) (A_star G_star : ℝ)
    (c_target : ∀ i, HsHead s (hSeq i)) (i : ℕ) (ξ : HsHead s (hSeq i)) : HsHead s (hSeq i) :=
  (∫ w, (∫ V, (∫ fld, sampleFullFourCycle hl h₀ P (wSpec (2 ^ L.N i))
        (effJ0_pos hl c L i) (effJ_pos hl c L i)
        (selectedMbar lam) (factoryHaarTol L.N i) (factoryOccTol L.N i)
        (effMeanCount hl c L i) (effQ0 hl c L i) s (hSeq i) A_star G_star w V fld ξ
      ∂fieldMeasure (2 ^ L.N i))
    ∂Joint.joint (FibreOf (jointSlot (2 ^ L.N i) (effJ0 hl c L i) (effJ hl c L i)
      (effJ0_pos hl c L i) (effJ_pos hl c L i) w.2.2)))
    ∂effFactoryMeasure hl c L i) -
  (HsHead.toSubEquiv s (hSeq i)).symm (nativeFourCycleTarget hl (hSeq i) 0) -
  (((2 ^ L.N i : ℕ) : ℝ)⁻¹ ^ 2) • c_target i

def physFullMeanMapDeriv1 {lam b₀ c : ℝ} (hl : 0 < lam) (h₀ : 0 < b₀)
    (P : ℕ → ℝ → ℝ → ℝ) (wSpec : ∀ D : ℕ, (Fin D → ℝ) → Fin D → ℝ)
    (L : ComplexLaboratory lam) (s : ℕ) (hSeq : ℕ → ℕ) (A_star G_star : ℝ) (i : ℕ)
    (ξ : HsHead s (hSeq i)) : HsOp s (hSeq i) :=
  ∫ w, (∫ V, (∫ fld, sampleFullFourCycleDeriv1 hl h₀ P (wSpec (2 ^ L.N i))
        (effJ0_pos hl c L i) (effJ_pos hl c L i)
        (selectedMbar lam) (factoryHaarTol L.N i) (factoryOccTol L.N i)
        (effMeanCount hl c L i) (effQ0 hl c L i) s (hSeq i) A_star G_star w V fld ξ
      ∂fieldMeasure (2 ^ L.N i))
    ∂Joint.joint (FibreOf (jointSlot (2 ^ L.N i) (effJ0 hl c L i) (effJ hl c L i)
      (effJ0_pos hl c L i) (effJ_pos hl c L i) w.2.2)))
    ∂effFactoryMeasure hl c L i

def physFullMeanMapDeriv2 {lam b₀ c : ℝ} (hl : 0 < lam) (h₀ : 0 < b₀)
    (P : ℕ → ℝ → ℝ → ℝ) (wSpec : ∀ D : ℕ, (Fin D → ℝ) → Fin D → ℝ)
    (L : ComplexLaboratory lam) (s : ℕ) (hSeq : ℕ → ℕ) (A_star G_star : ℝ) (i : ℕ)
    (ξ : HsHead s (hSeq i)) : HsHead s (hSeq i) →L[ℝ] HsOp s (hSeq i) :=
  ∫ w, (∫ V, (∫ fld, sampleFullFourCycleDeriv2 hl h₀ P (wSpec (2 ^ L.N i))
        (effJ0_pos hl c L i) (effJ_pos hl c L i)
        (selectedMbar lam) (factoryHaarTol L.N i) (factoryOccTol L.N i)
        (effMeanCount hl c L i) (effQ0 hl c L i) s (hSeq i) A_star G_star w V fld ξ
      ∂fieldMeasure (2 ^ L.N i))
    ∂Joint.joint (FibreOf (jointSlot (2 ^ L.N i) (effJ0 hl c L i) (effJ hl c L i)
      (effJ0_pos hl c L i) (effJ_pos hl c L i) w.2.2)))
    ∂effFactoryMeasure hl c L i

/-- Exact target translation identity (Finding C): `physFullMeanMap c_target ξ = physFullMeanMap 0 ξ - D⁻² • c_target`. -/
theorem physFullMeanMap_eq_zero_target_sub {lam b₀ c : ℝ} (hl : 0 < lam) (h₀ : 0 < b₀)
    (P : ℕ → ℝ → ℝ → ℝ) (wSpec : ∀ D : ℕ, (Fin D → ℝ) → Fin D → ℝ)
    (L : ComplexLaboratory lam) (s : ℕ) (hSeq : ℕ → ℕ) (A_star G_star : ℝ)
    (c_target : ∀ i, HsHead s (hSeq i)) (i : ℕ) (ξ : HsHead s (hSeq i)) :
    physFullMeanMap (c := c) hl h₀ P wSpec L s hSeq A_star G_star c_target i ξ =
      physFullMeanMap (c := c) hl h₀ P wSpec L s hSeq A_star G_star (fun _ => 0) i ξ -
        (((2 ^ L.N i : ℕ) : ℝ)⁻¹ ^ 2) • c_target i := by
  unfold physFullMeanMap; simp only [smul_zero, sub_zero]

/-! #### Joint Measurability for Arbitrary Measurable Raw-Dependent `X ↦ ξ(X)` -/

/-- Joint measurability of `pairAmp` on ANY measurable space `W`. -/
theorem pairAmp_measurable {lam b₀ : ℝ} (hl : 0 < lam) (h₀ : 0 < b₀)
    (P : ℕ → ℝ → ℝ → ℝ) (hP : ∀ n, Measurable (Function.uncurry (P n)))
    {D : ℕ} {W : Type*} [MeasurableSpace W]
    {raw chart : W → Fin D → ℝ} {Z_pair : W → Fin D × Fin D → ℝ}
    (hr : Measurable raw) (hy : Measurable chart) (hz : Measurable Z_pair) (p q : Fin D) :
    Measurable fun w => pairAmp hl h₀ P (raw w) (chart w) (Z_pair w) p q := by
  have ha : Measurable fun w => nativeLocations (chart w) := measurable_pi_lambda _ fun k =>
    ((measurable_pi_apply k.1).comp hy).prodMk ((measurable_pi_apply k.2).comp hy)
  have he := wind_raw_meas hl hr hy b₀ p q
  have hf : Measurable fun w => P (pairHead D) (chart w p) (chart w q) :=
    (hP _).comp (((measurable_pi_apply p).comp hy).prodMk ((measurable_pi_apply q).comp hy))
  have hv := sample_variance_meas hl h₀ ha (p, q)
  have hn := (sample_meas hl h₀ ha (p, q)).comp (measurable_id.prodMk hz)
  dsimp only [Function.comp_def, id_eq] at hn
  unfold pairAmp
  exact ((hf.div_const _).exp.mul ((measurable_const.add (hv.div_const _)).sqrt.inv)).mul
    ((measurable_const.add he).add (hn.div_const _))

/-- Joint measurability of `sampleFullFourCycle` at each fixed `perm` for ANY measurable raw-dependent `X ↦ ξ(X)`. -/
theorem sampleFullFourCycle_measurable_at_perm {lam b₀ : ℝ} (hl : 0 < lam) (h₀ : 0 < b₀)
    (P : ℕ → ℝ → ℝ → ℝ) (hP : ∀ n, Measurable (Function.uncurry (P n)))
    {d : ℕ} (wSpec : (Fin (2 ^ d) → ℝ) → Fin (2 ^ d) → ℝ) (hwSpec : Measurable wSpec)
    {J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J)
    (Mbar εH εOcc : ℝ) (nBar : Fin J₀ × Fin J → ℝ)
    (Q₀ : Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ)
    (s h : ℕ) (A_star G_star : ℝ)
    (ξ : (Fin (2 ^ d) → ℝ) → HsHead s h) (hξ : Measurable ξ)
    (perm : Equiv.Perm (Fin (2 ^ d))) :
    Measurable fun p : (((Fin (2 ^ d) → ℝ) × (Fin J₀ → Matrix.unitaryGroup (Fin (2 ^ d / J₀)) ℂ)) ×
        Joint.Frames (FibreOf (jointSlot (2 ^ d) J₀ J hJ₀ hJ perm))) × FieldSpace (2 ^ d) =>
      sampleFullFourCycle hl h₀ P wSpec hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star
        (p.1.1.1, p.1.1.2, perm) p.1.2 p.2 (ξ p.1.1.1) := by
  let sl := jointSlot (2 ^ d) J₀ J hJ₀ hJ perm
  let W := (((Fin (2 ^ d) → ℝ) × (Fin J₀ → Matrix.unitaryGroup (Fin (2 ^ d / J₀)) ℂ)) ×
    Joint.Frames (FibreOf sl)) × FieldSpace (2 ^ d)
  have hX : Measurable (fun p : W => p.1.1.1) := measurable_fst.comp (measurable_fst.comp measurable_fst)
  have hU0 : Measurable (fun p : W => p.1.1.2) := measurable_snd.comp (measurable_fst.comp measurable_fst)
  have hV : Measurable (fun p : W => p.1.2) := measurable_snd.comp measurable_fst
  have hZp : Measurable (fun p : W => p.2.1) := measurable_fst.comp measurable_snd
  have hZd : Measurable (fun p : W => p.2.2.1) :=
    measurable_fst.comp (measurable_snd.comp measurable_snd)
  have hζ : Measurable (fun p : W => p.2.2.2) :=
    measurable_snd.comp (measurable_snd.comp measurable_snd)
  have hw_meas : Measurable (fun p : W => wSpec p.1.1.1) := hwSpec.comp hX
  have hξ_val : Measurable (fun X => (ξ X).toSub.val) :=
    (LinearMap.toContinuousLinearMap ((HermCyclicHead h).subtype.comp (HsHead.toSubEquiv s h).toLinearMap)).continuous.measurable.comp hξ
  let Qp (p : W) := permChartMatrix hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star
    (fun X => (ξ X).toSub.val) (p.1.1.1, p.1.1.2, perm)
  let Bp (p : W) := fullPhysMat hl h₀ P (Nat.two_pow_pos d) sl p.1.1.1 (wSpec p.1.1.1)
    p.1.2 p.2.1 p.2.2.1 p.2.2.2 (Qp p)
  have hQ : Measurable Qp :=
    (permChartMatrix_measurable hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star
      (fun X => (ξ X).toSub.val) hξ_val).comp (hX.prodMk (hU0.prodMk measurable_const))
  have hQ_ent : ∀ i j, Measurable (fun p : W => Qp p i j) := fun i j => by
    have hcent : Continuous (fun M : Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ => M i j) :=
      (continuous_apply j).comp (continuous_apply i)
    exact hcent.measurable.comp hQ
  have hV_ent : ∀ i j, Measurable (fun p : W => blockFrameUnitary sl p.1.2 i j) := fun i j => by
    unfold blockFrameUnitary unblocks; simp only [Matrix.submatrix_apply, rankEquiv_symm_eq]
    split_ifs with h1
    · let ri : FibreOf sl (sl i) := ⟨i, rfl⟩
      let rj : FibreOf sl (sl i) := h1 ▸ (⟨j, rfl⟩ : FibreOf sl (sl j))
      have hcent : Continuous (fun M : Matrix (FibreOf sl (sl i)) (FibreOf sl (sl i)) ℂ => M ri rj) :=
        (continuous_apply rj).comp (continuous_apply ri)
      exact (hcent.comp (continuous_subtype_val.comp (continuous_apply (sl i)))).measurable.comp hV
    · exact measurable_const
  have hB_ent : ∀ i j, Measurable (fun p : W => Bp p i j) := fun i j => by
    have hconj : Measurable (fun p : W => blockFrameConj sl p.1.2 (Qp p) i j) := by
      unfold blockFrameConj; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
      exact Finset.measurable_sum _ fun k _ =>
        (Finset.measurable_sum _ fun r _ => (hV_ent i r).mul (hQ_ent r k)).mul
          (continuous_star.measurable.comp (hV_ent j k))
    have hlin : Measurable (fun p : W => fullPhysLin hl h₀ P sl p.1.1.1 (wSpec p.1.1.1) p.1.2 p.2.1 (Qp p) i j) := by
      unfold fullPhysLin offDiagMat
      refine (Complex.continuous_ofReal.measurable.comp (pairAmp_measurable hl h₀ P hP hX hw_meas hZp i j)).mul ?_
      by_cases hij : i = j <;> simp only [hij, ↓reduceIte]
      · exact measurable_const
      · exact hconj
    have hdiag : Measurable (fun p : W => fullDiagMat hl h₀ (Nat.two_pow_pos d) p.2.2.1 i j) := by
      unfold fullDiagMat; simp only [Matrix.diagonal_apply]
      split_ifs
      · refine Complex.continuous_ofReal.measurable.comp (Measurable.div_const ?_ _)
        unfold SoftClock.draw
        exact Finset.measurable_sum _ fun k _ => measurable_const.mul ((measurable_pi_apply k).comp hZd)
      · exact measurable_const
    dsimp only [Bp]; unfold fullPhysMat fullPhysConst
    refine hlin.add (hdiag.add ?_)
    by_cases hij : i = j <;> simp only [hij, ↓reduceIte]
    · exact measurable_const
    · exact Complex.continuous_ofReal.measurable.comp ((measurable_const.mul hζ).div
        (Real.continuous_sqrt.measurable.comp (mehler_meas hl ((measurable_pi_apply i).comp hw_meas)
          ((measurable_pi_apply j).comp hw_meas))))
  let projCLM : (HeadIdx4 h → ℂ) →L[ℝ] HsHead s h :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v => (HsHead.toSubEquiv s h).symm ⟨hermCyclicProj h v, hermCyclicProj_mem h v⟩
        map_add' := fun u v => by ext1; ext1; exact map_add (hermCyclicProj h) u v
        map_smul' := fun c u => by ext1; ext1; exact map_smul (hermCyclicProj h) c u }
  have hmeas_coord : Measurable (fun p : W => fun m : HeadIdx4 h =>
      polyFourCycleCoord4 lam (wSpec p.1.1.1) (Bp p) (Bp p) (Bp p) (Bp p) m) := by
    refine measurable_pi_lambda _ fun m => ?_
    unfold polyFourCycleCoord4
    refine measurable_const.mul (Finset.measurable_sum _ fun a _ => Finset.measurable_sum _ fun b _ =>
      Finset.measurable_sum _ fun c _ => Finset.measurable_sum _ fun e _ => ?_)
    have hG : ∀ u v : Fin (2 ^ d), Measurable (fun p : W => ((nativeGKernel lam (wSpec p.1.1.1 u) (wSpec p.1.1.1 v) : ℝ) : ℂ)) :=
      fun u v => Complex.continuous_ofReal.measurable.comp
        (Real.continuous_sqrt.measurable.comp (mehler_meas hl ((measurable_pi_apply u).comp hw_meas)
          ((measurable_pi_apply v).comp hw_meas)))
    have hT : Measurable (fun p : W => polyProfileTensor lam (wSpec p.1.1.1) (Pi.single m (1 : ℂ)) a b c e) := by
      unfold polyProfileTensor physicalEdgeTensor polyProfileVal
      refine ((((hG a b).mul (hG b c)).mul (hG c e)).mul (hG e a)).mul
        (Finset.measurable_sum _ fun k _ => measurable_const.mul (Complex.continuous_ofReal.measurable.comp ?_))
      exact ((((continuous_orthoQHermitePoly lam (k.val 0)).measurable.comp ((measurable_pi_apply a).comp hw_meas)).mul
        ((continuous_orthoQHermitePoly lam (k.val 1)).measurable.comp ((measurable_pi_apply b).comp hw_meas))).mul
        ((continuous_orthoQHermitePoly lam (k.val 2)).measurable.comp ((measurable_pi_apply c).comp hw_meas))).mul
        ((continuous_orthoQHermitePoly lam (k.val 3)).measurable.comp ((measurable_pi_apply e).comp hw_meas))
    exact (((hT.mul (hB_ent b a)).mul (hB_ent c b)).mul (hB_ent e c)).mul (hB_ent a e)
  have hfun_eq : (fun p : W => sampleFullFourCycle hl h₀ P wSpec hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star
        (p.1.1.1, p.1.1.2, perm) p.1.2 p.2 (ξ p.1.1.1)) =
      fun p : W => projCLM (fun m => polyFourCycleCoord4 lam (wSpec p.1.1.1) (Bp p) (Bp p) (Bp p) (Bp p) m) := by
    funext p; unfold sampleFullFourCycle polyFourCycleObs4; rfl
  rw [hfun_eq]
  exact projCLM.continuous.measurable.comp hmeas_coord

private theorem measurable_perm_curry {α₁ α₂ β : Type*}
    [MeasurableSpace α₁] [MeasurableSpace α₂] [MeasurableSpace β]
    {D : ℕ} (G : α₁ × α₂ × Equiv.Perm (Fin D) → β)
    (hG : ∀ perm, Measurable (fun xu : α₁ × α₂ => G (xu.1, xu.2, perm))) :
    Measurable G := by
  have hm : Measurable (fun q : (α₁ × α₂) × Equiv.Perm (Fin D) => G (q.1.1, q.1.2, q.2)) :=
    measurable_from_prod_countable_left hG
  exact hm.comp ((measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
    (measurable_snd.comp measurable_snd))

private theorem measurable_double_integral {α γ δ E : Type*}
    [MeasurableSpace α] [MeasurableSpace γ] [MeasurableSpace δ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (ν₁ : Measure γ) [SFinite ν₁] (ν₂ : Measure δ) [SFinite ν₂]
    (f : (α × γ) × δ → E) (hf : Measurable f) :
    Measurable fun x : α => ∫ v, (∫ z, f ((x, v), z) ∂ν₂) ∂ν₁ :=
  ((hf.stronglyMeasurable.integral_prod_right' (ν := ν₂)).integral_prod_right' (ν := ν₁)).measurable

/-- `(V, fld)`-averaged physical four-cycle observable at a factory sample `w` and parameter `ξ`. -/
def avgFullFourCycle {lam b₀ : ℝ} (hl : 0 < lam) (h₀ : 0 < b₀)
    (P : ℕ → ℝ → ℝ → ℝ) {d : ℕ} (wSpec : (Fin (2 ^ d) → ℝ) → Fin (2 ^ d) → ℝ)
    {J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J)
    (Mbar εH εOcc : ℝ) (nBar : Fin J₀ × Fin J → ℝ)
    (Q₀ : Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ)
    (s h : ℕ) (A_star G_star : ℝ)
    (w : FactorySpace (2 ^ d) J₀) (ξ : HsHead s h) : HsHead s h :=
  ∫ V, (∫ fld, sampleFullFourCycle hl h₀ P wSpec hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star
      w V fld ξ ∂fieldMeasure (2 ^ d))
    ∂Joint.joint (FibreOf (jointSlot (2 ^ d) J₀ J hJ₀ hJ w.2.2))

theorem avgFullFourCycle_measurable_at_perm {lam b₀ : ℝ} (hl : 0 < lam) (h₀ : 0 < b₀)
    (P : ℕ → ℝ → ℝ → ℝ) (hP : ∀ n, Measurable (Function.uncurry (P n)))
    {d : ℕ} (wSpec : (Fin (2 ^ d) → ℝ) → Fin (2 ^ d) → ℝ) (hwSpec : Measurable wSpec)
    {J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J)
    (Mbar εH εOcc : ℝ) (nBar : Fin J₀ × Fin J → ℝ)
    (Q₀ : Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ)
    (s h : ℕ) (A_star G_star : ℝ)
    (ξ : (Fin (2 ^ d) → ℝ) → HsHead s h) (hξ : Measurable ξ)
    (perm : Equiv.Perm (Fin (2 ^ d))) :
    Measurable fun xu : (Fin (2 ^ d) → ℝ) × (Fin J₀ → Matrix.unitaryGroup (Fin (2 ^ d / J₀)) ℂ) =>
      avgFullFourCycle hl h₀ P wSpec hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star
        (xu.1, xu.2, perm) (ξ xu.1) := by
  haveI : IsProbabilityMeasure (fieldMeasure (2 ^ d)) := fieldMeasure_isProbability (2 ^ d)
  haveI : IsProbabilityMeasure (Joint.joint (FibreOf (jointSlot (2 ^ d) J₀ J hJ₀ hJ perm))) := by
    unfold Joint.joint; exact Measure.pi.instIsProbabilityMeasure _
  exact measurable_double_integral
    (Joint.joint (FibreOf (jointSlot (2 ^ d) J₀ J hJ₀ hJ perm)))
    (fieldMeasure (2 ^ d)) _
    (sampleFullFourCycle_measurable_at_perm hl h₀ P hP wSpec hwSpec hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star ξ hξ perm)

/-- Joint measurability of the `(V, fld)`-averaged integrand on `FactorySpace` for ANY measurable `X ↦ ξ(X)`. -/
theorem sampleFullFourCycle_joint_measurable_rawDep {lam b₀ : ℝ} (hl : 0 < lam) (h₀ : 0 < b₀)
    (P : ℕ → ℝ → ℝ → ℝ) (hP : ∀ n, Measurable (Function.uncurry (P n)))
    {d : ℕ} (wSpec : (Fin (2 ^ d) → ℝ) → Fin (2 ^ d) → ℝ) (hwSpec : Measurable wSpec)
    {J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J)
    (Mbar εH εOcc : ℝ) (nBar : Fin J₀ × Fin J → ℝ)
    (Q₀ : Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ)
    (s h : ℕ) (A_star G_star : ℝ)
    (ξ : (Fin (2 ^ d) → ℝ) → HsHead s h) (hξ : Measurable ξ) :
    Measurable fun w : FactorySpace (2 ^ d) J₀ =>
      avgFullFourCycle hl h₀ P wSpec hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star w (ξ w.1) := by
  exact measurable_perm_curry
    (fun w : FactorySpace (2 ^ d) J₀ =>
      avgFullFourCycle hl h₀ P wSpec hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star w (ξ w.1))
    (avgFullFourCycle_measurable_at_perm hl h₀ P hP wSpec hwSpec hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star ξ hξ)

/-! #### Field Sign-Symmetry, Gaussian Moments, and Product-Law Fubini -/

theorem softBohrUniform_ae_mem_Icc : ∀ᵐ ζ ∂softBohrUniform, ζ ∈ Set.Icc (1 : ℝ) 2 :=
  ae_restrict_mem measurableSet_Icc

theorem iid_map_neg (I : Type*) [Fintype I] :
    (SoftClock.iid I).map (fun z => -z) = SoftClock.iid I := by
  have h1 : (gaussianReal 0 1).map (fun x : ℝ => -x) = gaussianReal 0 1 := by
    have := gaussianReal_map_neg (μ := (0 : ℝ)) (v := (1 : ℝ≥0))
    simpa using this
  have hpi : (fun z : I → ℝ => -z) = fun z i => -z i := rfl
  unfold SoftClock.iid; rw [hpi, Measure.pi_map_pi (fun _ => measurable_neg.aemeasurable)]
  simp only [h1]

theorem integral_iid_odd_eq_zero {I : Type*} [Fintype I] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : (I → ℝ) → E) (hf_odd : ∀ z, f (-z) = -f z) :
    ∫ z, f z ∂SoftClock.iid I = 0 := by
  by_cases hm : AEStronglyMeasurable f (SoftClock.iid I)
  · have hneg : ∫ z, f z ∂SoftClock.iid I = -(∫ z, f z ∂SoftClock.iid I) := by
      conv_lhs => rw [← iid_map_neg I]
      rw [integral_map measurable_neg.aemeasurable (by rwa [iid_map_neg])]
      simp only [hf_odd, integral_neg]
    have h2 : (2 : ℝ) • ∫ z, f z ∂SoftClock.iid I = 0 := by
      rw [two_smul]; conv_lhs => rhs; rw [hneg]
      exact add_neg_cancel _
    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
  · exact integral_undef (fun hi => hm hi.aestronglyMeasurable)

theorem avgFullFourCycle_fubini_rawDep {lam b₀ c : ℝ} (hl : 0 < lam) (h₀ : 0 < b₀)
    (P : ℕ → ℝ → ℝ → ℝ) (wSpec : ∀ D : ℕ, (Fin D → ℝ) → Fin D → ℝ)
    (L : ComplexLaboratory lam) (s : ℕ) (hSeq : ℕ → ℕ) (A_star G_star : ℝ)
    {i : ℕ} (hN1 : 1 ≤ L.N i) (ξ : (Fin (2 ^ L.N i) → ℝ) → HsHead s (hSeq i))
    (hint : Integrable (fun w => avgFullFourCycle hl h₀ P (wSpec (2 ^ L.N i))
      (effJ0_pos hl c L i) (effJ_pos hl c L i)
      (selectedMbar lam) (factoryHaarTol L.N i) (factoryOccTol L.N i)
      (effMeanCount hl c L i) (effQ0 hl c L i) s (hSeq i) A_star G_star w (ξ w.1))
      (effFactoryMeasure hl c L i)) :
    (∫ w, avgFullFourCycle hl h₀ P (wSpec (2 ^ L.N i))
        (effJ0_pos hl c L i) (effJ_pos hl c L i)
        (selectedMbar lam) (factoryHaarTol L.N i) (factoryOccTol L.N i)
        (effMeanCount hl c L i) (effQ0 hl c L i) s (hSeq i) A_star G_star w (ξ w.1)
      ∂effFactoryMeasure hl c L i) =
    ∫ X, condFullFourCycle (c := c) hl h₀ P wSpec L s hSeq A_star G_star i X (ξ X)
      ∂law lam (2 ^ L.N i) := by
  haveI : IsProbabilityMeasure (effInnerMeasure hl c L i) := effInnerMeasure_isProbability hl c L i
  have hD2 : 2 ≤ 2 ^ L.N i := calc 2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ L.N i := Nat.pow_le_pow_right (by norm_num) hN1
  haveI : IsProbabilityMeasure (law lam (2 ^ L.N i)) := WallInverse.probability hl hD2
  rw [effFactoryMeasure_eq_prod] at hint ⊢
  exact MeasureTheory.integral_prod _ hint

theorem physFullMeanMap_eq_integral_cond {lam b₀ c : ℝ} (hl : 0 < lam) (h₀ : 0 < b₀)
    (P : ℕ → ℝ → ℝ → ℝ) (wSpec : ∀ D : ℕ, (Fin D → ℝ) → Fin D → ℝ)
    (L : ComplexLaboratory lam) (s : ℕ) (hSeq : ℕ → ℕ) (A_star G_star : ℝ)
    (c_target : ∀ i, HsHead s (hSeq i)) {i : ℕ} (hN1 : 1 ≤ L.N i) (ξ : HsHead s (hSeq i))
    (hint : Integrable (fun w => avgFullFourCycle hl h₀ P (wSpec (2 ^ L.N i))
      (effJ0_pos hl c L i) (effJ_pos hl c L i)
      (selectedMbar lam) (factoryHaarTol L.N i) (factoryOccTol L.N i)
      (effMeanCount hl c L i) (effQ0 hl c L i) s (hSeq i) A_star G_star w ξ)
      (effFactoryMeasure hl c L i)) :
    physFullMeanMap (c := c) hl h₀ P wSpec L s hSeq A_star G_star c_target i ξ =
      (∫ X, condFullFourCycle (c := c) hl h₀ P wSpec L s hSeq A_star G_star i X ξ ∂law lam (2 ^ L.N i)) -
        (HsHead.toSubEquiv s (hSeq i)).symm (nativeFourCycleTarget hl (hSeq i) 0) -
        (((2 ^ L.N i : ℕ) : ℝ)⁻¹ ^ 2) • c_target i := by
  unfold physFullMeanMap
  refine congrArg (fun t => t -
    (HsHead.toSubEquiv s (hSeq i)).symm (nativeFourCycleTarget hl (hSeq i) 0) -
    (((2 ^ L.N i : ℕ) : ℝ)⁻¹ ^ 2) • c_target i) ?_
  exact avgFullFourCycle_fubini_rawDep hl h₀ P wSpec L s hSeq A_star G_star hN1 (fun _ => ξ) hint

end FullConditionalObservable

end SixBirdsBH.Replica.Gravitational.WallChart
