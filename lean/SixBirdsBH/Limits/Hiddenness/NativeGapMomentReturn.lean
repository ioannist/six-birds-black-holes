import SixBirdsBH.Limits.Hiddenness.CriticalMomentReturn
import SixBirdsBH.Replica.Scrambling.GaussianFrames

/-! Comparison-set-to-native-alphabet spectral gap transfer at arbitrary moment order `h`,
exact `4s`-copy padded swap-observable centered `2s`-th purity moment transfer uniformly
over fixed retained suffixes, and conditional finite returns into `NativeHighMomentTail`
and `CriticalMomentReturn` on the actual `nativeHistoryLaw`.

This kernel-proves Steps 2 and 4 of `app_d.tex:88-137` (`prop:iid`) and wires them into
conditional finite returns for Steps 5 and 6 (using the exact nearest-up half-bin cutoff
from `NativeBinReturn`), keeping the published comparison-set spectral gap
(Brandão–Harrow–Horodecki), the Haar centered purity moment bounds, the per-cell/gap
budget clearances, and the asymptotic choice of `L(n)` and scalar limits (`F_n → 0`,
critical rates) explicit outside this module. -/

noncomputable section
open scoped BigOperators Matrix Kronecker RealInnerProductSpace ENNReal
open MeasureTheory

namespace SixBirdsBH.Limits.Hiddenness.NativeGapMomentReturn

attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 300000

open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Prediction SixBirdsBH.Recovery
open SixBirdsBH.Limits.NativeWordSource SixBirdsBH.Limits.NativeMomentContraction
open SixBirdsBH.Limits.NativeMomentRepresentation SixBirdsBH.Limits.NativeMomentPurity
open SixBirdsBH.Limits.NativeMomentNorms SixBirdsBH.Limits.Hiddenness.NativeRows
open SixBirdsBH.Limits.Hiddenness.NativeBinReturn SixBirdsBH.Limits.Hiddenness.NativeWindowReturn
open SixBirdsBH.Limits.Hiddenness.NativeHighMomentTail SixBirdsBH.Limits.Hiddenness.CriticalMagnitude
open SixBirdsBH.Limits.Hiddenness.CriticalMomentReturn
open SixBirdsBH.Limits.EarlyClassical (eventMass)
open SixBirdsBH.Replica.Scrambling

local instance nativeGapMatrixMeasurable {I : Type*} [Fintype I] [DecidableEq I] :
    MeasurableSpace (CMatrix I I) := borel _
local instance nativeGapMatrixBorel {I : Type*} [Fintype I] [DecidableEq I] :
    BorelSpace (CMatrix I I) := ⟨rfl⟩
local instance nativeGapUnitaryCompact {I : Type*} [Fintype I] [DecidableEq I] :
    CompactSpace (Matrix.unitaryGroup I ℂ) := matrixUnitary_compact
local instance nativeGapFrameHaarProb {I : Type*} [Fintype I] [DecidableEq I] :
    IsProbabilityMeasure (frameHaar (I := I)) := isProbabilityMeasure_frameHaar
local instance nativeGapFrameHaarIsHaar {I : Type*} [Fintype I] [DecidableEq I] :
    Measure.IsHaarMeasure (frameHaar (I := I)) := by
  unfold frameHaar; infer_instance

section VarianceIdentity

variable {ι E : Type*} [Fintype ι] [Nonempty ι]
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Exact double-sum variance identity for any finite family of linear isometries,
requiring no symmetry of the uniform average `average A`. -/
theorem double_sum_deviation_sq (A : ι → E ≃ₗᵢ[ℝ] E) (v : E) :
    (∑ i : ι, ∑ j : ι, ‖A i v - A j v‖ ^ 2) =
      2 * (Fintype.card ι : ℝ) ^ 2 * (‖v‖ ^ 2 - ‖average A v‖ ^ 2) := by
  let m := average A v
  let x : ι → E := fun i => A i v - m
  have hxsum : (∑ i : ι, x i) = 0 := by
    simp only [x, Finset.sum_sub_distrib, sum_eq_card_smul_average, Finset.sum_const,
      Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ, m, sub_self]
  have hpair (i j : ι) :
      ‖A i v - A j v‖ ^ 2 = ‖x i‖ ^ 2 + ‖x j‖ ^ 2 - 2 * inner ℝ (x i) (x j) := by
    have hsub : A i v - A j v = x i - x j := by simp [x]
    rw [hsub, norm_sub_sq_real]
    ring
  simp_rw [hpair]
  have hcross : (∑ i : ι, ∑ j : ι, inner ℝ (x i) (x j)) = 0 := by
    simp_rw [← inner_sum, hxsum, inner_zero_right, Finset.sum_const_zero]
  have h1 : (∑ i : ι, ∑ j : ι, (‖x i‖ ^ 2 + ‖x j‖ ^ 2 - 2 * inner ℝ (x i) (x j))) =
      (Fintype.card ι : ℝ) * (∑ i : ι, ‖x i‖ ^ 2) +
        (Fintype.card ι : ℝ) * (∑ j : ι, ‖x j‖ ^ 2) -
        2 * (∑ i : ι, ∑ j : ι, inner ℝ (x i) (x j)) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
  rw [h1, hcross]
  have hdev : (∑ i : ι, ‖x i‖ ^ 2) = (Fintype.card ι : ℝ) * (‖v‖ ^ 2 - ‖m‖ ^ 2) :=
    sum_deviation_sq A v
  rw [hdev]
  ring

/-- For any isometry `T` on a real inner product space, `2 * ⟨v, v - T v⟩ = ‖T v - v‖^2`. -/
theorem two_inner_sub_eq_norm_sq (T : E ≃ₗᵢ[ℝ] E) (v : E) :
    2 * inner ℝ v (v - T v) = ‖T v - v‖ ^ 2 := by
  rw [inner_sub_right, real_inner_self_eq_norm_sq, norm_sub_sq_real, T.norm_map,
    real_inner_comm (T v) v]
  ring

omit [InnerProductSpace ℝ E] in
/-- Abstract triple-row comparison bound: if `x, s, t` are distinct indices in a finite type
and `‖f t - v‖ = ‖f s - f t‖`, then `‖f x - v‖^2 ≤ ∑ a, ∑ b, ‖f a - f b‖^2`. -/
theorem double_sum_nonST_bound {α : Type*} [Fintype α] [DecidableEq α]
    (f : α → E) (x s t : α) (hxS : x ≠ s) (hxT : x ≠ t) (hsT : s ≠ t) (v : E)
    (hanchor : ‖f t - v‖ = ‖f s - f t‖) :
    ‖f x - v‖ ^ 2 ≤ ∑ a : α, ∑ b : α, ‖f a - f b‖ ^ 2 := by
  have htri : ‖f x - v‖ ≤ ‖f x - f t‖ + ‖f t - v‖ := by
    simpa [sub_add_sub_cancel] using norm_add_le (f x - f t) (f t - v)
  rw [hanchor] at htri
  have hsq : ‖f x - v‖ ^ 2 ≤ 2 * ‖f x - f t‖ ^ 2 + 2 * ‖f s - f t‖ ^ 2 := by
    have hnn := norm_nonneg (f x - v)
    nlinarith [sq_nonneg (‖f x - f t‖ - ‖f s - f t‖)]
  have hrow_x : ‖f x - f t‖ ^ 2 ≤ ∑ b : α, ‖f x - f b‖ ^ 2 :=
    Finset.single_le_sum (f := fun b : α => ‖f x - f b‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ t)
  have hrow_s : ‖f s - f t‖ ^ 2 ≤ ∑ b : α, ‖f s - f b‖ ^ 2 :=
    Finset.single_le_sum (f := fun b : α => ‖f s - f b‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ t)
  have hrow_t : ‖f x - f t‖ ^ 2 + ‖f s - f t‖ ^ 2 ≤ ∑ b : α, ‖f t - f b‖ ^ 2 := by
    have hsum := Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun b : α => ‖f t - f b‖ ^ 2)
      (Finset.subset_univ ({x, s} : Finset α))
      (fun _ _ _ => sq_nonneg _)
    rw [Finset.sum_pair hxS, norm_sub_rev (f t) (f x), norm_sub_rev (f t) (f s)] at hsum
    exact hsum
  have hsum3 : (∑ b : α, ‖f x - f b‖ ^ 2) + (∑ b : α, ‖f s - f b‖ ^ 2) +
      (∑ b : α, ‖f t - f b‖ ^ 2) ≤ ∑ a : α, ∑ b : α, ‖f a - f b‖ ^ 2 := by
    have h3 := Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun a : α => ∑ b : α, ‖f a - f b‖ ^ 2)
      (Finset.subset_univ ({x, s, t} : Finset α))
      (fun _ _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
    have hnotmem : x ∉ ({s, t} : Finset α) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hxS, hxT⟩
    rw [Finset.sum_insert hnotmem, Finset.sum_pair hsT] at h3
    linarith
  linarith

end VarianceIdentity

section KCopyAction

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Exact `h`-fold tensor power of a square complex matrix on `Fin h → I`. -/
def tensorPower (h : ℕ) (U : CMatrix I I) : CMatrix (Fin h → I) (Fin h → I) :=
  fun f g => ∏ i : Fin h, U (f i) (g i)

omit [Fintype I] in
theorem tensorPower_one (h : ℕ) :
    tensorPower h (1 : CMatrix I I) = 1 := by
  ext f g
  simp only [tensorPower, Matrix.one_apply]
  by_cases hfg : f = g
  · subst hfg; simp
  · rw [if_neg hfg]
    have hex : ∃ i : Fin h, f i ≠ g i := by
      by_contra hall
      push_neg at hall
      exact hfg (funext hall)
    rcases hex with ⟨i, hi⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

omit [Fintype I] [DecidableEq I] in
theorem tensorPower_conjTranspose (h : ℕ) (U : CMatrix I I) :
    (tensorPower h U)ᴴ = tensorPower h Uᴴ := by
  ext f g
  simp only [tensorPower, Matrix.conjTranspose_apply, star_prod]

omit [DecidableEq I] in
theorem tensorPower_mul (h : ℕ) (U V : CMatrix I I) :
    tensorPower h (U * V) = tensorPower h U * tensorPower h V := by
  ext f g
  simp only [tensorPower, Matrix.mul_apply]
  calc
    (∏ i : Fin h, ∑ k : I, U (f i) k * V k (g i))
      = ∑ k : Fin h → I, ∏ i : Fin h, (U (f i) (k i) * V (k i) (g i)) :=
          Fintype.prod_sum (fun i k => U (f i) k * V k (g i))
    _ = ∑ k : Fin h → I, (∏ i : Fin h, U (f i) (k i)) * (∏ i : Fin h, V (k i) (g i)) := by
          refine Finset.sum_congr rfl fun k _ => Finset.prod_mul_distrib

omit [Fintype I] [DecidableEq I] in
theorem tensorPower_smul (h : ℕ) (z : ℂ) (U : CMatrix I I) :
    tensorPower h (z • U) = (z ^ h) • tensorPower h U := by
  ext f g
  simp only [tensorPower, Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem tensorPower_isometry (h : ℕ) (U : CMatrix I I) (hU : IsEncoding U) :
    IsEncoding (tensorPower h U) := by
  change (tensorPower h U)ᴴ * tensorPower h U = 1
  rw [tensorPower_conjTranspose, ← tensorPower_mul, hU, tensorPower_one]

/-- Arbitrary-order `h`-copy balanced conjugation on the real Hilbert–Schmidt carrier
`HS.HermitianSpace (Fin h → I)`. -/
def kCopyAction (h : ℕ) (U : CMatrix I I) (hU : IsEncoding U) :
    HS.HermitianSpace (Fin h → I) ≃ₗᵢ[ℝ] HS.HermitianSpace (Fin h → I) :=
  conjugateIsometry (tensorPower h U) (tensorPower_isometry h U hU)

@[simp] theorem toMatrix_kCopyAction (h : ℕ) (U : CMatrix I I) (hU : IsEncoding U)
    (v : HS.HermitianSpace (Fin h → I)) :
    HS.toMatrix (kCopyAction h U hU v) =
      tensorPower h U * HS.toMatrix v * tensorPower h Uᴴ := by
  simp only [kCopyAction, toMatrix_conjugateIsometry, tensorPower_conjTranspose]

theorem kCopyAction_one (h : ℕ) (v : HS.HermitianSpace (Fin h → I)) :
    kCopyAction h (1 : CMatrix I I) (by simp [IsEncoding]) v = v := by
  apply HS.toMatrix_injective
  simp only [toMatrix_kCopyAction, tensorPower_one, Matrix.conjTranspose_one,
    Matrix.one_mul, Matrix.mul_one]

theorem kCopyAction_mul (h : ℕ) (U V : CMatrix I I) (hU : IsEncoding U) (hV : IsEncoding V)
    (v : HS.HermitianSpace (Fin h → I)) :
    kCopyAction h (U * V) (square_isometry_mul U V hU hV) v =
      kCopyAction h U hU (kCopyAction h V hV v) := by
  apply HS.toMatrix_injective
  simp only [toMatrix_kCopyAction, Matrix.conjTranspose_mul, tensorPower_mul, Matrix.mul_assoc]

theorem kCopyAction_symm (h : ℕ) (U : CMatrix I I) (hU : IsEncoding U) :
    (kCopyAction h U hU).symm =
      kCopyAction h Uᴴ (square_isometry_adjoint U hU) := by
  ext v : 1
  apply HS.toMatrix_injective
  simp only [kCopyAction, conjugateIsometry_symm, toMatrix_conjugateIsometry,
    tensorPower_conjTranspose, Matrix.conjTranspose_conjTranspose]

/-- Multiplying a square isometry by a unit-modulus scalar preserves `IsEncoding`. -/
theorem smul_isEncoding (z : ℂ) (hz : ‖z‖ = 1) (U : CMatrix I I) (hU : IsEncoding U) :
    IsEncoding (z • U) := by
  change (z • U)ᴴ * (z • U) = 1
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hU]
  have hzz : star z * z = 1 := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz,
      one_pow, Complex.ofReal_one]
  rw [hzz, one_smul]

/-- Any unit-modulus global phase cancels identically in balanced `h`-copy conjugation. -/
theorem kCopyAction_smul (h : ℕ) (z : ℂ) (hz : ‖z‖ = 1) (U : CMatrix I I) (hU : IsEncoding U)
    (hzU : IsEncoding (z • U)) (v : HS.HermitianSpace (Fin h → I)) :
    kCopyAction h (z • U) hzU v = kCopyAction h U hU v := by
  have hzz : z * star z = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz, one_pow, Complex.ofReal_one]
  have hzh : z ^ h * (star z) ^ h = 1 := by
    rw [← mul_pow, hzz, one_pow]
  apply HS.toMatrix_injective
  simp only [toMatrix_kCopyAction, Matrix.conjTranspose_smul, tensorPower_smul,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [mul_comm ((star z) ^ h) (z ^ h), hzh, one_smul]

theorem kCopyAction_unitary_continuous (h : ℕ) (v : HS.HermitianSpace (Fin h → I)) :
    Continuous (fun U : Matrix.unitaryGroup I ℂ =>
      kCopyAction h U.val (Matrix.mem_unitaryGroup_iff'.mp U.property) v) := by
  have h_entry : ∀ a b : Fin h → I, Continuous (fun U : Matrix.unitaryGroup I ℂ =>
      HS.toMatrix (kCopyAction h U.val (Matrix.mem_unitaryGroup_iff'.mp U.property) v) a b) := by
    intro a b
    have hform : (fun U : Matrix.unitaryGroup I ℂ =>
        HS.toMatrix (kCopyAction h U.val (Matrix.mem_unitaryGroup_iff'.mp U.property) v) a b) =
        fun U => ∑ k : Fin h → I, (∑ l : Fin h → I,
          (∏ i : Fin h, U.val (a i) (l i)) * HS.toMatrix v l k) *
          (∏ i : Fin h, star (U.val (b i) (k i))) := by
      funext U
      simp only [toMatrix_kCopyAction, Matrix.mul_apply, tensorPower, Matrix.conjTranspose_apply]
    rw [hform]
    refine continuous_finset_sum _ fun k _ => Continuous.mul ?_ ?_
    · refine continuous_finset_sum _ fun l _ => Continuous.mul ?_ continuous_const
      refine continuous_finset_prod _ fun i _ => ?_
      exact ((continuous_apply (l i)).comp ((continuous_apply (a i)).comp continuous_subtype_val))
    · refine continuous_finset_prod _ fun i _ => ?_
      exact continuous_star.comp
        ((continuous_apply (k i)).comp ((continuous_apply (b i)).comp continuous_subtype_val))
  have hval : Continuous (fun U : Matrix.unitaryGroup I ℂ =>
      (kCopyAction h U.val (Matrix.mem_unitaryGroup_iff'.mp U.property) v).val) := by
    have heq : (fun U : Matrix.unitaryGroup I ℂ =>
        (kCopyAction h U.val (Matrix.mem_unitaryGroup_iff'.mp U.property) v).val) =
        fun U => WithLp.toLp 2 (fun p : (Fin h → I) × (Fin h → I) =>
          HS.toMatrix (kCopyAction h U.val (Matrix.mem_unitaryGroup_iff'.mp U.property) v) p.1 p.2) := by
      funext U; ext p; rfl
    rw [heq]
    exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun p => h_entry p.1 p.2)
  exact hval.subtype_mk _

end KCopyAction

section GapTransfer

variable {W : Type*} [Fintype W] [DecidableEq W] [Nonempty W]

/-- Real Hilbert–Schmidt space of `h`-copy Hermitian observables on `Basis W`. -/
abbrev KMomentSpace (W : Type*) [Fintype W] [DecidableEq W] (h : ℕ) :=
  HS.HermitianSpace (Fin h → Basis W)

/-- `h`-copy action of a single native alphabet letter `g ∈ {H, S, T, CX}`. -/
def kLetterAction (h : ℕ) (g : NativeLetter W) :
    KMomentSpace W h ≃ₗᵢ[ℝ] KMomentSpace W h :=
  kCopyAction h g.matrix g.isometry

/-- Exact `h`-copy action of a fixed-length native word. -/
def kNativeWordAction (h : ℕ) {L : ℕ} (w : NativeWord W L) :
    KMomentSpace W h ≃ₗᵢ[ℝ] KMomentSpace W h :=
  kCopyAction h (nativeWordMatrix w) (native_word_isometry w)

/-- Uniform one-letter native moment average `M` at order `h` (non-Hermitian in general). -/
def kNativeAverage (h : ℕ) : KMomentSpace W h →L[ℝ] KMomentSpace W h :=
  NativeMomentContraction.average (kLetterAction (W := W) h)

/-- Exact finite expectation under `nativeWordLaw W L` at order `h`. -/
def kNativeWordExpectation (h L : ℕ) (v : KMomentSpace W h) : KMomentSpace W h :=
  ∑ w : NativeWord W L, (nativeWordLaw W L).mass w • kNativeWordAction h w v

omit [Nonempty W] in
theorem kLetterAction_t_square (h : ℕ) (q : W) (v : KMomentSpace W h) :
    kLetterAction h (.single .s q) v =
      kLetterAction h (.single .t q) (kLetterAction h (.single .t q) v) := by
  have hs : (NativeLetter.single NativeSingle.s q).matrix =
      (NativeLetter.single NativeSingle.t q).matrix *
        (NativeLetter.single NativeSingle.t q).matrix := by
    simpa only [pow_two] using (native_placed_t_square q).symm
  apply HS.toMatrix_injective
  simp only [kLetterAction, toMatrix_kCopyAction, hs, Matrix.conjTranspose_mul,
    tensorPower_mul, Matrix.mul_assoc]

theorem kNativeAverage_as_law (h : ℕ) (v : KMomentSpace W h) :
    kNativeAverage (W := W) h v =
      ∑ g : NativeLetter W, (nativeLetterLaw W).mass g • kLetterAction h g v := by
  change NativeMomentContraction.average (kLetterAction (W := W) h) v = _
  rw [NativeMomentContraction.average_apply]
  simp only [nativeLetterLaw, FiniteLaw.uniform]
  rw [Finset.smul_sum]

private def kWordConsEquiv (L : ℕ) :
    (NativeLetter W × NativeWord W L) ≃ NativeWord W (L + 1) where
  toFun p := Fin.cons p.1 p.2
  invFun w := (w 0, Fin.tail w)
  left_inv p := by simp only [Fin.cons_zero, Fin.tail_cons]
  right_inv w := Fin.cons_self_tail w

private theorem kNative_word_cons_mass {L : ℕ} (g : NativeLetter W) (w : NativeWord W L) :
    (nativeWordLaw W (L + 1)).mass (Fin.cons g w) =
      (nativeLetterLaw W).mass g * (nativeWordLaw W L).mass w := by
  rw [native_word_iid_mass, Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  rw [← native_word_iid_mass]

theorem kNative_word_expectation (h L : ℕ) (v : KMomentSpace W h) :
    kNativeWordExpectation h L v = (kNativeAverage (W := W) h ^ L) v := by
  induction L generalizing v with
  | zero =>
    have hw (w : NativeWord W 0) : kNativeWordAction h w v = v := by
      have hm : nativeWordMatrix w = 1 := by
        simp [nativeWordMatrix, nativeListMatrix, SixBirdsBH.Decoding.placedWordMatrix]
      unfold kNativeWordAction
      simpa only [hm] using kCopyAction_one h v
    change (∑ w : NativeWord W 0, (nativeWordLaw W 0).mass w • kNativeWordAction h w v) = v
    simp only [hw, ← Finset.sum_smul, (nativeWordLaw W 0).total, one_smul]
  | succ L ih =>
    have hcons (g : NativeLetter W) (w : NativeWord W L) :
        kNativeWordAction h (Fin.cons g w) v =
          kNativeWordAction h w (kLetterAction h g v) := by
      have hm : nativeWordMatrix (Fin.cons g w) = nativeWordMatrix w * g.matrix := by
        simp [nativeWordMatrix, nativeListMatrix,
          SixBirdsBH.Decoding.placedWordMatrix, NativeLetter.matrix]
      unfold kNativeWordAction kLetterAction
      simpa only [hm] using kCopyAction_mul h (nativeWordMatrix w) g.matrix
        (native_word_isometry w) g.isometry v
    calc
      kNativeWordExpectation h (L + 1) v
        = ∑ g : NativeLetter W, ∑ w : NativeWord W L,
            ((nativeLetterLaw W).mass g * (nativeWordLaw W L).mass w) •
              kNativeWordAction h w (kLetterAction h g v) := by
            unfold kNativeWordExpectation
            rw [← (kWordConsEquiv (W := W) L).sum_comp
              (fun w : NativeWord W (L + 1) =>
                (nativeWordLaw W (L + 1)).mass w • kNativeWordAction h w v)]
            simp only [Fintype.sum_prod_type, kWordConsEquiv, Equiv.coe_fn_mk,
              kNative_word_cons_mass, hcons]
      _ = ∑ g : NativeLetter W, (nativeLetterLaw W).mass g •
            kNativeWordExpectation h L (kLetterAction h g v) := by
            refine Finset.sum_congr rfl fun g _ => ?_
            simp only [kNativeWordExpectation, Finset.smul_sum, smul_smul]
      _ = ∑ g : NativeLetter W, (nativeLetterLaw W).mass g •
            (kNativeAverage (W := W) h ^ L) (kLetterAction h g v) := by simp_rw [ih]
      _ = (kNativeAverage (W := W) h ^ L)
            (∑ g : NativeLetter W, (nativeLetterLaw W).mass g • kLetterAction h g v) := by
            simp only [map_sum, map_smul]
      _ = (kNativeAverage (W := W) h ^ L) (kNativeAverage (W := W) h v) := by
            rw [← kNativeAverage_as_law]
      _ = (kNativeAverage (W := W) h ^ (L + 1)) v := by
            rw [pow_succ, ContinuousLinearMap.mul_apply]

/-- Comparison-set gates (`app_d.tex:89-91`): identity, `H`, `T` and `T⁻¹`, `CX` and `CX⁻¹`
(unit-modulus determinant-1 scalar phases cancel identically by `kCopyAction_smul`). -/
inductive ComparisonGate (W : Type*) where
  | id
  | h (wire : W)
  | t (wire : W)
  | tinv (wire : W)
  | cx (pair : {p : W × W // p.1 ≠ p.2})
  | cxinv (pair : {p : W × W // p.1 ≠ p.2})
  deriving DecidableEq

/-- Unitary matrix of a comparison gate (up to unit-modulus phase). -/
def ComparisonGate.matrix : ComparisonGate W → CMatrix (Basis W) (Basis W)
  | .id => 1
  | .h w => (NativeLetter.single .h w).matrix
  | .t w => (NativeLetter.single .t w).matrix
  | .tinv w => (NativeLetter.single .t w).matrixᴴ
  | .cx p => (NativeLetter.cx p).matrix
  | .cxinv p => (NativeLetter.cx p).matrixᴴ

omit [Nonempty W] in
theorem ComparisonGate.isometry (g : ComparisonGate W) : IsEncoding g.matrix := by
  cases g with
  | id => simp [ComparisonGate.matrix, IsEncoding]
  | h w => exact (NativeLetter.single .h w).isometry
  | t w => exact (NativeLetter.single .t w).isometry
  | tinv w => exact square_isometry_adjoint _ (NativeLetter.single .t w).isometry
  | cx p => exact (NativeLetter.cx p).isometry
  | cxinv p => exact square_isometry_adjoint _ (NativeLetter.cx p).isometry

/-- `h`-copy action of a comparison gate. -/
def kComparisonAction (h : ℕ) (g : ComparisonGate W) :
    KMomentSpace W h ≃ₗᵢ[ℝ] KMomentSpace W h :=
  kCopyAction h g.matrix g.isometry

omit [Nonempty W] in
/-- The native relation `S = T^2` bounds `‖A_T v - v‖` and `‖A_{T⁻¹} v - v‖`
by the difference `‖A_S v - A_T v‖` of two native letters. -/
theorem kLetter_t_anchor (h : ℕ) (q : W) (v : KMomentSpace W h) :
    ‖kLetterAction h (.single .t q) v - v‖ =
      ‖kLetterAction h (.single .s q) v - kLetterAction h (.single .t q) v‖ ∧
    ‖(kLetterAction h (.single .t q)).symm v - v‖ =
      ‖kLetterAction h (.single .s q) v - kLetterAction h (.single .t q) v‖ := by
  have h1 : ‖kLetterAction h (.single .t q) v - v‖ =
      ‖kLetterAction h (.single .s q) v - kLetterAction h (.single .t q) v‖ := by
    calc
      ‖kLetterAction h (.single .t q) v - v‖
        = ‖kLetterAction h (.single .t q) (kLetterAction h (.single .t q) v - v)‖ :=
            ((kLetterAction h (.single .t q)).norm_map _).symm
      _ = ‖kLetterAction h (.single .s q) v - kLetterAction h (.single .t q) v‖ := by
            rw [map_sub, ← kLetterAction_t_square]
  refine ⟨h1, ?_⟩
  calc
    ‖(kLetterAction h (.single .t q)).symm v - v‖
      = ‖kLetterAction h (.single .t q) ((kLetterAction h (.single .t q)).symm v - v)‖ :=
          ((kLetterAction h (.single .t q)).norm_map _).symm
    _ = ‖v - kLetterAction h (.single .t q) v‖ := by
          rw [map_sub, LinearIsometryEquiv.apply_symm_apply]
    _ = ‖kLetterAction h (.single .t q) v - v‖ := norm_sub_rev _ _
    _ = ‖kLetterAction h (.single .s q) v - kLetterAction h (.single .t q) v‖ := h1

omit [Nonempty W] in
private theorem kComparisonAction_h (h : ℕ) (w : W) (v : KMomentSpace W h) :
    kComparisonAction h (.h w) v = kLetterAction h (.single .h w) v := rfl

omit [Nonempty W] in
private theorem kComparisonAction_t (h : ℕ) (w : W) (v : KMomentSpace W h) :
    kComparisonAction h (.t w) v = kLetterAction h (.single .t w) v := rfl

omit [Nonempty W] in
private theorem kComparisonAction_cx (h : ℕ) (p : {p : W × W // p.1 ≠ p.2}) (v : KMomentSpace W h) :
    kComparisonAction h (.cx p) v = kLetterAction h (.cx p) v := rfl

/-- Every comparison-set gate displacement is bounded by the exact native double-sum variance
`2 s_n^2 (‖v‖^2 - ‖M v‖^2)`, and its Dirichlet form `⟨v, v - A_g v⟩` by `s_n^2 (‖v‖^2 - ‖M v‖^2)`. -/
theorem kComparison_displacement_le (h : ℕ) (g : ComparisonGate W) (v : KMomentSpace W h) :
    ‖kComparisonAction h g v - v‖ ^ 2 ≤
      2 * (Fintype.card (NativeLetter W) : ℝ) ^ 2 *
        (‖v‖ ^ 2 - ‖kNativeAverage (W := W) h v‖ ^ 2) ∧
    inner ℝ v (v - kComparisonAction h g v) ≤
      (Fintype.card (NativeLetter W) : ℝ) ^ 2 *
        (‖v‖ ^ 2 - ‖kNativeAverage (W := W) h v‖ ^ 2) := by
  have hS : (∑ a : NativeLetter W, ∑ b : NativeLetter W,
        ‖kLetterAction h a v - kLetterAction h b v‖ ^ 2) =
      2 * (Fintype.card (NativeLetter W) : ℝ) ^ 2 *
        (‖v‖ ^ 2 - ‖kNativeAverage (W := W) h v‖ ^ 2) :=
    double_sum_deviation_sq (kLetterAction (W := W) h) v
  have hS_nn : 0 ≤ ∑ a : NativeLetter W, ∑ b : NativeLetter W,
      ‖kLetterAction h a v - kLetterAction h b v‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hterm_le (a b : NativeLetter W) :
      ‖kLetterAction h a v - kLetterAction h b v‖ ^ 2 ≤
        ∑ a' : NativeLetter W, ∑ b' : NativeLetter W,
          ‖kLetterAction h a' v - kLetterAction h b' v‖ ^ 2 :=
    (Finset.single_le_sum (f := fun b' : NativeLetter W => ‖kLetterAction h a v - kLetterAction h b' v‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ b)).trans
      (Finset.single_le_sum (f := fun a' : NativeLetter W =>
          ∑ b' : NativeLetter W, ‖kLetterAction h a' v - kLetterAction h b' v‖ ^ 2)
        (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
        (Finset.mem_univ a))
  have hdisp : ‖kComparisonAction h g v - v‖ ^ 2 ≤
      ∑ a : NativeLetter W, ∑ b : NativeLetter W,
        ‖kLetterAction h a v - kLetterAction h b v‖ ^ 2 := by
    cases g with
    | id =>
      have hid : kComparisonAction h .id v = v := kCopyAction_one h v
      rw [hid, sub_self, norm_zero, zero_pow (by decide)]
      exact hS_nn
    | h w =>
      rw [kComparisonAction_h]
      exact double_sum_nonST_bound (fun a : NativeLetter W => kLetterAction h a v)
        (.single .h w) (.single .s w) (.single .t w)
        (by intro hEq; cases hEq) (by intro hEq; cases hEq) (by intro hEq; cases hEq)
        v (kLetter_t_anchor h w v).1
    | t w =>
      rw [kComparisonAction_t, (kLetter_t_anchor h w v).1]
      exact hterm_le (.single .s w) (.single .t w)
    | tinv w =>
      have hsymm : kComparisonAction h (.tinv w) v = (kLetterAction h (.single .t w)).symm v := by
        unfold kComparisonAction ComparisonGate.matrix kLetterAction
        rw [kCopyAction_symm]
      rw [hsymm, (kLetter_t_anchor h w v).2]
      exact hterm_le (.single .s w) (.single .t w)
    | cx p =>
      let q : W := Classical.choice ‹Nonempty W›
      rw [kComparisonAction_cx]
      exact double_sum_nonST_bound (fun a : NativeLetter W => kLetterAction h a v)
        (.cx p) (.single .s q) (.single .t q)
        (by intro hEq; cases hEq) (by intro hEq; cases hEq) (by intro hEq; cases hEq)
        v (kLetter_t_anchor h q v).1
    | cxinv p =>
      let q : W := Classical.choice ‹Nonempty W›
      have hsymm : kComparisonAction h (.cxinv p) v = (kLetterAction h (.cx p)).symm v := by
        unfold kComparisonAction ComparisonGate.matrix kLetterAction
        rw [kCopyAction_symm]
      have hrev : ‖(kLetterAction h (.cx p)).symm v - v‖ = ‖kLetterAction h (.cx p) v - v‖ := by
        calc
          ‖(kLetterAction h (.cx p)).symm v - v‖
            = ‖kLetterAction h (.cx p) ((kLetterAction h (.cx p)).symm v - v)‖ :=
                ((kLetterAction h (.cx p)).norm_map _).symm
          _ = ‖v - kLetterAction h (.cx p) v‖ := by
                rw [map_sub, LinearIsometryEquiv.apply_symm_apply]
          _ = ‖kLetterAction h (.cx p) v - v‖ := norm_sub_rev _ _
      rw [hsymm, hrev]
      exact double_sum_nonST_bound (fun a : NativeLetter W => kLetterAction h a v)
        (.cx p) (.single .s q) (.single .t q)
        (by intro hEq; cases hEq) (by intro hEq; cases hEq) (by intro hEq; cases hEq)
        v (kLetter_t_anchor h q v).1
  rw [hS] at hdisp
  have hform : inner ℝ v (v - kComparisonAction h g v) ≤
      (Fintype.card (NativeLetter W) : ℝ) ^ 2 *
        (‖v‖ ^ 2 - ‖kNativeAverage (W := W) h v‖ ^ 2) := by
    have h2 := two_inner_sub_eq_norm_sq (kComparisonAction h g) v
    linarith [hdisp, h2]
  exact ⟨hdisp, hform⟩

/-- The Haar-invariant subspace of `KMomentSpace W h`: observables fixed by every unitary. -/
def haarInvariant (h : ℕ) : Submodule ℝ (KMomentSpace W h) where
  carrier := {v | ∀ U : Matrix.unitaryGroup (Basis W) ℂ,
    kCopyAction h U.val (Matrix.mem_unitaryGroup_iff'.mp U.property) v = v}
  zero_mem' := fun _ => map_zero _
  add_mem' := fun hx hy U => by rw [map_add, hx U, hy U]
  smul_mem' := fun c _ hx U => by rw [map_smul, hx U]

/-- Exact Haar twirl on `KMomentSpace W h` under `frameHaar`. -/
def haarAverage (h : ℕ) (v : KMomentSpace W h) : KMomentSpace W h :=
  ∫ U : Matrix.unitaryGroup (Basis W) ℂ,
    kCopyAction h U.val (Matrix.mem_unitaryGroup_iff'.mp U.property) v ∂frameHaar

omit [Nonempty W] in
theorem kCopyAction_unitary_integrable (h : ℕ) (v : KMomentSpace W h) :
    Integrable (fun U : Matrix.unitaryGroup (Basis W) ℂ =>
      kCopyAction h U.val (Matrix.mem_unitaryGroup_iff'.mp U.property) v) frameHaar :=
  (kCopyAction_unitary_continuous h v).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

omit [Nonempty W] in
theorem haarAverage_mem_invariant (h : ℕ) (v : KMomentSpace W h) :
    haarAverage (W := W) h v ∈ haarInvariant (W := W) h := by
  intro V
  have hint := kCopyAction_unitary_integrable (W := W) h v
  have hcomp := (kCopyAction h V.val (Matrix.mem_unitaryGroup_iff'.mp V.property)).toContinuousLinearMap.integral_comp_comm hint
  change (kCopyAction h V.val (Matrix.mem_unitaryGroup_iff'.mp V.property)).toContinuousLinearMap
    (∫ U, kCopyAction h U.val (Matrix.mem_unitaryGroup_iff'.mp U.property) v ∂frameHaar) = _
  rw [← hcomp]
  have hmul : (fun U : Matrix.unitaryGroup (Basis W) ℂ =>
      (kCopyAction h V.val (Matrix.mem_unitaryGroup_iff'.mp V.property)).toContinuousLinearMap
        (kCopyAction h U.val (Matrix.mem_unitaryGroup_iff'.mp U.property) v)) =
      fun U => kCopyAction h (V * U).val (Matrix.mem_unitaryGroup_iff'.mp (V * U).property) v := by
    funext U
    exact (kCopyAction_mul h V.val U.val
      (Matrix.mem_unitaryGroup_iff'.mp V.property)
      (Matrix.mem_unitaryGroup_iff'.mp U.property) v).symm
  rw [hmul]
  exact MeasureTheory.integral_mul_left_eq_self
    (fun U : Matrix.unitaryGroup (Basis W) ℂ =>
      kCopyAction h U.val (Matrix.mem_unitaryGroup_iff'.mp U.property) v) V

omit [Nonempty W] in
theorem haarAverage_eq_starProjection (h : ℕ) (v : KMomentSpace W h) :
    haarAverage (W := W) h v = (haarInvariant (W := W) h).starProjection v := by
  have hmem : haarAverage (W := W) h v ∈ haarInvariant (W := W) h :=
    haarAverage_mem_invariant h v
  have horth : v - haarAverage (W := W) h v ∈ (haarInvariant (W := W) h)ᗮ := by
    rw [Submodule.mem_orthogonal']
    intro w hw
    have hint := kCopyAction_unitary_integrable (W := W) h v
    have hinner_eq : inner ℝ w (haarAverage (W := W) h v) = inner ℝ w v := by
      have hcomm := (innerSL ℝ w).integral_comp_comm hint
      change (innerSL ℝ w) (haarAverage (W := W) h v) = _
      rw [haarAverage, ← hcomm]
      have hpt : (fun U : Matrix.unitaryGroup (Basis W) ℂ =>
          (innerSL ℝ w) (kCopyAction h U.val (Matrix.mem_unitaryGroup_iff'.mp U.property) v)) =
          fun _ => inner ℝ w v := by
        funext U
        change inner ℝ w (kCopyAction h U.val (Matrix.mem_unitaryGroup_iff'.mp U.property) v) = _
        rw [real_inner_comm, real_inner_comm v w]
        have hsymm : (kCopyAction h U.val (Matrix.mem_unitaryGroup_iff'.mp U.property)).symm w = w := by
          apply (kCopyAction h U.val (Matrix.mem_unitaryGroup_iff'.mp U.property)).injective
          rw [LinearIsometryEquiv.apply_symm_apply]
          exact (hw U).symm
        rw [(kCopyAction h U.val (Matrix.mem_unitaryGroup_iff'.mp U.property)).inner_map_eq_flip, hsymm]
      rw [hpt, MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul]
    rw [real_inner_comm, inner_sub_right, hinner_eq, sub_self]
  have hp_mem : (haarInvariant (W := W) h).starProjection v ∈ haarInvariant (W := W) h :=
    (haarInvariant (W := W) h).starProjection_apply_mem v
  have hp_orth : v - (haarInvariant (W := W) h).starProjection v ∈ (haarInvariant (W := W) h)ᗮ :=
    (haarInvariant (W := W) h).sub_starProjection_mem_orthogonal v
  have hdiff_mem : haarAverage (W := W) h v - (haarInvariant (W := W) h).starProjection v ∈
      haarInvariant (W := W) h := Submodule.sub_mem _ hmem hp_mem
  have hdiff_orth : haarAverage (W := W) h v - (haarInvariant (W := W) h).starProjection v ∈
      (haarInvariant (W := W) h)ᗮ := by
    have heq : haarAverage (W := W) h v - (haarInvariant (W := W) h).starProjection v =
        (v - (haarInvariant (W := W) h).starProjection v) - (v - haarAverage (W := W) h v) := by
      abel
    rw [heq]
    exact Submodule.sub_mem _ hp_orth horth
  have hinner0 : inner ℝ (haarAverage (W := W) h v - (haarInvariant (W := W) h).starProjection v)
      (haarAverage (W := W) h v - (haarInvariant (W := W) h).starProjection v) = 0 :=
    (Submodule.mem_orthogonal' _ _).mp hdiff_orth _ hdiff_mem
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hinner0)

omit [Nonempty W] in
theorem kLetter_fixes_haarInvariant (h : ℕ) (g : NativeLetter W) {v : KMomentSpace W h}
    (hv : v ∈ haarInvariant (W := W) h) : kLetterAction h g v = v :=
  hv ⟨g.matrix, Matrix.mem_unitaryGroup_iff'.mpr g.isometry⟩

theorem kNativeAverage_fixes_haarInvariant (h : ℕ) {v : KMomentSpace W h}
    (hv : v ∈ haarInvariant (W := W) h) : kNativeAverage (W := W) h v = v := by
  rw [kNativeAverage_as_law]
  simp only [kLetter_fixes_haarInvariant h _ hv, ← Finset.sum_smul, (nativeLetterLaw W).total,
    one_smul]

theorem kNativeAverage_pow_fixes_haarInvariant (h L : ℕ) {v : KMomentSpace W h}
    (hv : v ∈ haarInvariant (W := W) h) : (kNativeAverage (W := W) h ^ L) v = v := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [pow_succ', ContinuousLinearMap.mul_apply, ih, kNativeAverage_fixes_haarInvariant h hv]

theorem kNativeAverage_mem_haarOrth (h : ℕ) {v : KMomentSpace W h}
    (hv : v ∈ (haarInvariant (W := W) h)ᗮ) :
    kNativeAverage (W := W) h v ∈ (haarInvariant (W := W) h)ᗮ := by
  rw [kNativeAverage_as_law]
  refine Submodule.sum_mem _ fun g _ => Submodule.smul_mem _ _ ?_
  rw [Submodule.mem_orthogonal']
  intro w hw
  have hsymm : (kLetterAction h g).symm w = w := by
    apply (kLetterAction h g).injective
    rw [LinearIsometryEquiv.apply_symm_apply]
    exact (kLetter_fixes_haarInvariant h g hw).symm
  rw [(kLetterAction h g).inner_map_eq_flip, hsymm]
  exact (Submodule.mem_orthogonal' _ _).mp hv w hw

/-- Step 2 of `prop:iid` (`app_d.tex:103-114`): from any comparison-set spectral gap `γ ≥ 0`
on `(haarInvariant h)ᗮ` (for any finite law on `ComparisonGate W` with arbitrary unit-modulus
phases, in particular the Brandão–Harrow–Horodecki adjacent-pair set `G`), derive:
1. the exact native contraction `‖M v‖^2 ≤ (1 - γ / (2 s_n^2)) ‖v‖^2` on `(haarInvariant h)ᗮ`, and
2. the `L`-step exponential mixing bound `‖M^L v - P_Haar v‖ ≤ exp(-γ L / (4 s_n^2)) ‖v‖`. -/
theorem native_gap_from_comparison_gap (h : ℕ)
    {J : Type*} [Fintype J] (law : FiniteLaw J)
    (gate : J → ComparisonGate W) (phase : J → ℂ) (hphase : ∀ j, ‖phase j‖ = 1)
    (γ : ℝ) (hγ0 : 0 ≤ γ)
    (hgap : ∀ v ∈ (haarInvariant (W := W) h)ᗮ,
      γ * ‖v‖ ^ 2 ≤ inner ℝ v (v - ∑ j : J, law.mass j •
        kCopyAction h (phase j • (gate j).matrix)
          (smul_isEncoding (phase j) (hphase j) (gate j).matrix (gate j).isometry) v)) :
    let s : ℕ := Fintype.card W * (Fintype.card W + 2)
    (∀ v ∈ (haarInvariant (W := W) h)ᗮ,
      ‖kNativeAverage (W := W) h v‖ ^ 2 ≤ (1 - γ / (2 * (s : ℝ) ^ 2)) * ‖v‖ ^ 2) ∧
    (∀ L : ℕ, ∀ v : KMomentSpace W h,
      ‖kNativeWordExpectation h L v - haarAverage (W := W) h v‖ ≤
        Real.exp (-γ * (L : ℝ) / (4 * (s : ℝ) ^ 2)) * ‖v‖) := by
  intro s
  have hs_eq : (Fintype.card (NativeLetter W) : ℝ) = (s : ℝ) := by
    exact_mod_cast native_alphabet_card (W := W)
  have hs_pos : (0 : ℝ) < (s : ℝ) := by
    have hcard : 0 < Fintype.card W := Fintype.card_pos
    exact_mod_cast Nat.mul_pos hcard (Nat.add_pos_left hcard 2)
  have hs2_pos : (0 : ℝ) < (s : ℝ) ^ 2 := sq_pos_of_pos hs_pos
  have h1step : ∀ v ∈ (haarInvariant (W := W) h)ᗮ,
      ‖kNativeAverage (W := W) h v‖ ^ 2 ≤ (1 - γ / (2 * (s : ℝ) ^ 2)) * ‖v‖ ^ 2 := by
    intro v hv
    have hg := hgap v hv
    have hrewrite :
        v - ∑ j : J, law.mass j •
          kCopyAction h (phase j • (gate j).matrix)
            (smul_isEncoding (phase j) (hphase j) (gate j).matrix (gate j).isometry) v =
        ∑ j : J, law.mass j • (v - kComparisonAction h (gate j) v) := by
      have hsum : (∑ j : J, law.mass j • v) = v := by
        rw [← Finset.sum_smul, law.total, one_smul]
      conv_lhs => arg 1; rw [← hsum]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← smul_sub]
      congr 2
      exact kCopyAction_smul h (phase j) (hphase j) (gate j).matrix (gate j).isometry
        (smul_isEncoding (phase j) (hphase j) (gate j).matrix (gate j).isometry) v
    rw [hrewrite, inner_sum] at hg
    have hupper : (∑ j : J, inner ℝ v (law.mass j • (v - kComparisonAction h (gate j) v))) ≤
        (s : ℝ) ^ 2 * (‖v‖ ^ 2 - ‖kNativeAverage (W := W) h v‖ ^ 2) := by
      calc
        (∑ j : J, inner ℝ v (law.mass j • (v - kComparisonAction h (gate j) v)))
          = ∑ j : J, law.mass j * inner ℝ v (v - kComparisonAction h (gate j) v) := by
              refine Finset.sum_congr rfl fun j _ => real_inner_smul_right _ _ _
        _ ≤ ∑ j : J, law.mass j *
              ((s : ℝ) ^ 2 * (‖v‖ ^ 2 - ‖kNativeAverage (W := W) h v‖ ^ 2)) := by
              refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (law.nonneg j)
              simpa only [hs_eq] using (kComparison_displacement_le h (gate j) v).2
        _ = (s : ℝ) ^ 2 * (‖v‖ ^ 2 - ‖kNativeAverage (W := W) h v‖ ^ 2) := by
              rw [← Finset.sum_mul, law.total, one_mul]
    have hcomb : γ * ‖v‖ ^ 2 ≤ (s : ℝ) ^ 2 * (‖v‖ ^ 2 - ‖kNativeAverage (W := W) h v‖ ^ 2) :=
      hg.trans hupper
    have htight : ‖kNativeAverage (W := W) h v‖ ^ 2 ≤ (1 - γ / (s : ℝ) ^ 2) * ‖v‖ ^ 2 := by
      have hdiv : γ / (s : ℝ) ^ 2 * ‖v‖ ^ 2 ≤ ‖v‖ ^ 2 - ‖kNativeAverage (W := W) h v‖ ^ 2 := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hs2_pos]
        linarith
      linarith
    have hhalf : γ / (2 * (s : ℝ) ^ 2) ≤ γ / (s : ℝ) ^ 2 := by
      have h2le : (s : ℝ) ^ 2 ≤ 2 * (s : ℝ) ^ 2 := by linarith
      exact div_le_div_of_nonneg_left hγ0 hs2_pos h2le
    nlinarith [sq_nonneg ‖v‖]
  refine ⟨h1step, ?_⟩
  have h1step_exp : ∀ v ∈ (haarInvariant (W := W) h)ᗮ,
      ‖kNativeAverage (W := W) h v‖ ≤ Real.exp (-γ / (4 * (s : ℝ) ^ 2)) * ‖v‖ := by
    intro v hv
    have hsq := h1step v hv
    have hexp : 1 - γ / (2 * (s : ℝ) ^ 2) ≤ Real.exp (-γ / (2 * (s : ℝ) ^ 2)) := by
      have h := Real.add_one_le_exp (-γ / (2 * (s : ℝ) ^ 2))
      have heq : 1 - γ / (2 * (s : ℝ) ^ 2) = -γ / (2 * (s : ℝ) ^ 2) + 1 := by ring
      rw [heq]
      exact h
    have hsq2 : ‖kNativeAverage (W := W) h v‖ ^ 2 ≤
        (Real.exp (-γ / (4 * (s : ℝ) ^ 2)) * ‖v‖) ^ 2 := by
      rw [mul_pow, ← Real.exp_nat_mul]
      have h2arg : (2 : ℕ) * (-γ / (4 * (s : ℝ) ^ 2)) = -γ / (2 * (s : ℝ) ^ 2) := by
        push_cast; ring
      rw [h2arg]
      exact hsq.trans (mul_le_mul_of_nonneg_right hexp (sq_nonneg _))
    nlinarith [norm_nonneg (kNativeAverage (W := W) h v),
      mul_nonneg (Real.exp_pos (-γ / (4 * (s : ℝ) ^ 2))).le (norm_nonneg v)]
  have hpow_orth : ∀ L : ℕ, ∀ u ∈ (haarInvariant (W := W) h)ᗮ,
      ‖(kNativeAverage (W := W) h ^ L) u‖ ≤
        Real.exp (-γ * (L : ℝ) / (4 * (s : ℝ) ^ 2)) * ‖u‖ := by
    intro L
    induction L with
    | zero =>
      intro u _
      simp
    | succ L ih =>
      intro u hu
      have hu1 : kNativeAverage (W := W) h u ∈ (haarInvariant (W := W) h)ᗮ :=
        kNativeAverage_mem_haarOrth h hu
      rw [pow_succ, ContinuousLinearMap.mul_apply]
      calc
        ‖(kNativeAverage (W := W) h ^ L) (kNativeAverage (W := W) h u)‖
          ≤ Real.exp (-γ * (L : ℝ) / (4 * (s : ℝ) ^ 2)) * ‖kNativeAverage (W := W) h u‖ :=
              ih _ hu1
        _ ≤ Real.exp (-γ * (L : ℝ) / (4 * (s : ℝ) ^ 2)) *
              (Real.exp (-γ / (4 * (s : ℝ) ^ 2)) * ‖u‖) :=
              mul_le_mul_of_nonneg_left (h1step_exp u hu) (Real.exp_pos _).le
        _ = Real.exp (-γ * ((L + 1 : ℕ) : ℝ) / (4 * (s : ℝ) ^ 2)) * ‖u‖ := by
              rw [← mul_assoc, ← Real.exp_add]
              congr 2
              push_cast
              ring
  intro L v
  rw [kNative_word_expectation, haarAverage_eq_starProjection]
  have hsplit : (kNativeAverage (W := W) h ^ L) v - (haarInvariant (W := W) h).starProjection v =
      (kNativeAverage (W := W) h ^ L) (v - (haarInvariant (W := W) h).starProjection v) := by
    rw [map_sub, kNativeAverage_pow_fixes_haarInvariant h L
      ((haarInvariant (W := W) h).starProjection_apply_mem v)]
  rw [hsplit]
  have horth : v - (haarInvariant (W := W) h).starProjection v ∈ (haarInvariant (W := W) h)ᗮ :=
    (haarInvariant (W := W) h).sub_starProjection_mem_orthogonal v
  have hnorm_le : ‖v - (haarInvariant (W := W) h).starProjection v‖ ≤ ‖v‖ := by
    have horth0 : inner ℝ ((haarInvariant (W := W) h).starProjection v)
        (v - (haarInvariant (W := W) h).starProjection v) = 0 := by
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal' _ _).mp horth _
        ((haarInvariant (W := W) h).starProjection_apply_mem v)
    have hpyth : ‖v‖ ^ 2 = ‖(haarInvariant (W := W) h).starProjection v‖ ^ 2 +
        ‖v - (haarInvariant (W := W) h).starProjection v‖ ^ 2 := by
      have hv : v = (haarInvariant (W := W) h).starProjection v +
          (v - (haarInvariant (W := W) h).starProjection v) := by abel
      conv_lhs => rw [hv]
      rw [norm_add_sq_real, horth0]
      ring
    nlinarith [sq_nonneg ‖(haarInvariant (W := W) h).starProjection v‖,
      norm_nonneg (v - (haarInvariant (W := W) h).starProjection v), norm_nonneg v]
  exact (hpow_orth L _ horth).trans (mul_le_mul_of_nonneg_left hnorm_le (Real.exp_pos _).le)

end GapTransfer

section SwapMomentTransfer

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Pairing equivalence between `4s` copies and `2s` pairs of copies. -/
def pairIndexEquiv (s : ℕ) : Fin (4 * s) ≃ Fin (2 * s) × Fin 2 where
  toFun i := (⟨i.val / 2, by omega⟩, ⟨i.val % 2, by omega⟩)
  invFun p := ⟨2 * p.1.val + p.2.val, by omega⟩
  left_inv i := by ext; dsimp; omega
  right_inv p := by
    rcases p with ⟨a, b⟩
    ext <;> dsimp <;> omega

/-- Basis equivalence between `Fin (4s) → I` and `Fin (2s) → I × I`. -/
def pairBasisEquiv (I : Type*) (s : ℕ) : (Fin (4 * s) → I) ≃ (Fin (2 * s) → I × I) where
  toFun f p := (f ((pairIndexEquiv s).symm (p, 0)), f ((pairIndexEquiv s).symm (p, 1)))
  invFun g i :=
    let pb := pairIndexEquiv s i
    if pb.2 = 0 then (g pb.1).1 else (g pb.1).2
  left_inv f := by
    funext i
    dsimp only
    have h01 : (pairIndexEquiv s i).2 = 0 ∨ (pairIndexEquiv s i).2 = 1 := by
      generalize (pairIndexEquiv s i).2 = b
      fin_cases b <;> simp
    rcases h01 with h0 | h1
    · rw [if_pos h0, ← h0]
      exact congrArg f ((pairIndexEquiv s).symm_apply_apply i)
    · have hne : (pairIndexEquiv s i).2 ≠ 0 := by rw [h1]; decide
      rw [if_neg hne, ← h1]
      exact congrArg f ((pairIndexEquiv s).symm_apply_apply i)
  right_inv g := by
    funext p
    ext
    · simp only [pairIndexEquiv, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk, Fin.val_zero]
      have h0 : (⟨(2 * p.val + 0) % 2, by omega⟩ : Fin 2) = 0 := Fin.ext (by dsimp; omega)
      rw [if_pos h0]
      exact congrArg (fun q => (g q).1) (Fin.ext (by dsimp; omega))
    · simp only [pairIndexEquiv, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk, Fin.val_one]
      have h1 : (⟨(2 * p.val + 1) % 2, by omega⟩ : Fin 2) ≠ 0 := by
        intro hEq
        have := congrArg Fin.val hEq
        dsimp at this
        omega
      rw [if_neg h1]
      exact congrArg (fun q => (g q).2) (Fin.ext (by dsimp; omega))

/-- Tensor product of `2s` matrices on `I × I`, placed on `Fin (4s) → I`. -/
def pairFactorMatrix {s : ℕ} (f : Fin (2 * s) → CMatrix (I × I) (I × I)) :
    CMatrix (Fin (4 * s) → I) (Fin (4 * s) → I) :=
  fun a b => ∏ p : Fin (2 * s), f p (pairBasisEquiv I s a p) (pairBasisEquiv I s b p)

omit [Fintype I] [DecidableEq I] in
theorem pairFactorMatrix_conjTranspose {s : ℕ}
    (f : Fin (2 * s) → CMatrix (I × I) (I × I)) :
    (pairFactorMatrix f)ᴴ = pairFactorMatrix (fun p => (f p)ᴴ) := by
  ext a b
  simp only [pairFactorMatrix, Matrix.conjTranspose_apply, star_prod]

omit [Fintype I] [DecidableEq I] in
theorem pairFactorMatrix_hermitian {s : ℕ}
    (f : Fin (2 * s) → CMatrix (I × I) (I × I)) (hf : ∀ p, (f p)ᴴ = f p) :
    (pairFactorMatrix f)ᴴ = pairFactorMatrix f := by
  rw [pairFactorMatrix_conjTranspose]
  congr 1; funext p; exact hf p

omit [DecidableEq I] in
theorem pairFactorMatrix_mul {s : ℕ}
    (f g : Fin (2 * s) → CMatrix (I × I) (I × I)) :
    pairFactorMatrix f * pairFactorMatrix g = pairFactorMatrix (fun p => f p * g p) := by
  ext a b
  simp only [pairFactorMatrix, Matrix.mul_apply]
  symm
  calc
    (∏ p : Fin (2 * s), ∑ k : I × I, f p (pairBasisEquiv I s a p) k * g p k (pairBasisEquiv I s b p))
      = ∑ k : Fin (2 * s) → I × I, ∏ p : Fin (2 * s),
          (f p (pairBasisEquiv I s a p) (k p) * g p (k p) (pairBasisEquiv I s b p)) :=
          Fintype.prod_sum _
    _ = ∑ k : Fin (2 * s) → I × I,
          (∏ p : Fin (2 * s), f p (pairBasisEquiv I s a p) (k p)) *
          (∏ p : Fin (2 * s), g p (k p) (pairBasisEquiv I s b p)) := by
          refine Finset.sum_congr rfl fun k _ => Finset.prod_mul_distrib
    _ = ∑ c : Fin (4 * s) → I,
          (∏ p : Fin (2 * s), f p (pairBasisEquiv I s a p) (pairBasisEquiv I s c p)) *
          (∏ p : Fin (2 * s), g p (pairBasisEquiv I s c p) (pairBasisEquiv I s b p)) := by
          exact ((pairBasisEquiv I s).sum_comp (fun k : Fin (2 * s) → I × I =>
            (∏ p : Fin (2 * s), f p (pairBasisEquiv I s a p) (k p)) *
            (∏ p : Fin (2 * s), g p (k p) (pairBasisEquiv I s b p)))).symm

omit [DecidableEq I] in
theorem pairFactorMatrix_trace {s : ℕ}
    (f : Fin (2 * s) → CMatrix (I × I) (I × I)) :
    Matrix.trace (pairFactorMatrix f) = ∏ p : Fin (2 * s), Matrix.trace (f p) := by
  simp only [Matrix.trace, Matrix.diag_apply, pairFactorMatrix]
  rw [(pairBasisEquiv I s).sum_comp (fun x : Fin (2 * s) → I × I => ∏ p : Fin (2 * s), f p (x p) (x p))]
  exact (Fintype.prod_sum (fun p x => f p x x)).symm

omit [Fintype I] [DecidableEq I] in
theorem tensorPower_eq_pairFactorMatrix (s : ℕ) (U : CMatrix I I) :
    tensorPower (4 * s) U = pairFactorMatrix (fun _ => U ⊗ₖ U) := by
  ext a b
  simp only [tensorPower, pairFactorMatrix, Matrix.kronecker_apply, pairBasisEquiv,
    Equiv.coe_fn_mk]
  rw [← (pairIndexEquiv s).symm.prod_comp (fun i => U (a i) (b i))]
  rw [Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun p _ => ?_
  simp [Fin.prod_univ_two]

/-- Hermitian `4s`-copy observable built from `2s` Hermitian two-copy factors. -/
def pairFactorObservable {s : ℕ} (f : Fin (2 * s) → HS.HermitianSpace (I × I)) :
    HS.HermitianSpace (Fin (4 * s) → I) :=
  ofMatrix (pairFactorMatrix (fun p => HS.toMatrix (f p)))
    (pairFactorMatrix_hermitian _ (fun p => HS.toMatrix_hermitian (f p)))

omit [DecidableEq I] in
theorem pairFactorObservable_inner {s : ℕ}
    (f g : Fin (2 * s) → HS.HermitianSpace (I × I)) :
    inner ℝ (pairFactorObservable f) (pairFactorObservable g) =
      ∏ p : Fin (2 * s), inner ℝ (f p) (g p) := by
  have htr : Matrix.trace (pairFactorMatrix (fun p => HS.toMatrix (f p)) *
      pairFactorMatrix (fun p => HS.toMatrix (g p))) =
      ∏ p : Fin (2 * s), Matrix.trace (HS.toMatrix (f p) * HS.toMatrix (g p)) := by
    rw [pairFactorMatrix_mul, pairFactorMatrix_trace]
  have hreal (p : Fin (2 * s)) :
      Matrix.trace (HS.toMatrix (f p) * HS.toMatrix (g p)) =
        (inner ℝ (f p) (g p) : ℂ) := by
    have hconj : star (Matrix.trace (HS.toMatrix (f p) * HS.toMatrix (g p))) =
        Matrix.trace (HS.toMatrix (f p) * HS.toMatrix (g p)) := by
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
        HS.toMatrix_hermitian, HS.toMatrix_hermitian, Matrix.trace_mul_comm]
    have him : (Matrix.trace (HS.toMatrix (f p) * HS.toMatrix (g p))).im = 0 := by
      have h := congrArg Complex.im hconj
      simp only [Complex.star_def, Complex.conj_im] at h
      linarith
    rw [HS.inner_eq_trace]
    exact Complex.ext rfl (by simp [him])
  rw [HS.inner_eq_trace]
  change (Matrix.trace (pairFactorMatrix (fun p => HS.toMatrix (f p)) *
    pairFactorMatrix (fun p => HS.toMatrix (g p)))).re = _
  rw [htr]
  simp_rw [hreal]
  rw [← Complex.ofReal_prod, Complex.ofReal_re]

theorem kCopyAction_pairFactorObservable {s : ℕ} (U : CMatrix I I) (hU : IsEncoding U)
    (f : Fin (2 * s) → HS.HermitianSpace (I × I)) :
    kCopyAction (4 * s) U hU (pairFactorObservable f) =
      pairFactorObservable (fun p => twoCopyAction U hU (f p)) := by
  apply HS.toMatrix_injective
  simp only [toMatrix_kCopyAction, pairFactorObservable, toMatrix_ofMatrix,
    tensorPower_eq_pairFactorMatrix, pairFactorMatrix_mul, toMatrix_twoCopyAction]

end SwapMomentTransfer

section PurityReturn

variable {W R H : Type*} [Fintype W] [DecidableEq W] [Nonempty W]
  [Fintype R] [DecidableEq R] [Fintype H] [DecidableEq H]

/-- Physical marginal purity of a density `σ` across `cut : W ≃ R ⊕ H`. -/
def cutPurity (cut : W ≃ R ⊕ H) (σ : Density (Basis W)) : ℝ :=
  purity ((σ.reindex (cutBasisEquiv cut)).marginalRight)

/-- `4s`-copy density tensor `ρ^{\otimes 4s}` in `KMomentSpace W (4 * s)`. -/
def densityPower4s (s : ℕ) (ρ : Density (Basis W)) : KMomentSpace W (4 * s) :=
  pairFactorObservable (fun _ : Fin (2 * s) => densityPair ρ)

/-- `4s`-copy padded swap observable: for `m ≤ 2 * s`, `m` copies of
`partialSwapObservable cut` and `2 * s - m` copies of `identityObservable`
(saturating at `2 * s` swaps for `m > 2 * s`), with exact norm `D^(2s)` for every `m`. -/
def cutSwapPadded (cut : W ≃ R ⊕ H) (s m : ℕ) : KMomentSpace W (4 * s) :=
  pairFactorObservable (fun p : Fin (2 * s) =>
    if p.val < m then partialSwapObservable cut else identityObservable)

omit [Nonempty W] in
theorem kCopyAction_densityPower4s (s : ℕ) (U : CMatrix (Basis W) (Basis W))
    (hU : IsEncoding U) (ρ : Density (Basis W)) :
    kCopyAction (4 * s) U hU (densityPower4s s ρ) =
      densityPower4s s (ρ.encode U hU) := by
  unfold densityPower4s
  rw [kCopyAction_pairFactorObservable]
  congr 1; funext p
  exact twoCopyAction_densityPair U hU ρ

omit [Nonempty W] in
theorem densityPower4s_norm_le_one (s : ℕ) (ρ : Density (Basis W)) :
    ‖densityPower4s s ρ‖ ≤ 1 := by
  have hsq : ‖densityPower4s s ρ‖ ^ 2 = (purity ρ ^ 2) ^ (2 * s) := by
    rw [← real_inner_self_eq_norm_sq, densityPower4s, pairFactorObservable_inner]
    simp only [real_inner_self_eq_norm_sq, densityPair_norm, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
  have hp1 : purity ρ ≤ 1 := purity_le_one ρ
  have hp0 : 0 ≤ purity ρ := (purity_pos ρ).le
  have hp2 : purity ρ ^ 2 ≤ 1 := by nlinarith
  have hpow : (purity ρ ^ 2) ^ (2 * s) ≤ 1 := pow_le_one₀ (sq_nonneg _) hp2
  nlinarith [norm_nonneg (densityPower4s s ρ)]

omit [Nonempty W] in
theorem cutSwapPadded_norm (cut : W ≃ R ⊕ H) (s m : ℕ) :
    ‖cutSwapPadded cut s m‖ = (Fintype.card (Basis W) : ℝ) ^ (2 * s) := by
  have hid_sq : inner ℝ (identityObservable (I := Basis W)) identityObservable =
      (Fintype.card (Basis W) : ℝ) ^ 2 := by
    rw [HS.inner_eq_trace, toMatrix_identityObservable, Matrix.mul_one, Matrix.trace_one,
      Fintype.card_prod, Complex.natCast_re, Nat.cast_mul, sq]
  have hsq : ‖cutSwapPadded cut s m‖ ^ 2 = ((Fintype.card (Basis W) : ℝ) ^ (2 * s)) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, cutSwapPadded, pairFactorObservable_inner]
    have hfac (p : Fin (2 * s)) :
        inner ℝ (if p.val < m then partialSwapObservable cut else identityObservable)
          (if p.val < m then partialSwapObservable cut else identityObservable) =
        (Fintype.card (Basis W) : ℝ) ^ 2 := by
      by_cases hp : p.val < m
      · rw [if_pos hp]; exact partialSwapObservable_inner_self cut
      · rw [if_neg hp]; exact hid_sq
    simp_rw [hfac]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm 2 (2 * s),
      pow_mul]
  have hn := norm_nonneg (cutSwapPadded cut s m)
  have hd : (0 : ℝ) ≤ (Fintype.card (Basis W) : ℝ) ^ (2 * s) := by positivity
  nlinarith

omit [Nonempty W] in
theorem cutSwapPadded_inner_densityPower4s (cut : W ≃ R ⊕ H) (s m : ℕ) (hm : m ≤ 2 * s)
    (σ : Density (Basis W)) :
    inner ℝ (cutSwapPadded cut s m) (densityPower4s s σ) = (cutPurity cut σ) ^ m := by
  rw [cutSwapPadded, densityPower4s, pairFactorObservable_inner]
  have hid : inner ℝ identityObservable (densityPair σ) = 1 := by
    rw [HS.inner_eq_trace, toMatrix_identityObservable, Matrix.one_mul, densityPair,
      toMatrix_pairObservable, Matrix.trace_kronecker, σ.trace_one, mul_one, Complex.one_re]
  have hswap : inner ℝ (partialSwapObservable cut) (densityPair σ) = cutPurity cut σ :=
    partialSwapObservable_density_pair cut σ
  have hterm (p : Fin (2 * s)) :
      inner ℝ (if p.val < m then partialSwapObservable cut else identityObservable) (densityPair σ) =
      if p.val < m then cutPurity cut σ else 1 := by
    by_cases hp : p.val < m
    · rw [if_pos hp, if_pos hp, hswap]
    · rw [if_neg hp, if_neg hp, hid]
  simp_rw [hterm]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  congr 1
  have hcard : (Finset.univ.filter (fun p : Fin (2 * s) => p.val < m)).card = m := by
    let e : Fin m ≃ {p : Fin (2 * s) // p ∈ Finset.univ.filter (fun p : Fin (2 * s) => p.val < m)} :=
      { toFun := fun i => ⟨⟨i.val, lt_of_lt_of_le i.isLt hm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩⟩
        invFun := fun p => ⟨p.1.val, (Finset.mem_filter.mp p.2).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [← Fintype.card_coe, ← Fintype.card_congr e, Fintype.card_fin]
  exact hcard

/-- Exact Haar centered `2s`-th purity moment of `ρ` across `cut` under `frameHaar`. -/
def haarCenteredPurityMoment (cut : W ≃ R ⊕ H) (ρ : Density (Basis W)) (μ : ℝ) (s : ℕ) : ℝ :=
  ∫ U : Matrix.unitaryGroup (Basis W) ℂ,
    |cutPurity cut (ρ.encode U.val (Matrix.mem_unitaryGroup_iff'.mp U.property)) - μ| ^ (2 * s)
      ∂frameHaar

/-- Step 4 of `prop:iid` (`app_d.tex:119-123`): for any fixed suffix unitary `V`, any density `ρ`,
any center `μ` with `|μ| ≤ 1`, and any comparison-set spectral gap `γ ≥ 0` at order `4s`,
the native-word centered `2s`-th purity moment differs from the Haar centered `2s`-th purity
moment by at most `(2 D)^(2s) * exp(-γ L / (4 s_n^2))`. -/
theorem native_fixed_suffix_centered_purity_moment_transfer (cut : W ≃ R ⊕ H)
    (V : CMatrix (Basis W) (Basis W)) (hV : IsEncoding V)
    (ρ : Density (Basis W)) (μ : ℝ) (hμ : |μ| ≤ 1) (s L : ℕ)
    {J : Type*} [Fintype J] (law : FiniteLaw J)
    (gate : J → ComparisonGate W) (phase : J → ℂ) (hphase : ∀ j, ‖phase j‖ = 1)
    (γ : ℝ) (hγ0 : 0 ≤ γ)
    (hgap : ∀ v ∈ (haarInvariant (W := W) (4 * s))ᗮ,
      γ * ‖v‖ ^ 2 ≤ inner ℝ v (v - ∑ j : J, law.mass j •
        kCopyAction (4 * s) (phase j • (gate j).matrix)
          (smul_isEncoding (phase j) (hphase j) (gate j).matrix (gate j).isometry) v)) :
    |(∑ u : NativeWord W L, (nativeWordLaw W L).mass u *
        |cutPurity cut (ρ.encode (V * nativeWordMatrix u)
          (square_isometry_mul V _ hV (native_word_isometry u))) - μ| ^ (2 * s)) -
      haarCenteredPurityMoment cut ρ μ s| ≤
      (2 * (Fintype.card (Basis W) : ℝ)) ^ (2 * s) *
        Real.exp (-γ * (L : ℝ) / (4 * ((Fintype.card W * (Fintype.card W + 2) : ℕ) : ℝ) ^ 2)) := by
  let s_n : ℕ := Fintype.card W * (Fintype.card W + 2)
  let η : ℝ := Real.exp (-γ * (L : ℝ) / (4 * (s_n : ℝ) ^ 2))
  have hmix : ‖kNativeWordExpectation (4 * s) L (densityPower4s s ρ) -
      haarAverage (W := W) (4 * s) (densityPower4s s ρ)‖ ≤ η := by
    have h := (native_gap_from_comparison_gap (W := W) (4 * s) law gate phase hphase γ hγ0 hgap).2 L
      (densityPower4s s ρ)
    exact h.trans (mul_le_of_le_one_right (Real.exp_pos _).le (densityPower4s_norm_le_one s ρ))
  have hbin (x : ℝ) : |x - μ| ^ (2 * s) =
      ∑ m ∈ Finset.range (2 * s + 1),
        (Nat.choose (2 * s) m : ℝ) * (-μ) ^ (2 * s - m) * x ^ m := by
    have heven : |x - μ| ^ (2 * s) = (x - μ) ^ (2 * s) := by
      rw [pow_mul, sq_abs, ← pow_mul]
    rw [heven, sub_eq_add_neg, add_pow]
    refine Finset.sum_congr rfl fun m _ => by ring
  have hnat_m (m : ℕ) (hm : m ≤ 2 * s) :
      (∑ u : NativeWord W L, (nativeWordLaw W L).mass u *
        (cutPurity cut (ρ.encode (V * nativeWordMatrix u)
          (square_isometry_mul V _ hV (native_word_isometry u)))) ^ m) =
      inner ℝ (cutSwapPadded cut s m)
        (kCopyAction (4 * s) V hV (kNativeWordExpectation (4 * s) L (densityPower4s s ρ))) := by
    rw [kNativeWordExpectation, map_sum, inner_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    unfold kNativeWordAction
    rw [map_smul, real_inner_smul_right, ← kCopyAction_mul, kCopyAction_densityPower4s,
      cutSwapPadded_inner_densityPower4s cut s m hm]
  have hhaar_m (m : ℕ) (hm : m ≤ 2 * s) :
      (∫ U : Matrix.unitaryGroup (Basis W) ℂ,
        (cutPurity cut (ρ.encode U.val (Matrix.mem_unitaryGroup_iff'.mp U.property))) ^ m ∂frameHaar) =
      inner ℝ (cutSwapPadded cut s m)
        (kCopyAction (4 * s) V hV (haarAverage (W := W) (4 * s) (densityPower4s s ρ))) := by
    have hVfix : kCopyAction (4 * s) V hV (haarAverage (W := W) (4 * s) (densityPower4s s ρ)) =
        haarAverage (W := W) (4 * s) (densityPower4s s ρ) :=
      haarAverage_mem_invariant (4 * s) (densityPower4s s ρ)
        ⟨V, Matrix.mem_unitaryGroup_iff'.mpr hV⟩
    rw [hVfix]
    have hint := kCopyAction_unitary_integrable (W := W) (4 * s) (densityPower4s s ρ)
    have hcomm := (innerSL ℝ (cutSwapPadded cut s m)).integral_comp_comm hint
    change _ = (innerSL ℝ (cutSwapPadded cut s m)) (haarAverage (W := W) (4 * s) (densityPower4s s ρ))
    rw [haarAverage, ← hcomm]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
    change _ = inner ℝ (cutSwapPadded cut s m)
      (kCopyAction (4 * s) U.val (Matrix.mem_unitaryGroup_iff'.mp U.property) (densityPower4s s ρ))
    rw [kCopyAction_densityPower4s, cutSwapPadded_inner_densityPower4s cut s m hm]
  have hdiff_m (m : ℕ) (hm : m ≤ 2 * s) :
      |(∑ u : NativeWord W L, (nativeWordLaw W L).mass u *
          (cutPurity cut (ρ.encode (V * nativeWordMatrix u)
            (square_isometry_mul V _ hV (native_word_isometry u)))) ^ m) -
        (∫ U : Matrix.unitaryGroup (Basis W) ℂ,
          (cutPurity cut (ρ.encode U.val (Matrix.mem_unitaryGroup_iff'.mp U.property))) ^ m ∂frameHaar)| ≤
        (Fintype.card (Basis W) : ℝ) ^ (2 * s) * η := by
    rw [hnat_m m hm, hhaar_m m hm, ← inner_sub_right, ← map_sub]
    calc
      |inner ℝ (cutSwapPadded cut s m)
          (kCopyAction (4 * s) V hV (kNativeWordExpectation (4 * s) L (densityPower4s s ρ) -
            haarAverage (W := W) (4 * s) (densityPower4s s ρ)))|
        ≤ ‖cutSwapPadded cut s m‖ *
            ‖kCopyAction (4 * s) V hV (kNativeWordExpectation (4 * s) L (densityPower4s s ρ) -
              haarAverage (W := W) (4 * s) (densityPower4s s ρ))‖ :=
            abs_real_inner_le_norm _ _
      _ = (Fintype.card (Basis W) : ℝ) ^ (2 * s) *
            ‖kNativeWordExpectation (4 * s) L (densityPower4s s ρ) -
              haarAverage (W := W) (4 * s) (densityPower4s s ρ)‖ := by
            rw [cutSwapPadded_norm, (kCopyAction (4 * s) V hV).norm_map]
      _ ≤ (Fintype.card (Basis W) : ℝ) ^ (2 * s) * η :=
            mul_le_mul_of_nonneg_left hmix (by positivity)
  have hint_m (m : ℕ) (hm : m ≤ 2 * s) :
      Integrable (fun U : Matrix.unitaryGroup (Basis W) ℂ =>
        (Nat.choose (2 * s) m : ℝ) * (-μ) ^ (2 * s - m) *
          (cutPurity cut (ρ.encode U.val (Matrix.mem_unitaryGroup_iff'.mp U.property))) ^ m)
        frameHaar := by
    have hcont : Continuous (fun U : Matrix.unitaryGroup (Basis W) ℂ =>
        (cutPurity cut (ρ.encode U.val (Matrix.mem_unitaryGroup_iff'.mp U.property))) ^ m) := by
      have heq : (fun U : Matrix.unitaryGroup (Basis W) ℂ =>
          (cutPurity cut (ρ.encode U.val (Matrix.mem_unitaryGroup_iff'.mp U.property))) ^ m) =
          fun U => inner ℝ (cutSwapPadded cut s m)
            (kCopyAction (4 * s) U.val (Matrix.mem_unitaryGroup_iff'.mp U.property)
              (densityPower4s s ρ)) := by
        funext U
        rw [kCopyAction_densityPower4s, cutSwapPadded_inner_densityPower4s cut s m hm]
      rw [heq]
      exact (innerSL ℝ (cutSwapPadded cut s m)).continuous.comp
        (kCopyAction_unitary_continuous (4 * s) _)
    exact (continuous_const.mul hcont).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hnat_exp :
      (∑ u : NativeWord W L, (nativeWordLaw W L).mass u *
        |cutPurity cut (ρ.encode (V * nativeWordMatrix u)
          (square_isometry_mul V _ hV (native_word_isometry u))) - μ| ^ (2 * s)) =
      ∑ m ∈ Finset.range (2 * s + 1),
        (Nat.choose (2 * s) m : ℝ) * (-μ) ^ (2 * s - m) *
          (∑ u : NativeWord W L, (nativeWordLaw W L).mass u *
            (cutPurity cut (ρ.encode (V * nativeWordMatrix u)
              (square_isometry_mul V _ hV (native_word_isometry u)))) ^ m) := by
    simp_rw [hbin, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    refine Finset.sum_congr rfl fun u _ => by ring
  have hhaar_exp :
      haarCenteredPurityMoment cut ρ μ s =
      ∑ m ∈ Finset.range (2 * s + 1),
        (Nat.choose (2 * s) m : ℝ) * (-μ) ^ (2 * s - m) *
          (∫ U : Matrix.unitaryGroup (Basis W) ℂ,
            (cutPurity cut (ρ.encode U.val (Matrix.mem_unitaryGroup_iff'.mp U.property))) ^ m
              ∂frameHaar) := by
    unfold haarCenteredPurityMoment
    simp_rw [hbin]
    rw [MeasureTheory.integral_finset_sum _ (fun m hm => hint_m m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)))]
    refine Finset.sum_congr rfl fun m _ => ?_
    exact MeasureTheory.integral_const_mul _ _
  rw [hnat_exp, hhaar_exp, ← Finset.sum_sub_distrib]
  have htri : |∑ m ∈ Finset.range (2 * s + 1),
      ((Nat.choose (2 * s) m : ℝ) * (-μ) ^ (2 * s - m) *
        (∑ u : NativeWord W L, (nativeWordLaw W L).mass u *
          (cutPurity cut (ρ.encode (V * nativeWordMatrix u)
            (square_isometry_mul V _ hV (native_word_isometry u)))) ^ m) -
      (Nat.choose (2 * s) m : ℝ) * (-μ) ^ (2 * s - m) *
        (∫ U : Matrix.unitaryGroup (Basis W) ℂ,
          (cutPurity cut (ρ.encode U.val (Matrix.mem_unitaryGroup_iff'.mp U.property))) ^ m
            ∂frameHaar))| ≤
      ∑ m ∈ Finset.range (2 * s + 1),
        (Nat.choose (2 * s) m : ℝ) * |μ| ^ (2 * s - m) *
          ((Fintype.card (Basis W) : ℝ) ^ (2 * s) * η) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m hm => ?_)
    have hmle : m ≤ 2 * s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    rw [← mul_sub, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_pow, abs_neg]
    exact mul_le_mul_of_nonneg_left (hdiff_m m hmle) (by positivity)
  have hbin_sum :
      (∑ m ∈ Finset.range (2 * s + 1),
        (Nat.choose (2 * s) m : ℝ) * |μ| ^ (2 * s - m) *
          ((Fintype.card (Basis W) : ℝ) ^ (2 * s) * η)) =
      (1 + |μ|) ^ (2 * s) * ((Fintype.card (Basis W) : ℝ) ^ (2 * s) * η) := by
    rw [← Finset.sum_mul]
    congr 1
    rw [add_pow]
    refine Finset.sum_congr rfl fun m _ => by simp [mul_comm]
  have h1μ : (1 + |μ|) ^ (2 * s) ≤ (2 : ℝ) ^ (2 * s) :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  calc
    _ ≤ (1 + |μ|) ^ (2 * s) * ((Fintype.card (Basis W) : ℝ) ^ (2 * s) * η) :=
          hbin_sum ▸ htri
    _ ≤ (2 : ℝ) ^ (2 * s) * ((Fintype.card (Basis W) : ℝ) ^ (2 * s) * η) :=
          mul_le_mul_of_nonneg_right h1μ (by positivity)
    _ = (2 * (Fintype.card (Basis W) : ℝ)) ^ (2 * s) * η := by
          rw [mul_pow, mul_assoc]

end PurityReturn

section HistoryInstantiation

variable {D F Z : Type*} [Fintype D] [DecidableEq D]
  [Fintype F] [DecidableEq F] [Fintype Z] [DecidableEq Z]
  [Nonempty (ClassicalWires D F Z)] {n : ℕ}

private theorem density_encode_congr {I : Type*} [Fintype I] [DecidableEq I]
    (ρ : Density I) {U V : CMatrix I I} (hU : IsEncoding U) (hV : IsEncoding V) (hUV : U = V) :
    ρ.encode U hU = ρ.encode V hV := by
  subst hUV; rfl

/-- At positive clock `0 < c.val`, averaging over the retained suffix leaves the initial
iid native word law intact and returns the uniform centered `2s`-th purity moment bound on
`nativeHistoryLaw` directly from a comparison-set spectral gap at order `4s`. -/
theorem native_history_centered_purity_moment_from_gap
    (order : ClassicalWires D F Z ≃ Fin (n + 1)) (L : ℕ) (depth : Fin n → ℕ)
    (c : EvaporationClock (n + 1)) (hc : 0 < c.val)
    (ρ : Density (Basis (ClassicalWires D F Z))) (μ : ℝ) (hμ : |μ| ≤ 1) (s : ℕ)
    {J : Type*} [Fintype J] (law : FiniteLaw J)
    (gate : J → ComparisonGate (ClassicalWires D F Z)) (phase : J → ℂ)
    (hphase : ∀ j, ‖phase j‖ = 1) (γ : ℝ) (hγ0 : 0 ≤ γ)
    (hgap : ∀ v ∈ (haarInvariant (W := ClassicalWires D F Z) (4 * s))ᗮ,
      γ * ‖v‖ ^ 2 ≤ inner ℝ v (v - ∑ j : J, law.mass j •
        kCopyAction (4 * s) (phase j • (gate j).matrix)
          (smul_isEncoding (phase j) (hphase j) (gate j).matrix (gate j).isometry) v)) :
    (∑ h : NativeHistory order L depth,
      (nativeHistoryLaw order L depth).mass h *
        |nativePrefixPurity (physicalCut order c.val) order h c.val ρ - μ| ^ (2 * s)) ≤
      haarCenteredPurityMoment (physicalCut order c.val) ρ μ s +
        (2 * (Fintype.card (Basis (ClassicalWires D F Z)) : ℝ)) ^ (2 * s) *
          Real.exp (-γ * (L : ℝ) /
            (4 * ((Fintype.card (ClassicalWires D F Z) *
              (Fintype.card (ClassicalWires D F Z) + 2) : ℕ) : ℝ) ^ 2)) := by
  rw [native_history_average]
  let err : ℝ := (2 * (Fintype.card (Basis (ClassicalWires D F Z)) : ℝ)) ^ (2 * s) *
    Real.exp (-γ * (L : ℝ) /
      (4 * ((Fintype.card (ClassicalWires D F Z) *
        (Fintype.card (ClassicalWires D F Z) + 2) : ℕ) : ℝ) ^ 2))
  calc
    (∑ suf : NativeSuffix order depth, (nativeSuffixLaw order depth).mass suf *
        ∑ u : NativeWord (ClassicalWires D F Z) L,
          (nativeWordLaw (ClassicalWires D F Z) L).mass u *
            |nativePrefixPurity (physicalCut order c.val) order (u, suf) c.val ρ - μ| ^ (2 * s))
      ≤ ∑ suf : NativeSuffix order depth, (nativeSuffixLaw order depth).mass suf *
          (haarCenteredPurityMoment (physicalCut order c.val) ρ μ s + err) := by
          refine Finset.sum_le_sum fun suf _ =>
            mul_le_mul_of_nonneg_left ?_ ((nativeSuffixLaw order depth).nonneg suf)
          let V := nativeListMatrix (nativeTailPrefix order suf c.val)
          have hV : IsEncoding V := native_list_isometry _
          have hpt (u : NativeWord (ClassicalWires D F Z) L) :
              nativePrefixPurity (physicalCut order c.val) order (u, suf) c.val ρ =
                cutPurity (physicalCut order c.val)
                  (ρ.encode (V * nativeWordMatrix u)
                    (square_isometry_mul V _ hV (native_word_isometry u))) := by
            unfold nativePrefixPurity cutPurity
            refine congrArg
              (fun σ : Density (Basis (ClassicalWires D F Z)) =>
                purity ((σ.reindex (cutBasisEquiv (physicalCut order c.val))).marginalRight)) ?_
            exact density_encode_congr ρ _ _
              (native_sampled_positive_prefix order (u, suf) c.val hc)
          simp_rw [hpt]
          have hb := native_fixed_suffix_centered_purity_moment_transfer
            (physicalCut order c.val) V hV ρ μ hμ s L law gate phase hphase γ hγ0 hgap
          exact (abs_le.mp hb).2 |> fun h => by linarith
    _ = haarCenteredPurityMoment (physicalCut order c.val) ρ μ s + err := by
          rw [← Finset.sum_mul, (nativeSuffixLaw order depth).total, one_mul]

omit [Nonempty (ClassicalWires D F Z)] in
/-- At clock zero, the radiation register is empty so `nativePrefixPurity` equals `1` identically. -/
theorem nativePrefixPurity_clock_zero
    (order : ClassicalWires D F Z ≃ Fin (n + 1)) {L : ℕ} {depth : Fin n → ℕ}
    (h : NativeHistory order L depth) (t : ℕ) (ht : t = 0)
    (ρ : Density (Basis (ClassicalWires D F Z))) :
    nativePrefixPurity (physicalCut order t) order h t ρ = 1 := by
  subst ht
  let x₀ : Basis (Radiation order 0) := fun w => False.elim (Nat.not_lt_zero _ w.property)
  have huniq : ∀ y : Basis (Radiation order 0), y = x₀ :=
    fun y => funext fun w => False.elim (Nat.not_lt_zero _ w.property)
  let σ : Density (Basis (Radiation order 0)) :=
    ((nativePrefixDensity order h 0 ρ).reindex (cutBasisEquiv (physicalCut order 0))).marginalRight
  have htr : σ.matrix x₀ x₀ = 1 := by
    have h1 := σ.trace_one
    rw [Matrix.trace, Fintype.sum_eq_single x₀ (fun y hy => False.elim (hy (huniq y)))] at h1
    simpa only [Matrix.diag_apply] using h1
  change (Matrix.trace (σ.matrix * σ.matrix)).re = 1
  rw [Matrix.trace, Fintype.sum_eq_single x₀ (fun y hy => False.elim (hy (huniq y))),
    Matrix.diag_apply, Matrix.mul_apply,
    Fintype.sum_eq_single x₀ (fun y hy => False.elim (hy (huniq y))),
    htr, mul_one, Complex.one_re]

/-- Classical conditioned centered `2s`-th purity moment on `nativeHistoryLaw` from a
comparison-set spectral gap at order `4s`. -/
theorem classical_centered_moment_from_gap
    (order : ClassicalWires D F Z ≃ Fin (n + 1)) (L : ℕ) (depth : Fin n → ℕ)
    (c : EvaporationClock (n + 1)) (hc : 0 < c.val) (l : ClassicalCatalog D F)
    (μ : ℝ) (hμ : |μ| ≤ 1) (s : ℕ)
    {J : Type*} [Fintype J] (law : FiniteLaw J)
    (gate : J → ComparisonGate (ClassicalWires D F Z)) (phase : J → ℂ)
    (hphase : ∀ j, ‖phase j‖ = 1) (γ : ℝ) (hγ0 : 0 ≤ γ)
    (hgap : ∀ v ∈ (haarInvariant (W := ClassicalWires D F Z) (4 * s))ᗮ,
      γ * ‖v‖ ^ 2 ≤ inner ℝ v (v - ∑ j : J, law.mass j •
        kCopyAction (4 * s) (phase j • (gate j).matrix)
          (smul_isEncoding (phase j) (hphase j) (gate j).matrix (gate j).isometry) v)) :
    classicalCenteredMoment order L depth c l μ s ≤
      haarCenteredPurityMoment (physicalCut order c.val)
        (classicalScheduleInitial (Z := Z) l.1 l.2).marginalRight μ s +
        (2 * (Fintype.card (Basis (ClassicalWires D F Z)) : ℝ)) ^ (2 * s) *
          Real.exp (-γ * (L : ℝ) /
            (4 * ((Fintype.card (ClassicalWires D F Z) *
              (Fintype.card (ClassicalWires D F Z) + 2) : ℕ) : ℝ) ^ 2)) :=
  native_history_centered_purity_moment_from_gap order L depth c hc
    (classicalScheduleInitial (Z := Z) l.1 l.2).marginalRight μ hμ s
    law gate phase hphase γ hγ0 hgap

/-- Quantum conditioned centered `2s`-th purity moment on `nativeHistoryLaw` (retaining `Ref`)
from a comparison-set spectral gap at order `4s`. -/
theorem quantum_centered_moment_from_gap
    (order : ClassicalWires D F Z ≃ Fin (n + 1)) (L : ℕ) (depth : Fin n → ℕ)
    (c : EvaporationClock (n + 1)) (hc : 0 < c.val) (f : F → Bool)
    (μ : ℝ) (hμ : |μ| ≤ 1) (s : ℕ)
    {J : Type*} [Fintype J] (law : FiniteLaw J)
    (gate : J → ComparisonGate (ClassicalWires D F Z)) (phase : J → ℂ)
    (hphase : ∀ j, ‖phase j‖ = 1) (γ : ℝ) (hγ0 : 0 ≤ γ)
    (hgap : ∀ v ∈ (haarInvariant (W := ClassicalWires D F Z) (4 * s))ᗮ,
      γ * ‖v‖ ^ 2 ≤ inner ℝ v (v - ∑ j : J, law.mass j •
        kCopyAction (4 * s) (phase j • (gate j).matrix)
          (smul_isEncoding (phase j) (hphase j) (gate j).matrix (gate j).isometry) v)) :
    quantumCenteredMoment order L depth c f μ s ≤
      haarCenteredPurityMoment (physicalCut order c.val)
        (quantumScheduleInitial (D := D) (Z := Z) f).marginalRight μ s +
        (2 * (Fintype.card (Basis (ClassicalWires D F Z)) : ℝ)) ^ (2 * s) *
          Real.exp (-γ * (L : ℝ) /
            (4 * ((Fintype.card (ClassicalWires D F Z) *
              (Fintype.card (ClassicalWires D F Z) + 2) : ℕ) : ℝ) ^ 2)) :=
  native_history_centered_purity_moment_from_gap order L depth c hc
    (quantumScheduleInitial (D := D) (Z := Z) f).marginalRight μ hμ s
    law gate phase hphase γ hγ0 hgap

/-- Direct wiring of the comparison-set spectral gap and Haar centered `2s`-th purity moments
into `NativeHighMomentTail.positive_outside_of_centered_moments` on the actual
`nativeHistoryLaw` (simultaneously over all clocks outside the window and both full catalogues). -/
theorem positive_outside_from_comparison_gap (j : ℕ) (hj : 0 < j)
    (order : ClassicalWires D F Z ≃ Fin (n + 1)) (L : ℕ) (depth : Fin n → ℕ)
    (w s : ℕ) (hs : 1 ≤ s) (e : ℝ) (he : 0 ≤ e)
    (μC aC : EvaporationClock (n + 1) → ClassicalCatalog D F → ℝ)
    (μQ aQ : EvaporationClock (n + 1) → (F → Bool) → ℝ)
    {J : Type*} [Fintype J] (law : FiniteLaw J)
    (gate : J → ComparisonGate (ClassicalWires D F Z)) (phase : J → ℂ)
    (hphase : ∀ j', ‖phase j'‖ = 1) (γ : ℝ) (hγ0 : 0 ≤ γ)
    (hgap : ∀ v ∈ (haarInvariant (W := ClassicalWires D F Z) (4 * s))ᗮ,
      γ * ‖v‖ ^ 2 ≤ inner ℝ v (v - ∑ j' : J, law.mass j' •
        kCopyAction (4 * s) (phase j' • (gate j').matrix)
          (smul_isEncoding (phase j') (hphase j') (gate j').matrix (gate j').isometry) v))
    (hC : ∀ c l, FarCut (n + 1) 0 w c →
      0 < aC c l ∧
      |μC c l| ≤ 1 ∧
      (c.val = 0 → μC c l = 1) ∧
      μC c l + aC c l ≤ purityThreshold j (tropicalCeiling (n + 1) 0 c.val) ∧
      (0 < c.val →
        haarCenteredPurityMoment (physicalCut order c.val)
          (classicalScheduleInitial (Z := Z) l.1 l.2).marginalRight (μC c l) s +
          (2 * (Fintype.card (Basis (ClassicalWires D F Z)) : ℝ)) ^ (2 * s) *
            Real.exp (-γ * (L : ℝ) /
              (4 * ((Fintype.card (ClassicalWires D F Z) *
                (Fintype.card (ClassicalWires D F Z) + 2) : ℕ) : ℝ) ^ 2)) ≤
          e * (aC c l) ^ (2 * s)))
    (hQ : ∀ c f, FarCut (n + 1) (Fintype.card D) w c →
      0 < aQ c f ∧
      |μQ c f| ≤ 1 ∧
      (c.val = 0 → μQ c f = 1) ∧
      μQ c f + aQ c f ≤ purityThreshold j (tropicalCeiling (n + 1) (Fintype.card D) c.val) ∧
      (0 < c.val →
        haarCenteredPurityMoment (physicalCut order c.val)
          (quantumScheduleInitial (D := D) (Z := Z) f).marginalRight (μQ c f) s +
          (2 * (Fintype.card (Basis (ClassicalWires D F Z)) : ℝ)) ^ (2 * s) *
            Real.exp (-γ * (L : ℝ) /
              (4 * ((Fintype.card (ClassicalWires D F Z) *
                (Fintype.card (ClassicalWires D F Z) + 2) : ℕ) : ℝ) ^ 2)) ≤
          e * (aQ c f) ^ (2 * s))) :
    eventMass (nativeHistoryLaw order L depth) (PositiveOutside j hj order w) ≤
      (((n + 2) * (2 ^ (Fintype.card D + Fintype.card F) + 2 ^ Fintype.card F) : ℕ) : ℝ) * e := by
  apply positive_outside_of_centered_moments j hj order L depth w s hs e he μC aC μQ aQ
  · intro c l hf
    rcases hC c l hf with ⟨ha, hμ, hμ0, hth, hmom⟩
    refine ⟨ha, hth, ?_⟩
    by_cases hc0 : c.val = 0
    · have hzero : classicalCenteredMoment order L depth c l (μC c l) s = 0 := by
        unfold classicalCenteredMoment classicalPurity
        rw [hμ0 hc0]
        refine Finset.sum_eq_zero fun h _ => ?_
        have hp : nativePrefixPurity (physicalCut order c.val) order h c.val
            (classicalScheduleInitial (Z := Z) l.1 l.2).marginalRight = 1 :=
          nativePrefixPurity_clock_zero order h c.val hc0 _
        rw [hp, sub_self, abs_zero, zero_pow (by omega), mul_zero]
      rw [hzero]
      exact mul_nonneg he (pow_nonneg ha.le _)
    · exact (classical_centered_moment_from_gap order L depth c (Nat.pos_of_ne_zero hc0) l
        (μC c l) hμ s law gate phase hphase γ hγ0 hgap).trans (hmom (Nat.pos_of_ne_zero hc0))
  · intro c f hf
    rcases hQ c f hf with ⟨ha, hμ, hμ0, hth, hmom⟩
    refine ⟨ha, hth, ?_⟩
    by_cases hc0 : c.val = 0
    · have hzero : quantumCenteredMoment order L depth c f (μQ c f) s = 0 := by
        unfold quantumCenteredMoment quantumPurity
        rw [hμ0 hc0]
        refine Finset.sum_eq_zero fun h _ => ?_
        have hp : nativePrefixPurity (physicalCut order c.val) order h c.val
            (quantumScheduleInitial (D := D) (Z := Z) f).marginalRight = 1 :=
          nativePrefixPurity_clock_zero order h c.val hc0 _
        rw [hp, sub_self, abs_zero, zero_pow (by omega), mul_zero]
      rw [hzero]
      exact mul_nonneg he (pow_nonneg ha.le _)
    · exact (quantum_centered_moment_from_gap order L depth c (Nat.pos_of_ne_zero hc0) f
        (μQ c f) hμ s law gate phase hphase γ hγ0 hgap).trans (hmom (Nat.pos_of_ne_zero hc0))

/-- Direct wiring of the comparison-set spectral gap at order `4` (`s = 1`) and Haar centered
second purity moments into `CriticalMomentReturn` for both classical and quantum all-clock
hiddenness magnitude tails (including inside the window). -/
theorem all_clock_magnitude_from_comparison_gap (j : ℕ) (hj : 0 < j)
    (order : ClassicalWires D F Z ≃ Fin (n + 1)) (L : ℕ) (depth : Fin n → ℕ)
    (targetC targetQ : EvaporationClock (n + 1) → Fin ((n + 1) * j + 1))
    (μC aC μQ aQ : EvaporationClock (n + 1) → ℝ) (e : ℝ) (he : 0 ≤ e)
    (haC : ∀ c, 0 < aC c) (haQ : ∀ c, 0 < aQ c)
    (hμC : ∀ c, |μC c| ≤ 1) (hμQ : ∀ c, |μQ c| ≤ 1)
    (hμC0 : ∀ c : EvaporationClock (n + 1), c.val = 0 → μC c = 1)
    (hμQ0 : ∀ c : EvaporationClock (n + 1), c.val = 0 → μQ c = 1)
    (hgapC : ∀ c l (h : NativeHistory order L depth),
      classicalIndex j hj order h c l ≠ targetC c → aC c ≤ |classicalPurity order h c l - μC c|)
    (hgapQ : ∀ c f (h : NativeHistory order L depth),
      quantumIndex j hj order h c f ≠ targetQ c → aQ c ≤ |quantumPurity order h c f - μQ c|)
    {J : Type*} [Fintype J] (law : FiniteLaw J)
    (gate : J → ComparisonGate (ClassicalWires D F Z)) (phase : J → ℂ)
    (hphase : ∀ j', ‖phase j'‖ = 1) (γ : ℝ) (hγ0 : 0 ≤ γ)
    (hspec : ∀ v ∈ (haarInvariant (W := ClassicalWires D F Z) 4)ᗮ,
      γ * ‖v‖ ^ 2 ≤ inner ℝ v (v - ∑ j' : J, law.mass j' •
        kCopyAction 4 (phase j' • (gate j').matrix)
          (smul_isEncoding (phase j') (hphase j') (gate j').matrix (gate j').isometry) v))
    (hhaarC : ∀ c (l : ClassicalCatalog D F), 0 < c.val →
      haarCenteredPurityMoment (physicalCut order c.val)
        (classicalScheduleInitial (Z := Z) l.1 l.2).marginalRight (μC c) 1 +
        (2 * (Fintype.card (Basis (ClassicalWires D F Z)) : ℝ)) ^ 2 *
          Real.exp (-γ * (L : ℝ) /
            (4 * ((Fintype.card (ClassicalWires D F Z) *
              (Fintype.card (ClassicalWires D F Z) + 2) : ℕ) : ℝ) ^ 2)) ≤
        e * (aC c) ^ 2)
    (hhaarQ : ∀ c (f : F → Bool), 0 < c.val →
      haarCenteredPurityMoment (physicalCut order c.val)
        (quantumScheduleInitial (D := D) (Z := Z) f).marginalRight (μQ c) 1 +
        (2 * (Fintype.card (Basis (ClassicalWires D F Z)) : ℝ)) ^ 2 *
          Real.exp (-γ * (L : ℝ) /
            (4 * ((Fintype.card (ClassicalWires D F Z) *
              (Fintype.card (ClassicalWires D F Z) + 2) : ℕ) : ℝ) ^ 2)) ≤
        e * (aQ c) ^ 2)
    (η : ℝ) (hη : 0 < η) (hηhalf : η ≤ 1 / 2) :
    eventMass (nativeHistoryLaw order L depth) (fun h => ∃ c,
      ENNReal.ofReal (entropyAllowance ((n + 2) * ((n + 1) * j + 1)) η) <
        classicalCD j hj order h c) ≤ (n + 2 : ℝ) * e / η ∧
    eventMass (nativeHistoryLaw order L depth) (fun h => ∃ c,
      ENNReal.ofReal (entropyAllowance ((n + 2) * ((n + 1) * j + 1)) η) <
        quantumCD j hj order h c) ≤ (n + 2 : ℝ) * e / η := by
  refine ⟨?_, ?_⟩
  · apply classical_original_from_centered_squares j hj order L depth targetC μC aC e
      haC hgapC ?_ η hη hηhalf
    intro c l
    by_cases hc0 : c.val = 0
    · have hzero : classicalCenteredMoment order L depth c l (μC c) 1 = 0 := by
        unfold classicalCenteredMoment classicalPurity
        rw [hμC0 c hc0]
        refine Finset.sum_eq_zero fun h _ => ?_
        have hp : nativePrefixPurity (physicalCut order c.val) order h c.val
            (classicalScheduleInitial (Z := Z) l.1 l.2).marginalRight = 1 :=
          nativePrefixPurity_clock_zero order h c.val hc0 _
        rw [hp, sub_self, abs_zero, zero_pow (by decide), mul_zero]
      rw [hzero]
      exact mul_nonneg he (sq_nonneg _)
    · exact (classical_centered_moment_from_gap order L depth c (Nat.pos_of_ne_zero hc0) l
        (μC c) (hμC c) 1 law gate phase hphase γ hγ0 hspec).trans
        (hhaarC c l (Nat.pos_of_ne_zero hc0))
  · apply quantum_original_from_centered_squares j hj order L depth targetQ μQ aQ e
      haQ hgapQ ?_ η hη hηhalf
    intro c f
    by_cases hc0 : c.val = 0
    · have hzero : quantumCenteredMoment order L depth c f (μQ c) 1 = 0 := by
        unfold quantumCenteredMoment quantumPurity
        rw [hμQ0 c hc0]
        refine Finset.sum_eq_zero fun h _ => ?_
        have hp : nativePrefixPurity (physicalCut order c.val) order h c.val
            (quantumScheduleInitial (D := D) (Z := Z) f).marginalRight = 1 :=
          nativePrefixPurity_clock_zero order h c.val hc0 _
        rw [hp, sub_self, abs_zero, zero_pow (by decide), mul_zero]
      rw [hzero]
      exact mul_nonneg he (sq_nonneg _)
    · exact (quantum_centered_moment_from_gap order L depth c (Nat.pos_of_ne_zero hc0) f
        (μQ c) (hμQ c) 1 law gate phase hphase γ hγ0 hspec).trans
        (hhaarQ c f (Nat.pos_of_ne_zero hc0))

end HistoryInstantiation

#print axioms double_sum_deviation_sq
#print axioms kCopyAction_smul
#print axioms kNative_word_expectation
#print axioms kComparison_displacement_le
#print axioms native_gap_from_comparison_gap
#print axioms native_fixed_suffix_centered_purity_moment_transfer
#print axioms classical_centered_moment_from_gap
#print axioms quantum_centered_moment_from_gap
#print axioms positive_outside_from_comparison_gap
#print axioms all_clock_magnitude_from_comparison_gap

end SixBirdsBH.Limits.Hiddenness.NativeGapMomentReturn
