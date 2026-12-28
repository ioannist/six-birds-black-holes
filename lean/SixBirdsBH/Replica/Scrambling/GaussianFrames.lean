import SixBirdsBH.Replica.Scrambling.FullGram
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Topology.Algebra.Star.Unitary

/-! Radial complex Gaussian frames and the null event of a singular frame. -/
noncomputable section
open scoped ENNReal
open MeasureTheory MeasureTheory.Measure Set

namespace SixBirdsBH.Replica.Scrambling
open SixBirdsQGGR

variable {I : Type*} [Fintype I]

/-- Matrix entries as a real Euclidean source, using the Frobenius norm. -/
abbrev FrameSpace (I : Type*) [Fintype I] := EuclideanSpace ℂ (I × I)

local instance : InnerProductSpace ℝ (FrameSpace I) := InnerProductSpace.complexToReal

def frameMatrix (x : FrameSpace I) : CMatrix I I := fun i j => x (i, j)

def frameEntries (G : CMatrix I I) : FrameSpace I := WithLp.toLp 2 fun ij => G ij.1 ij.2

@[simp] theorem frameMatrix_entries (G : CMatrix I I) : frameMatrix (frameEntries G) = G := rfl

@[simp] theorem frameEntries_matrix (x : FrameSpace I) : frameEntries (frameMatrix x) = x := rfl

@[simp] theorem frameMatrix_add (x y : FrameSpace I) :
    frameMatrix (x + y) = frameMatrix x + frameMatrix y := rfl

@[simp] theorem frameEntries_add (G H : CMatrix I I) :
    frameEntries (G + H) = frameEntries G + frameEntries H := rfl

@[simp] theorem frameMatrix_smul (r : ℝ) (x : FrameSpace I) :
    frameMatrix (r • x) = r • frameMatrix x := rfl

@[simp] theorem frameEntries_smul (r : ℝ) (G : CMatrix I I) :
    frameEntries (r • G) = r • frameEntries G := rfl

private theorem continuous_frameMatrix : Continuous (frameMatrix (I := I)) := by
  apply continuous_matrix
  intro i j
  exact PiLp.continuous_apply 2 _ (i, j)

private def frameGaussianDensity (b : ℝ) (x : FrameSpace I) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-b * ‖x‖ ^ 2)) /
    ENNReal.ofReal ((Real.pi / b) ^ (Module.finrank ℝ (FrameSpace I) / 2 : ℝ))

/-- Independent centred complex Gaussian entries with radial density
proportional to `exp (-b * ‖G‖²_F)`. The complex standard law is `b = 1`. -/
def frameGaussian (b : ℝ) : Measure (FrameSpace I) := volume.withDensity (frameGaussianDensity b)

theorem isProbabilityMeasure_frameGaussian {b : ℝ} (hb : 0 < b) :
    IsProbabilityMeasure (frameGaussian (I := I) b) := by
  let Z := (Real.pi / b) ^ (Module.finrank ℝ (FrameSpace I) / 2 : ℝ)
  have hZ : 0 < Z := Real.rpow_pos_of_pos (div_pos Real.pi_pos hb) _
  have hc : Integrable (fun x : FrameSpace I => Complex.exp (-(b : ℂ) * ‖x‖ ^ 2)) := by
    simpa using GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
      (show 0 < (b : ℂ).re from hb) 0 (0 : FrameSpace I)
  have hint : Integrable (fun x : FrameSpace I => Real.exp (-b * ‖x‖ ^ 2)) := by
    simpa only [Complex.norm_exp, Complex.neg_re, Complex.mul_re,
      ← Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] using hc.norm
  have hlin : ∫⁻ x : FrameSpace I, ENNReal.ofReal (Real.exp (-b * ‖x‖ ^ 2)) ∂volume =
      ENNReal.ofReal Z := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => Real.exp_nonneg _),
      GaussianFourier.integral_rexp_neg_mul_sq_norm hb]
  refine ⟨?_⟩
  rw [frameGaussian, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  change (∫⁻ x : FrameSpace I, ENNReal.ofReal (Real.exp (-b * ‖x‖ ^ 2)) /
    ENNReal.ofReal Z ∂volume) = 1
  simp_rw [div_eq_mul_inv]
  rw [lintegral_mul_const _ (Measurable.ennreal_ofReal (by fun_prop)), hlin,
    ENNReal.mul_inv_cancel (ne_of_gt (ENNReal.ofReal_pos.mpr hZ)) ENNReal.ofReal_ne_top]

/-- Scalar translations reduce the singular locus to finite root sets on
every fibre. Fubini and Lebesgue translation invariance return to the original
frame, with no diagonal coordinate conditioned away. -/
theorem ae_frameMatrix_isUnit_volume [DecidableEq I] :
    ∀ᵐ x : FrameSpace I ∂volume, IsUnit (frameMatrix x) := by
  let μ : Measure (FrameSpace I) := volume
  let ν : Measure ℂ := volume
  let shift (z : ℂ) : FrameSpace I := frameEntries (Matrix.scalar I z)
  have hshift : Continuous shift := by
    apply (PiLp.continuous_toLp 2 _).comp
    apply continuous_pi
    intro p
    by_cases h : p.1 = p.2
    · simpa [shift, frameEntries, Matrix.scalar_apply, Matrix.diagonal, h] using
        (continuous_id : Continuous (fun z : ℂ => z))
    · simpa [shift, frameEntries, Matrix.scalar_apply, Matrix.diagonal, h] using
        (continuous_const : Continuous (fun _ : ℂ => (0 : ℂ)))
  have hunit : MeasurableSet {x : FrameSpace I | IsUnit (frameMatrix x)} := by
    simp only [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    exact (isClosed_singleton.preimage continuous_frameMatrix.matrix_det).measurableSet.compl
  have hp : MeasurableSet {p : FrameSpace I × ℂ | IsUnit (frameMatrix (p.1 + shift p.2))} :=
    hunit.preimage (continuous_fst.add (hshift.comp continuous_snd)).measurable
  have hprod : ∀ᵐ p ∂μ.prod ν, IsUnit (frameMatrix (p.1 + shift p.2)) := by
    rw [ae_prod_iff_ae_ae hp]
    refine ae_of_all _ fun x => ?_
    let M := frameMatrix x
    have hroots : {z : ℂ | (-M).charpoly.IsRoot z}.Finite :=
      Polynomial.finite_setOf_isRoot (Matrix.charpoly_monic (-M)).ne_zero
    filter_upwards [show ∀ᵐ z ∂ν, z ∉ {z : ℂ | (-M).charpoly.IsRoot z} from
      ae_iff.mpr (by simpa using hroots.measure_zero ν)] with z hz
    rw [frameMatrix_add, frameMatrix_entries, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    simpa only [Set.mem_setOf_eq, Polynomial.IsRoot, Matrix.eval_charpoly, sub_neg_eq_add,
      add_comm (Matrix.scalar I z) M] using hz
  have hswap : ∀ᵐ z ∂ν, ∀ᵐ x ∂μ, IsUnit (frameMatrix (x + shift z)) :=
    (ae_ae_comm hp).mp ((ae_prod_iff_ae_ae hp).mp hprod)
  obtain ⟨z, hz⟩ := hswap.exists
  have ht := measurePreserving_add_right μ (shift z)
  change ∀ᵐ x ∂μ, IsUnit (frameMatrix x)
  rw [← ht.map_eq, ae_map_iff ht.measurable.aemeasurable hunit]
  exact hz

theorem ae_frameMatrix_isUnit_gaussian [DecidableEq I] (b : ℝ) :
    ∀ᵐ x ∂frameGaussian (I := I) b, IsUnit (frameMatrix x) :=
  (withDensity_absolutelyContinuous _ _).ae_le ae_frameMatrix_isUnit_volume

open scoped Matrix in
private theorem frame_norm_sq (x : FrameSpace I) :
    ‖x‖ ^ 2 = (Matrix.trace ((frameMatrix x)ᴴ * frameMatrix x)).re := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [Matrix.trace, Matrix.diag, Complex.re_sum, Matrix.mul_apply,
    Matrix.conjTranspose_apply, frameMatrix]
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  simp [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re]

open scoped Matrix in
/-- Unitary row mixing on the Gaussian frames is an exact real isometry in
the Euclidean entry coordinates. -/
def leftFrameIsometry [DecidableEq I] (U : Matrix.unitaryGroup I ℂ) :
    FrameSpace I ≃ₗᵢ[ℝ] FrameSpace I where
  toLinearEquiv :=
    { toFun := fun x => frameEntries (U.val * frameMatrix x)
      invFun := fun x => frameEntries (U.valᴴ * frameMatrix x)
      left_inv := fun x => by
        simp [← Matrix.mul_assoc, show U.valᴴ * U.val = 1 from U.property.1]
      right_inv := fun x => by
        simp [← Matrix.mul_assoc, show U.val * U.valᴴ = 1 from U.property.2]
      map_add' := fun x y => by simp [Matrix.mul_add]
      map_smul' := fun r x => by simp }
  norm_map' x := by
    change ‖frameEntries (U.val * frameMatrix x)‖ = ‖x‖
    have h : ‖frameEntries (U.val * frameMatrix x)‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [frame_norm_sq, frame_norm_sq, frameMatrix_entries, Matrix.conjTranspose_mul,
        Matrix.mul_assoc _ U.valᴴ, ← Matrix.mul_assoc U.valᴴ,
        show U.valᴴ * U.val = 1 from U.property.1, Matrix.one_mul]
    nlinarith [norm_nonneg (frameEntries (U.val * frameMatrix x)), norm_nonneg x]

@[simp] theorem frameMatrix_leftFrameIsometry [DecidableEq I] (U : Matrix.unitaryGroup I ℂ)
    (x : FrameSpace I) : frameMatrix (leftFrameIsometry U x) = U.val * frameMatrix x := rfl

theorem measurePreserving_leftFrameIsometry [DecidableEq I] (U : Matrix.unitaryGroup I ℂ) (b : ℝ) :
    MeasurePreserving (leftFrameIsometry U) (frameGaussian b) (frameGaussian b) := by
  let e := leftFrameIsometry U
  refine ⟨e.continuous.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply e.continuous.measurable hs, frameGaussian,
    withDensity_apply _ (e.continuous.measurable hs), withDensity_apply _ hs,
    ← lintegral_indicator (e.continuous.measurable hs), ← lintegral_indicator hs]
  conv_rhs => rw [← e.measurePreserving.lintegral_comp_emb e.toHomeomorph.measurableEmbedding]
  apply lintegral_congr
  intro x
  have hd : frameGaussianDensity b (e x) = frameGaussianDensity b x := by
    simp [frameGaussianDensity, e.norm_map]
  by_cases hx : e x ∈ s
  · have hpre : x ∈ e ⁻¹' s := hx
    simp only [Set.indicator_of_mem hx, Set.indicator_of_mem hpre, hd]
  · have hpre : x ∉ e ⁻¹' s := hx
    simp only [Set.indicator_of_notMem hx, Set.indicator_of_notMem hpre]

section Haar

open scoped Matrix Matrix.Norms.L2Operator
variable [DecidableEq I]

local instance gaussianMatrixMeasurable : MeasurableSpace (CMatrix I I) := borel _
local instance gaussianMatrixBorel : BorelSpace (CMatrix I I) := ⟨rfl⟩

local instance : CompactSpace (Matrix.unitaryGroup I ℂ) := matrixUnitary_compact

private def frameUnitaryCompact : TopologicalSpace.PositiveCompacts (Matrix.unitaryGroup I ℂ) where
  carrier := univ
  isCompact' := isCompact_univ
  interior_nonempty' := by simp

/-- Normalized Haar measure on the actual finite-dimensional unitary group. -/
def frameHaar : Measure (Matrix.unitaryGroup I ℂ) := haarMeasure frameUnitaryCompact

theorem isProbabilityMeasure_frameHaar : IsProbabilityMeasure (frameHaar (I := I)) := ⟨haarMeasure_self⟩

local instance : IsProbabilityMeasure (frameHaar (I := I)) := isProbabilityMeasure_frameHaar
private instance : IsHaarMeasure (frameHaar (I := I)) := isHaarMeasure_haarMeasure _

/-- The unitary polar image, extended by the identity on the null singular set. -/
def framePolar (x : FrameSpace I) : Matrix.unitaryGroup I ℂ := by
  classical
  exact if h : IsUnit (frameMatrix x) then
      ⟨polarFrame (frameMatrix x), Matrix.mem_unitaryGroup_iff'.mpr (polarFrame_encoding _ h)⟩
    else 1

private theorem measurable_framePolar : Measurable (framePolar (I := I)) := by
  classical
  apply Measurable.subtype_mk
  change Measurable (fun x : FrameSpace I => (framePolar x).val)
  have hcoe : (fun x : FrameSpace I => (framePolar x).val) = fun x =>
      if IsUnit (frameMatrix x) then polarFrame (frameMatrix x) else (1 : CMatrix I I) := by
    funext x
    by_cases h : IsUnit (frameMatrix x) <;> simp [framePolar, h]
  rw [hcoe]
  refine Measurable.ite ?_ (polarFrame_measurable.comp continuous_frameMatrix.measurable)
    measurable_const
  simp only [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  exact (isClosed_singleton.preimage continuous_frameMatrix.matrix_det).measurableSet.compl

private theorem framePolar_left_ae (b : ℝ) (U : Matrix.unitaryGroup I ℂ) :
    (fun x => U * framePolar x) =ᵐ[frameGaussian b] framePolar ∘ leftFrameIsometry U := by
  filter_upwards [ae_frameMatrix_isUnit_gaussian (I := I) b] with x hx
  have hUx : IsUnit (frameMatrix (leftFrameIsometry U x)) := by
    rw [frameMatrix_leftFrameIsometry]
    exact (isUnit_iff_exists_inv.mpr ⟨star U.val, U.property.2⟩).mul hx
  apply Subtype.ext
  change U.val * (framePolar x).val = (framePolar (leftFrameIsometry U x)).val
  have hr : (framePolar (leftFrameIsometry U x)).val =
      polarFrame (frameMatrix (leftFrameIsometry U x)) := by
    simp only [framePolar, hUx, dite_true]
  rw [hr, frameMatrix_leftFrameIsometry]
  simp only [framePolar, hx, dite_true]
  exact (polarFrame_left _ _ U.property.1).symm

/-- Left invariance of the Gaussian source and polar equivariance make the
law of its unitary factor exactly normalized Haar. -/
theorem framePolar_map_eq_haar {b : ℝ} (hb : 0 < b) :
    (frameGaussian (I := I) b).map framePolar = frameHaar := by
  let μ : Measure (FrameSpace I) := frameGaussian b
  let law := μ.map framePolar
  haveI : IsProbabilityMeasure μ := isProbabilityMeasure_frameGaussian hb
  haveI : IsProbabilityMeasure law := Measure.isProbabilityMeasure_map measurable_framePolar.aemeasurable
  haveI : IsMulLeftInvariant law := ⟨fun U => by
    rw [Measure.map_map (measurable_const_mul U) measurable_framePolar]
    change (frameGaussian b).map (fun x => U * framePolar x) = law
    rw [Measure.map_congr (framePolar_left_ae b U),
      ← Measure.map_map measurable_framePolar (leftFrameIsometry U).continuous.measurable,
      (measurePreserving_leftFrameIsometry U b).map_eq]⟩
  haveI : IsHaarMeasure law := isHaarMeasure_of_isCompact_nonempty_interior law univ isCompact_univ
    (by simp) (by simp) (by simp)
  exact isHaarMeasure_eq_of_isProbabilityMeasure law frameHaar

/-- The two polar factors from independent source draws have the product
Haar law, with their actual Gaussian frame maps retained. -/
theorem independent_framePolar_haar {b : ℝ} (hb : 0 < b) :
    ((frameGaussian (I := I) b).prod (frameGaussian (I := I) b)).map (Prod.map framePolar framePolar) =
      (frameHaar (I := I)).prod (frameHaar (I := I)) := by
  haveI : IsProbabilityMeasure (frameGaussian (I := I) b) := isProbabilityMeasure_frameGaussian hb
  rw [← Measure.map_prod_map _ _ measurable_framePolar measurable_framePolar, framePolar_map_eq_haar hb]

/-- The retained relative frame has normalized Haar law as a unitary, so
an actual measurable word selector can consume it directly. -/
theorem measurePreserving_relativeFrame {b : ℝ} (hb : 0 < b) :
    MeasurePreserving
      (fun p : FrameSpace I × FrameSpace I => (framePolar p.1)⁻¹ * framePolar p.2)
      ((frameGaussian (I := I) b).prod (frameGaussian b)) frameHaar := by
  let ν : Measure (Matrix.unitaryGroup I ℂ) := frameHaar
  haveI : IsProbabilityMeasure ν := isProbabilityMeasure_frameHaar
  haveI : IsMulLeftInvariant ν := inferInstanceAs (IsMulLeftInvariant (frameHaar (I := I)))
  have hpolar : MeasurePreserving (Prod.map (framePolar (I := I)) framePolar)
      ((frameGaussian (I := I) b).prod (frameGaussian b)) (ν.prod ν) :=
    ⟨measurable_framePolar.prodMap measurable_framePolar, independent_framePolar_haar hb⟩
  let relative (p : Matrix.unitaryGroup I ℂ × Matrix.unitaryGroup I ℂ) := p.1⁻¹ * p.2
  have hrel : MeasurePreserving relative (ν.prod ν) ν :=
    (measurePreserving_snd (μ := ν) (ν := ν)).comp
    (measurePreserving_prod_inv_mul ν ν)
  change MeasurePreserving (relative ∘ Prod.map framePolar framePolar) _ ν
  exact hrel.comp hpolar

/-- The retained full-Gram observable on the two Gaussian frames has the
unitary Haar law realized as a measure on complex matrices. -/
theorem fullGramUnitary_gaussian_haar {b : ℝ} (hb : 0 < b) :
    ((frameGaussian (I := I) b).prod (frameGaussian b)).map
      (fun p => fullGramUnitary (frameMatrix p.1) (frameMatrix p.2)) =
      (frameHaar (I := I)).map Subtype.val := by
  let μ : Measure (FrameSpace I) := frameGaussian b
  let ν : Measure (Matrix.unitaryGroup I ℂ) := frameHaar
  let relative (p : Matrix.unitaryGroup I ℂ × Matrix.unitaryGroup I ℂ) := p.1⁻¹ * p.2
  haveI : IsProbabilityMeasure μ := isProbabilityMeasure_frameGaussian hb
  haveI : IsProbabilityMeasure ν := inferInstanceAs (IsProbabilityMeasure (frameHaar (I := I)))
  haveI : IsMulLeftInvariant ν := inferInstanceAs (IsMulLeftInvariant (frameHaar (I := I)))
  have hrel : MeasurePreserving relative (ν.prod ν) ν :=
    (measurePreserving_snd (μ := ν) (ν := ν)).comp (measurePreserving_prod_inv_mul ν ν)
  have hae : (fun p : FrameSpace I × FrameSpace I =>
      fullGramUnitary (frameMatrix p.1) (frameMatrix p.2)) =ᵐ[μ.prod μ]
      fun p => (relative (Prod.map framePolar framePolar p)).val := by
    filter_upwards [quasiMeasurePreserving_fst.ae (ae_frameMatrix_isUnit_gaussian (I := I) b),
      quasiMeasurePreserving_snd.ae (ae_frameMatrix_isUnit_gaussian (I := I) b)] with p h₁ h₂
    simp only [relative, Prod.map_fst, Prod.map_snd, framePolar, h₁, h₂, dite_true]
    exact fullGramUnitary_polar _ _
  rw [Measure.map_congr hae]
  change (μ.prod μ).map ((Subtype.val ∘ relative) ∘ Prod.map framePolar framePolar) = ν.map Subtype.val
  rw [← Measure.map_map (measurable_subtype_coe.comp hrel.measurable)
    (measurable_framePolar.prodMap measurable_framePolar), independent_framePolar_haar hb,
    ← Measure.map_map measurable_subtype_coe hrel.measurable, hrel.map_eq]

/-- Every entry of every balanced tensor moment has the exact Haar value. -/
theorem fullGramUnitary_balanced_moment {b : ℝ} (hb : 0 < b) {ν : ℕ}
    (a c : Fin ν → I × I) :
    let entry (U : CMatrix I I) := ∏ k, U (a k).1 (a k).2 * star (U (c k).1 (c k).2)
    let law := ((frameGaussian (I := I) b).prod (frameGaussian b)).map
      (fun p => fullGramUnitary (frameMatrix p.1) (frameMatrix p.2))
    (∫ U, entry U ∂law) = ∫ U, entry U ∂((frameHaar (I := I)).map Subtype.val) := by
  intro entry
  dsimp only
  rw [fullGramUnitary_gaussian_haar hb]

end Haar

#print axioms isProbabilityMeasure_frameGaussian
#print axioms ae_frameMatrix_isUnit_gaussian
#print axioms measurePreserving_leftFrameIsometry
#print axioms framePolar_map_eq_haar
#print axioms independent_framePolar_haar
#print axioms measurePreserving_relativeFrame
#print axioms fullGramUnitary_gaussian_haar
#print axioms fullGramUnitary_balanced_moment

end SixBirdsBH.Replica.Scrambling
