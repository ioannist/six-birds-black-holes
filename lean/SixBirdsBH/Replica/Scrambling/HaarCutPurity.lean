import SixBirdsBH.Replica.Scrambling.GaussianFrames
import SixBirdsBH.Limits.NativeMomentNorms
import Mathlib.MeasureTheory.Group.Integral

/-! Haar purity on a physical cut. Haar invariance lets us insert the
already computed finite Clifford average of the cut observable. -/
noncomputable section
open MeasureTheory MeasureTheory.Measure Finset
open scoped RealInnerProductSpace Matrix Kronecker Matrix.Norms.L2Operator

namespace SixBirdsBH.Replica.Scrambling
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Prediction
open SixBirdsBH.Evaporation.GeneratorFaithfulness SixBirdsBH.Evaporation.UniformNormalizerChannels
open SixBirdsBH.Limits.NativeMomentRepresentation SixBirdsBH.Limits.NativeMomentPurity
open SixBirdsBH.Limits.NativeMomentNorms

variable {W : Type*} [Fintype W] [DecidableEq W]

local instance : MeasurableSpace (CMatrix (Basis W) (Basis W)) := borel _
local instance : BorelSpace (CMatrix (Basis W) (Basis W)) := ⟨rfl⟩
local instance : CompactSpace (Matrix.unitaryGroup (Basis W) ℂ) := matrixUnitary_compact
local instance : IsProbabilityMeasure (frameHaar (I := Basis W)) := isProbabilityMeasure_frameHaar
local instance : IsHaarMeasure (frameHaar (I := Basis W)) := by unfold frameHaar; infer_instance

private def haarPullbackPair (v w : MomentSpace W) (U : Matrix.unitaryGroup (Basis W) ℂ) : ℝ :=
  inner ℝ ((twoCopyAction U.val U.property.1).symm v) w

private theorem haar_pullback_pair_continuous (v w : MomentSpace W) :
    Continuous (haarPullbackPair v w) := by
  unfold haarPullbackPair
  simp_rw [twoCopyAction_symm,HS.inner_eq_trace,toMatrix_twoCopyAction,Matrix.conjTranspose_conjTranspose]
  have hU : Continuous (fun U : Matrix.unitaryGroup (Basis W) ℂ => U.val) := continuous_subtype_val
  have hV : Continuous (fun U : Matrix.unitaryGroup (Basis W) ℂ => U.valᴴ) := by fun_prop
  have hpair (f : Matrix.unitaryGroup (Basis W) ℂ → CMatrix (Basis W) (Basis W)) (hf : Continuous f) :
      Continuous (fun U => f U ⊗ₖ f U) := by
    apply continuous_matrix
    intro i j
    exact (hf.matrix_elem i.1 j.1).mul (hf.matrix_elem i.2 j.2)
  let tr := (Matrix.traceLinearMap (Basis W × Basis W) ℝ ℂ).toContinuousLinearMap
  exact Complex.continuous_re.comp (tr.continuous.comp
    ((((hpair _ hV).mul continuous_const).mul (hpair _ hU)).mul continuous_const))

private theorem haar_pullback_pair_integrable (v w : MomentSpace W) :
    Integrable (haarPullbackPair v w) (frameHaar (I := Basis W)) :=
  (haar_pullback_pair_continuous v w).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem haar_pullback_pair_mul (v w : MomentSpace W) (V U : Matrix.unitaryGroup (Basis W) ℂ) :
    haarPullbackPair v w (V * U) = haarPullbackPair ((twoCopyAction V.val V.property.1).symm v) w U := by
  unfold haarPullbackPair
  congr 1
  apply (twoCopyAction (V * U).val (V * U).property.1).injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  change v = twoCopyAction (V.val*U.val) (square_isometry_mul _ _ V.property.1 U.property.1) _
  rw [twoCopyAction_mul_apply V.val U.val V.property.1 U.property.1,
    LinearIsometryEquiv.apply_symm_apply,LinearIsometryEquiv.apply_symm_apply]

private theorem haar_pullback_pair_clifford_average (v w : MomentSpace W) :
    (∫ U, haarPullbackPair (cliffordPullbackAverage v) w U ∂(frameHaar (I := Basis W))) =
      ∫ U, haarPullbackPair v w U ∂(frameHaar (I := Basis W)) := by
  let μ := frameHaar (I := Basis W)
  let a (C : PhysicalNormalizerChannel W) := (uniformChannelLaw (W := W)).mass C
  let V (C : PhysicalNormalizerChannel W) : Matrix.unitaryGroup (Basis W) ℂ :=
    ⟨channelUnitary C, Matrix.mem_unitaryGroup_iff'.mpr (channelUnitary_isometry C)⟩
  have hpoint (U : Matrix.unitaryGroup (Basis W) ℂ) :
      haarPullbackPair (cliffordPullbackAverage v) w U =
        ∑ C : PhysicalNormalizerChannel W, a C * haarPullbackPair v w (V C * U) := by
    unfold haarPullbackPair cliffordPullbackAverage
    simp only [_root_.map_sum,map_smul,sum_inner,real_inner_smul_left]
    apply Finset.sum_congr rfl
    intro C _
    exact congrArg (a C * ·) (haar_pullback_pair_mul v w (V C) U).symm
  simp_rw [hpoint]
  rw [integral_finset_sum]
  · simp_rw [integral_const_mul,integral_mul_left_eq_self,← Finset.sum_mul]
    change (∑ C, (uniformChannelLaw (W := W)).mass C) * _ = _
    rw [FiniteLaw.total,one_mul]
  · intro C _
    have hc : Continuous (fun U => haarPullbackPair v w (V C * U)) :=
      (haar_pullback_pair_continuous v w).comp (continuous_const.mul continuous_id)
    exact (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).const_mul _

variable {R H : Type*} [Fintype R] [DecidableEq R] [Fintype H] [DecidableEq H]

/-- The mean is for the Haar part of the selected Gaussian-frame source,
with the actual density left at the original physical cut. -/
theorem haar_cut_purity_mean (cut : W ≃ R ⊕ H) (ρ : Density (Basis W)) :
    (∫ U : Matrix.unitaryGroup (Basis W) ℂ,
      purity (((ρ.encode U.val U.property.1).reindex (cutBasisEquiv cut)).marginalRight)
      ∂(frameHaar (I := Basis W))) = inner ℝ (cutInvariant cut) (densityPair ρ) := by
  let v := partialSwapObservable cut
  let w := densityPair ρ
  have hread (U : Matrix.unitaryGroup (Basis W) ℂ) :
      haarPullbackPair v w U = purity (((ρ.encode U.val U.property.1).reindex (cutBasisEquiv cut)).marginalRight) := by
    rw [haarPullbackPair,(twoCopyAction U.val U.property.1).symm.inner_map_eq_flip,
      LinearIsometryEquiv.symm_symm,twoCopyAction_densityPair]
    exact partialSwapObservable_density_pair cut _
  have hfix (U : Matrix.unitaryGroup (Basis W) ℂ) :
      haarPullbackPair (cutInvariant cut) w U = inner ℝ (cutInvariant cut) w := by
    unfold haarPullbackPair
    rw [twoCopyAction_symm,cutInvariant_fixed]
  simp_rw [← hread]
  rw [← haar_pullback_pair_clifford_average,cliffordPullbackAverage_partialSwap]
  simp_rw [hfix]
  simp [w]

theorem haar_cut_rankr_purity_mean [Nonempty W] (cut : W ≃ R ⊕ H) (ρ : Density (Basis W))
    (r : ℝ) (hr : 0 < r) (hρ : purity ρ = 1/r) :
    (∫ U : Matrix.unitaryGroup (Basis W) ℂ,
      purity (((ρ.encode U.val U.property.1).reindex (cutBasisEquiv cut)).marginalRight)
        ∂(frameHaar (I := Basis W))) =
      invariantPurity (Fintype.card (Basis R)) (Fintype.card (Basis H)) r := by
  rw [haar_cut_purity_mean]
  exact cutInvariant_rankr_mean cut ρ r hr hρ

#print axioms haar_cut_purity_mean
#print axioms haar_cut_rankr_purity_mean

end SixBirdsBH.Replica.Scrambling
