import SixBirdsBH.Replica.Scrambling.HaarPauliColumn
import SixBirdsBH.Replica.Scrambling.SphereCoordinateVolume

/-! The angular law of a column of the actual unitary Haar measure. Its
real-coordinate small-ball estimate uses finite-dimensional volume. -/
noncomputable section
open scoped ENNReal BigOperators Matrix Matrix.Norms.L2Operator InnerProductSpace
open Set MeasureTheory MeasureTheory.Measure Metric WithLp

namespace SixBirdsBH.Replica.Scrambling
open SixBirdsQGGR

variable {I : Type*} [Fintype I] [DecidableEq I]

private abbrev Vec (I : Type*) := EuclideanSpace ℂ I
private abbrev UGroup (I : Type*) [Fintype I] [DecidableEq I] := Matrix.unitaryGroup I ℂ

local instance : MeasurableSpace (CMatrix I I) := borel _
local instance : BorelSpace (CMatrix I I) := ⟨rfl⟩
local instance : CompactSpace (UGroup I) := matrixUnitary_compact
local instance : IsProbabilityMeasure (frameHaar (I:=I)) := isProbabilityMeasure_frameHaar

/-- The selected column in Euclidean coordinates, with its phase retained. -/
def haarColumn (i : I) (U : UGroup I) : Vec I := toLp 2 (fun j => U.val j i)

private def action (U : UGroup I) (v : Vec I) : Vec I :=
  Matrix.toEuclideanCLM (n:=I) (𝕜:=ℂ) U.val v

private theorem action_mul (U V : UGroup I) (v : Vec I) :
    action (U*V) v = action U (action V v) := by
  change Matrix.toEuclideanCLM (n:=I) (𝕜:=ℂ) (U.val*V.val) v = _
  rw [map_mul]
  rfl

private theorem action_single (U : UGroup I) (i : I) :
    action U (EuclideanSpace.single i 1) = haarColumn i U := by
  ext j
  simp [action,haarColumn,Matrix.ofLp_toEuclideanCLM,EuclideanSpace.single_apply,
    Matrix.mulVec,dotProduct,mul_ite,Finset.sum_ite_eq']

private theorem continuous_action :
    Continuous (fun p : UGroup I × Vec I => action p.1 p.2) := by
  change Continuous (fun p : UGroup I × Vec I => toLp 2 (p.1.val *ᵥ ofLp p.2))
  exact (PiLp.continuous_toLp 2 (fun _ : I => ℂ)).comp
    ((continuous_subtype_val.comp continuous_fst).matrix_mulVec
      ((PiLp.continuous_ofLp 2 (fun _ : I => ℂ)).comp continuous_snd))

private theorem continuous_column (i : I) : Continuous (haarColumn i) := by
  change Continuous (fun U : UGroup I => toLp 2 (fun j => U.val j i))
  exact (PiLp.continuous_toLp 2 (fun _ : I => ℂ)).comp
    (continuous_pi fun j => continuous_subtype_val.matrix_elem j i)

private def actionIso (U : UGroup I) : Vec I ≃ₗᵢ[ℝ] Vec I := by
  let op (V : UGroup I) : Vec I →L[ℝ] Vec I :=
    (Matrix.toEuclideanCLM (n:=I) (𝕜:=ℂ) V.val).restrictScalars ℝ
  have hleft (v : Vec I) : op U⁻¹ (op U v) = v := by
    change action U⁻¹ (action U v) = _
    rw [← action_mul,inv_mul_cancel]
    simp [action]
  have hright (v : Vec I) : op U (op U⁻¹ v) = v := by
    change action U (action U⁻¹ v) = _
    rw [← action_mul,mul_inv_cancel]
    simp [action]
  have hcontract (V : UGroup I) (v : Vec I) : ‖op V v‖ ≤ ‖v‖ := by
    change ‖Matrix.toEuclideanCLM (n:=I) (𝕜:=ℂ) V.val v‖ ≤ ‖v‖
    apply (ContinuousLinearMap.le_opNorm _ v).trans
    rw [Matrix.l2_opNorm_toEuclideanCLM]
    exact mul_le_of_le_one_left (norm_nonneg _) (matrix_unitary_norm_le_one V)
  refine ⟨{ (op U).toLinearMap with invFun := op U⁻¹, left_inv := hleft, right_inv := hright },?_⟩
  intro v
  apply le_antisymm (hcontract U v)
  have h := hcontract U⁻¹ (op U v)
  rwa [hleft] at h

private theorem action_norm (U : UGroup I) (v : Vec I) : ‖action U v‖ = ‖v‖ :=
  (actionIso U).norm_map v

private theorem column_of_unit_vector (i : I) (v : Vec I) (hv : ‖v‖ = 1) :
    ∃ V : UGroup I, haarColumn i V = v := by
  classical
  let w (j : I) : Vec I := if j = i then v else 0
  have hO : Orthonormal ℂ (({i} : Set I).restrict w) := by
    rw [orthonormal_iff_ite]
    intro a b
    have ha : (a:I) = i := a.property
    have hb : (b:I) = i := b.property
    have hab := Subtype.ext (ha.trans hb.symm)
    simp [w,hb,hab,inner_self_eq_norm_sq_to_K,hv]
  obtain ⟨b,hb⟩ := hO.exists_orthonormalBasis_extension_of_card_eq finrank_euclideanSpace
  let a := EuclideanSpace.basisFun I ℂ
  refine ⟨⟨a.toBasis.toMatrix b,a.toMatrix_orthonormalBasis_mem_unitary b⟩,?_⟩
  ext j
  change a.repr (b i) j = v j
  rw [hb i rfl]
  simp [a,w]

/-- Normalize a nonzero vector radially, extending the map by zero at zero. -/
def radial (v : Vec I) : Vec I := (‖v‖⁻¹ : ℝ) • v

omit [DecidableEq I] in
private theorem radial_measurable : Measurable (radial (I:=I)) :=
  (continuous_norm.measurable.inv).smul measurable_id

omit [DecidableEq I] in
private theorem radial_norm {v : Vec I} (hv : v ≠ 0) : ‖radial v‖ = 1 := by
  rw [radial,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

private theorem action_radial (U : UGroup I) (v : Vec I) :
    action U (radial v) = radial (action U v) := by
  change actionIso U (radial v) = radial (actionIso U v)
  rw [radial,radial,map_smul,LinearIsometryEquiv.norm_map]

variable [Nonempty I]

/-- Uniform probability on the open unit ball for real Hilbert volume. -/
def vectorBallLaw : Measure (Vec I) :=
  (volume (ball (0 : Vec I) 1))⁻¹ • (volume.restrict (ball (0 : Vec I) 1))

omit [DecidableEq I] [Nonempty I] in
private theorem ball_volume_ne_zero : volume (ball (0 : Vec I) 1) ≠ 0 :=
  (measure_ball_pos _ _ (by norm_num)).ne'

local instance : IsProbabilityMeasure (vectorBallLaw (I:=I)) := by
  constructor
  rw [vectorBallLaw,Measure.smul_apply,Measure.restrict_apply MeasurableSet.univ,univ_inter,
    smul_eq_mul,ENNReal.inv_mul_cancel ball_volume_ne_zero measure_ball_lt_top.ne]

omit [DecidableEq I] in
private theorem ball_ae_nonzero : ∀ᵐ v ∂(vectorBallLaw (I:=I)), v ≠ 0 := by
  rw [ae_iff]
  change vectorBallLaw {v : Vec I | ¬v ≠ 0} = 0
  simp only [not_not,Set.setOf_eq_eq_singleton,vectorBallLaw,Measure.smul_apply,
    Measure.restrict_apply (measurableSet_singleton _),smul_eq_mul]
  exact mul_eq_zero_of_right _ (measure_mono_null inter_subset_left (measure_singleton _))

omit [Nonempty I] in
private theorem action_preserves_ball (U : UGroup I) :
    MeasurePreserving (action U) vectorBallLaw vectorBallLaw := by
  let e := actionIso U
  have hball : e ⁻¹' ball (0 : Vec I) 1 = ball 0 1 := by
    ext x
    simp [Metric.mem_ball,dist_zero_right,e]
  have hm := e.measurePreserving
  have hr : (volume.restrict (ball (0 : Vec I) 1)).map e = volume.restrict (ball 0 1) := by
    apply Measure.ext
    intro s hs
    rw [Measure.map_apply hm.measurable hs,Measure.restrict_apply (hm.measurable hs),Measure.restrict_apply hs]
    calc
      _ = volume (e ⁻¹' (s ∩ ball 0 1)) := by rw [preimage_inter,hball]
      _ = _ := hm.measure_preimage (hs.inter measurableSet_ball).nullMeasurableSet
  refine ⟨hm.measurable,?_⟩
  change (vectorBallLaw (I:=I)).map e = vectorBallLaw
  rw [vectorBallLaw,Measure.map_smul,hr]

/-- Radial normalization of the real volume law gives the exact marginal
of one column of the same normalized Haar group measure. -/
theorem haar_column_ball_law (i : I) :
    (frameHaar (I:=I)).map (haarColumn i) = (vectorBallLaw (I:=I)).map radial := by
  let μ := frameHaar (I:=I)
  let ν := vectorBallLaw (I:=I)
  let col := haarColumn i
  have hc : Measurable col := (continuous_column i).measurable
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply hc hs,Measure.map_apply radial_measurable hs]
  let S : Set (UGroup I × Vec I) := {p | action p.1 (radial p.2) ∈ s}
  have hS : MeasurableSet S :=
    (continuous_action.measurable.comp (measurable_fst.prodMk (radial_measurable.comp measurable_snd))) hs
  change μ (col ⁻¹' s) = ν (radial ⁻¹' s)
  have hleft (U : UGroup I) : ν (Prod.mk U ⁻¹' S) = ν (radial ⁻¹' s) := by
    have he : Prod.mk U ⁻¹' S = action U ⁻¹' (radial ⁻¹' s) := by
      ext v
      change action U (radial v) ∈ s ↔ radial (action U v) ∈ s
      rw [action_radial]
    rw [he,(action_preserves_ball U).measure_preimage (radial_measurable hs).nullMeasurableSet]
  have hright : ∀ᵐ v ∂ν, μ ((fun U => (U,v)) ⁻¹' S) = μ (col ⁻¹' s) := by
    filter_upwards [ball_ae_nonzero (I:=I)] with v hv
    obtain ⟨V,hV⟩ := column_of_unit_vector i (radial v) (radial_norm hv)
    have he : (fun U : UGroup I => (U,v)) ⁻¹' S = (fun U => U*V) ⁻¹' (col ⁻¹' s) := by
      ext U
      change action U (radial v) ∈ s ↔ haarColumn i (U*V) ∈ s
      rw [← hV,← action_single,← action_single,action_mul]
    rw [he,(frameHaar_right_mul V).measure_preimage (hc hs).nullMeasurableSet]
  calc
    _ = ∫⁻ v, μ ((fun U => (U,v)) ⁻¹' S) ∂ν := by rw [lintegral_congr_ae hright,lintegral_const]; simp [ν]
    _ = (μ.prod ν) S := (Measure.prod_apply_symm hS).symm
    _ = ∫⁻ U, ν (Prod.mk U ⁻¹' S) ∂μ := Measure.prod_apply hS
    _ = _ := by simp [hleft,lintegral_const,μ]

/-- A real coordinate of a normalized complex Haar column has small-ball
probability at most twice the tolerance times the square root of the
complex dimension. Any real unit direction is allowed. -/
theorem haar_column_real_small_ball (i : I) (u : Vec I) (hu : ‖u‖ = 1) (t : ℝ) (ht : 0 ≤ t) :
    (frameHaar (I:=I)).real {V | |inner ℝ u (haarColumn i V)| ≤ t} ≤
      2*t*√(Fintype.card I : ℝ) := by
  let S : Set (Vec I) := {v | |inner ℝ u v| ≤ t}
  let B : Set (Vec I) := ball 0 1
  let C : Set (Vec I) := {v ∈ B | |inner ℝ u v| ≤ t*‖v‖}
  have hinner : Continuous (fun v : Vec I => inner ℝ u v) := continuous_const.inner continuous_id
  have hs : MeasurableSet S := measurableSet_le hinner.abs.measurable measurable_const
  have hsub : (radial ⁻¹' S) ∩ B ⊆ C := by
    intro v hv
    refine ⟨hv.2,?_⟩
    by_cases hz : v = 0
    · simp [hz]
    have hvn := norm_pos_iff.mpr hz
    have h := hv.1
    change |inner ℝ u (radial v)| ≤ t at h
    rw [radial,real_inner_smul_right,abs_mul,abs_of_nonneg (by positivity : 0 ≤ ‖v‖⁻¹),mul_comm] at h
    exact (mul_inv_le_iff₀ hvn).mp h
  have hfinite : volume C ≠ ∞ :=
    ((measure_mono (show C ⊆ B from fun _ hv => hv.1)).trans_lt measure_ball_lt_top).ne
  have hpos : 0 < (volume : Measure (Vec I)).real B :=
    ENNReal.toReal_pos ball_volume_ne_zero measure_ball_lt_top.ne
  have hdim : Module.finrank ℝ (Vec I) = 2 * Fintype.card I := by
    rw [finrank_real_of_complex,finrank_euclideanSpace]
  have hball := real_direction_cone_volume (Fintype.card_pos (α:=I)) hdim u hu t ht
  change (volume : Measure (Vec I)).real C ≤ 2*t*√(Fintype.card I : ℝ)*volume.real B at hball
  have hprob : (frameHaar (I:=I)).real (haarColumn i ⁻¹' S) =
      (volume.real B)⁻¹ * (volume : Measure (Vec I)).real ((radial ⁻¹' S) ∩ B) := by
    unfold Measure.real
    rw [← Measure.map_apply (continuous_column i).measurable hs,haar_column_ball_law,
      Measure.map_apply radial_measurable hs,vectorBallLaw,Measure.smul_apply,smul_eq_mul,
      Measure.restrict_apply (radial_measurable hs),ENNReal.toReal_mul,ENNReal.toReal_inv]
  calc
    _ = _ := hprob
    _ ≤ (volume.real B)⁻¹ * (volume : Measure (Vec I)).real C :=
      mul_le_mul_of_nonneg_left (measureReal_mono hsub hfinite) (by positivity)
    _ ≤ (volume.real B)⁻¹ * (2*t*√(Fintype.card I : ℝ)*volume.real B) :=
      mul_le_mul_of_nonneg_left hball (by positivity)
    _ = _ := by rw [← mul_assoc, mul_comm (volume.real B)⁻¹, mul_assoc,inv_mul_cancel₀ hpos.ne',mul_one]

#print axioms haar_column_ball_law
#print axioms haar_column_real_small_ball

end SixBirdsBH.Replica.Scrambling
