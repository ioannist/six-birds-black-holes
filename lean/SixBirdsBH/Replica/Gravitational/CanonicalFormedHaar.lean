import SixBirdsBH.Replica.Gravitational.CanonicalFormationBall

/-! Conditional full Haar exposure for the original joint coefficient draw.
The right rotation acts on B and fixes C. The test on the retained C
coordinates can be any Borel set. -/
noncomputable section
namespace SixBirdsBH.Replica.Gravitational.CanonicalFormedHaar

open MeasureTheory MeasureTheory.Measure Set Matrix SixBirdsQGGR
open CanonicalFormationBall JtDysonAndEnsembleReturn SixBirdsBH.Replica.Scrambling
open scoped Matrix Kronecker ComplexOrder ENNReal Matrix.Norms.L2Operator

variable {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
abbrev Sample (I K : Type*) [Fintype I] [Fintype K] := Coeff (I × (I ⊕ K))

def basisBlock (x : Sample I K) : Matrix I I ℂ := fun i j => x (i, Sum.inl j)
def codeBlock (x : Sample I K) : Matrix I K ℂ := fun i k => x (i, Sum.inr k)

private def rightRotation (V : Matrix.unitaryGroup I ℂ) : Matrix.unitaryGroup (I × (I ⊕ K)) ℂ := by
  let A := V.val.transpose
  have ha : Aᴴ * A = 1 := by
    change V.valᴴ.transpose * V.val.transpose = 1
    rw [← Matrix.transpose_mul, show V.val * V.valᴴ = 1 from V.property.2, Matrix.transpose_one]
  let W : Matrix (I ⊕ K) (I ⊕ K) ℂ := Matrix.fromBlocks A 0 0 1
  have hw : Wᴴ * W = 1 := by simp [W, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply, ha]
  exact ⟨(1 : Matrix I I ℂ) ⊗ₖ W, Matrix.kronecker_mem_unitary
    (1 : Matrix.unitaryGroup I ℂ).property (Matrix.mem_unitaryGroup_iff'.mpr hw)⟩

private abbrev rotate (V : Matrix.unitaryGroup I ℂ) :=
  vecUnitaryIsometry (rightRotation (K:=K) V)

private theorem rotation_blocks (V : Matrix.unitaryGroup I ℂ) (x : Sample I K) :
    basisBlock (rotate V x) = basisBlock x * V.val ∧ codeBlock (rotate V x) = codeBlock x := by
  constructor
  · ext i j
    change ((rightRotation V).val *ᵥ x.ofLp) (i, Sum.inl j) = _
    simp [rightRotation, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
      Matrix.one_apply, Fintype.sum_sum_type, Matrix.fromBlocks, basisBlock, Matrix.mul_apply, mul_comm]
  · ext i k
    change ((rightRotation V).val *ᵥ x.ofLp) (i, Sum.inr k) = _
    simp [rightRotation, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
      Matrix.one_apply, Fintype.sum_sum_type, Matrix.fromBlocks, codeBlock]

private theorem isUnit_unitary (V : Matrix.unitaryGroup I ℂ) : IsUnit V.val :=
  isUnit_iff_exists_inv.mpr ⟨V.valᴴ, V.property.2⟩

private theorem basis_isUnit {r : I → ℝ} (hr : ∀ i, 0 ≤ r i) {g T : ℝ} (hg : 0 < g)
    {x : Sample I K} (hx : x ∈ formation r g T) : IsUnit (basisBlock x) := by
  let A := (basisBlock x)ᴴ * diagonal (fun i => (r i : ℂ)) * basisBlock x
  have h : (A - g • 1).PosSemidef := ((formation_iff_grams r hr x hg.le T).mp hx).1
  have hp : (g • (1 : Matrix I I ℂ)).PosDef := Matrix.PosDef.one.smul hg
  have hu : A.PosDef := by simpa using Matrix.PosDef.posSemidef_add h hp
  exact isUnit_of_mul_isUnit_right hu.isUnit

private theorem invariant_cut (V : Matrix.unitaryGroup I ℂ) (r : I → ℝ)
    (hr : ∀ i, 0 ≤ r i) {g T : ℝ} (hg : 0 ≤ g) (x : Sample I K) :
    rotate V x ∈ formation r g T ↔ x ∈ formation r g T := by
  let R := diagonal (fun i => (r i : ℂ))
  let A := (basisBlock x)ᴴ * R * basisBlock x
  let C := (codeBlock x)ᴴ * R * codeBlock x
  have q := rotation_blocks V x
  have hab : (basisBlock (rotate V x))ᴴ * R * basisBlock (rotate V x) = V.valᴴ * A * V.val := by
    rw [q.1, Matrix.conjTranspose_mul]
    simp only [A, Matrix.mul_assoc]
  have hshift : V.valᴴ * A * V.val - g • 1 = V.valᴴ * (A - g • 1) * V.val := by
    simp [Matrix.mul_sub, Matrix.sub_mul, show V.valᴴ * V.val = 1 from V.property.1]
  have htrace : (V.valᴴ * A * V.val).trace = A.trace := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, show V.val * V.valᴴ = 1 from V.property.2,
      Matrix.one_mul]
  have hleft := formation_iff_grams r hr (rotate V x) hg T
  have hright := formation_iff_grams r hr x hg T
  dsimp only at hleft hright
  rw [hleft, hright]
  change (((basisBlock (rotate V x))ᴴ * R * basisBlock (rotate V x) - g • 1).PosSemidef ∧
    ((codeBlock (rotate V x))ᴴ * R * codeBlock (rotate V x) - g • 1).PosSemidef ∧
    ((basisBlock (rotate V x))ᴴ * R * basisBlock (rotate V x)).trace.re +
      ((codeBlock (rotate V x))ᴴ * R * codeBlock (rotate V x)).trace.re ≤ T) ↔ _
  rw [hab, q.2, hshift, htrace]
  exact and_congr_left' (Matrix.IsUnit.posSemidef_star_left_conjugate_iff (isUnit_unitary V))

local instance matrixMeas (P Q : Type*) : MeasurableSpace (CMatrix P Q) := borel _
local instance matrixBorel (P Q : Type*) : BorelSpace (CMatrix P Q) := ⟨rfl⟩

omit [DecidableEq I] [DecidableEq K] in
private theorem basisContinuous : Continuous (basisBlock : Sample I K → _) :=
  continuous_matrix fun i j => PiLp.continuous_apply 2 _ (i, Sum.inl j)

omit [DecidableEq I] [DecidableEq K] in
private theorem codeContinuous : Continuous (codeBlock : Sample I K → _) :=
  continuous_matrix fun i k => PiLp.continuous_apply 2 _ (i, Sum.inr k)

/-- Off the formed set the exposure can be totalized at the identity basis. -/
private def safeBasis (x : Sample I K) : Matrix I I ℂ := by
  classical
  exact if IsUnit (basisBlock x) then basisBlock x else 1

omit [DecidableEq K] in
private theorem safeUnit (x : Sample I K) : IsUnit (safeBasis x) := by
  classical
  by_cases h : IsUnit (basisBlock x) <;> simp [safeBasis, h]

omit [DecidableEq K] in
private theorem safeMeas : Measurable (safeBasis : Sample I K → _) := by
  classical
  apply Measurable.ite _ basisContinuous.measurable measurable_const
  simp only [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  exact (isClosed_singleton.preimage basisContinuous.matrix_det).measurableSet.compl

variable {M : Type*} [Fintype M] [DecidableEq M]

def exposure (F : CMatrix M I) (hF : (Fᴴ * F).PosDef) (x : Sample I K) :
    Matrix.unitaryGroup I ℂ := canonicalFullGramUnitaryGroup F (safeBasis x) hF (safeUnit x)

omit [DecidableEq K] in
private theorem exposureMeas (F : CMatrix M I) (hF : (Fᴴ * F).PosDef) :
    Measurable (exposure (K:=K) F hF) :=
  canonicalFullGramUnitaryGroup_measurable _ _ measurable_const safeMeas _ _

private theorem exposure_rotation (V : Matrix.unitaryGroup I ℂ) (F : CMatrix M I)
    (hF : (Fᴴ * F).PosDef) {x : Sample I K} (hb : IsUnit (basisBlock x)) :
    exposure F hF (rotate V x) = V⁻¹ * exposure F hF x := by
  classical
  have hb' : IsUnit (basisBlock (rotate V x)) := (rotation_blocks V x).1 ▸ hb.mul (isUnit_unitary V)
  apply Subtype.ext
  change canonicalFullGramUnitary F (safeBasis (rotate V x)) =
    V.valᴴ * canonicalFullGramUnitary F (safeBasis x)
  rw [show safeBasis (rotate V x) = basisBlock x * V.val by simpa [safeBasis, hb'] using (rotation_blocks V x).1,
    show safeBasis x = basisBlock x by simp [safeBasis,hb]]
  exact (canonical_full_gram_unitary_exposure (M':=M) (K:=I) F (basisBlock x) 1 hF hb).2.2.2.2.1 V

/-- At each positive packet metric, retain any Borel condition on the *same*
two code columns, and perform both Gram cuts and the combined trace cut.
The image equals the original event mass times normalized Haar, including
events of zero mass. No independence of the formed B and C is assumed. -/
theorem formed_Haar (F : CMatrix M I) (r : I → ℝ) (hr : ∀ i, 0 < r i)
    (hGram : Fᴴ * F = diagonal (fun i => (r i : ℂ)))
    {g T : ℝ} (hg : 0 < g) (S : Set (CMatrix I K)) (hS : MeasurableSet S) :
    let hF : (Fᴴ * F).PosDef := hGram ▸ Matrix.PosDef.diagonal (fun i => Complex.zero_lt_real.mpr (hr i))
    let E := formation r g T ∩ codeBlock ⁻¹' S
    let μ := vecGaussian (I × (I ⊕ K))
    (μ.restrict E).map (exposure F hF) = μ E • frameHaar := by
  intro hF E μ
  letI : CompactSpace (Matrix.unitaryGroup I ℂ) := matrixUnitary_compact
  letI : IsProbabilityMeasure μ := isProbabilityMeasure_vecGaussian _
  letI : IsProbabilityMeasure (frameHaar (I:=I)) := isProbabilityMeasure_frameHaar
  letI : IsHaarMeasure (frameHaar (I:=I)) := isHaarMeasure_haarMeasure _
  let ν := μ.restrict E
  let law := ν.map (exposure F hF)
  have he : MeasurableSet E := by
    have hc := (formation_closed (I:=I) (J:=I) (K:=K) g T).preimage
      ((continuous_const (y:=r)).prodMk (continuous_id : Continuous (id : Sample I K → _)))
    exact hc.measurableSet.inter (codeContinuous.measurable hS)
  have hm := exposureMeas (K:=K) F hF
  haveI : IsMulLeftInvariant law := ⟨fun U => by
    let V := U⁻¹
    have hpre : (rotate V) ⁻¹' E = E := by
      ext x
      exact and_congr (invariant_cut V r (fun i => (hr i).le) hg.le x)
        (by change codeBlock (rotate V x) ∈ S ↔ codeBlock x ∈ S; rw [(rotation_blocks V x).2])
    have mp := (measurePreserving_vecUnitaryIsometry (rightRotation (K:=K) V)).restrict_preimage he
    change MeasurePreserving (rotate V) (μ.restrict ((rotate V) ⁻¹' E)) ν at mp
    rw [hpre] at mp
    have hequiv : (fun x => U * exposure F hF x) =ᵐ[ν] (exposure F hF) ∘ rotate V := by
      filter_upwards [ae_restrict_mem he] with x hx
      have hb := basis_isUnit (fun i => (hr i).le) hg hx.1
      simpa [V] using (exposure_rotation V F hF hb).symm
    change (ν.map (exposure F hF)).map _ = _
    rw [Measure.map_map (measurable_const_mul U) hm]
    change ν.map (fun x => U * exposure F hF x) = law
    rw [Measure.map_congr hequiv,
      ← Measure.map_map hm mp.measurable, mp.map_eq]⟩
  have h := isMulInvariant_eq_smul_of_compactSpace law (frameHaar (I:=I))
  have mass := congrArg (fun m : Measure (Matrix.unitaryGroup I ℂ) => m univ) h
  simp [law,ν,Measure.map_apply hm] at mass
  have hc : μ E = (haarScalarFactor law (frameHaar (I:=I)) : ℝ≥0∞) := by
    simpa only [ENNReal.smul_def, smul_eq_mul, mul_one] using mass
  calc law = _ := h
       _ = _ := by ext s; simp [hc]

/-- Unnormalized return on the *joint* source. H can be the before-input
spectral box, further intersected with any spectral observation. The input
measure on its subtype is the original spectral measure restricted to H.
The scalar in the conclusion is the joint source's own event mass. -/
theorem joint_formed_Haar {W : Type*} [MeasurableSpace W] (μ : Measure W)
    (F : W → CMatrix M I) (r : W → I → ℝ) (hmF : Measurable F) (hmr : Measurable r)
    (hGram : ∀ w, (F w)ᴴ * F w = diagonal (fun i => (r w i : ℂ)))
    (H : Set W) (hH : MeasurableSet H) (hpos : ∀ w ∈ H, ∀ i, 0 < r w i)
    {g T : ℝ} (hg : 0 < g) (S : Set (CMatrix I K)) (hS : MeasurableSet S) :
    let hF (w : H) : ((F w)ᴴ * F w).PosDef :=
      hGram w ▸ Matrix.PosDef.diagonal (fun i => Complex.zero_lt_real.mpr (hpos w w.property i))
    let source := (μ.comap ((↑) : H → W)).prod (vecGaussian (I × (I ⊕ K)))
    let E : Set (H × Sample I K) := {p | p.2 ∈ formation (r p.1) g T ∧ codeBlock p.2 ∈ S}
    let U := fun p : H × Sample I K => exposure (F p.1) (hF p.1) p.2
    (μ.comap ((↑) : H → W)).map ((↑) : H → W) = μ.restrict H ∧
      (source.restrict E).map U = source E • frameHaar := by
  intro hF source E U
  refine ⟨map_comap_subtype_coe hH _, ?_⟩
  let γ := vecGaussian (I × (I ⊕ K))
  letI : IsProbabilityMeasure γ := isProbabilityMeasure_vecGaussian _
  letI : IsProbabilityMeasure (frameHaar (I:=I)) := isProbabilityMeasure_frameHaar
  have he : MeasurableSet E := by
    have hr : Measurable (fun p : H × Sample I K => r p.1) :=
      hmr.comp (measurable_subtype_coe.comp measurable_fst)
    exact ((hr.prodMk measurable_snd) (formation_closed g T).measurableSet).inter
      ((codeContinuous.measurable.comp measurable_snd) hS)
  have hu : Measurable U := canonicalFullGramUnitaryGroup_measurable _ _
    (hmF.comp (measurable_subtype_coe.comp measurable_fst)) (safeMeas.comp measurable_snd) _ _
  ext A hA
  rw [Measure.map_apply hu hA, Measure.restrict_apply (hu hA), Measure.smul_apply, smul_eq_mul]
  change ((μ.comap ((↑) : H → W)).prod γ) (U ⁻¹' A ∩ E) =
    ((μ.comap ((↑) : H → W)).prod γ) E * frameHaar A
  rw [Measure.prod_apply ((hu hA).inter he), Measure.prod_apply he,
    ← lintegral_mul_const' (frameHaar A) _ (measure_ne_top _ _)]
  apply lintegral_congr
  intro w
  have h := formed_Haar (T:=T) (F w) (r w) (hpos w w.property) (hGram w) hg S hS
  have hv := congrArg (fun m : Measure (Matrix.unitaryGroup I ℂ) => m A) h
  change ((γ.restrict (formation (r w) g T ∩ codeBlock ⁻¹' S)).map
    (exposure (F w) (hF w))) A =
    (γ (formation (r w) g T ∩ codeBlock ⁻¹' S) • frameHaar) A at hv
  rw [Measure.map_apply (exposureMeas _ _) hA,
    Measure.restrict_apply (exposureMeas _ _ hA), Measure.smul_apply, smul_eq_mul] at hv
  exact hv

/-- The probability and the unitary law use exactly the same sample space.
Here the spectral box is imposed on the old spectral measure, then the
Gaussian Gram event is imposed, before dividing by its own joint mass. -/
theorem operational_box_Haar [Nonempty I] {W : Type*} [MeasurableSpace W]
    (μ : Measure W) [IsProbabilityMeasure μ] (r : W → I → ℝ)
    (F : W → CMatrix M I) (hmF : Measurable F) (hr : ∀ i, Measurable (fun w => r w i))
    (hGram : ∀ w, (F w)ᴴ * F w = diagonal (fun i => (r w i : ℂ)))
    (e : K ↪ I) {κ m g T : ℝ} (hκ : 0 < κ) (hg : 0 < g) (hT : 2*g*Fintype.card (I ⊕ K) < T)
    (hi : Integrable (fun w => ∑ i, (r w i - 1)^8) μ)
    (h8 : ∫ w, (∑ i, (r w i - 1)^8) ∂μ ≤ m * κ^(-8 : ℤ)) (hκ₈ : 1024*m ≤ κ^(8 : ℕ)) :
    let H := spectralBoxEvent r
    let hF (w : H) : ((F w)ᴴ * F w).PosDef :=
      hGram w ▸ Matrix.PosDef.diagonal (fun i => Complex.zero_lt_real.mpr
        (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) (w.property i).1))
    let source := (μ.comap ((↑) : H → W)).prod (vecGaussian (I × (I ⊕ K)))
    let E : Set (H × Sample I K) := {p | p.2 ∈ formation (r p.1) g T}
    let U := fun p : H × Sample I K => exposure (F p.1) (hF p.1) p.2
    0 < source E ∧ (source E) ≠ ⊤ ∧
      (((source E)⁻¹ • source.restrict E).map U = frameHaar) := by
  intro H hF source E U
  have hm := (jt_spectral_box_markov_exclusion μ r κ m hκ hr hi h8).1
  let γ := vecGaussian (I × (I ⊕ K))
  letI : IsProbabilityMeasure γ := isProbabilityMeasure_vecGaussian _
  have hmr := measurable_pi_lambda _ hr
  have he : MeasurableSet E :=
    (((hmr.comp (measurable_subtype_coe.comp measurable_fst)).prodMk measurable_snd)
      (formation_closed g T).measurableSet)
  have heq : (source E).toReal = ∫ w in H, cutProbability (J:=I) (K:=K) (r w) g T ∂μ := by
    let P (w : W) := γ (formation (r w) g T)
    have hP : Measurable P := (measurable_measure_prodMk_left (ν:=γ)
      (formation_closed g T).measurableSet).comp hmr
    change (((μ.comap ((↑) : H → W)).prod γ) E).toReal = ∫ w in H, (P w).toReal ∂μ
    rw [Measure.prod_apply he, integral_toReal hP.aemeasurable (ae_of_all _ fun w => measure_lt_top _ _)]
    exact congrArg ENNReal.toReal (lintegral_subtype_comap hm P)
  obtain ⟨hb,hl,_⟩ := own_denominators e μ r hκ hg hT hr hi h8 hκ₈
  have hz : 0 < (source E).toReal := heq ▸ hb.trans_le hl
  obtain ⟨hn,ht⟩ := ENNReal.toReal_pos_iff.mp hz
  have hpos : ∀ w ∈ H, ∀ i, 0 < r w i := fun w hw i =>
    lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) (hw i).1
  have jm := (joint_formed_Haar (T:=T) μ F r hmF hmr hGram H hm hpos hg
    (Set.univ : Set (CMatrix I K)) MeasurableSet.univ).2
  have hu : (source.restrict E).map U = (source E) • frameHaar := by simpa [source,E,U] using jm
  refine ⟨hn,ht.ne,?_⟩
  rw [Measure.map_smul, hu, smul_smul, ENNReal.inv_mul_cancel hn.ne' ht.ne, one_smul]

#print axioms operational_box_Haar
#print axioms joint_formed_Haar
#print axioms formed_Haar
end SixBirdsBH.Replica.Gravitational.CanonicalFormedHaar
