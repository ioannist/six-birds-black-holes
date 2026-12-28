import SixBirdsBH.Replica.Gravitational.BohrStreamingRefinement
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Topology.Instances.Matrix

/-! Lift the physical projective one-qubit net to determinant-one
representatives so that all recursive residuals are special unitary. -/
noncomputable section
open Matrix SixBirdsBH.Replica.Scrambling
open SixBirdsQGGR SixBirdsBH.Decoding SixBirdsBH.Evaporation SixBirdsBH.Limits.NativeWordSource
open scoped Matrix Kronecker Matrix.Norms.L2Operator

namespace SixBirdsBH.Replica.Gravitational

private abbrev QMatrix := Matrix (Fin 2) (Fin 2) ℂ
private abbrev QUnitary := Matrix.unitaryGroup (Fin 2) ℂ

private def bohr_phase_fix (z : ℂ) : ℂ := Complex.exp (-(Complex.I * (z.arg : ℂ)) / 2)

private theorem bohr_phase_fix_norm (z : ℂ) : ‖bohr_phase_fix z‖ = 1 := by
  rw [bohr_phase_fix, Complex.norm_exp]
  have h : (-(Complex.I * (z.arg : ℂ)) / 2).re = 0 := by
    rw [show -(Complex.I * (z.arg : ℂ)) / 2 = Complex.I * ((-z.arg/2 : ℝ) : ℂ) by
      push_cast; ring]
    simp [Complex.mul_re]
  rw [h, Real.exp_zero]

private theorem bohr_phase_fix_det (z : ℂ) (hz : ‖z‖ = 1) : bohr_phase_fix z ^ 2 * z = 1 := by
  have hz0 : z ≠ 0 := by intro h; simp [h] at hz
  have hlog : Complex.log z = Complex.I * (z.arg : ℂ) := by
    apply Complex.ext <;> simp [Complex.log_re, Complex.log_im, hz, Complex.mul_re, Complex.mul_im]
  unfold bohr_phase_fix
  rw [pow_two, ← Complex.exp_add, show -(Complex.I * (z.arg : ℂ)) / 2 +
      -(Complex.I * (z.arg : ℂ)) / 2 = -(Complex.I * (z.arg : ℂ)) by ring,
    ← hlog, Complex.exp_neg, Complex.exp_log hz0, inv_mul_cancel₀ hz0]

private theorem bohr_det_unit_norm (U : QUnitary) : ‖U.val.det‖ = 1 := by
  have h : U.valᴴ * U.val = 1 := Matrix.mem_unitaryGroup_iff'.mp U.property
  have hdet := congrArg Matrix.det h
  rw [Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_one] at hdet
  have hn := congrArg norm hdet
  rw [norm_mul, norm_star, norm_one] at hn
  nlinarith [norm_nonneg U.val.det]

private def bohr_phase_unitary (z : ℂ) (hz : ‖z‖ = 1) (U : QUnitary) : QUnitary :=
  ⟨z • U.val, Matrix.mem_unitaryGroup_iff'.mpr (by
    have hU : U.valᴴ * U.val = 1 := Matrix.mem_unitaryGroup_iff'.mp U.property
    have hs : star z * z = 1 := by
      change (starRingEnd ℂ) z * z = 1
      rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hz]
      norm_num
    change (z • U.val)ᴴ * (z • U.val) = 1
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hU, hs, one_smul])⟩

private def bohr_normalized_qubit (U : QUnitary) : QUnitary :=
  bohr_phase_unitary (bohr_phase_fix U.val.det) (bohr_phase_fix_norm _) U

private theorem bohr_normalized_qubit_det (U : QUnitary) : (bohr_normalized_qubit U).val.det = 1 := by
  change ((bohr_phase_fix U.val.det) • U.val).det = 1
  rw [Matrix.det_smul, Fintype.card_fin]
  exact bohr_phase_fix_det _ (bohr_det_unit_norm U)

private theorem bohr_normalization_continuous (U : QUnitary) (hU : U.val.det = 1) :
    ContinuousAt (fun A : QMatrix => bohr_phase_fix A.det • A) U.val := by
  have harg : ContinuousAt (fun A : QMatrix => A.det.arg) U.val := by
    have hdet : Continuous (Matrix.det : QMatrix → ℂ) := continuous_id.matrix_det
    have harg' : ContinuousAt Complex.arg U.val.det := by
      rw [hU]
      apply Complex.continuousAt_arg
      simp [Complex.slitPlane]
    exact harg'.comp hdet.continuousAt
  have hcoeff : ContinuousAt (fun A : QMatrix => bohr_phase_fix A.det) U.val := by
    unfold bohr_phase_fix
    exact Complex.continuous_exp.continuousAt.comp
      (((continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp harg)).neg).div_const 2)
  exact hcoeff.smul continuousAt_id

private theorem bohr_normalization_fixes (U : QUnitary) (hU : U.val.det = 1) :
    bohr_phase_fix U.val.det • U.val = U.val := by
  simp [hU, bohr_phase_fix]

/-- Compactness bounds the lengths required in an inverse-closed
special-unitary net, starting from pointwise density. -/
theorem bohr_finite_seed_net {L : Type*} (gate : L → Matrix.unitaryGroup (Fin 2) ℂ)
    (dense : ∀ (U : Matrix.unitaryGroup (Fin 2) ℂ), U.val.det = 1 →
      ∃ word : List L, ‖(word.map gate).prod.val - U.val‖ < 1/200) :
    ∃ b : ℕ, ∀ (U : Matrix.unitaryGroup (Fin 2) ℂ), U.val.det = 1 →
      ∃ word : List L, word.length ≤ b ∧ ‖(word.map gate).prod.val - U.val‖ ≤ 1/200 := by
  classical
  letI : CompactSpace QUnitary := matrixUnitary_compact
  let S : Set QUnitary := {U | U.val.det = 1}
  have hS : IsCompact S := (isClosed_eq continuous_subtype_val.matrix_det
    continuous_const).isCompact
  let ball (w : List L) : Set QUnitary := {U | ‖(w.map gate).prod.val - U.val‖ < 1/200}
  have hopen (w : List L) : IsOpen (ball w) :=
    isOpen_lt ((continuous_const.sub continuous_subtype_val).norm) continuous_const
  have hcover : S ⊆ ⋃ w, ball w := fun U hU => Set.mem_iUnion.mpr (dense U hU)
  obtain ⟨s, hs⟩ := hS.elim_finite_subcover ball hopen hcover
  refine ⟨s.sup List.length, fun U hU => ?_⟩
  obtain ⟨w, hw, hclose⟩ := Set.mem_iUnion₂.mp (hs hU)
  exact ⟨w, Finset.le_sup hw, hclose.le⟩

#print axioms bohr_finite_seed_net

private def bohr_one_wire_chart : Fin 2 ≃ Basis Unit := unitBasisEquiv.symm

private def bohr_qubit_chart (A : Matrix (Basis Unit) (Basis Unit) ℂ) : QMatrix :=
  A.submatrix bohr_one_wire_chart bohr_one_wire_chart

private theorem bohr_submatrix_norm_le {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
    [DecidableEq J] (e : J ≃ I) (A : Matrix I I ℂ) : ‖A.submatrix e e‖ ≤ ‖A‖ := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM, ← Matrix.l2_opNorm_toEuclideanCLM]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  let T := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e.symm
  have h : Matrix.toEuclideanCLM (𝕜 := ℂ) (A.submatrix e e) x =
      T (Matrix.toEuclideanCLM (𝕜 := ℂ) A (T.symm x)) := by
    ext j
    change (Matrix.toEuclideanCLM (𝕜 := ℂ) (A.submatrix e e) x) j =
      (Matrix.toEuclideanCLM (𝕜 := ℂ) A (T.symm x)) (e j)
    simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Matrix.submatrix_apply,
      T, LinearIsometryEquiv.piLpCongrLeft_symm, LinearIsometryEquiv.piLpCongrLeft_apply]
    change (∑ k, A (e j) (e k) * x k) = ∑ i, A (e j) i * x (e.symm i)
    simpa only [e.symm_apply_apply] using (e.sum_comp (fun i => A (e j) i * x (e.symm i)))
  rw [h, T.norm_map, ← T.symm.norm_map x]
  exact (Matrix.toEuclideanCLM (𝕜 := ℂ) A).le_opNorm _

/-- Matrix of an executed single-wire native word in the two-state basis. -/
def bohr_qubit_word (word : List (NativeLetter Unit)) : Matrix.unitaryGroup (Fin 2) ℂ :=
  ⟨bohr_qubit_chart (nativeListMatrix word), Matrix.mem_unitaryGroup_iff'.mpr (by
    change (bohr_qubit_chart (nativeListMatrix word))ᴴ * bohr_qubit_chart (nativeListMatrix word) = 1
    unfold bohr_qubit_chart
    rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
      native_list_isometry, Matrix.submatrix_one_equiv])⟩

private theorem bohr_qubit_projective_dense (U : QUnitary) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (word : List (NativeLetter Unit)) (z : ℂ), ‖z‖ = 1 ∧
      ‖z • (bohr_qubit_word word).val - U.val‖ < δ := by
  let e := bohr_one_wire_chart
  let V := U.val.submatrix e.symm e.symm
  have hV : Vᴴ * V = 1 := by
    dsimp [V]
    rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
      show U.valᴴ * U.val = 1 from Matrix.mem_unitaryGroup_iff'.mp U.property,
      Matrix.submatrix_one_equiv]
  obtain ⟨_, w, z, hz, hnear⟩ := native_projective_density () ⟨V, hV⟩ hδ
  let word := List.ofFn w
  have hnear' : ‖nativeListMatrix word - z • V‖ < δ := hnear
  have hz0 : z ≠ 0 := by intro h; simp [h] at hz
  have hlift : (nativeListMatrix word - z • V).submatrix e e =
      (bohr_qubit_word word).val - z • U.val := by
    ext i j
    simp [V, e, bohr_qubit_word, bohr_qubit_chart]
  refine ⟨word, z⁻¹, by simp [norm_inv, hz], ?_⟩
  rw [show z⁻¹ • (bohr_qubit_word word).val - U.val =
      z⁻¹ • ((bohr_qubit_word word).val - z • U.val) by
    rw [smul_sub, smul_smul, inv_mul_cancel₀ hz0, one_smul],
    norm_smul, norm_inv, hz, inv_one, one_mul, ← hlift]
  exact (bohr_submatrix_norm_le e _).trans_lt hnear'

private theorem bohr_qubit_word_append (a b : List (NativeLetter Unit)) :
    bohr_qubit_word (a++b) = bohr_qubit_word b * bohr_qubit_word a := by
  apply Subtype.ext
  change bohr_qubit_chart (nativeListMatrix (a++b)) =
    bohr_qubit_chart (nativeListMatrix b) * bohr_qubit_chart (nativeListMatrix a)
  rw [native_list_append]
  unfold bohr_qubit_chart
  rw [Matrix.submatrix_mul_equiv]

private theorem bohr_qubit_val_mul (U V : QUnitary) : (U*V : QUnitary).val = U.val * V.val := rfl

private theorem bohr_qubit_word_inverse (a : List (NativeLetter Unit)) :
    bohr_qubit_word (nativeInverseWord a) = (bohr_qubit_word a)⁻¹ := by
  apply Subtype.ext
  change bohr_qubit_chart (nativeListMatrix (nativeInverseWord a)) =
    (bohr_qubit_chart (nativeListMatrix a))ᴴ
  rw [native_inverse_matrix]
  rfl

private theorem bohr_qubit_word_empty : bohr_qubit_word [] = 1 := by
  apply Subtype.ext
  change bohr_qubit_chart 1 = 1
  exact Matrix.submatrix_one_equiv _

/-- A signed one-qubit slot, with forward and inverse representatives in
the physical alphabet. The central minus identity charges zero gates. -/
private def bohr_small_word (U : QUnitary) : Prop :=
  ∃ (w : List (NativeLetter Unit)) (z : ℂ),
    w.length ≤ 7 ∧ ‖z‖ = 1 ∧ U.val = z • (bohr_qubit_word w).val

private abbrev BohrOneQubitSlot := {U : QUnitary // U.val.det = 1 ∧
  bohr_small_word U ∧ bohr_small_word U⁻¹}

private def bohr_slot_reverse (U : BohrOneQubitSlot) : BohrOneQubitSlot :=
  ⟨U.val⁻¹, by
    refine ⟨?_, U.property.2.2, by simpa using U.property.2.1⟩
    change (U.val.valᴴ).det = 1
    rw [Matrix.det_conjTranspose, U.property.1, star_one]⟩

private theorem bohr_slot_lift (w : List (NativeLetter Unit)) (hw : w.length ≤ 1) :
    ∃ U : BohrOneQubitSlot, U.val = bohr_normalized_qubit (bohr_qubit_word w) := by
  let V := bohr_qubit_word w
  let z := bohr_phase_fix V.val.det
  let U := bohr_normalized_qubit V
  refine ⟨⟨U, bohr_normalized_qubit_det V, ⟨w, z, by omega, bohr_phase_fix_norm _, rfl⟩, ?_⟩, rfl⟩
  refine ⟨nativeInverseWord w, star z, (native_inverse_length w).trans (by omega),
    by rw [norm_star]; exact bohr_phase_fix_norm _, ?_⟩
  rw [bohr_qubit_word_inverse]
  exact Matrix.conjTranspose_smul _ _

private theorem bohr_slot_minus : ∃ U : BohrOneQubitSlot, U.val.val = -(1 : QMatrix) := by
  let U := bohr_phase_unitary (-1) (by simp) (1 : QUnitary)
  have hU : U.val = -(1 : QMatrix) := by change (-1 : ℂ) • _ = _; simp
  have hi : U⁻¹ = U := by
    apply Subtype.ext
    change U.valᴴ = U.val
    simp [hU]
  have hs : bohr_small_word U := ⟨[], -1, by simp, by simp, by simp [hU, bohr_qubit_word_empty]⟩
  refine ⟨⟨U, by simp [hU, Matrix.det_neg], hs, by rw [hi]; exact hs⟩, hU⟩

private theorem bohr_slot_word_phase (w : List (NativeLetter Unit)) :
    ∃ (a : List BohrOneQubitSlot) (z : ℂ), ‖z‖ = 1 ∧
      (a.map Subtype.val).prod.val = z • (bohr_qubit_word w).val := by
  induction w with
  | nil => exact ⟨[], 1, norm_one, by simp [bohr_qubit_word_empty]⟩
  | cons g w ih =>
    obtain ⟨a, z, hz, ha⟩ := ih
    obtain ⟨V, hV⟩ := bohr_slot_lift [g] (by simp)
    let c := bohr_phase_fix (bohr_qubit_word [g]).val.det
    refine ⟨a++[V], z*c, by rw [norm_mul, hz]; simp [c, bohr_phase_fix_norm], ?_⟩
    have hv : V.val.val = c • (bohr_qubit_word [g]).val := congrArg Subtype.val hV
    rw [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton,
      bohr_qubit_val_mul, ha, hv, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      show g::w = [g]++w from rfl, bohr_qubit_word_append]
    rfl

private theorem bohr_slot_word_det (a : List BohrOneQubitSlot) : (a.map Subtype.val).prod.val.det = 1 := by
  induction a with
  | nil => simp
  | cons g a ih =>
    simp only [List.map_cons, List.prod_cons, bohr_qubit_val_mul, Matrix.det_mul, g.property.1, ih, mul_one]

private theorem bohr_actual_native_seed_dense (U : QUnitary) (hU : U.val.det = 1) :
    ∃ word : List BohrOneQubitSlot, ‖(word.map Subtype.val).prod.val - U.val‖ < 1/200 := by
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp (bohr_normalization_continuous U hU)
    (1/200) (by norm_num)
  obtain ⟨w, phase, hphase, hw⟩ := bohr_qubit_projective_dense U hδ
  let V := bohr_qubit_word w
  let M := bohr_phase_unitary phase hphase V
  let Z := bohr_normalized_qubit M
  have hZ : ‖Z.val - U.val‖ < 1/200 := by
    have h := hclose (show dist M.val U.val < δ by simpa only [dist_eq_norm] using hw)
    simpa only [dist_eq_norm, bohr_normalization_fixes U hU, Z, bohr_normalized_qubit, bohr_phase_unitary] using h
  let t := bohr_phase_fix M.val.det * phase
  have ht : Z.val = t • V.val := by
    change (bohr_phase_fix M.val.det) • (phase • V.val) = _
    rw [smul_smul]
  obtain ⟨a, z, _, ha⟩ := bohr_slot_word_phase w
  have hZdet := bohr_normalized_qubit_det M
  rw [← show Z = bohr_normalized_qubit M from rfl, ht, Matrix.det_smul, Fintype.card_fin] at hZdet
  have hadet := bohr_slot_word_det a
  rw [ha, Matrix.det_smul, Fintype.card_fin] at hadet
  have hdet : V.val.det ≠ 0 := by
    intro h; rw [h, mul_zero] at hZdet; exact zero_ne_one hZdet
  have hsq : t^2 = z^2 := mul_right_cancel₀ hdet (hZdet.trans hadet.symm)
  have hsign : (t-z)*(t+z) = 0 := by linear_combination hsq
  rcases mul_eq_zero.mp hsign with hp | hm
  · refine ⟨a, ?_⟩
    rwa [ha, ← sub_eq_zero.mp hp, ← ht]
  · obtain ⟨g, hg⟩ := bohr_slot_minus
    have hneg : t = -z := eq_neg_iff_add_eq_zero.mpr hm
    refine ⟨g::a, ?_⟩
    rw [List.map_cons, List.prod_cons, bohr_qubit_val_mul, hg, ha, neg_mul, one_mul, ← neg_smul,
      ← hneg, ← ht]
    exact hZ

private theorem bohr_slot_word_expand (a : List BohrOneQubitSlot) :
    ∃ (w : List (NativeLetter Unit)) (z : ℂ),
      w.length ≤ 7 * a.length ∧ ‖z‖ = 1 ∧ (a.map Subtype.val).prod.val = z • (bohr_qubit_word w).val := by
  induction a with
  | nil => exact ⟨[], 1, by simp, norm_one, by simp [bohr_qubit_word_empty]⟩
  | cons g a ih =>
    obtain ⟨w, z, hw, hz, he⟩ := ih
    obtain ⟨v, t, hv, ht, hg⟩ := g.property.2.1
    refine ⟨w++v, t*z, by simp only [List.length_append, List.length_cons]; omega,
      by rw [norm_mul, ht, hz, one_mul], ?_⟩
    rw [List.map_cons, List.prod_cons, bohr_qubit_val_mul, hg, he, bohr_qubit_word_append,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rfl

/-- Operator-norm synthesis of an uncontrolled physical qubit up to
one scalar phase. The bound counts gates after expanding all inverses
in the literal H/S/T/CX alphabet. -/
theorem bohr_native_one_qubit_cost :
    ∃ C : ℝ, 0 < C ∧ ∀ (U : Matrix.unitaryGroup (Fin 2) ℂ) (η : ℝ), 0 < η → η ≤ 1 →
      ∃ (word : List (NativeLetter Unit)) (z : ℂ), ‖z‖ = 1 ∧
        ‖(bohr_qubit_word word).val - z • U.val‖ ≤ η ∧
        (word.length : ℝ) ≤ C*(1+Real.log (1/η))^bohrNativeExponent := by
  obtain ⟨b, hb⟩ := bohr_finite_seed_net (fun g : BohrOneQubitSlot => g.val) bohr_actual_native_seed_dense
  let c : ℝ := 5*(1+1/Real.log 2)^bohrNativeExponent
  have hc : 0 < c := by
    have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    positivity
  refine ⟨7*(b+1)*c, by positivity, ?_⟩
  intro U η hη hη₁
  obtain ⟨n, hn, hcost⟩ := bohr_native_refinement_cost hη hη₁
  let V := bohr_normalized_qubit U
  obtain ⟨a, ha, hnear⟩ := bohr_native_refinement_levels (fun g : BohrOneQubitSlot => g.val)
    bohr_slot_reverse (fun _ => rfl) (fun g => g.property.1) b hb n V (bohr_normalized_qubit_det U)
  obtain ⟨word, w, hw, hnorm, hword⟩ := bohr_slot_word_expand a
  let u := bohr_phase_fix U.val.det
  have hu : ‖u‖ = 1 := bohr_phase_fix_norm _
  have hw0 : w ≠ 0 := by intro h; simp [h] at hnorm
  refine ⟨word, w⁻¹*u, by simp [norm_inv, hnorm, hu], ?_, ?_⟩
  · have h := hnear.trans hn
    rw [hword, show V.val = u • U.val from rfl] at h
    rw [show (bohr_qubit_word word).val - (w⁻¹*u) • U.val =
        w⁻¹ • (w • (bohr_qubit_word word).val - u • U.val) by
      rw [smul_sub, smul_smul, smul_smul, inv_mul_cancel₀ hw0, one_smul],
      norm_smul, norm_inv, hnorm, inv_one, one_mul]
    exact h
  · have hbound : (word.length : ℝ) ≤ 7*(b : ℝ)*(5 : ℝ)^n := by
      have h := hw.trans (Nat.mul_le_mul_left 7 ha)
      exact (by exact_mod_cast h : (word.length : ℝ) ≤ 7*((5 : ℝ)^n*(b : ℝ))).trans_eq (by ring)
    refine hbound.trans ?_
    have hn' : (5 : ℝ)^n ≤ c*(1+Real.log (1/η))^bohrNativeExponent := hcost
    refine (mul_le_mul_of_nonneg_left hn' (by positivity : 0 ≤ 7*(b : ℝ))).trans ?_
    have hp : 0 ≤ (1+Real.log (1/η))^bohrNativeExponent := by
      have := Real.log_nonneg ((one_le_div hη).2 hη₁)
      positivity
    nlinarith [mul_nonneg hc.le hp]

#print axioms bohr_native_one_qubit_cost

private def bohr_place_local {W : Type*} (q : W) : NativeLetter Unit → NativeLetter W
  | .single g _ => .single g q
  | .cx p => (p.property (Subsingleton.elim _ _)).elim

private theorem bohr_one_wire_gate (g : NativeSingle) :
    (bohr_qubit_word [.single g ()]).val = g.toOne.matrix := by
  have hl : nativeListMatrix [.single g ()] = singleLift () g.toOne.matrix := by
    simp [nativeListMatrix, NativeLetter.toPlaced, placedWordMatrix, PlacedGate.matrix]
  change relocate unitBasisEquiv (nativeListMatrix [.single g ()]) = _
  rw [hl]
  ext i j
  have he : (fun _ : {w : Unit // w ≠ ()} => i) = (fun _ => j) := by
    funext w
    exact (w.property (Subsingleton.elim _ _)).elim
  simp [singleLift, relocate, tensorOnSum, unitBasisEquiv, wireBasisEquiv, sumBasisEquiv, he]

private theorem bohr_place_word {W : Type*} [Fintype W] [DecidableEq W] (q : W)
    (w : List (NativeLetter Unit)) :
    nativeListMatrix (w.map (bohr_place_local q)) = singleLift q (bohr_qubit_word w).val := by
  induction w with
  | nil => simp [nativeListMatrix, placedWordMatrix, bohr_qubit_word_empty]
  | cons g w ih =>
    change nativeListMatrix (([g] ++ w).map (bohr_place_local q)) =
      singleLift q (bohr_qubit_word ([g] ++ w)).val
    rw [List.map_append, native_list_append, bohr_qubit_word_append, bohr_qubit_val_mul, map_mul, ih]
    cases g with
    | single g wire =>
      cases wire
      simp [bohr_one_wire_gate, bohr_place_local, nativeListMatrix, NativeLetter.toPlaced,
        placedWordMatrix, PlacedGate.matrix]
    | cx p => exact (p.property (Subsingleton.elim _ _)).elim

private theorem bohr_single_lift_norm {W : Type*} [Fintype W] [DecidableEq W] (q : W)
    (A : QMatrix) : ‖singleLift q A‖ ≤ ‖A‖ := by
  let C := {w : W // w ≠ q}
  let B := relocate unitBasisEquiv.symm A
  let I : Matrix (Basis C) (Basis C) ℂ := 1
  change ‖relocate (wireBasisEquiv (singleSplit q)) (tensorOnSum B I)‖ ≤ ‖A‖
  refine (bohr_submatrix_norm_le (wireBasisEquiv (singleSplit q)).symm _).trans ?_
  refine (bohr_submatrix_norm_le (sumBasisEquiv Unit C) _).trans ?_
  refine (matrix_kronecker_opNorm_le B I).trans ?_
  have hI : ‖I‖ ≤ 1 := matrix_unitary_norm_le_one (1 : Matrix.unitaryGroup (Basis C) ℂ)
  exact (mul_le_of_le_one_right (norm_nonneg _) hI).trans (bohr_submatrix_norm_le unitBasisEquiv A)

private theorem bohr_single_lift_difference {W : Type*} [Fintype W] [DecidableEq W] (q : W)
    (A B : QMatrix) (z : ℂ) :
    singleLift q A - z • singleLift q B = singleLift q (A-z • B) := by
  ext i j
  simp [singleLift, tensorOnSum, relocate, sub_mul, mul_assoc]

/-- Source-known replacement of an uncontrolled slot on a designated wire.
The operator-norm comparison holds on the entire static register. -/
theorem bohr_native_placed_one_qubit_cost :
    ∃ C : ℝ, 0 < C ∧ ∀ {W : Type} [Fintype W] [DecidableEq W] (q : W)
      (U : Matrix.unitaryGroup (Fin 2) ℂ) (η : ℝ), 0 < η → η ≤ 1 →
      ∃ (word : List (NativeLetter W)) (z : ℂ), ‖z‖ = 1 ∧
        ‖nativeListMatrix word - z • singleLift q U.val‖ ≤ η ∧
        (word.length : ℝ) ≤ C*(1+Real.log (1/η))^bohrNativeExponent := by
  obtain ⟨C, hC, h⟩ := bohr_native_one_qubit_cost
  refine ⟨C, hC, fun q U η hη hη₁ => ?_⟩
  obtain ⟨word, z, hz, hword, hlen⟩ := h U η hη hη₁
  refine ⟨word.map (bohr_place_local q), z, hz, ?_, by simpa only [List.length_map] using hlen⟩
  rw [bohr_place_word, bohr_single_lift_difference]
  exact (bohr_single_lift_norm q _).trans hword

#print axioms bohr_native_placed_one_qubit_cost

private def bohr_control_blocks (A B : QMatrix) : Matrix (Fin 2 × Bool) (Fin 2 × Bool) ℂ :=
  Matrix.blockDiagonal (fun b => if b then B else A)

private theorem bohr_control_blocks_mul (A B C D : QMatrix) :
    bohr_control_blocks A B * bohr_control_blocks C D = bohr_control_blocks (A*C) (B*D) := by
  unfold bohr_control_blocks
  rw [← Matrix.blockDiagonal_mul]
  congr 1
  funext b
  cases b <;> rfl

/-- Every full controlled U(2) is implemented by two CX gates, three
uncontrolled target gates, and one uncontrolled control phase. -/
theorem bohr_controlled_full_unitary_factors (U : Matrix.unitaryGroup (Fin 2) ℂ) :
    ∃ (A B C : Matrix.unitaryGroup (Fin 2) ℂ) (z : ℂ), ‖z‖ = 1 ∧
      bohr_control_blocks 1 (z • 1) * bohr_control_blocks A.val A.val *
        bohr_control_blocks 1 bohr_flip_qubit.val * bohr_control_blocks B.val B.val *
        bohr_control_blocks 1 bohr_flip_qubit.val * bohr_control_blocks C.val C.val =
      bohr_control_blocks 1 U.val := by
  let V := bohr_normalized_qubit U
  obtain ⟨A, B, C, hI, hU⟩ := bohr_controlled_special_unitary_factors V (bohr_normalized_qubit_det U)
  let t := bohr_phase_fix U.val.det
  have ht : ‖t‖ = 1 := bohr_phase_fix_norm _
  have ht0 : t ≠ 0 := by intro h; simp [h] at ht
  refine ⟨A, B, C, t⁻¹, by simp [norm_inv, ht], ?_⟩
  have hI' : A.val * B.val * C.val = 1 := congrArg Subtype.val hI
  have hU' : A.val * bohr_flip_qubit.val * B.val * bohr_flip_qubit.val * C.val = t • U.val :=
    congrArg Subtype.val hU
  simp only [bohr_control_blocks_mul, Matrix.mul_one, Matrix.one_mul, Matrix.smul_mul]
  rw [hI', hU', smul_smul, inv_mul_cancel₀ ht0, one_smul]

#print axioms bohr_controlled_full_unitary_factors

end SixBirdsBH.Replica.Gravitational
