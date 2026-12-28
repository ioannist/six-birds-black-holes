import SixBirdsBH.Limits.NativeMomentRepresentation

/-! Actual iid native-word moments and one retained native suffix history.
All finite expectations use the owned syntax laws. The word moment identity,
fixed-suffix projection identity, and original-history error are proved here;
none is an input field, and no access cuts are independently redrawn. -/
noncomputable section
open scoped BigOperators Matrix Kronecker RealInnerProductSpace
namespace SixBirdsBH.Limits.NativeMomentWordReturn
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 3000000
open SixBirdsQGGR SixBirdsBH.Evaporation NativeWordSource NativeMomentRepresentation

variable {W : Type*} [Fintype W] [DecidableEq W] [Nonempty W]

/-- Exact actual two-copy action of a chronological native list. -/
def nativeListAction (w : List (NativeLetter W)) : MomentSpace W ≃ₗᵢ[ℝ] MomentSpace W :=
  twoCopyAction (nativeListMatrix w) (native_list_isometry w)

def nativeWordAction {L : ℕ} (w : NativeWord W L) : MomentSpace W ≃ₗᵢ[ℝ] MomentSpace W :=
  twoCopyAction (nativeWordMatrix w) (native_word_isometry w)

private theorem action_one (v : MomentSpace W) :
    twoCopyAction (1 : CMatrix (Basis W) (Basis W)) (by simp [IsEncoding]) v=v := by
  apply HS.toMatrix_injective
  simp only [toMatrix_twoCopyAction,Matrix.one_kronecker_one,
    Matrix.one_mul,Matrix.mul_one,Matrix.conjTranspose_one]

theorem native_list_action_cons (g : NativeLetter W) (w : List (NativeLetter W))
    (v : MomentSpace W) :
    nativeListAction (g::w) v=nativeListAction w (letterAction g v) := by
  simpa only [nativeListAction,nativeListMatrix,List.map_cons,
    SixBirdsBH.Decoding.placedWordMatrix,letterAction,NativeLetter.matrix] using
      twoCopyAction_mul_apply (nativeListMatrix w) g.matrix
        (native_list_isometry w) g.isometry v

theorem native_word_action_cons {L : ℕ} (g : NativeLetter W) (w : NativeWord W L)
    (v : MomentSpace W) :
    nativeWordAction (Fin.cons g w) v=nativeWordAction w (letterAction g v) := by
  change nativeListAction (List.ofFn (Fin.cons g w)) v=
    nativeListAction (List.ofFn w) (letterAction g v)
  rw [List.ofFn_cons,native_list_action_cons]

private def wordConsEquiv (L : ℕ) :
    (NativeLetter W × NativeWord W L) ≃ NativeWord W (L+1) where
  toFun p := Fin.cons p.1 p.2
  invFun w := (w 0,Fin.tail w)
  left_inv p := by simp only [Fin.cons_zero,Fin.tail_cons]
  right_inv w := Fin.cons_self_tail w

/-- The first-letter split is derived from the original iid point masses. -/
theorem native_word_cons_mass {L : ℕ} (g : NativeLetter W) (w : NativeWord W L) :
    (nativeWordLaw W (L+1)).mass (Fin.cons g w)=
      (nativeLetterLaw W).mass g*(nativeWordLaw W L).mass w := by
  rw [native_word_iid_mass,Fin.prod_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ]
  rw [←native_word_iid_mass]

/-- Exact finite expectation on the owned fixed-length word carrier. -/
def nativeWordExpectation (L : ℕ) (v : MomentSpace W) : MomentSpace W :=
  ∑ w : NativeWord W L,(nativeWordLaw W L).mass w • nativeWordAction w v

/-- The actual iid native word has moment (nativeAverage)^L. Matrix-image
multiplicities, chronology, and the actual source weights are retained. -/
theorem native_word_expectation (L : ℕ) (v : MomentSpace W) :
    nativeWordExpectation L v=(nativeAverage (W:=W)^L) v := by
  induction L generalizing v with
  | zero =>
    have hw (w : NativeWord W 0) : nativeWordAction w v=v := by
      have hm : nativeWordMatrix w=1 := by
        simp [nativeWordMatrix,nativeListMatrix,SixBirdsBH.Decoding.placedWordMatrix]
      unfold nativeWordAction
      simpa only [hm] using action_one v
    change (∑ w : NativeWord W 0,(nativeWordLaw W 0).mass w • nativeWordAction w v)=v
    simp only [hw,←Finset.sum_smul,(nativeWordLaw W 0).total,one_smul]
  | succ L ih =>
    calc
      nativeWordExpectation (L+1) v=
          ∑ g : NativeLetter W,∑ w : NativeWord W L,
            ((nativeLetterLaw W).mass g*(nativeWordLaw W L).mass w) •
              nativeWordAction w (letterAction g v) := by
        unfold nativeWordExpectation
        rw [←(wordConsEquiv (W:=W) L).sum_comp
          (fun w : NativeWord W (L+1) =>
            (nativeWordLaw W (L+1)).mass w • nativeWordAction w v)]
        simp only [Fintype.sum_prod_type,wordConsEquiv,Equiv.coe_fn_mk,
          native_word_cons_mass,native_word_action_cons]
      _ = ∑ g : NativeLetter W,(nativeLetterLaw W).mass g •
          nativeWordExpectation L (letterAction g v) := by
        apply Finset.sum_congr rfl
        intro g _
        simp only [nativeWordExpectation,Finset.smul_sum,smul_smul]
      _ = ∑ g : NativeLetter W,(nativeLetterLaw W).mass g •
          (nativeAverage (W:=W)^L) (letterAction g v) := by simp_rw [ih]
      _ = (nativeAverage (W:=W)^L)
          (∑ g : NativeLetter W,(nativeLetterLaw W).mass g • letterAction g v) := by
        simp only [map_sum,map_smul]
      _ = (nativeAverage (W:=W)^L) (nativeAverage (W:=W) v) := by
        rw [←nativeAverage_as_law]
      _ = (nativeAverage (W:=W)^(L+1)) v := by
        rw [pow_succ,ContinuousLinearMap.mul_apply]

/-- The finite native-word moment estimate now concerns the actual word law. -/
theorem native_word_expectation_error (L : ℕ) (v : MomentSpace W) :
    ‖nativeWordExpectation L v-nativeProjection (W:=W) v‖≤
      nativeRate (W:=W)^L*‖v‖ := by
  rw [native_word_expectation]
  have hnorm := (native_moment_contraction (W:=W)).2.2 L
  calc
    ‖(nativeAverage (W:=W)^L) v-nativeProjection (W:=W) v‖=
        ‖(nativeAverage (W:=W)^L-nativeProjection (W:=W)) v‖ := rfl
    _ ≤ ‖nativeAverage (W:=W)^L-nativeProjection (W:=W)‖*‖v‖ :=
      (nativeAverage (W:=W)^L-nativeProjection (W:=W)).le_opNorm v
    _ ≤ nativeRate (W:=W)^L*‖v‖ :=
      mul_le_mul_of_nonneg_right hnorm (norm_nonneg v)

/-- Every actual native word fixes the constructed common fixed space. -/
theorem native_list_fixes_fixed (w : List (NativeLetter W)) {v : MomentSpace W}
    (hv : v∈nativeFixed (W:=W)) : nativeListAction w v=v := by
  induction w with
  | nil =>
    simpa only [nativeListAction,nativeListMatrix,List.map_nil,
      SixBirdsBH.Decoding.placedWordMatrix] using action_one v
  | cons g w ih =>
    rw [native_list_action_cons,show letterAction g v=v from hv g,ih]

theorem native_projection_mem_fixed (v : MomentSpace W) :
    nativeProjection (W:=W) v∈nativeFixed (W:=W) :=
  (NativeMomentContraction.fixed (letterAction (W:=W))).starProjection_apply_mem v

/-- Actual suffix actions fix the actual projection pointwise. -/
theorem native_list_action_projection (w : List (NativeLetter W)) (v : MomentSpace W) :
    nativeListAction w (nativeProjection (W:=W) v)=nativeProjection (W:=W) v :=
  native_list_fixes_fixed w (native_projection_mem_fixed v)

variable {n : ℕ}

/-- One retained original-wire tail prefix, with no redrawing at an access cut. -/
def nativeTailAction (order : W ≃ Fin (n+1)) {depth : Fin n→ℕ}
    (s : NativeSuffix order depth) (t : ℕ) : MomentSpace W ≃ₗᵢ[ℝ] MomentSpace W :=
  nativeListAction (nativeTailPrefix order s t)

/-- The exact two-copy action of the actual original positive prefix. -/
def nativeSampledAction (order : W ≃ Fin (n+1)) {L : ℕ} {depth : Fin n→ℕ}
    (x : NativeHistory order L depth) (t : ℕ) : MomentSpace W ≃ₗᵢ[ℝ] MomentSpace W :=
  twoCopyAction ((nativeSampledSchedule order x).prefixMatrix t)
    ((nativeSampledSchedule order x).prefix_isometry t)

theorem native_sampled_action_positive (order : W ≃ Fin (n+1)) {L : ℕ}
    {depth : Fin n→ℕ} (x : NativeHistory order L depth) (t : ℕ) (ht : 0<t)
    (v : MomentSpace W) :
    nativeSampledAction order x t v=
      nativeTailAction order x.2 t (nativeWordAction x.1 v) := by
  apply HS.toMatrix_injective
  simp only [nativeSampledAction,nativeTailAction,nativeListAction,nativeWordAction,
    toMatrix_twoCopyAction,native_sampled_positive_prefix order x t ht,
    nativeWordMatrix,Matrix.conjTranspose_mul,Matrix.mul_kronecker_mul,Matrix.mul_assoc]

theorem native_tail_action_projection (order : W ≃ Fin (n+1)) {depth : Fin n→ℕ}
    (s : NativeSuffix order depth) (t : ℕ) (v : MomentSpace W) :
    nativeTailAction order s t (nativeProjection (W:=W) v)=nativeProjection (W:=W) v :=
  native_list_action_projection _ v

/-- Finite conditional expectation on a fixed retained suffix slice. -/
def nativeConditionalExpectation (order : W ≃ Fin (n+1)) (L : ℕ) {depth : Fin n→ℕ}
    (s : NativeSuffix order depth) (t : ℕ) (v : MomentSpace W) : MomentSpace W :=
  ∑ u : NativeWord W L,(nativeWordLaw W L).mass u •
    nativeSampledAction order (u,s) t v

/-- Conditional on the entire suffix, the actual original-prefix moment is
R(T_tail) M^L, with the SAME initial iid law on every suffix slice. -/
theorem native_fixed_suffix_expectation (order : W ≃ Fin (n+1)) (L : ℕ)
    {depth : Fin n→ℕ} (s : NativeSuffix order depth) (t : ℕ) (ht : 0<t)
    (v : MomentSpace W) :
    nativeConditionalExpectation order L s t v=
      nativeTailAction order s t ((nativeAverage (W:=W)^L) v) := by
  calc
    nativeConditionalExpectation order L s t v=
        ∑ u : NativeWord W L,(nativeWordLaw W L).mass u •
          nativeTailAction order s t (nativeWordAction u v) := by
      apply Finset.sum_congr rfl
      intro u _
      rw [native_sampled_action_positive order (u,s) t ht]
    _ = nativeTailAction order s t (nativeWordExpectation L v) := by
      simp only [nativeWordExpectation,map_sum,map_smul]
    _ = nativeTailAction order s t ((nativeAverage (W:=W)^L) v) := by
      rw [native_word_expectation]

/-- Uniform fixed-suffix error: the suffix coefficients cost no mixing loss. -/
theorem native_fixed_suffix_error (order : W ≃ Fin (n+1)) (L : ℕ)
    {depth : Fin n→ℕ} (s : NativeSuffix order depth) (t : ℕ) (ht : 0<t)
    (v : MomentSpace W) :
    ‖nativeConditionalExpectation order L s t v-nativeProjection (W:=W) v‖≤
      nativeRate (W:=W)^L*‖v‖ := by
  calc
    ‖nativeConditionalExpectation order L s t v-nativeProjection (W:=W) v‖=
        ‖nativeTailAction order s t (nativeWordExpectation L v)-
          nativeTailAction order s t (nativeProjection (W:=W) v)‖ := by
      rw [native_fixed_suffix_expectation order L s t ht,native_word_expectation,
        native_tail_action_projection]
    _ = ‖nativeWordExpectation L v-nativeProjection (W:=W) v‖ := by
      rw [←map_sub,LinearIsometryEquiv.norm_map]
    _ ≤ nativeRate (W:=W)^L*‖v‖ := native_word_expectation_error L v

/-- A fixed retained suffix has the same scalar readout error, uniformly in
all of its native gates and word lengths. -/
theorem native_fixed_suffix_readout_error (order : W ≃ Fin (n+1)) (L : ℕ)
    {depth : Fin n→ℕ} (s : NativeSuffix order depth) (t : ℕ) (ht : 0<t)
    (v : MomentSpace W) (R : MomentSpace W →L[ℝ] ℝ) :
    |(∑ u : NativeWord W L,(nativeWordLaw W L).mass u*
      R (nativeSampledAction order (u,s) t v))-R (nativeProjection (W:=W) v)|≤
        ‖R‖*(nativeRate (W:=W)^L*‖v‖) := by
  calc
    _ = ‖R (nativeConditionalExpectation order L s t v-nativeProjection (W:=W) v)‖ := by
      simp only [nativeConditionalExpectation,map_sub,map_sum,map_smul,smul_eq_mul,
        Real.norm_eq_abs]
    _ ≤ ‖R‖*‖nativeConditionalExpectation order L s t v-nativeProjection (W:=W) v‖ :=
      R.le_opNorm _
    _ ≤ ‖R‖*(nativeRate (W:=W)^L*‖v‖) :=
      mul_le_mul_of_nonneg_left (native_fixed_suffix_error order L s t ht v)
        (norm_nonneg R)

/-- Exact expectation on the original complete native-history sample space. -/
def nativeHistoryExpectation (order : W ≃ Fin (n+1)) (L : ℕ)
    (depth : Fin n→ℕ) (t : ℕ) (v : MomentSpace W) : MomentSpace W :=
  ∑ x : NativeHistory order L depth,(nativeHistoryLaw order L depth).mass x •
    nativeSampledAction order x t v

/-- Actual vector-valued finite disintegration, earned from the owned history
point masses. This retains one suffix across all clocks. -/
theorem native_history_expectation_disintegration (order : W ≃ Fin (n+1)) (L : ℕ)
    (depth : Fin n→ℕ) (t : ℕ) (v : MomentSpace W) :
    nativeHistoryExpectation order L depth t v=
      ∑ s : NativeSuffix order depth,(nativeSuffixLaw order depth).mass s •
        nativeConditionalExpectation order L s t v := by
  unfold nativeHistoryExpectation nativeConditionalExpectation
  simp only [Fintype.sum_prod_type,native_history_mass,mul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro u _
  exact smul_comm _ _ _

/-- The unchanged original history law has the same quantitative moment error.
No independent-cut source is substituted into this expectation. -/
theorem native_history_expectation_error (order : W ≃ Fin (n+1)) (L : ℕ)
    (depth : Fin n→ℕ) (t : ℕ) (ht : 0<t) (v : MomentSpace W) :
    ‖nativeHistoryExpectation order L depth t v-nativeProjection (W:=W) v‖≤
      nativeRate (W:=W)^L*‖v‖ := by
  let μ := nativeSuffixLaw order depth
  have hcenter : nativeHistoryExpectation order L depth t v-nativeProjection (W:=W) v=
      ∑ s : NativeSuffix order depth,μ.mass s •
        (nativeConditionalExpectation order L s t v-nativeProjection (W:=W) v) := by
    rw [native_history_expectation_disintegration]
    simp only [smul_sub,Finset.sum_sub_distrib]
    rw [←Finset.sum_smul,μ.total,one_smul]
  rw [hcenter]
  calc
    ‖∑ s : NativeSuffix order depth,μ.mass s •
        (nativeConditionalExpectation order L s t v-nativeProjection (W:=W) v)‖≤
        ∑ s : NativeSuffix order depth,‖μ.mass s •
          (nativeConditionalExpectation order L s t v-nativeProjection (W:=W) v)‖ :=
      norm_sum_le _ _
    _ = ∑ s : NativeSuffix order depth,μ.mass s *
        ‖nativeConditionalExpectation order L s t v-nativeProjection (W:=W) v‖ := by
      apply Finset.sum_congr rfl
      intro s _
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (μ.nonneg s)]
    _ ≤ ∑ s : NativeSuffix order depth,μ.mass s*(nativeRate (W:=W)^L*‖v‖) := by
      apply Finset.sum_le_sum
      intro s _
      exact mul_le_mul_of_nonneg_left
        (native_fixed_suffix_error order L s t ht v) (μ.nonneg s)
    _ = nativeRate (W:=W)^L*‖v‖ := by
      rw [←Finset.sum_mul,μ.total,one_mul]

/-- For unit-ball vectors the actual original-prefix moment error is at most
nativeRate^L, where the strict rate was earned from the actual representation. -/
theorem native_history_unit_vector_error (order : W ≃ Fin (n+1)) (L : ℕ)
    (depth : Fin n→ℕ) (t : ℕ) (ht : 0<t) (v : MomentSpace W) (hv : ‖v‖≤1) :
    ‖nativeHistoryExpectation order L depth t v-nativeProjection (W:=W) v‖≤
      nativeRate (W:=W)^L := by
  apply (native_history_expectation_error order L depth t ht v).trans
  have hr := (native_moment_contraction (W:=W)).1
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hv (pow_nonneg hr L)

/-- Scalar continuous-linear readouts of the actual original prefix inherit
the same finite rate with the explicit readout/vector norm bill. -/
theorem native_history_readout_error (order : W ≃ Fin (n+1)) (L : ℕ)
    (depth : Fin n→ℕ) (t : ℕ) (ht : 0<t) (v : MomentSpace W)
    (R : MomentSpace W →L[ℝ] ℝ) :
    |(∑ x : NativeHistory order L depth,(nativeHistoryLaw order L depth).mass x*
      R (nativeSampledAction order x t v))-R (nativeProjection (W:=W) v)|≤
        ‖R‖*(nativeRate (W:=W)^L*‖v‖) := by
  calc
    _ = ‖R (nativeHistoryExpectation order L depth t v-nativeProjection (W:=W) v)‖ := by
      simp only [nativeHistoryExpectation,map_sub,map_sum,map_smul,smul_eq_mul,
        Real.norm_eq_abs]
    _ ≤ ‖R‖*‖nativeHistoryExpectation order L depth t v-nativeProjection (W:=W) v‖ :=
      R.le_opNorm _
    _ ≤ ‖R‖*(nativeRate (W:=W)^L*‖v‖) :=
      mul_le_mul_of_nonneg_left (native_history_expectation_error order L depth t ht v)
        (norm_nonneg R)

#print axioms native_list_action_cons
#print axioms native_word_action_cons
#print axioms native_word_cons_mass
#print axioms native_word_expectation
#print axioms native_word_expectation_error
#print axioms native_list_fixes_fixed
#print axioms native_projection_mem_fixed
#print axioms native_list_action_projection
#print axioms native_sampled_action_positive
#print axioms native_tail_action_projection
#print axioms native_fixed_suffix_expectation
#print axioms native_fixed_suffix_error
#print axioms native_fixed_suffix_readout_error
#print axioms native_history_expectation_disintegration
#print axioms native_history_expectation_error
#print axioms native_history_unit_vector_error
#print axioms native_history_readout_error
end SixBirdsBH.Limits.NativeMomentWordReturn
