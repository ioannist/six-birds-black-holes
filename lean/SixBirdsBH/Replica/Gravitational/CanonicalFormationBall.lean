import SixBirdsBH.Replica.Gravitational.JtDysonAndEnsembleReturn
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! The finite Gaussian formation denominator of the canonical packet source.
The real dimension of the pair of complex coefficient matrices B,C is twice
the number of complex entries. The Gaussian is on those coefficients, before
the two Gram cuts and combined trace cut. -/

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.CanonicalFormationBall

open MeasureTheory Set Metric JtDysonAndEnsembleReturn
open scoped ENNReal
variable {ι : Type*} [Fintype ι] [Nonempty ι]
abbrev Coeff (ι : Type*) [Fintype ι] := EuclideanSpace ℂ ι


omit [Nonempty ι] in
theorem dimension : Module.finrank ℝ (Coeff ι) = 2 * Fintype.card ι := by
  rw [← Module.finrank_mul_finrank ℝ ℂ (Coeff ι)]
  simp [Coeff]

/-- Uniform mass lower bound for balls whose centres range over a bounded set.
The factorial, exponent and power use the joint B,C dimension d. -/
theorem gaussian_ball {c : Coeff ι} {K δ : ℝ} (hc : ‖c‖ ≤ K) (hδ : 0 < δ) :
    ENNReal.ofReal (Real.exp (-(K+δ)^2) * δ^(2*Fintype.card ι) / (Fintype.card ι).factorial) ≤
      vecGaussian ι (ball c δ) := by
  let d := Fintype.card ι
  let L := Real.exp (-(K+δ)^2) / Real.pi^d
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hpoint (x : Coeff ι) (hx : x ∈ ball c δ) : ENNReal.ofReal L ≤ ENNReal.ofReal (Real.exp (-‖x‖^2) / Real.pi^(Fintype.card ι)) := by
    have hdist : ‖x-c‖ < δ := by simpa [dist_eq_norm] using hx
    have hnorm : ‖x‖ ≤ K+δ := by linarith [norm_sub_norm_le x c]
    apply ENNReal.ofReal_le_ofReal
    exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg (by nlinarith [norm_nonneg x]))) (by positivity)
  have hm := setLIntegral_mono' (μ := (volume : Measure (Coeff ι))) measurableSet_ball hpoint
  rw [setLIntegral_const, InnerProductSpace.volume_ball_of_dim_even dimension,
    dimension] at hm
  rw [vecGaussian, withDensity_apply _ measurableSet_ball]
  refine le_trans ?_ hm
  dsimp [L,d]
  rw [← ENNReal.ofReal_pow hδ.le, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  apply le_of_eq
  field_simp

section GramCuts
open Matrix
open scoped Matrix.Norms.Frobenius
variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]

private def vec (M : Matrix I J ℂ) : Coeff (I × J) := WithLp.toLp 2 fun ij => M ij.1 ij.2

private theorem matrix_norm (M : Matrix I J ℂ) : ‖M‖ = ‖vec M‖ := by
  simp only [Matrix.frobenius_norm_def, vec, PiLp.norm_eq_of_L2,
    Fintype.sum_prod_type, Real.sqrt_eq_rpow, Real.rpow_two]

private def act (M : Matrix I J ℂ) (v : Coeff J) : Coeff I :=
  WithLp.toLp 2 (M *ᵥ (v : J → ℂ))

private theorem act_bound (M : Matrix I J ℂ) (v : Coeff J) : ‖act M v‖ ≤ ‖M‖ * ‖v‖ := by
  simpa only [act, ← Matrix.replicateCol_mulVec, Matrix.frobenius_norm_replicateCol] using
    Matrix.frobenius_norm_mul M (Matrix.replicateCol Unit (v : J → ℂ))

private def cols (M : Matrix I (J ⊕ K) ℂ) : Matrix I J ℂ := fun i j => M i (.inl j)
private def cols' (M : Matrix I (J ⊕ K) ℂ) : Matrix I K ℂ := fun i k => M i (.inr k)

private theorem block_squares (M : Matrix I (J ⊕ K) ℂ) :
    ‖cols M‖^2 + ‖cols' M‖^2 = ‖M‖^2 := by
  simp only [matrix_norm, vec, PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type, Fintype.sum_sum_type]
  simp [cols, cols', Finset.sum_add_distrib]

/-- Row weighting by the square root of the common packet Gram diagonal. -/
def weighted (r : I → ℝ) (x : Coeff (I × J)) : Matrix I J ℂ :=
  fun i j => (Real.sqrt (r i) : ℂ) * x (i,j)

private theorem weight_norm {r : I → ℝ} {u : ℝ} (hr : ∀ i, r i ≤ u)
    (hu : 0 ≤ u) (x : Coeff (I × J)) :
    ‖weighted r x‖ ≤ Real.sqrt u * ‖x‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  rw [matrix_norm, mul_pow, Real.sq_sqrt hu, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2,
    Finset.mul_sum]
  apply Finset.sum_le_sum
  intro ij _
  change ‖(Real.sqrt (r ij.1) : ℂ) * x ij‖ ^ 2 ≤ u * ‖x ij‖ ^ 2
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  exact mul_le_mul_of_nonneg_right ((sq_le_sq₀ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).mpr
    (Real.sqrt_le_sqrt (hr ij.1)) |>.trans_eq (Real.sq_sqrt hu)) (sq_nonneg _)

private theorem weight_sub (r : I → ℝ) (x c : Coeff (I × J)) :
    weighted r (x-c) = weighted r x - weighted r c := by
  ext i j
  simp [weighted, mul_sub]

/-- In a block with nominal smallest singular value a, a Frobenius change
of at most d preserves the entire quadratic-form floor (a-d)^2. -/
private theorem block_floor {M M₀ : Matrix I J ℂ} {a d : ℝ}
    (h₀ : ∀ v, ‖act M₀ v‖ = a * ‖v‖) (h : ‖M-M₀‖ ≤ d) (v : Coeff J) :
    (a-d)*‖v‖ ≤ ‖act M v‖ := by
  have he : act (M-M₀) v = act M v - act M₀ v := by
    ext i
    exact congrFun (Matrix.sub_mulVec M M₀ _) i
  have hb := (act_bound (M-M₀) v).trans (mul_le_mul_of_nonneg_right h (norm_nonneg v))
  rw [he, norm_sub_rev] at hb
  have ht := norm_sub_norm_le (act M₀ v) (act M v)
  rw [h₀] at ht
  linarith

/-- Two singular-value floors and the combined Gram trace cap of (9).
The squared Frobenius norm is the sum of all squared entries of both
physical blocks, i.e. the trace of the two Grams together. -/
def formation (r : I → ℝ) (g T : ℝ) : Set (Coeff (I × (J ⊕ K))) :=
  {x | (∀ v, Real.sqrt g * ‖v‖ ≤ ‖act (cols (weighted r x)) v‖) ∧
       (∀ v, Real.sqrt g * ‖v‖ ≤ ‖act (cols' (weighted r x)) v‖) ∧
       ‖weighted r x‖^2 ≤ T}

theorem contains_ball {r : I → ℝ} {u g T δ : ℝ} {c : Coeff (I × (J ⊕ K))}
    (hu : 0 ≤ u) (hr : ∀ i, r i ≤ u) (hT : 0 ≤ T)
    (hleft : ∀ v, ‖act (cols (weighted r c)) v‖ = Real.sqrt (2*g) * ‖v‖)
    (hright : ∀ v, ‖act (cols' (weighted r c)) v‖ = Real.sqrt (2*g) * ‖v‖)
    (hgap : Real.sqrt u * δ ≤ Real.sqrt (2*g)-Real.sqrt g)
    (hcap : ‖weighted r c‖ + Real.sqrt u * δ ≤ Real.sqrt T) :
    ball c δ ⊆ formation r g T := by
  intro x hx
  let d := Real.sqrt u * δ
  have hx' : ‖x-c‖ < δ := by simpa [dist_eq_norm] using hx
  have hw : ‖weighted r x - weighted r c‖ ≤ d := by
    rw [← weight_sub]
    exact (weight_norm hr hu _).trans (mul_le_mul_of_nonneg_left hx'.le (Real.sqrt_nonneg _))
  have hs := block_squares (weighted r x - weighted r c)
  have hl : ‖cols (weighted r x) - cols (weighted r c)‖ ≤ d := by
    apply le_trans _ hw
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖cols (weighted r x - weighted r c)‖^2 ≤ _
    linarith [sq_nonneg ‖cols' (weighted r x - weighted r c)‖]
  have hrr : ‖cols' (weighted r x) - cols' (weighted r c)‖ ≤ d := by
    apply le_trans _ hw
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖cols' (weighted r x - weighted r c)‖^2 ≤ _
    linarith [sq_nonneg ‖cols (weighted r x - weighted r c)‖]
  have hd : Real.sqrt g ≤ Real.sqrt (2*g)-d := by dsimp [d]; linarith
  refine ⟨fun v => (mul_le_mul_of_nonneg_right hd (norm_nonneg v)).trans
    (block_floor hleft hl v), fun v => (mul_le_mul_of_nonneg_right hd (norm_nonneg v)).trans
    (block_floor hright hrr v), ?_⟩
  have hnorm := norm_sub_norm_le (weighted r x) (weighted r c)
  have hle : ‖weighted r x‖ ≤ Real.sqrt T := by dsimp [d] at hw; linarith
  exact ((sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mpr hle).trans_eq (Real.sq_sqrt hT)

end GramCuts

section Receiver
open Matrix
open scoped Matrix.Norms.Frobenius
variable {I K : Type*} [Fintype I] [Fintype K] [DecidableEq I]

private def place {J : Type*} (e : J ↪ I) (a : ℝ) : Matrix I J ℂ :=
  fun i j => if e j = i then a else 0

private theorem place_act {J : Type*} [Fintype J] (e : J ↪ I) {a : ℝ} (ha : 0 ≤ a)
    (v : Coeff J) : ‖act (place e a) v‖ = a * ‖v‖ := by
  classical
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg ha (norm_nonneg _))).mp
  rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  have hrow (i : I) : ‖(act (place e a) v) i‖^2 =
      ∑ j : J, if e j = i then a^2 * ‖v j‖^2 else 0 := by
    change ‖∑ j, (if e j = i then (a:ℂ) else 0)*v j‖^2 = _
    by_cases h : ∃ q, e q = i
    · obtain ⟨q,rfl⟩ := h
      simp [e.injective.eq_iff, ite_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow]
    · push_neg at h
      simp [h]
  simp_rw [hrow]
  rw [Finset.sum_comm, Finset.mul_sum]
  simp

private def target (e : K ↪ I) (a : ℝ) : Matrix I (I ⊕ K) ℂ :=
  fun i j => if Sum.elim id e j = i then a else 0

private def center (e : K ↪ I) (r : I → ℝ) (a : ℝ) : Coeff (I × (I ⊕ K)) :=
  WithLp.toLp 2 fun ij => target e a ij.1 ij.2 / (Real.sqrt (r ij.1) : ℂ)

private theorem restores (e : K ↪ I) {r : I → ℝ} (hr : ∀ i, 0 < r i) (a : ℝ) :
    weighted r (center e r a) = target e a := by
  ext i j
  change (Real.sqrt (r i):ℂ) * (target e a i j / (Real.sqrt (r i):ℂ)) = _
  have hn : (Real.sqrt (r i):ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (hr i)).ne'
  field_simp

private theorem target_size (e : K ↪ I) (a : ℝ) :
    ‖target e a‖^2 = a^2 * Fintype.card (I ⊕ K) := by
  rw [matrix_norm, PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type, Finset.sum_comm]
  change (∑ j : I ⊕ K, ∑ i : I, ‖(if Sum.elim id e j = i then (a : ℂ) else 0)‖^2) = _
  simp [apply_ite, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_comm]

private theorem center_size (e : K ↪ I) {r : I → ℝ} {l : ℝ} (hl : 0 < l)
    (hr : ∀ i, l ≤ r i) (a : ℝ) :
    ‖center e r a‖ ≤ Real.sqrt (a^2 * Fintype.card (I ⊕ K) / l) := by
  apply Real.le_sqrt_of_sq_le
  rw [le_div_iff₀ hl, ← target_size e a, matrix_norm, PiLp.norm_sq_eq_of_L2,
    PiLp.norm_sq_eq_of_L2, Finset.sum_mul]
  refine Finset.sum_le_sum fun ij _ => ?_
  change ‖target e a ij.1 ij.2 / (Real.sqrt (r ij.1):ℂ)‖^2*l ≤ ‖target e a ij.1 ij.2‖^2
  rw [norm_div, div_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt (hl.le.trans (hr _)), div_mul_eq_mul_div, div_le_iff₀ (hl.trans_le (hr _))]
  exact mul_le_mul_of_nonneg_left (hr _) (sq_nonneg _)

/-- The same ball of the two source Gaussians pays both eigenvalue floors
and their joint trace cut. Only the spectral coordinates range over the box. -/
theorem conditional_formation_mass [Nonempty I] (e : K ↪ I)
    {r : I → ℝ} {l u g T : ℝ} (hl : 0 < l) (hu : 0 < u) (hg : 0 < g)
    (hr : ∀ i, l ≤ r i ∧ r i ≤ u)
    (hT : 2*g*Fintype.card (I ⊕ K) < T) :
    let a := Real.sqrt (2*g)
    let size := 2*g*Fintype.card (I ⊕ K)
    let δ := min (a-Real.sqrt g) (Real.sqrt T-Real.sqrt size) / (2*Real.sqrt u)
    let d := Fintype.card (I × (I ⊕ K))
    let floor := Real.exp (-(Real.sqrt (size/l)+δ)^2) * δ^(2*d) / d.factorial
    0 < floor ∧ ENNReal.ofReal floor ≤ vecGaussian (I × (I ⊕ K)) (formation r g T) := by
  intro a size δ d floor
  have ha : a^2 = 2*g := Real.sq_sqrt (by positivity)
  have hs : 0 ≤ size := by dsimp [size]; positivity
  have hT0 := hs.trans_lt hT
  have hsg : Real.sqrt g < a := Real.sqrt_lt_sqrt hg.le (by linarith)
  have hST : Real.sqrt size < Real.sqrt T := Real.sqrt_lt_sqrt hs hT
  have hδ : 0 < δ := div_pos (lt_min (sub_pos.mpr hsg) (sub_pos.mpr hST))
    (mul_pos (by norm_num) (Real.sqrt_pos.mpr hu))
  have hd : Real.sqrt u * δ ≤ min (a-Real.sqrt g) (Real.sqrt T-Real.sqrt size) := by
    have hh : Real.sqrt u * δ = min (a-Real.sqrt g) (Real.sqrt T-Real.sqrt size) / 2 := by
      dsimp [δ]; field_simp
    rw [hh]
    have := lt_min (sub_pos.mpr hsg) (sub_pos.mpr hST)
    linarith
  let c := center e r a
  have hc : ‖c‖ ≤ Real.sqrt (size/l) := by
    simpa [c,size,ha] using center_size e hl (fun i => (hr i).1) a
  have hrestore : weighted r c = target e a := restores e (fun i => hl.trans_le (hr i).1) a
  have hn : ‖target e a‖ = Real.sqrt size := by
    rw [← Real.sqrt_sq (norm_nonneg (target e a)), target_size, ha]
  have hsub : ball c δ ⊆ formation r g T := by
    apply contains_ball hu.le (fun i => (hr i).2) hT0.le
    · rw [hrestore]; exact place_act (Function.Embedding.refl I) (Real.sqrt_nonneg _)
    · rw [hrestore]; exact place_act e (Real.sqrt_nonneg _)
    · exact hd.trans (min_le_left _ _)
    · rw [hrestore, hn]
      linarith [hd.trans (min_le_right _ _)]
  refine ⟨?_, (gaussian_ball hc hδ).trans (measure_mono hsub)⟩
  dsimp [floor]
  positivity

end Receiver

section Denominator
open Matrix
open scoped Matrix.Norms.Frobenius
variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]

private theorem cont_weight {H : Type*} [Fintype H] (i : I) (j : H) :
    Continuous (fun p : (I → ℝ) × Coeff (I × H) => weighted p.1 p.2 i j) :=
  (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp
    ((continuous_apply i).comp continuous_fst))).mul
    ((PiLp.continuous_apply 2 _ (i,j)).comp continuous_snd)

private theorem cont_block {H : Type*} [Fintype H] (e : J → H) (v : Coeff J) :
    Continuous (fun p : (I → ℝ) × Coeff (I × H) =>
      ‖act (fun i j => weighted p.1 p.2 i (e j)) v‖) := by
  apply Continuous.norm
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro i
  exact continuous_finset_sum _ (fun j _ => (cont_weight i (e j)).mul continuous_const)

theorem formation_closed (g T : ℝ) :
    IsClosed {p : (I → ℝ) × Coeff (I × (J ⊕ K)) | p.2 ∈ formation p.1 g T} := by
  have hn : Continuous (fun p : (I → ℝ) × Coeff (I × (J ⊕ K)) => ‖weighted p.1 p.2‖^2) := by
    simp_rw [matrix_norm]
    apply Continuous.pow _ 2
    apply Continuous.norm
    exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun ij => cont_weight ij.1 ij.2)
  change IsClosed {p : (I → ℝ) × Coeff (I × (J ⊕ K)) |
    (∀ v, Real.sqrt g * ‖v‖ ≤ ‖act (cols (weighted p.1 p.2)) v‖) ∧
    (∀ v, Real.sqrt g * ‖v‖ ≤ ‖act (cols' (weighted p.1 p.2)) v‖) ∧
    ‖weighted p.1 p.2‖^2 ≤ T}
  simp only [Set.setOf_and, Set.setOf_forall]
  exact (isClosed_iInter fun v => isClosed_le continuous_const (cont_block Sum.inl v)).inter
    ((isClosed_iInter fun v => isClosed_le continuous_const (cont_block Sum.inr v)).inter
      (isClosed_le hn continuous_const))

/-- The probability of the two actual Gram cuts conditional on the packet diagonal. -/
def cutProbability (r : I → ℝ) (g T : ℝ) : ℝ :=
  (vecGaussian (I × (J ⊕ K)) (formation r g T)).toReal

theorem measurable_cutProbability (g T : ℝ) :
    Measurable (fun r : I → ℝ => cutProbability (J:=J) (K:=K) r g T) := by
  letI := isProbabilityMeasure_vecGaussian (I × (J ⊕ K))
  exact (measurable_measure_prodMk_left (ν := vecGaussian (I × (J ⊕ K)))
    (formation_closed g T).measurableSet).ennreal_toReal

/-- Uniform *own* lower bound on both the unboxed and boxed denominators.
Only the spectral eighth moment and its threshold remain as source laws. -/
theorem own_denominators [Nonempty I] [DecidableEq I] (e : K ↪ I)
    {W : Type*} [MeasurableSpace W] (μ : Measure W) [IsProbabilityMeasure μ]
    (r : W → I → ℝ) {κ M g T : ℝ} (hκ : 0 < κ) (hg : 0 < g)
    (hT : 2*g*Fintype.card (I ⊕ K) < T)
    (hr : ∀ i, Measurable (fun w => r w i))
    (hi : Integrable (fun w => ∑ i, (r w i - 1)^8) μ)
    (h8 : ∫ w, (∑ i, (r w i - 1)^8) ∂μ ≤ M * κ^(-8 : ℤ))
    (hκ₈ : 1024*M ≤ κ^(8 : ℕ)) :
    let size := 2*g*Fintype.card (I ⊕ K)
    let δ := min (Real.sqrt (2*g)-Real.sqrt g) (Real.sqrt T-Real.sqrt size) /
      (2*Real.sqrt (3/2))
    let d := Fintype.card (I × (I ⊕ K))
    let b := Real.exp (-(Real.sqrt (size/(1/2))+δ)^2) * δ^(2*d) / d.factorial
    let D := fun w => cutProbability (J:=I) (K:=K) (r w) g T
    0 < b/2 ∧ b/2 ≤ ∫ w in spectralBoxEvent r, D w ∂μ ∧
      (∫ w in spectralBoxEvent r, D w ∂μ) ≤ ∫ w, D w ∂μ := by
  intro size δ d b D
  letI := isProbabilityMeasure_vecGaussian (I × (I ⊕ K))
  obtain ⟨hm, _, htail⟩ := jt_spectral_box_markov_exclusion μ r κ M hκ hr hi h8
  have hbox : 1/2 ≤ μ.real (spectralBoxEvent r) := by
    have hh := htail hκ₈
    change μ.real (spectralBoxEvent r)ᶜ ≤ 1/4 at hh
    rw [measureReal_compl hm] at hh
    simp only [probReal_univ] at hh
    linarith
  have hd0 : 0 ≤ D := fun w => ENNReal.toReal_nonneg
  have hd1 (w : W) : D w ≤ 1 := by
    change (vecGaussian _ _).toReal ≤ 1
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ:=vecGaussian (I × (I ⊕ K))) (s:=formation (r w) g T))
  have hdmeas : Measurable D :=
    (measurable_cutProbability g T).comp (measurable_pi_lambda _ hr)
  have hdi : Integrable D μ := Integrable.of_bound hdmeas.aestronglyMeasurable 1
    (ae_of_all _ fun w => by simpa [Real.norm_eq_abs, abs_of_nonneg (hd0 w)] using hd1 w)
  have hball (w : W) (hw : w ∈ spectralBoxEvent r) : 0 < b ∧ b ≤ D w := by
    obtain ⟨hpos,hprob⟩ := conditional_formation_mass e (l:=1/2) (u:=3/2)
      (by norm_num) (by norm_num) hg hw hT
    refine ⟨hpos, ?_⟩
    change ENNReal.ofReal b ≤ _ at hprob
    have hb := ENNReal.toReal_mono (measure_ne_top _ _) hprob
    rwa [ENNReal.toReal_ofReal (show 0 ≤ b from hpos.le)] at hb
  have hex : (spectralBoxEvent r).Nonempty := by
    by_contra! h
    rw [h] at hbox
    norm_num at hbox
  obtain ⟨w, hw⟩ := hex
  have hb := (hball w hw).1
  refine ⟨by linarith, ?_, setIntegral_le_integral hdi (ae_of_all _ hd0)⟩
  have hl := setIntegral_mono_on (μ:=μ) (integrableOn_const (measure_ne_top _ _))
    hdi.integrableOn hm (fun x hx => (hball x hx).2)
  rw [setIntegral_const, smul_eq_mul] at hl
  nlinarith [mul_le_mul_of_nonneg_right hbox hb.le]

end Denominator

section GramIdentity
open Matrix
open scoped Matrix.Norms.Frobenius ComplexOrder
variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]

private theorem self_dot (v : J → ℂ) :
    star v ⬝ᵥ v = ((‖WithLp.toLp 2 v‖^2 : ℝ) : ℂ) := by
  rw [PiLp.norm_sq_eq_of_L2, Complex.ofReal_sum, dotProduct]
  exact Finset.sum_congr rfl fun j _ => by simp [Complex.conj_mul']

private theorem gram_floor [DecidableEq J] (M : Matrix I J ℂ) {g : ℝ} (hg : 0 ≤ g) :
    (Mᴴ * M - g • (1 : Matrix J J ℂ)).PosSemidef ↔
      ∀ v, Real.sqrt g * ‖v‖ ≤ ‖act M v‖ := by
  have hh : (Mᴴ * M - g • (1 : Matrix J J ℂ)).IsHermitian := by
    unfold Matrix.IsHermitian
    simp
  rw [Matrix.posSemidef_iff_dotProduct_mulVec, and_iff_right hh]
  have hq (v : J → ℂ) :
      star v ⬝ᵥ ((Mᴴ * M - g • 1) *ᵥ v) =
        ((‖act M (WithLp.toLp 2 v)‖^2 - g*‖WithLp.toLp 2 v‖^2 : ℝ) : ℂ) := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul,
      ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec, self_dot, self_dot]
    push_cast; rfl
  simp_rw [hq, Complex.zero_le_real, sub_nonneg]
  have he (v : Coeff J) : g*‖v‖^2 ≤ ‖act M v‖^2 ↔ Real.sqrt g * ‖v‖ ≤ ‖act M v‖ := by
    rw [← sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) (norm_nonneg _),
      mul_pow, Real.sq_sqrt hg]
  exact ⟨fun h v => (he v).mp (h v), fun h v => (he _).mpr (h (WithLp.toLp 2 v))⟩

private theorem trace_gram (M : Matrix I J ℂ) : (Mᴴ*M).trace.re = ‖M‖^2 := by
  rw [matrix_norm]
  change _ = hsNorm M ^ 2
  rw [hsNorm_eq_sqrt_trace, Matrix.trace_mul_comm]
  exact (Real.sq_sqrt (RCLike.nonneg_iff.mp
    (Matrix.posSemidef_self_mul_conjTranspose M).trace_nonneg).1).symm

/-- Cut (9) in the original coefficient coordinates. -/
theorem formation_iff_grams [DecidableEq I] [DecidableEq J] [DecidableEq K]
    (r : I → ℝ) (hr : ∀ i, 0 ≤ r i) (x : Coeff (I × (J ⊕ K))) {g : ℝ} (hg : 0 ≤ g) (T : ℝ) :
    let R := Matrix.diagonal (fun i => (r i : ℂ))
    let B : Matrix I J ℂ := fun i j => x (i, Sum.inl j)
    let C : Matrix I K ℂ := fun i k => x (i, Sum.inr k)
    let A_B := Bᴴ * R * B
    let A_C := Cᴴ * R * C
    x ∈ formation r g T ↔ (A_B - g • 1).PosSemidef ∧
      (A_C - g • 1).PosSemidef ∧ A_B.trace.re + A_C.trace.re ≤ T := by
  intro R B C A_B A_C
  let S := Matrix.diagonal (fun i => (Real.sqrt (r i) : ℂ))
  have hs : Sᴴ*S = R := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [S,R, ← sq, ← Complex.ofReal_pow, Real.sq_sqrt (hr i)]
    · simp [S,R,hij]
  have hb : cols (weighted r x) = S*B := by ext i j; simp [S,B,cols,weighted,Matrix.diagonal_mul]
  have hc : cols' (weighted r x) = S*C := by ext i j; simp [S,C,cols',weighted,Matrix.diagonal_mul]
  have hab : (cols (weighted r x))ᴴ * cols (weighted r x) = A_B := by
    rw [hb]
    simp only [A_B,Matrix.conjTranspose_mul,Matrix.mul_assoc,← hs]
  have hac : (cols' (weighted r x))ᴴ * cols' (weighted r x) = A_C := by
    rw [hc]
    simp only [A_C,Matrix.conjTranspose_mul,Matrix.mul_assoc,← hs]
  rw [← hab, ← hac, gram_floor _ hg, gram_floor _ hg, trace_gram, trace_gram, block_squares]
  rfl
end GramIdentity

#print axioms formation_iff_grams

#print axioms gaussian_ball
#print axioms contains_ball
#print axioms conditional_formation_mass
#print axioms formation_closed
#print axioms measurable_cutProbability
#print axioms own_denominators

end SixBirdsBH.Replica.Gravitational.CanonicalFormationBall
