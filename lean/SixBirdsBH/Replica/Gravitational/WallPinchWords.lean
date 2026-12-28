import SixBirdsBH.Replica.Gravitational.WallChartTransfer

/-!
# M4C.1 File 1: Degree-12 Pure-Cell Haar Concentration (`WallPinchWords`)

Extends the pure-cell trace-word concentration event `pureCellConcEvent` to all word lengths
`1 ≤ k ≤ Lmax` (specialized to `Lmax = 12`) via one generic finite-union estimate over
`traceWord_concentration`, proves measurability of the admitted pure-cell event, and lifts
the complement bound to superpolynomial decay on `effFactoryMeasure` intersected with
`goodAdmitted ∧ chartEventE`.
-/
noncomputable section
namespace SixBirdsBH.Replica.Gravitational.WallChart

open Classical Matrix Filter MeasureTheory MeasureTheory.Measure Set Real ProbabilityTheory
open scoped ENNReal NNReal Topology BigOperators ComplexConjugate Matrix.Norms.L2Operator
open SixBirdsQGGR
open SixBirdsBH.Replica
open SixBirdsBH.Replica.Scrambling
open SixBirdsBH.Replica.Gravitational
open SixBirdsBH.Replica.Gravitational.Quenched
open SixBirdsBH.Replica.Gravitational.WallInverse
open SixBirdsBH.Replica.Gravitational.WallFactory
open SixBirdsBH.Replica.Gravitational.WallCoarse
open SixBirdsBH.Closure.Approximate.MeckesConcentration
open BohrSpectralQuantiles BohrBeyEquilibrium BohrThermalEmissionContinuumReturn

set_option maxHeartbeats 800000

local instance instPinchWordsMeasMat {I : Type*} : MeasurableSpace (Matrix I I ℂ) := borel _
local instance instPinchWordsBorelMat {I : Type*} : BorelSpace (Matrix I I ℂ) := ⟨rfl⟩
local instance instPinchWordsCompactU {I : Type*} [Fintype I] [DecidableEq I] :
    CompactSpace (Matrix.unitaryGroup I ℂ) := matrixUnitary_compact
local instance instPinchWordsProbHaar {I : Type*} [Fintype I] [DecidableEq I] :
    IsProbabilityMeasure (frameHaar (I := I)) := isProbabilityMeasure_frameHaar
local instance instPinchWordsMeasPerm {D : ℕ} : MeasurableSpace (Equiv.Perm (Fin D)) := ⊤
local instance instPinchWordsSingPerm {D : ℕ} : MeasurableSingletonClass (Equiv.Perm (Fin D)) := ⟨fun _ => trivial⟩

section PureCellConcentrationUpTo

/-- Generic pure-cell concentration event on `U₀` (independent of raw draw `X` and profile `ξ`):
every pure-cell trace word of length `1 ≤ k ≤ Lmax` lies within `t` of its conditional Haar mean. -/
def pureCellConcEventUpTo (Lmax : ℕ) {D J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J) (hJ₀D : J₀ ∣ D)
    (perm : Equiv.Perm (Fin D)) (Q₀ : CMatrix (Fin D) (Fin D)) (t : ℝ)
    (U₀ : Fin J₀ → Matrix.unitaryGroup (Fin (D / J₀)) ℂ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → k ≤ Lmax → ∀ w : Fin k → Fin J₀ × Fin J,
    let wl : List (WordFactor J₀ J) := List.ofFn fun r => .joint (w r)
    ‖wordTrace hJ₀ hJ hJ₀D perm Q₀ wl U₀ -
      ∫ x, wordTrace hJ₀ hJ hJ₀D perm Q₀ wl x ∂coarseHaarMeasure D J₀‖ < t

/-- Degree-12 pure-cell concentration event covering all 2-edge (`2..6`) and 4-edge (`4..12`)
expansions of linear/cubic chart words. -/
def pureCellConcEvent12 {D J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J) (hJ₀D : J₀ ∣ D)
    (perm : Equiv.Perm (Fin D)) (Q₀ : CMatrix (Fin D) (Fin D)) (t : ℝ)
    (U₀ : Fin J₀ → Matrix.unitaryGroup (Fin (D / J₀)) ℂ) : Prop :=
  pureCellConcEventUpTo 12 hJ₀ hJ hJ₀D perm Q₀ t U₀

theorem pureCellConcEventUpTo_mono {L₁ L₂ : ℕ} (hL : L₁ ≤ L₂) {D J₀ J : ℕ}
    (hJ₀ : 0 < J₀) (hJ : 0 < J) (hJ₀D : J₀ ∣ D)
    (perm : Equiv.Perm (Fin D)) (Q₀ : CMatrix (Fin D) (Fin D)) {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂)
    {U₀ : Fin J₀ → Matrix.unitaryGroup (Fin (D / J₀)) ℂ}
    (h : pureCellConcEventUpTo L₂ hJ₀ hJ hJ₀D perm Q₀ t₁ U₀) :
    pureCellConcEventUpTo L₁ hJ₀ hJ hJ₀D perm Q₀ t₂ U₀ :=
  fun k hk1 hkL w => lt_of_lt_of_le (h k hk1 (hkL.trans hL) w) ht

/-- Generic finite-union Haar concentration bound for `pureCellConcEventUpTo Lmax` via
`traceWord_concentration`. -/
theorem pureCellConcEventUpTo_compl_prob_le (published : MeckesMeckesCor17)
    {Lmax : ℕ} (hLmax : 1 ≤ Lmax) {D J₀ J : ℕ}
    (hD : 0 < D) (hJ₀ : 0 < J₀) (hJ : 0 < J) (hn₀ : 0 < D / J₀) (hJ₀D : J₀ ∣ D)
    (perm : Equiv.Perm (Fin D)) {Q₀ : CMatrix (Fin D) (Fin D)} {M : ℝ} (hM : 1 ≤ M)
    (hQ : ‖Q₀‖ ≤ M) {t : ℝ} (ht : 0 < t) :
    let K : ℝ := (Fintype.card (Fin J₀ × Fin J) : ℝ)
    (coarseHaarMeasure D J₀).real {U₀ | ¬ pureCellConcEventUpTo Lmax hJ₀ hJ hJ₀D perm Q₀ t U₀} ≤
      4 * (Lmax : ℝ) * K ^ Lmax *
        Real.exp (-((D : ℝ) * ((D / J₀ : ℕ) : ℝ) * t ^ 2) /
          (96 * (Lmax : ℝ) ^ 2 * M ^ (2 * Lmax))) := by
  intro K
  haveI : IsProbabilityMeasure (coarseHaarMeasure D J₀) := coarseHaarMeasure_isProbability D J₀
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one hM
  have hK1 : (1 : ℝ) ≤ K := by
    have : 1 ≤ Fintype.card (Fin J₀ × Fin J) := by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      exact Nat.mul_pos hJ₀ hJ
    dsimp only [K]; exact_mod_cast this
  let μ := coarseHaarMeasure D J₀
  let eBd : ℝ := Real.exp (-((D : ℝ) * ((D / J₀ : ℕ) : ℝ) * t ^ 2) /
    (96 * (Lmax : ℝ) ^ 2 * M ^ (2 * Lmax)))
  let badAt (k : ℕ) : Set (Fin J₀ → Matrix.unitaryGroup (Fin (D / J₀)) ℂ) :=
    ⋃ w : Fin k → Fin J₀ × Fin J,
      let wl : List (WordFactor J₀ J) := List.ofFn fun r => .joint (w r)
      {U₀ | t ≤ ‖wordTrace hJ₀ hJ hJ₀D perm Q₀ wl U₀ - ∫ x, wordTrace hJ₀ hJ hJ₀D perm Q₀ wl x ∂μ‖}
  have hsub : {U₀ | ¬ pureCellConcEventUpTo Lmax hJ₀ hJ hJ₀D perm Q₀ t U₀} ⊆
      ⋃ r : Fin Lmax, badAt (r.val + 1) := by
    intro U₀ hU₀
    unfold pureCellConcEventUpTo at hU₀
    push_neg at hU₀
    obtain ⟨k, hk1, hkL, w, hw⟩ := hU₀
    obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    refine Set.mem_iUnion.mpr ⟨⟨k', by omega⟩, ?_⟩
    refine Set.mem_iUnion.mpr ⟨w, not_lt.mp hw⟩
  have hword_bd : ∀ {k : ℕ} (hk1 : 1 ≤ k) (hkL : k ≤ Lmax) (w : Fin k → Fin J₀ × Fin J),
      let wl : List (WordFactor J₀ J) := List.ofFn fun r => .joint (w r)
      μ.real {U₀ | t ≤ ‖wordTrace hJ₀ hJ hJ₀D perm Q₀ wl U₀ -
        ∫ x, wordTrace hJ₀ hJ hJ₀D perm Q₀ wl x ∂μ‖} ≤ 4 * eBd := by
    intro k hk1 hkL w wl
    let B : Fin wl.length → CMatrix (Fin D) (Fin D) :=
      fun r => pushFactorMatrix hJ₀ hJ hJ₀D perm (wl.get r)
    have hlen : wl.length = k := List.length_ofFn
    have hwl_eq : ∀ U₀, wordTrace hJ₀ hJ hJ₀D perm Q₀ wl U₀ = traceWord hJ₀D perm Q₀ B U₀ :=
      fun U₀ => wordTrace_eq_traceWord hJ₀ hJ hJ₀D perm Q₀ wl U₀
    simp_rw [hwl_eq]
    have hconc := traceWord_concentration published hD hJ₀ hn₀ hJ₀D perm hMpos hQ
      (by omega : 1 ≤ wl.length) B (fun r => pushFactorMatrix_opNorm_le hJ₀ hJ hJ₀D perm _) ht
    refine hconc.trans ?_
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
    rw [neg_div, neg_div]
    refine neg_le_neg ?_
    rw [hlen]
    have hk_le_r : (k : ℝ) ≤ (Lmax : ℝ) := by exact_mod_cast hkL
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    exact mul_le_mul
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hkpos.le hk_le_r 2) (by norm_num))
      (pow_le_pow_right₀ hM (by omega)) (by positivity) (by positivity)
  have hbad_le : ∀ r : Fin Lmax, μ.real (badAt (r.val + 1)) ≤ K ^ Lmax * (4 * eBd) := by
    intro r
    refine (MeasureTheory.measureReal_iUnion_fintype_le (μ := μ) _).trans ?_
    calc ∑ w : Fin (r.val + 1) → Fin J₀ × Fin J,
            μ.real {U₀ | t ≤ ‖wordTrace hJ₀ hJ hJ₀D perm Q₀
              (List.ofFn fun j => .joint (w j)) U₀ -
              ∫ x, wordTrace hJ₀ hJ hJ₀D perm Q₀ (List.ofFn fun j => .joint (w j)) x ∂μ‖}
        ≤ ∑ _w : Fin (r.val + 1) → Fin J₀ × Fin J, (4 * eBd) :=
          Finset.sum_le_sum fun w _ => hword_bd (by omega) r.isLt w
      _ = K ^ (r.val + 1) * (4 * eBd) := by simp [K]
      _ ≤ K ^ Lmax * (4 * eBd) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hK1 r.isLt) (by dsimp [eBd]; positivity)
  calc μ.real {U₀ | ¬ pureCellConcEventUpTo Lmax hJ₀ hJ hJ₀D perm Q₀ t U₀}
      ≤ μ.real (⋃ r : Fin Lmax, badAt (r.val + 1)) := MeasureTheory.measureReal_mono hsub
    _ ≤ ∑ r : Fin Lmax, μ.real (badAt (r.val + 1)) :=
        MeasureTheory.measureReal_iUnion_fintype_le (μ := μ) _
    _ ≤ ∑ _r : Fin Lmax, (K ^ Lmax * (4 * eBd)) := Finset.sum_le_sum fun r _ => hbad_le r
    _ = (Lmax : ℝ) * (K ^ Lmax * (4 * eBd)) := by simp
    _ = 4 * (Lmax : ℝ) * K ^ Lmax * eBd := by ring

/-- Measurability of `{w : FactorySpace D J₀ | pureCellConcEventUpTo Lmax ... w.2.2 ... w.2.1}`:
it is a finite union over `perm` of `Set.univ ×ˢ (U_open ×ˢ {perm})`. -/
theorem factorySpace_pureCellConcEventUpTo_measurableSet (Lmax : ℕ) {D J₀ J : ℕ}
    (hJ₀ : 0 < J₀) (hJ : 0 < J) (hJ₀D : J₀ ∣ D)
    (Q₀ : CMatrix (Fin D) (Fin D)) (t : ℝ) :
    MeasurableSet
      {w : FactorySpace D J₀ | pureCellConcEventUpTo Lmax hJ₀ hJ hJ₀D w.2.2 Q₀ t w.2.1} := by
  let Uset (perm : Equiv.Perm (Fin D)) : Set (Fin J₀ → Matrix.unitaryGroup (Fin (D / J₀)) ℂ) :=
    {U₀ | pureCellConcEventUpTo Lmax hJ₀ hJ hJ₀D perm Q₀ t U₀}
  have hU_meas : ∀ perm, MeasurableSet (Uset perm) := by
    intro perm
    have heq : Uset perm = ⋂ r : Fin Lmax, ⋂ w : Fin (r.val + 1) → Fin J₀ × Fin J,
        (fun U₀ => ‖wordTrace hJ₀ hJ hJ₀D perm Q₀ (List.ofFn fun j => .joint (w j)) U₀ -
          ∫ x, wordTrace hJ₀ hJ hJ₀D perm Q₀ (List.ofFn fun j => .joint (w j)) x
            ∂coarseHaarMeasure D J₀‖) ⁻¹' Set.Iio t := by
      ext U₀
      simp only [Uset, Set.mem_setOf_eq, pureCellConcEventUpTo, Set.mem_iInter, Set.mem_preimage,
        Set.mem_Iio]
      constructor
      · intro h r w; exact h (r.val + 1) (by omega) r.isLt w
      · intro h k hk1 hkL w
        obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
        exact h ⟨k', by omega⟩ w
    rw [heq]
    refine MeasurableSet.iInter fun r => MeasurableSet.iInter fun w => ?_
    have hcont : Continuous (fun U₀ : Fin J₀ → Matrix.unitaryGroup (Fin (D / J₀)) ℂ =>
        wordTrace hJ₀ hJ hJ₀D perm Q₀ (List.ofFn fun j => .joint (w j)) U₀) :=
      wordTrace_continuous hJ₀ hJ hJ₀D perm Q₀ _
    exact (hcont.sub continuous_const).norm.measurable measurableSet_Iio
  have hS_eq : {w : FactorySpace D J₀ | pureCellConcEventUpTo Lmax hJ₀ hJ hJ₀D w.2.2 Q₀ t w.2.1} =
      ⋃ perm : Equiv.Perm (Fin D),
        Set.univ ×ˢ (Uset perm ×ˢ ({perm} : Set (Equiv.Perm (Fin D)))) := by
    ext ⟨X, U₀, perm⟩
    simp [Uset]
  rw [hS_eq]
  exact MeasurableSet.iUnion fun perm =>
    MeasurableSet.univ.prod ((hU_meas perm).prod (measurableSet_singleton perm))

end PureCellConcentrationUpTo

section EffectiveSuperpolynomial

/-- Subpolynomial bound `K_i = J₀ * J ≤ D_i ^ η` eventually for every `η > 0`. -/
theorem eff_card_joint_rpow_le_eventually {lam c : ℝ} (hl : 0 < lam) (hc : 0 < c)
    (L : ComplexLaboratory lam) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ i in atTop,
      (Fintype.card (Fin (effJ0 hl c L i) × Fin (effJ hl c L i)) : ℝ) ≤
        ((2 ^ L.N i : ℕ) : ℝ) ^ η := by
  have hD_top : Tendsto (fun i => (2 ^ L.N i : ℕ)) atTop atTop := by
    simpa [Quenched.dimension] using (Quenched.increasing L.size).tendsto_atTop
  have hDr_top : Tendsto (fun i => ((2 ^ L.N i : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hD_top
  have hll_top : Tendsto (fun i => Real.log (Real.log ((2 ^ L.N i : ℕ) : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp hDr_top)
  have hll_div : Tendsto (fun i => Real.log (Real.log ((2 ^ L.N i : ℕ) : ℝ)) /
      Real.log ((2 ^ L.N i : ℕ) : ℝ)) atTop (𝓝 0) := by
    have haux : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) :=
      (isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero.congr'
        (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with x _; rw [Real.rpow_one])
    exact haux.comp (Real.tendsto_log_atTop.comp hDr_top)
  filter_upwards [prefixReady_eventually hl hc L,
    hDr_top.eventually (eventually_ge_atTop (Real.exp (Real.exp 2))),
    hll_top.eventually (eventually_ge_atTop (max 1 (36 * c / η))),
    hll_div.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < η / 6)),
    (Real.tendsto_log_atTop.comp hDr_top).eventually (eventually_ge_atTop (3 * (c + 1) / η))]
    with i hpr hDbig hll_ge hll_small hlog_big
  obtain ⟨_, hJ0_eq, hJ_eq_eff, _, _, _⟩ := eff_of_prefixReady hl c L hpr
  let D : ℝ := ((2 ^ L.N i : ℕ) : ℝ)
  let J₀ : ℕ := effJ0 hl c L i
  let J : ℕ := effJ hl c L i
  have hD_gt1 : 1 < D := lt_of_lt_of_le
    (by linarith [Real.add_one_le_exp (Real.exp 2), Real.exp_pos 2]) hDbig
  have hD_pos : 0 < D := lt_trans zero_lt_one hD_gt1
  have hlogD_pos : 0 < Real.log D := Real.log_pos hD_gt1
  have hy_ge1 : 1 ≤ Real.log (Real.log D) := (le_max_left _ _).trans hll_ge
  have hy_pos : 0 < Real.log (Real.log D) := lt_of_lt_of_le zero_lt_one hy_ge1
  have hy_gec : 36 * c / η ≤ Real.log (Real.log D) := (le_max_right _ _).trans hll_ge
  have hJ0_pos : (0 : ℝ) < (J₀ : ℝ) := Nat.cast_pos.mpr (effJ0_pos hl c L i)
  have hJ_pos : (0 : ℝ) < (J : ℝ) := Nat.cast_pos.mpr (effJ_pos hl c L i)
  change (Fintype.card (Fin J₀ × Fin J) : ℝ) ≤ D ^ η
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.cast_mul, Real.rpow_def_of_pos hD_pos]
  refine (Real.exp_log (mul_pos hJ0_pos hJ_pos)).symm.trans_le (Real.exp_le_exp.mpr ?_)
  have hD_cast : (2 : ℝ) ^ L.N i = D := by dsimp only [D]; push_cast; rfl
  have hJ_eq : (J : ℝ) = (J₀ : ℝ) *
      (2 : ℝ) ^ ⌈c * (⌈12 * Real.log D / Real.log (Real.log D)⌉₊ : ℝ) / Real.log 2⌉₊ := by
    dsimp only [J, J₀]; rw [hJ_eq_eff, hJ0_eq]; unfold slotsAt; push_cast; rw [hD_cast]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogJ0 : Real.log (J₀ : ℝ) ≤ Real.log (Real.log D) := by
    refine Real.log_le_log hJ0_pos ?_
    have h1 : ((2 ^ selectedStage hl L i : ℕ) : ℝ) ≤ Real.log (2 ^ L.N i) := by
      simpa [Quenched.dimension] using hpr.2.1.choose_spec.1
    simpa [J₀, hJ0_eq, hD_cast] using h1
  rw [hJ_eq, Real.log_mul hJ0_pos.ne' (by positivity), Real.log_mul hJ0_pos.ne' (by positivity),
    Real.log_pow]
  have hceil1 : (⌈12 * Real.log D / Real.log (Real.log D)⌉₊ : ℝ) ≤
      12 * Real.log D / Real.log (Real.log D) + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  have hceil2 : (⌈c * (⌈12 * Real.log D / Real.log (Real.log D)⌉₊ : ℝ) / Real.log 2⌉₊ : ℝ) *
      Real.log 2 ≤ c * (⌈12 * Real.log D / Real.log (Real.log D)⌉₊ : ℝ) + 1 := by
    have hlog2_le1 : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h1 := mul_le_mul_of_nonneg_right
      (Nat.ceil_lt_add_one (by positivity : 0 ≤ c * (⌈12 * Real.log D / Real.log (Real.log D)⌉₊ : ℝ) /
        Real.log 2)).le hlog2_pos.le
    rw [add_mul, div_mul_cancel₀ _ hlog2_pos.ne', one_mul] at h1
    linarith
  have hc_term : c * (12 * Real.log D / Real.log (Real.log D)) ≤ Real.log D * η / 3 := by
    rw [← mul_div_assoc, div_le_iff₀ hy_pos]
    have h1 := (div_le_iff₀ hη).mp hy_gec
    nlinarith [mul_le_mul_of_nonneg_right h1 hlogD_pos.le]
  have hll_term : 2 * Real.log (Real.log D) ≤ Real.log D * η / 3 := by
    have h1 : Real.log (Real.log D) < η / 6 * Real.log D := (div_lt_iff₀ hlogD_pos).mp hll_small
    linarith
  have hconst_term : c + 1 ≤ Real.log D * η / 3 := by
    dsimp only [Function.comp_apply] at hlog_big
    have h1 : 3 * (c + 1) ≤ Real.log D * η := (div_le_iff₀ hη).mp hlog_big
    linarith
  nlinarith [mul_le_mul_of_nonneg_left hceil1 hc.le]

/-- Superpolynomial decay of `¬ pureCellConcEventUpTo Lmax` at tolerance `D_i^{-3/8}` under
`effFactoryMeasure` for any fixed `Lmax ≥ 1`. -/
theorem eff_pureCellConcEventUpTo_compl_superpoly (published : MeckesMeckesCor17)
    {lam c : ℝ} (hl : 0 < lam) (hc : 0 < c) (L : ComplexLaboratory lam)
    {Lmax : ℕ} (hLmax : 1 ≤ Lmax) (r : ℕ) :
    Tendsto (fun i =>
      (((2 ^ L.N i : ℕ) : ℝ) ^ r) *
        (effFactoryMeasure hl c L i
          {w | ¬ pureCellConcEventUpTo Lmax (effJ0_pos hl c L i) (effJ_pos hl c L i)
            (effJ0_dvd hl c L i) w.2.2 (effQ0 hl c L i)
            (((2 ^ L.N i : ℕ) : ℝ) ^ (-(3 / 8 : ℝ))) w.2.1}).toReal)
      atTop (𝓝 0) := by
  let Mbar := selectedMbar lam
  have hMbar_ge1 : 1 ≤ Mbar := selectedMbar_ge_one lam
  have hMbar_pos : 0 < Mbar := lt_of_lt_of_le zero_lt_one hMbar_ge1
  let denom : ℝ := 96 * (Lmax : ℝ) ^ 2 * Mbar ^ (2 * Lmax)
  have hdenom_pos : 0 < denom := by dsimp [denom]; positivity
  have hD_top : Tendsto (fun i => (2 ^ L.N i : ℕ)) atTop atTop := by
    simpa [Quenched.dimension] using (Quenched.increasing L.size).tendsto_atTop
  have hDr_top : Tendsto (fun i => ((2 ^ L.N i : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hD_top
  have hη_pos : (0 : ℝ) < 1 / (Lmax : ℝ) := by positivity
  have hlim : Tendsto (fun D : ℝ => D ^ (r + 1) * Real.exp (-D / denom)) atTop (𝓝 0) := by
    have h1 := ((isLittleO_pow_exp_atTop (n := r + 1)).tendsto_div_nhds_zero.comp
      (tendsto_id.const_mul_atTop (inv_pos.mpr hdenom_pos))).const_mul (denom ^ (r + 1))
    rw [mul_zero] at h1
    refine h1.congr' (Eventually.of_forall fun D => ?_)
    dsimp only [Function.comp_apply, id_eq]
    have hpow : denom ^ (r + 1) * (denom⁻¹ * D) ^ (r + 1) = D ^ (r + 1) := by
      rw [← mul_pow, ← mul_assoc, mul_inv_cancel₀ hdenom_pos.ne', one_mul]
    rw [div_eq_mul_inv, ← Real.exp_neg, ← mul_assoc, hpow]
    congr 2; rw [div_eq_mul_inv]; ring
  have hdom := (hlim.comp hDr_top).const_mul (4 * (Lmax : ℝ))
  rw [mul_zero] at hdom
  refine squeeze_zero'
    (Eventually.of_forall fun i => mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) ENNReal.toReal_nonneg)
    ?_ hdom
  filter_upwards [selectedQ0_refAdmitted_eventually hl hc L, eff_eq_selected_eventually hl hc L,
    eff_card_joint_rpow_le_eventually hl hc L hη_pos,
    eff_card_joint_rpow_le_eventually hl hc L (by norm_num : (0 : ℝ) < 1 / 4),
    hD_top.eventually (eventually_ge_atTop 2)] with i hrefi heff hK_η hK_14 hD2
  let D : ℝ := ((2 ^ L.N i : ℕ) : ℝ)
  let J₀ : ℕ := effJ0 hl c L i
  let J : ℕ := effJ hl c L i
  let hJ₀ : 0 < J₀ := effJ0_pos hl c L i
  let hJ : 0 < J := effJ_pos hl c L i
  let hdiv : J₀ ∣ 2 ^ L.N i := effJ0_dvd hl c L i
  have hDpos : 0 < D := by dsimp [D]; positivity
  have hD_nat : 0 < 2 ^ L.N i := Nat.two_pow_pos _
  have hD1 : (1 : ℝ) ≤ D := by
    have : (2 : ℝ) ≤ D := by dsimp only [D]; exact_mod_cast hD2
    linarith
  have hJ0_le_K : (J₀ : ℝ) ≤ (Fintype.card (Fin J₀ × Fin J) : ℝ) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.cast_mul]
    exact le_mul_of_one_le_right (Nat.cast_nonneg _) (by exact_mod_cast Nat.succ_le_of_lt hJ)
  have hn0_ge : D ^ (3 / 4 : ℝ) ≤ ((2 ^ L.N i / J₀ : ℕ) : ℝ) := by
    rw [Nat.cast_div hdiv (by positivity)]
    calc D ^ (3 / 4 : ℝ) = D / D ^ (1 / 4 : ℝ) := by
          rw [eq_div_iff (by positivity), ← Real.rpow_add hDpos]; norm_num
      _ ≤ D / (J₀ : ℝ) := div_le_div_of_nonneg_left hDpos.le (by positivity) (hJ0_le_K.trans hK_14)
  have hn0_pos : 0 < 2 ^ L.N i / J₀ := by
    have : (1 : ℝ) ≤ ((2 ^ L.N i / J₀ : ℕ) : ℝ) :=
      (Real.one_le_rpow hD1 (by norm_num)).trans hn0_ge
    exact_mod_cast (lt_of_lt_of_le zero_lt_one this)
  have hprob : (effFactoryMeasure hl c L i
      {w | ¬ pureCellConcEventUpTo Lmax hJ₀ hJ hdiv w.2.2 (effQ0 hl c L i)
        (D ^ (-(3 / 8 : ℝ))) w.2.1}).toReal ≤
      4 * (Lmax : ℝ) * D * Real.exp (-D / denom) := by
    refine factoryMeasure_pureHaar_compl_le hl hD2
      (physicalInterchangeRate_nonneg _ _) _
      (fun perm U₀ => pureCellConcEventUpTo Lmax hJ₀ hJ hdiv perm (effQ0 hl c L i)
        (D ^ (-(3 / 8 : ℝ))) U₀)
      (by positivity) fun perm => ?_
    have hc1 := pureCellConcEventUpTo_compl_prob_le published hLmax hD_nat hJ₀ hJ hn0_pos hdiv perm
      hMbar_ge1 hrefi.1.2.2.2.2.2.2.2.2.2 (Real.rpow_pos_of_pos hDpos (-(3 / 8 : ℝ)))
    refine hc1.trans ?_
    have hK_pow : (Fintype.card (Fin J₀ × Fin J) : ℝ) ^ Lmax ≤ D := by
      calc (Fintype.card (Fin J₀ × Fin J) : ℝ) ^ Lmax
          ≤ (D ^ (1 / (Lmax : ℝ))) ^ Lmax := pow_le_pow_left₀ (Nat.cast_nonneg _) hK_η Lmax
        _ = D ^ ((1 / (Lmax : ℝ)) * (Lmax : ℝ)) := by
            rw [← Real.rpow_natCast _ Lmax, ← Real.rpow_mul hDpos.le]
        _ = D := by rw [one_div_mul_cancel (by positivity), Real.rpow_one]
    have hexp : Real.exp (-(D * ((2 ^ L.N i / J₀ : ℕ) : ℝ) * (D ^ (-(3 / 8 : ℝ))) ^ 2) / denom) ≤
        Real.exp (-D / denom) := by
      apply Real.exp_le_exp.mpr
      rw [neg_div, neg_div]
      refine neg_le_neg (div_le_div_of_nonneg_right ?_ hdenom_pos.le)
      have ht2 : (D ^ (-(3 / 8 : ℝ))) ^ 2 = D ^ (-(3 / 4 : ℝ)) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hDpos.le]; norm_num
      rw [ht2]
      calc D = D * (D ^ (3 / 4 : ℝ) * D ^ (-(3 / 4 : ℝ))) := by
              rw [← Real.rpow_add hDpos]; norm_num
        _ ≤ D * (((2 ^ L.N i / J₀ : ℕ) : ℝ) * D ^ (-(3 / 4 : ℝ))) := by gcongr
        _ = D * ((2 ^ L.N i / J₀ : ℕ) : ℝ) * D ^ (-(3 / 4 : ℝ)) := by ring
    exact mul_le_mul (mul_le_mul_of_nonneg_left hK_pow (by positivity)) hexp
      (Real.exp_pos _).le (by positivity)
  calc D ^ r * (effFactoryMeasure hl c L i
        {w | ¬ pureCellConcEventUpTo Lmax hJ₀ hJ hdiv w.2.2 (effQ0 hl c L i)
          (D ^ (-(3 / 8 : ℝ))) w.2.1}).toReal
      ≤ D ^ r * (4 * (Lmax : ℝ) * D * Real.exp (-D / denom)) :=
        mul_le_mul_of_nonneg_left hprob (pow_nonneg hDpos.le r)
    _ = 4 * (Lmax : ℝ) * (D ^ (r + 1) * Real.exp (-D / denom)) := by rw [pow_succ]; ring

/-- Combined superpolynomial decay of the complement of `goodAdmitted ∧ chartEventE ∧ pureCellConcEvent12`
under `effFactoryMeasure`. -/
theorem eff_goodAdmitted_chartEventE_pure12_compl_superpoly
    {lam : ℝ} (hl : 0 < lam) {s : ℕ} (hs : 2 ≤ s)
    (published : MeckesMeckesCor17) {c : ℝ} (hc : 0 < c)
    (L : ComplexLaboratory lam) (hSeq : ℕ → ℕ) (r : ℕ) :
    let A_star := effAStar hl hs
    let G_star := effGStar hl hs
    Tendsto (fun i =>
      (((2 ^ L.N i : ℕ) : ℝ) ^ r) *
        (effFactoryMeasure hl c L i
          {w | ¬ (goodAdmitted (effJ0_pos hl c L i) (effJ_pos hl c L i)
              (selectedMbar lam) (factoryHaarTol L.N i) (factoryOccTol L.N i)
              (effMeanCount hl c L i) w.2.2 w.2.1 (effQ0 hl c L i) ∧
            chartEventE hl (effJ0_pos hl c L i) (effJ_pos hl c L i)
              (selectedMbar lam) (factoryHaarTol L.N i) (factoryOccTol L.N i)
              (effMeanCount hl c L i) (effQ0 hl c L i) s (hSeq i) A_star G_star w.2.2 w.2.1 ∧
            pureCellConcEvent12 (effJ0_pos hl c L i) (effJ_pos hl c L i)
              (effJ0_dvd hl c L i) w.2.2 (effQ0 hl c L i)
              (((2 ^ L.N i : ℕ) : ℝ) ^ (-(3 / 8 : ℝ))) w.2.1)}).toReal)
      atTop (𝓝 0) := by
  intro A_star G_star
  have h1 := eff_good_chart_compl_superpoly hl hs published hc L hSeq r
  have h2 := eff_pureCellConcEventUpTo_compl_superpoly published hl hc L (by norm_num : 1 ≤ 12) r
  have hsum : Tendsto (fun i =>
      (((2 ^ L.N i : ℕ) : ℝ) ^ r) *
        (effFactoryMeasure hl c L i
          {w | ¬ (goodAdmitted (effJ0_pos hl c L i) (effJ_pos hl c L i)
              (selectedMbar lam) (factoryHaarTol L.N i) (factoryOccTol L.N i)
              (effMeanCount hl c L i) w.2.2 w.2.1 (effQ0 hl c L i) ∧
            chartEventE hl (effJ0_pos hl c L i) (effJ_pos hl c L i)
              (selectedMbar lam) (factoryHaarTol L.N i) (factoryOccTol L.N i)
              (effMeanCount hl c L i) (effQ0 hl c L i) s (hSeq i) A_star G_star w.2.2 w.2.1)}).toReal +
      (((2 ^ L.N i : ℕ) : ℝ) ^ r) *
        (effFactoryMeasure hl c L i
          {w | ¬ pureCellConcEvent12 (effJ0_pos hl c L i) (effJ_pos hl c L i)
            (effJ0_dvd hl c L i) w.2.2 (effQ0 hl c L i)
            (((2 ^ L.N i : ℕ) : ℝ) ^ (-(3 / 8 : ℝ))) w.2.1}).toReal) atTop (𝓝 (0 + 0)) :=
    h1.add h2
  rw [add_zero] at hsum
  have hD_top : Tendsto (fun i => (2 ^ L.N i : ℕ)) atTop atTop := by
    simpa [Quenched.dimension] using (Quenched.increasing L.size).tendsto_atTop
  refine squeeze_zero'
    (Eventually.of_forall fun i => mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) ENNReal.toReal_nonneg)
    ?_ hsum
  filter_upwards [hD_top.eventually (eventually_ge_atTop 2)] with i hD2
  have hd1 : 1 ≤ L.N i := by
    by_contra h0
    have : L.N i = 0 := by omega
    rw [this] at hD2; norm_num at hD2
  haveI : IsProbabilityMeasure (effFactoryMeasure hl c L i) :=
    effFactoryMeasure_isProbability hl c L hd1
  let μ := effFactoryMeasure hl c L i
  let S₁ : Set (FactorySpace (2 ^ L.N i) (effJ0 hl c L i)) :=
    {w | ¬ (goodAdmitted (effJ0_pos hl c L i) (effJ_pos hl c L i)
        (selectedMbar lam) (factoryHaarTol L.N i) (factoryOccTol L.N i)
        (effMeanCount hl c L i) w.2.2 w.2.1 (effQ0 hl c L i) ∧
      chartEventE hl (effJ0_pos hl c L i) (effJ_pos hl c L i)
        (selectedMbar lam) (factoryHaarTol L.N i) (factoryOccTol L.N i)
        (effMeanCount hl c L i) (effQ0 hl c L i) s (hSeq i) A_star G_star w.2.2 w.2.1)}
  let S₂ : Set (FactorySpace (2 ^ L.N i) (effJ0 hl c L i)) :=
    {w | ¬ pureCellConcEvent12 (effJ0_pos hl c L i) (effJ_pos hl c L i)
      (effJ0_dvd hl c L i) w.2.2 (effQ0 hl c L i)
      (((2 ^ L.N i : ℕ) : ℝ) ^ (-(3 / 8 : ℝ))) w.2.1}
  have hsub : {w | ¬ (goodAdmitted (effJ0_pos hl c L i) (effJ_pos hl c L i)
        (selectedMbar lam) (factoryHaarTol L.N i) (factoryOccTol L.N i)
        (effMeanCount hl c L i) w.2.2 w.2.1 (effQ0 hl c L i) ∧
      chartEventE hl (effJ0_pos hl c L i) (effJ_pos hl c L i)
        (selectedMbar lam) (factoryHaarTol L.N i) (factoryOccTol L.N i)
        (effMeanCount hl c L i) (effQ0 hl c L i) s (hSeq i) A_star G_star w.2.2 w.2.1 ∧
      pureCellConcEvent12 (effJ0_pos hl c L i) (effJ_pos hl c L i)
        (effJ0_dvd hl c L i) w.2.2 (effQ0 hl c L i)
        (((2 ^ L.N i : ℕ) : ℝ) ^ (-(3 / 8 : ℝ))) w.2.1)} ⊆ S₁ ∪ S₂ := by
    intro w hw; simp only [Set.mem_union, Set.mem_setOf_eq, S₁, S₂] at hw ⊢; tauto
  have hu : (μ {w | ¬ (goodAdmitted (effJ0_pos hl c L i) (effJ_pos hl c L i)
        (selectedMbar lam) (factoryHaarTol L.N i) (factoryOccTol L.N i)
        (effMeanCount hl c L i) w.2.2 w.2.1 (effQ0 hl c L i) ∧
      chartEventE hl (effJ0_pos hl c L i) (effJ_pos hl c L i)
        (selectedMbar lam) (factoryHaarTol L.N i) (factoryOccTol L.N i)
        (effMeanCount hl c L i) (effQ0 hl c L i) s (hSeq i) A_star G_star w.2.2 w.2.1 ∧
      pureCellConcEvent12 (effJ0_pos hl c L i) (effJ_pos hl c L i)
        (effJ0_dvd hl c L i) w.2.2 (effQ0 hl c L i)
        (((2 ^ L.N i : ℕ) : ℝ) ^ (-(3 / 8 : ℝ))) w.2.1)}).toReal ≤ (μ S₁).toReal + (μ S₂).toReal := by
    rw [← ENNReal.toReal_add (measure_ne_top μ S₁) (measure_ne_top μ S₂)]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top μ S₁, measure_ne_top μ S₂⟩)
      ((measure_mono hsub).trans (measure_union_le S₁ S₂))
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left hu (pow_nonneg (Nat.cast_nonneg _) r)

end EffectiveSuperpolynomial

end SixBirdsBH.Replica.Gravitational.WallChart
