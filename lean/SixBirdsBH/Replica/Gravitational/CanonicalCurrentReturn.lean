import SixBirdsBH.Replica.Gravitational.CanonicalCurrentArithmetic
import SixBirdsBH.Replica.Scrambling.NativeDensity

/-!
# Exact Current-Bin Operational Return and Four-Requirement Master (A3.2 Module 4)

Closes Eddy Finding 4 (Round 2 Addendum 3 Item 1) by replacing the supplied calibration
oracle `(U_hat₄, G₄, hcal₄, p_cal)` on the operational branch with the literal pure-digit
rational/quadratic selector certified in Modules 1–3:
1. `currentWordFromDigits`: executable selector operating strictly on the `3N² + N` integer
   current-bin digits `(CurrentCoord N → ℤ)` via `reconstructFromDigitsQ`, `roundedScoreQ`,
   and `CanonicalFiniteScores.firstScore` — never reading `U_0₄`, `E_op`, or grid attainability.
2. `momentChannelDiamondDistance_map_eq`: exact pushforward invariance of the order-`ν`
   moment-channel diamond distance across all finite reference dimensions `r : ℕ`.
3. `exact_current_bin_formed_diamond_lt`: instantiates
   `CanonicalFiniteScores.deterministic_current_word_return` directly on the formed subtype
   `Ω_* = {q | q ∈ E_op}` and finite attained-outcome subtype `O_* = Set.range bin_*`,
   then transports along `μ_*.map Subtype.val = μ₄` to prove the strict `< 1 / (4 * N₄)`
   diamond bound on `μ₄` (with zero `hb`, `cover`, `ha`, `hs` or calibration premises).
4. `exact_current_bin_operational_return` (prechosen finite native pool with certified slack)
   and `exact_current_bin_unconditional_pool_return` (constructing the before-input finite
   native pool via `NativeDensity.native_projective_density` and `nativeGram_finite_net` at
   `ρ₄ = 1 / (32 * N₄)`), plus the full `exact_current_bin_and_canonical_master_return`
   combining Branches 1–4 without `U_hat₄`, `G₄`, `hcal₄`, or `p_cal`.
-/

noncomputable section

namespace SixBirdsBH.Replica.Gravitational.CanonicalCurrent

open MeasureTheory Set Filter Real Matrix SixBirdsQGGR
open SixBirdsBH.Replica.Gravitational
open SixBirdsBH.Replica.Gravitational.CanonicalFormationBall
open SixBirdsBH.Replica.Gravitational.CanonicalFormedHaar
open SixBirdsBH.Replica.Gravitational.CanonicalPacketFrame
open SixBirdsBH.Replica.Gravitational.CanonicalFiniteScores
open SixBirdsBH.Replica.Gravitational.EulerGaussianReceiver
open SixBirdsBH.Replica.Gravitational.EulerRayJets
open SixBirdsBH.Replica.Gravitational.JtDysonAndEnsembleReturn
open SixBirdsBH.Replica.Gravitational.PacketCircuit
open SixBirdsBH.Replica.Gravitational.PacketCircuit.Realized
open SixBirdsBH.Replica.Gravitational.PacketNative
open SixBirdsBH.Replica.Gravitational.PacketBG
open SixBirdsBH.Replica.Gravitational.PacketEuler
open SixBirdsBH.Replica.Gravitational.PacketOperational
open SixBirdsBH.Replica.Gravitational.BohrBeyRigidity
open SixBirdsBH.Replica.Gravitational.BohrThermalEmissionContinuumReturn
open SixBirdsBH.Replica.Scrambling
open SixBirdsBH.Evaporation
open SixBirdsBH.Limits.NativeWordSource
open SixBirdsBH.Closure.SourceIndependence.DesignFailure
open scoped Matrix MatrixOrder ComplexOrder Kronecker ENNReal Topology BigOperators Matrix.Norms.L2Operator

set_option maxHeartbeats 400000
set_option synthInstance.maxSize 1200

local instance currRetMatrixMeas (P Q : Type*) : MeasurableSpace (CMatrix P Q) := borel _
local instance currRetMatrixBorel (P Q : Type*) : BorelSpace (CMatrix P Q) := ⟨rfl⟩

/-! ### Section 1: Pure-Digit Executable Selector and Diamond-Distance Transport -/

/-- Pure-digit rational score vector over the finite native pool, computed strictly from the
`3N² + N` integer current-bin coordinates via `reconstructFromDigitsQ` and `roundedScoreQ`. -/
def currentScoresFromDigits {N : ℕ} {W₄ : Type*} [Fintype W₄] [DecidableEq W₄]
    (eW : Fin N ≃ Basis W₄) {k₄ : ℕ} (L₄ : Fin k₄ → ℕ)
    (word₄ : (i : Fin k₄) → NativeWord W₄ (L₄ i))
    (c₀ K : ℕ) (δ τ : ℚ) (d : CurrentCoord N → ℤ) : Fin k₄ → ℚ :=
  roundedScoreQ (fun i => nativeWordMatrixQ (word₄ i))
    (reconstructFromDigitsQ eW c₀ K δ d) τ

/-- Pure-digit executable word selector operating strictly on the `3N² + N` integer
current-bin coordinates via `currentScoresFromDigits` and `firstScore`.
Never inspects attainability, `E_op`, or `U_0₄`. -/
def currentWordFromDigits {N : ℕ} {W₄ : Type*} [Fintype W₄] [DecidableEq W₄]
    (eW : Fin N ≃ Basis W₄) {k₄ : ℕ} [Nonempty (Fin k₄)]
    (L₄ : Fin k₄ → ℕ) (word₄ : (i : Fin k₄) → NativeWord W₄ (L₄ i))
    (c₀ K : ℕ) (δ τ : ℚ) (d : CurrentCoord N → ℤ) : Fin k₄ :=
  firstScore (currentScoresFromDigits eW L₄ word₄ c₀ K δ τ d)

private lemma continuous_currMomentUnitary {I : Type*} [Fintype I] [DecidableEq I] (ν : ℕ) :
    Continuous (fun U : Matrix.unitaryGroup I ℂ => (momentUnitary U ν).val) := by
  induction ν with
  | zero => exact continuous_const
  | succ ν ih =>
      apply continuous_matrix
      intro p q
      exact (continuous_subtype_val.matrix_elem p.1 q.1).mul (ih.matrix_elem p.2 q.2)

private lemma continuous_currMomentConjugation {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] (ν : ℕ)
    (X : CMatrix (MomentIndex I ν × J) (MomentIndex I ν × J)) :
    Continuous (fun U : Matrix.unitaryGroup I ℂ => momentConjugation ν U X) := by
  have h : Continuous (fun U : Matrix.unitaryGroup I ℂ =>
      (momentUnitary U ν).val ⊗ₖ (1 : CMatrix J J)) := by
    apply continuous_matrix
    intro p q
    exact ((continuous_currMomentUnitary ν).matrix_elem p.1 q.1).mul continuous_const
  exact (h.mul continuous_const).mul h.matrix_conjTranspose

/-- Pushforward invariance of `momentChannelAverage` along any measurable map. -/
theorem momentChannelAverage_map_eq {Ω₁ Ω₂ I J : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {μ : Measure Ω₁} {f : Ω₁ → Ω₂} (hf : Measurable f)
    (ν : ℕ) {U : Ω₂ → Matrix.unitaryGroup I ℂ} (hU : Measurable U)
    (X : CMatrix (MomentIndex I ν × J) (MomentIndex I ν × J)) :
    momentChannelAverage (μ.map f) ν U X = momentChannelAverage μ ν (U ∘ f) X := by
  unfold momentChannelAverage
  exact integral_map hf.aemeasurable
    ((continuous_currMomentConjugation ν X).measurable.comp hU).aestronglyMeasurable

/-- Pushforward invariance of `momentChannelDiamondDistance` across all finite reference sizes. -/
theorem momentChannelDiamondDistance_map_eq {Ω₁ Ω₂ I : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [Fintype I] [DecidableEq I]
    {μ : Measure Ω₁} {f : Ω₁ → Ω₂} (hf : Measurable f) (ν : ℕ)
    {U V : Ω₂ → Matrix.unitaryGroup I ℂ} (hU : Measurable U) (hV : Measurable V) :
    momentChannelDiamondDistance (μ.map f) ν U V =
      momentChannelDiamondDistance μ ν (U ∘ f) (V ∘ f) := by
  unfold momentChannelDiamondDistance
  congr 1
  ext d
  simp_rw [momentChannelAverage_map_eq hf ν hU, momentChannelAverage_map_eq hf ν hV]

/-- For every finite reference dimension `r` and every test matrix `X` with `traceNorm X ≤ 1`,
the channel difference trace norm is bounded by `momentChannelDiamondDistance`. -/
theorem traceNorm_momentChannelAverage_sub_le_diamond {Ω I : Type*}
    [MeasurableSpace Ω] [Fintype I] [DecidableEq I]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : ℕ)
    {U V : Ω → Matrix.unitaryGroup I ℂ} (hU : Measurable U) (hV : Measurable V)
    (r : ℕ) (X : CMatrix (MomentIndex I ν × Fin r) (MomentIndex I ν × Fin r))
    (hX : traceNorm X ≤ 1) :
    traceNorm (momentChannelAverage μ ν V X - momentChannelAverage μ ν U X) ≤
      momentChannelDiamondDistance μ ν U V := by
  unfold momentChannelDiamondDistance
  refine le_csSup ?_ ⟨r, X, hX, rfl⟩
  refine ⟨2, ?_⟩
  rintro d ⟨r', X', hX', rfl⟩
  have htriv : ∀ ω, ∃ z : ℂ, ‖z‖ = 1 ∧ ‖(V ω).val - z • (U ω).val‖ ≤ 2 := fun ω =>
    ⟨1, norm_one, by
      rw [one_smul]
      have h1 := matrix_unitary_norm_le_one (V ω)
      have h2 := matrix_unitary_norm_le_one (U ω)
      exact (norm_sub_le _ _).trans (by linarith)⟩
  have hbd := momentChannelAverage_difference_bound μ ν U V hU hV htriv X'
  exact (hbd.trans (mul_le_of_le_one_right (le_min zero_le_two (by positivity)) hX')).trans
    (min_le_left _ _)

/-! ### Section 2: Direct Instantiation of `deterministic_current_word_return` on `Ω_*` -/

/-- Exact rational tolerance choice before sampling: given `χ = 1/(16 N) - ρ > 0`, pick
a rational `0 < τ ≤ min 1 (χ / 16)`. -/
theorem exists_rational_score_tol {χ : ℝ} (hχ : 0 < χ) :
    ∃ τ : ℚ, 0 < τ ∧ τ ≤ 1 ∧ (τ : ℝ) ≤ χ / 16 := by
  obtain ⟨τ, hτ0, hτ_lt⟩ := exists_rat_btwn (lt_min zero_lt_one (show (0 : ℝ) < χ / 16 by linarith))
  refine ⟨τ, by exact_mod_cast hτ0, ?_, hτ_lt.le.trans (min_le_right _ _)⟩
  exact_mod_cast hτ_lt.le.trans (min_le_left _ _)

/-- Abstract formed-subtype bridge into `CanonicalFiniteScores.deterministic_current_word_return`:
keeps `O_*` (the finite attained-outcome subtype) strictly as a proof device while the executable
selector operates directly on `D`. -/
private theorem formed_subtype_deterministic_diamond_lt
    {Ω D I : Type*} [MeasurableSpace Ω] [MeasurableSpace D] [Countable D] [MeasurableSingletonClass D]
    [Fintype I] [DecidableEq I]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {E : Set Ω} (hE : MeasurableSet E) (hsupp : μ Eᶜ = 0)
    {k : ℕ} [Nonempty (Fin k)] (X : Fin k → Matrix.unitaryGroup I ℂ)
    (U : Ω → Matrix.unitaryGroup I ℂ) (hU : Measurable U)
    (digits : Ω → D) (hdigits : Measurable digits) (hfin : (digits '' E).Finite)
    (A : D → CMatrix I I) (s : D → Fin k → ℚ)
    (ρ χ : ℝ) (hρ : 0 ≤ ρ) (hχ : 0 < χ) (hbudget : ρ + χ = 1 / (16 * (Fintype.card I : ℝ)))
    (cover : ∀ ω ∈ E, ∃ i, ∃ z : ℂ, ‖z‖ = 1 ∧ ‖(X i).val - z • (U ω).val‖ ≤ ρ)
    (ha : ∀ ω ∈ E, ‖A (digits ω) - (U ω).val‖ ≤ χ / 16)
    (hs : ∀ ω ∈ E, ∀ i : Fin k, |(s (digits ω) i : ℝ) - score (X i).val (A (digits ω))| ≤ χ / 16) :
    momentChannelDiamondDistance μ 2 U (fun ω => X (firstScore (s (digits ω)))) <
      1 / (4 * (Fintype.card I : ℝ)) := by
  classical
  let Ωstar := {ω : Ω // ω ∈ E}
  let μstar : Measure Ωstar := μ.comap Subtype.val
  obtain ⟨hprob_star, hmap_eq⟩ := subtype_comap_map_eq μ hE hsupp
  letI : IsProbabilityMeasure μstar := hprob_star
  let Ostar := {d : D // d ∈ digits '' E}
  haveI : Finite Ostar := hfin.to_subtype
  letI : Fintype Ostar := Fintype.ofFinite Ostar
  letI : MeasurableSpace Ostar := ⊤
  haveI : MeasurableSingletonClass Ostar := ⟨fun _ => trivial⟩
  let binStar : Ωstar → Ostar := fun ω => ⟨digits ω.val, ⟨ω.val, ω.property, rfl⟩⟩
  have hbinStar_m : Measurable binStar := by
    intro S _
    have hpre : binStar ⁻¹' S = (digits ∘ Subtype.val) ⁻¹' (Subtype.val '' S) := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_image, Function.comp_apply, binStar]
      exact ⟨fun h => ⟨⟨digits ω.val, ⟨ω.val, ω.property, rfl⟩⟩, h, rfl⟩,
        fun ⟨⟨d, hd⟩, hS, heq⟩ => by cases heq; exact hS⟩
    rw [hpre]
    exact (hdigits.comp measurable_subtype_coe) (Set.to_countable _).measurableSet
  have hdet := deterministic_current_word_return μstar X (U ∘ Subtype.val)
    (hU.comp measurable_subtype_coe) binStar hbinStar_m (fun o => A o.val) (fun o => s o.val)
    ρ χ hρ hχ hbudget (fun ω => cover ω.val ω.property) (fun ω => ha ω.val ω.property)
    (fun o i => by
      obtain ⟨ω₀, hω₀, heq⟩ := o.property
      simpa only [← heq] using hs ω₀ hω₀ i)
  have hDx_m : Measurable (fun ω => X (firstScore (s (digits ω)))) :=
    (measurable_of_countable (fun d => X (firstScore (s d)))).comp hdigits
  have hcomp_eq : (fun ω : Ωstar => X (firstScore (s (binStar ω).val))) =
      (fun ω => X (firstScore (s (digits ω)))) ∘ Subtype.val := rfl
  rw [hcomp_eq, ← momentChannelDiamondDistance_map_eq measurable_subtype_coe 2 hU hDx_m,
    hmap_eq] at hdet
  exact hdet

private theorem opExposureOn_measurable {N : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (e : Fin N ≃ I) {κ : ℝ} (hκ : 0 < κ) :
    Measurable (fun q : spectralBoxEvent (opWeights (N := N) κ) × Sample (Fin N) (Fin 2) =>
      canonicalFullGramUnitaryGroup
        (opSquareFrameOn e (opWeights (N := N) κ q.1)) (opFormedBasis e q.2)
        (opSquareFrameOn_posDef e hκ q.1) (opFormedBasis_isUnit e q.2)) := by
  have hfun :
      (fun q : spectralBoxEvent (opWeights (N := N) κ) × Sample (Fin N) (Fin 2) =>
        canonicalFullGramUnitaryGroup
          (opSquareFrameOn e (opWeights (N := N) κ q.1)) (opFormedBasis e q.2)
          (opSquareFrameOn_posDef e hκ q.1) (opFormedBasis_isUnit e q.2)) =
      SixBirdsBH.Replica.Gravitational.Joint.labelU e.symm ∘
        (fun q : spectralBoxEvent (opWeights (N := N) κ) × Sample (Fin N) (Fin 2) =>
          exposure (squareFrame (opWeights (N := N) κ q.1)) (opSquareFrame_posDef hκ q.1) q.2) :=
    funext (opExposureOn_eq_labelU e hκ)
  rw [hfun]
  exact (SixBirdsBH.Replica.Gravitational.Joint.cont_label e.symm).measurable.comp
    (opExposure_measurable hκ)

private theorem formed_score_bracket
    {N : ℕ} {W₄ : Type*} [Fintype W₄] [DecidableEq W₄]
    (eW : Fin N ≃ Basis W₄) {κ g_op T_op : ℝ} (hκ : 0 < κ)
    {g' T' τ : ℚ} (hg' : 0 < g') (hgg' : (g' : ℝ) ≤ g_op) (hTT' : T_op ≤ (T' : ℝ))
    (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (plan : CurrentRootPlan N g' T' τ)
    {k₄ : ℕ} (L₄ : Fin k₄ → ℕ) (word₄ : (i : Fin k₄) → NativeWord W₄ (L₄ i))
    (q : spectralBoxEvent (opWeights (N := N) κ) × Sample (Fin N) (Fin 2))
    (hq : q.2 ∈ formation (opWeights (N := N) κ q.1) g_op T_op) (i : Fin k₄) :
    |(currentScoresFromDigits eW L₄ word₄ plan.c₀ plan.K plan.δ τ
        (encodeCurrentDigits plan.δ (physCurrentR κ q.1) (physCurrentA κ q) (physCurrentS κ q)) i : ℝ) -
      score (nativeGramWordUnitary L₄ word₄ i).val
        (reconstructFromDigits eW plan.c₀ plan.K plan.δ
          (encodeCurrentDigits plan.δ (physCurrentR κ q.1) (physCurrentA κ q) (physCurrentS κ q)))| ≤
      (τ : ℝ) := by
  have hA2 := (reconstructFromDigits_formed_error_le eW hκ hg' hgg' hTT' hτ0 hτ1 plan q hq).2
  have hWi : ‖(nativeWordMatrixQ (word₄ i)).map QISqrt2.toComplexHom‖ ≤ 1 := by
    rw [nativeWordMatrixQ_map]
    exact matrix_unitary_norm_le_one (nativeGramWordUnitary L₄ word₄ i)
  have hspec := (roundedScoreQ_spec (fun j => nativeWordMatrixQ (word₄ j))
    (reconstructFromDigitsQ eW plan.c₀ plan.K plan.δ
      (encodeCurrentDigits plan.δ (physCurrentR κ q.1) (physCurrentA κ q) (physCurrentS κ q)))
    hτ0 i hWi
    (by rw [reconstructFromDigitsQ_map]; exact hA2)).2.2
  rw [nativeWordMatrixQ_map, reconstructFromDigitsQ_map] at hspec
  exact hspec

/-- **Core Formed-Domain Exact Current-Bin Diamond Theorem:**
Instantiates `CanonicalFiniteScores.deterministic_current_word_return` directly on the
formed subtype `Ω_* = {q | q ∈ E_op}` and finite attained-outcome subtype `O_*`, then
transports back to `μ₄` along `μ_*.map Subtype.val = μ₄`. Zero calibration premises. -/
theorem exact_current_bin_formed_diamond_lt
    {N : ℕ} (_hN : 2 ≤ N) {W₄ : Type*} [Fintype W₄] [DecidableEq W₄]
    (eW : Fin N ≃ Basis W₄) {κ g_op T_op : ℝ} (hκ : 0 < κ) (hg_op : 0 < g_op)
    {g' T' τ : ℚ} (hg' : 0 < g') (hgg' : (g' : ℝ) ≤ g_op) (hTT' : T_op ≤ (T' : ℝ))
    (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (plan : CurrentRootPlan N g' T' τ)
    (μ₄ : Measure (spectralBoxEvent (opWeights (N := N) κ) × Sample (Fin N) (Fin 2)))
    [IsProbabilityMeasure μ₄]
    (hsupp : μ₄ {q | q.2 ∈ formation (opWeights (N := N) κ q.1) g_op T_op}ᶜ = 0)
    {k₄ : ℕ} [Nonempty (Fin k₄)] (L₄ : Fin k₄ → ℕ) (word₄ : (i : Fin k₄) → NativeWord W₄ (L₄ i))
    (ρ₄ : ℝ) (hρ₄ : 0 ≤ ρ₄) (hslack₄ : ρ₄ < 1 / (16 * (Fintype.card (Basis W₄) : ℝ)))
    (hτ_le : (τ : ℝ) ≤ (1 / (16 * (Fintype.card (Basis W₄) : ℝ)) - ρ₄) / 16)
    (cover₄ : ∀ U : {U : CMatrix (Basis W₄) (Basis W₄) // IsEncoding U},
      ∃ i, ∃ z : ℂ, ‖z‖ = 1 ∧ ‖nativeWordMatrix (word₄ i) - z • U.val‖ < ρ₄) :
    let H_op := spectralBoxEvent (opWeights (N := N) κ)
    let U_0₄ : H_op × Sample (Fin N) (Fin 2) → Matrix.unitaryGroup (Basis W₄) ℂ :=
      fun q => canonicalFullGramUnitaryGroup
        (opSquareFrameOn eW (opWeights (N := N) κ q.1)) (opFormedBasis eW q.2)
        (opSquareFrameOn_posDef eW hκ q.1) (opFormedBasis_isUnit eW q.2)
    let digits : H_op × Sample (Fin N) (Fin 2) → CurrentCoord N → ℤ :=
      fun q => encodeCurrentDigits plan.δ (physCurrentR κ q.1) (physCurrentA κ q) (physCurrentS κ q)
    let D_x : H_op × Sample (Fin N) (Fin 2) → Matrix.unitaryGroup (Basis W₄) ℂ :=
      fun q => nativeGramWordUnitary L₄ word₄
        (currentWordFromDigits eW L₄ word₄ plan.c₀ plan.K plan.δ τ (digits q))
    Measurable (fun q => currentWordFromDigits eW L₄ word₄ plan.c₀ plan.K plan.δ τ (digits q)) ∧
    momentChannelDiamondDistance μ₄ 2 U_0₄ D_x < 1 / (4 * (Fintype.card (Basis W₄) : ℝ)) := by
  intro H_op U_0₄ digits D_x
  set E_op : Set (H_op × Sample (Fin N) (Fin 2)) :=
    {q | q.2 ∈ formation (opWeights (N := N) κ q.1) g_op T_op}
  have hE_meas : MeasurableSet E_op :=
    (((measurable_pi_lambda _ (opWeights_measurable κ)).comp
      (measurable_subtype_coe.comp measurable_fst)).prodMk measurable_snd)
      (formation_closed g_op T_op).measurableSet
  have hdigits_m : Measurable digits := measurable_encodeCurrentDigits κ plan.δ
  have hpick_m : Measurable (fun q =>
      currentWordFromDigits eW L₄ word₄ plan.c₀ plan.K plan.δ τ (digits q)) :=
    (measurable_of_countable (currentWordFromDigits eW L₄ word₄ plan.c₀ plan.K plan.δ τ)).comp hdigits_m
  have hU0_m : Measurable U_0₄ := opExposureOn_measurable eW hκ
  have hfin : (digits '' E_op).Finite := by
    let B : ℕ := Nat.ceil ((T' + 2) / plan.δ)
    let box : Set (CurrentCoord N → ℤ) := Set.univ.pi fun _ => Set.Icc (-(B : ℤ)) (B : ℤ)
    have hbox : box.Finite := Set.Finite.pi fun _ => Set.finite_Icc _ _
    refine hbox.subset ?_
    rintro d ⟨q, hq, rfl⟩ c _
    exact formed_digits_mem_box hκ hg_op hTT' plan.hδ_pos q hq c
  set N₄ : ℝ := (Fintype.card (Basis W₄) : ℝ)
  set χ : ℝ := 1 / (16 * N₄) - ρ₄
  have hχ_pos : 0 < χ := sub_pos.mpr hslack₄
  have hbudget : ρ₄ + χ = 1 / (16 * N₄) := by dsimp only [χ]; ring
  have hdiam := formed_subtype_deterministic_diamond_lt μ₄ hE_meas hsupp
    (nativeGramWordUnitary L₄ word₄) U_0₄ hU0_m
    digits hdigits_m hfin (reconstructFromDigits eW plan.c₀ plan.K plan.δ)
    (currentScoresFromDigits eW L₄ word₄ plan.c₀ plan.K plan.δ τ)
    ρ₄ χ hρ₄ hχ_pos hbudget
    (fun q _ => by
      obtain ⟨i, z, hz, hlt⟩ := cover₄ ⟨(U_0₄ q).val, (U_0₄ q).property.1⟩
      exact ⟨i, z, hz, hlt.le⟩)
    (fun q hq =>
      (reconstructFromDigits_formed_error_le eW hκ hg' hgg' hTT' hτ0 hτ1 plan q hq).1.trans hτ_le)
    (fun q hq i =>
      (formed_score_bracket eW hκ hg' hgg' hTT' hτ0 hτ1 plan L₄ word₄ q hq i).trans hτ_le)
  exact ⟨hpick_m, hdiam⟩

/-! ### Section 3: Exact Current-Bin Operational Return (Prechosen & Unconditional Pools) -/

/-- **Exact Current-Bin Operational Return (Prechosen Pool with Certified Slack):**
Eliminates `U_hat₄`, `G₄`, `hcal₄`, and `p_cal` completely from the operational branch.
Fixes one before-input rational plan `(g', T', τ, plan)` depending ONLY on `(N, g_op, T_op, ρ₄)`,
and exports own formation mass, exact Haar pushforward, pointwise physical exposure, and
strict `< 1 / (4 * N₄)` diamond distance across all finite reference dimensions `r : ℕ`. -/
theorem exact_current_bin_operational_return
    {K_src : ℝ} {dpp : ∀ {κ : ℝ} (hκ : 0 < κ), K_src ≤ κ → NativeLimitingDpp κ hκ}
    {rh : ∀ {lam : ℝ} (hl : 0 < lam), WeightedRHFixedEllExpansion lam hl}
    (ci : LimitingContourInterface dpp rh)
    {N : ℕ} (hN : 2 ≤ N) {W₄ : Type*} [Fintype W₄] [DecidableEq W₄]
    (eW : Fin N ≃ Basis W₄) {g_op T_op : ℝ} (hg_op : 0 < g_op) (hT_op : 2 * g_op * ((N : ℝ) + 2) < T_op)
    {k₄ : ℕ} [Nonempty (Fin k₄)] (L₄ : Fin k₄ → ℕ) (word₄ : (i : Fin k₄) → NativeWord W₄ (L₄ i))
    (ρ₄ : ℝ) (hρ₄ : 0 ≤ ρ₄) (hslack₄ : ρ₄ < 1 / (16 * (Fintype.card (Basis W₄) : ℝ)))
    (cover₄ : ∀ U : {U : CMatrix (Basis W₄) (Basis W₄) // IsEncoding U},
      ∃ i, ∃ z : ℂ, ‖z‖ = 1 ∧ ‖nativeWordMatrix (word₄ i) - z • U.val‖ < ρ₄) :
    let N₄ : ℝ := (Fintype.card (Basis W₄) : ℝ)
    ∃ (M8_N K : ℝ) (g' T' τ : ℚ) (_ : 0 < g') (_ : 0 < τ)
      (plan : CurrentRootPlan N g' T' τ),
      0 ≤ M8_N ∧ 1 ≤ K ∧ K_src ≤ K ∧ ci.κ₀ ≤ K ∧
      (g' : ℝ) ≤ g_op ∧ T_op ≤ (T' : ℝ) ∧ τ ≤ 1 ∧ (τ : ℝ) ≤ (1 / (16 * N₄) - ρ₄) / 16 ∧
      ∀ {κ : ℝ} (hκ : 0 < κ) (hsrc : K_src ≤ κ), K ≤ κ →
        let H_op := spectralBoxEvent (opWeights (N := N) κ)
        let source_op := ((dpp hκ hsrc).μ.comap ((↑) : H_op → Spectrum)).prod
          (vecGaussian (Fin N × (Fin N ⊕ Fin 2)))
        let E_op : Set (H_op × Sample (Fin N) (Fin 2)) :=
          {q | q.2 ∈ formation (opWeights (N := N) κ q.1) g_op T_op}
        let μ₄ := (source_op E_op)⁻¹ • source_op.restrict E_op
        let F₄ : H_op × Sample (Fin N) (Fin 2) → CMatrix (Basis W₄) (Basis W₄) :=
          fun q => opSquareFrameOn eW (opWeights (N := N) κ q.1)
        let B₄ : H_op × Sample (Fin N) (Fin 2) → CMatrix (Basis W₄) (Basis W₄) :=
          fun q => opFormedBasis eW q.2
        let U_0₄ : H_op × Sample (Fin N) (Fin 2) → Matrix.unitaryGroup (Basis W₄) ℂ :=
          fun q => canonicalFullGramUnitaryGroup (F₄ q) (B₄ q)
            (opSquareFrameOn_posDef eW hκ q.1) (opFormedBasis_isUnit eW q.2)
        let digits : H_op × Sample (Fin N) (Fin 2) → CurrentCoord N → ℤ :=
          fun q => encodeCurrentDigits plan.δ (physCurrentR κ q.1) (physCurrentA κ q) (physCurrentS κ q)
        let wordChoice : (CurrentCoord N → ℤ) → Fin k₄ :=
          currentWordFromDigits eW L₄ word₄ plan.c₀ plan.K plan.δ τ
        let D_x : H_op × Sample (Fin N) (Fin 2) → Matrix.unitaryGroup (Basis W₄) ℂ :=
          fun q => nativeGramWordUnitary L₄ word₄ (wordChoice (digits q))
        0 < source_op E_op ∧ source_op E_op ≠ ⊤ ∧ μ₄ E_opᶜ = 0 ∧
        μ₄.map U_0₄ = frameHaar ∧
        (∀ q ∈ E_op,
          B₄ q = Matrix.reindex eW eW (basisBlock q.2) ∧
          canonicalFullGramUnitary (opPhysicalFrameOn eW κ q.1) (B₄ q) =
            canonicalFullGramUnitary (F₄ q) (B₄ q)) ∧
        Measurable (wordChoice ∘ digits) ∧
        momentChannelDiamondDistance μ₄ 2 U_0₄ D_x < 1 / (4 * N₄) ∧
        (∀ (r : ℕ) (X : CMatrix (MomentIndex (Basis W₄) 2 × Fin r) (MomentIndex (Basis W₄) 2 × Fin r)),
          traceNorm X ≤ 1 →
          traceNorm (momentChannelAverage μ₄ 2 D_x X - momentChannelAverage frameHaar 2 id X) <
            1 / (4 * N₄)) := by
  intro N₄
  obtain ⟨M8_N, K, hM8_N, hK1, hKsrc, hKci, hOp⟩ := operational_packet_box_Haar N hN ci hg_op hT_op
  obtain ⟨g', T', hg', hgg', hTT', hT'_gtR⟩ := exists_rational_formed_budget hg_op hT_op
  have hT'_gt : 2 * g' * ((N : ℚ) + 2) < T' := by
    have h : ((2 * g' * ((N : ℚ) + 2) : ℚ) : ℝ) < (T' : ℝ) := by push_cast; exact hT'_gtR
    exact Rat.cast_lt.mp h
  obtain ⟨τ, hτ0, hτ1, hτ_le⟩ := exists_rational_score_tol (sub_pos.mpr hslack₄)
  obtain ⟨plan⟩ := exists_currentRootPlan hN hg' hT'_gt hτ0
  refine ⟨M8_N, K, g', T', τ, hg', hτ0, plan, hM8_N, hK1, hKsrc, hKci, hgg', hTT', hτ1, hτ_le,
    fun {κ} hκ hsrc hK => ?_⟩
  intro H_op source_op E_op μ₄ F₄ B₄ U_0₄ digits wordChoice D_x
  obtain ⟨_, hpos_op, htop_op, hhaar_op, _⟩ := hOp hκ hsrc hK
  haveI : IsProbabilityMeasure μ₄ := ⟨by
    change ((source_op E_op)⁻¹ • source_op.restrict E_op) Set.univ = 1
    rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
    exact ENNReal.inv_mul_cancel hpos_op.ne' htop_op⟩
  have hE_meas : MeasurableSet E_op :=
    (((measurable_pi_lambda _ (opWeights_measurable κ)).comp
      (measurable_subtype_coe.comp measurable_fst)).prodMk measurable_snd)
      (formation_closed g_op T_op).measurableSet
  have hsupp : μ₄ E_opᶜ = 0 := by
    rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply' hE_meas,
      Set.compl_inter_self, measure_empty, mul_zero]
  have hU0_haar : μ₄.map U_0₄ = frameHaar := opExposureOn_map_eq_frameHaar eW hκ μ₄ hhaar_op
  have hU0_m : Measurable U_0₄ := opExposureOn_measurable eW hκ
  obtain ⟨hpick_m, hdiam⟩ := exact_current_bin_formed_diamond_lt hN eW hκ hg_op hg' hgg' hTT'
    hτ0 hτ1 plan μ₄ hsupp L₄ word₄ ρ₄ hρ₄ hslack₄ hτ_le cover₄
  have hDx_m : Measurable D_x :=
    (measurable_of_countable (nativeGramWordUnitary L₄ word₄)).comp hpick_m
  refine ⟨hpos_op, htop_op, hsupp, hU0_haar,
    fun q hq => ⟨opFormedBasis_eq_on_formation eW (opWeights_nonneg hκ q.1) hg_op hq,
      opPhysicalFrameOn_exposure_eq_squareFrameOn eW hκ q.1 (B₄ q)⟩,
    hpick_m, hdiam, fun r X hX => ?_⟩
  rw [← momentChannelAverage_eq_haar_of_map_eq_frameHaar hU0_m hU0_haar 2 X]
  exact (traceNorm_momentChannelAverage_sub_le_diamond μ₄ 2 hU0_m hDx_m r X hX).trans_lt hdiam

/-- **Unconditional Exact Current-Bin Return (Constructing the Native Pool Before Sampling):**
Constructs the before-input finite native pool `(k₄, L₄, word₄)` directly via
`NativeDensity.native_projective_density` and `NativeGramReturn.nativeGram_finite_net` at
strict slack `ρ₄ = 1 / (32 * N₄) < 1 / (16 * N₄)` (requiring no supplied pool or calibration
oracle), and returns the strict `< 1 / (4 * N₄)` operational Haar diamond bound. -/
theorem exact_current_bin_unconditional_pool_return
    {K_src : ℝ} {dpp : ∀ {κ : ℝ} (hκ : 0 < κ), K_src ≤ κ → NativeLimitingDpp κ hκ}
    {rh : ∀ {lam : ℝ} (hl : 0 < lam), WeightedRHFixedEllExpansion lam hl}
    (ci : LimitingContourInterface dpp rh)
    {N : ℕ} (hN : 2 ≤ N) {W₄ : Type*} [Fintype W₄] [DecidableEq W₄]
    (eW : Fin N ≃ Basis W₄) {g_op T_op : ℝ} (hg_op : 0 < g_op) (hT_op : 2 * g_op * ((N : ℝ) + 2) < T_op) :
    let N₄ : ℝ := (Fintype.card (Basis W₄) : ℝ)
    ∃ (k₄ : ℕ) (_ : Nonempty (Fin k₄)) (L₄ : Fin k₄ → ℕ)
      (word₄ : (i : Fin k₄) → NativeWord W₄ (L₄ i))
      (M8_N K : ℝ) (g' T' τ : ℚ) (_ : 0 < g') (_ : 0 < τ)
      (plan : CurrentRootPlan N g' T' τ),
      0 ≤ M8_N ∧ 1 ≤ K ∧ K_src ≤ K ∧ ci.κ₀ ≤ K ∧
      ∀ {κ : ℝ} (hκ : 0 < κ) (hsrc : K_src ≤ κ), K ≤ κ →
        let H_op := spectralBoxEvent (opWeights (N := N) κ)
        let source_op := ((dpp hκ hsrc).μ.comap ((↑) : H_op → Spectrum)).prod
          (vecGaussian (Fin N × (Fin N ⊕ Fin 2)))
        let E_op : Set (H_op × Sample (Fin N) (Fin 2)) :=
          {q | q.2 ∈ formation (opWeights (N := N) κ q.1) g_op T_op}
        let μ₄ := (source_op E_op)⁻¹ • source_op.restrict E_op
        let F₄ : H_op × Sample (Fin N) (Fin 2) → CMatrix (Basis W₄) (Basis W₄) :=
          fun q => opSquareFrameOn eW (opWeights (N := N) κ q.1)
        let B₄ : H_op × Sample (Fin N) (Fin 2) → CMatrix (Basis W₄) (Basis W₄) :=
          fun q => opFormedBasis eW q.2
        let U_0₄ : H_op × Sample (Fin N) (Fin 2) → Matrix.unitaryGroup (Basis W₄) ℂ :=
          fun q => canonicalFullGramUnitaryGroup (F₄ q) (B₄ q)
            (opSquareFrameOn_posDef eW hκ q.1) (opFormedBasis_isUnit eW q.2)
        let digits : H_op × Sample (Fin N) (Fin 2) → CurrentCoord N → ℤ :=
          fun q => encodeCurrentDigits plan.δ (physCurrentR κ q.1) (physCurrentA κ q) (physCurrentS κ q)
        let wordChoice : (CurrentCoord N → ℤ) → Fin k₄ :=
          currentWordFromDigits eW L₄ word₄ plan.c₀ plan.K plan.δ τ
        let D_x : H_op × Sample (Fin N) (Fin 2) → Matrix.unitaryGroup (Basis W₄) ℂ :=
          fun q => nativeGramWordUnitary L₄ word₄ (wordChoice (digits q))
        0 < source_op E_op ∧ source_op E_op ≠ ⊤ ∧ μ₄ E_opᶜ = 0 ∧
        μ₄.map U_0₄ = frameHaar ∧
        (∀ q ∈ E_op,
          B₄ q = Matrix.reindex eW eW (basisBlock q.2) ∧
          canonicalFullGramUnitary (opPhysicalFrameOn eW κ q.1) (B₄ q) =
            canonicalFullGramUnitary (F₄ q) (B₄ q)) ∧
        Measurable (wordChoice ∘ digits) ∧
        momentChannelDiamondDistance μ₄ 2 U_0₄ D_x < 1 / (4 * N₄) ∧
        (∀ (r : ℕ) (X : CMatrix (MomentIndex (Basis W₄) 2 × Fin r) (MomentIndex (Basis W₄) 2 × Fin r)),
          traceNorm X ≤ 1 →
          traceNorm (momentChannelAverage μ₄ 2 D_x X - momentChannelAverage frameHaar 2 id X) <
            1 / (4 * N₄)) := by
  intro N₄
  have hW4_ne : Nonempty W₄ := by
    by_contra h
    haveI : IsEmpty W₄ := not_nonempty_iff.mp h
    have hcard1 : Fintype.card (Basis W₄) = 1 := by simp [Basis]
    have hcardN : Fintype.card (Fin N) = Fintype.card (Basis W₄) := Fintype.card_congr eW
    rw [hcard1, Fintype.card_fin] at hcardN
    omega
  obtain ⟨q₀⟩ := hW4_ne
  have hN4_pos : 0 < N₄ := by
    dsimp only [N₄]; exact Nat.cast_pos.mpr Fintype.card_pos
  set ρ₄ : ℝ := 1 / (32 * N₄)
  have hρ₄_pos : 0 < ρ₄ := by dsimp only [ρ₄]; positivity
  have hslack₄ : ρ₄ < 1 / (16 * N₄) := by
    dsimp only [ρ₄]
    rw [one_div_lt_one_div (by positivity) (by positivity)]
    linarith
  obtain ⟨k₄, L₄, word₄, cover₄⟩ :=
    nativeGram_finite_net (fun U => native_projective_density q₀ U hρ₄_pos)
  have hk₄_ne : Nonempty (Fin k₄) := by
    obtain ⟨i, _⟩ := cover₄ ⟨1, by simp [IsEncoding]⟩
    exact ⟨i⟩
  letI : Nonempty (Fin k₄) := hk₄_ne
  obtain ⟨M8_N, K, g', T', τ, hg', hτ0, plan, hM8, hK1, hKsrc, hKci, _, _, _, _, hret⟩ :=
    exact_current_bin_operational_return ci hN eW hg_op hT_op L₄ word₄ ρ₄ hρ₄_pos.le hslack₄ cover₄
  exact ⟨k₄, hk₄_ne, L₄, word₄, M8_N, K, g', T', τ, hg', hτ0, plan, hM8, hK1, hKsrc, hKci, hret⟩

/-! ### Section 4: Joint Four-Requirement Master Return Without Calibration Oracle -/

/-- **Exact Current-Bin + Canonical Four-Requirement Master Return:**
Unifies Branch 1 (boxed Euler return on `Prior`), Branch 2 (junction work & noncommuting clock),
Branch 3 (EoW middle-bin isometry & Fredholm separation), Branch 4 (exact pure-digit current-bin
operational return with strict `< 1 / (4 * N₄)` diamond distance across arbitrary finite
references), and the robust negative witness — with ZERO `U_hat₄`, `G₄`, `hcal₄`, or `p_cal`
premises. -/
theorem exact_current_bin_and_canonical_master_return
    {K_src : ℝ} {dpp : ∀ {κ : ℝ} (hκ : 0 < κ), K_src ≤ κ → NativeLimitingDpp κ hκ}
    (bey : BeyTheorem24) (bg : ∀ {lam : ℝ} (hl : 0 < lam), BGProp11Input lam hl)
    {rh : ∀ {lam : ℝ} (hl : 0 < lam), WeightedRHFixedEllExpansion lam hl}
    (ci : LimitingContourInterface dpp rh)
    -- Branch 1 literal canonical eight-packet receiver inputs
    {g T δ : ℝ} (hd : 0 < δ) (hg : 0 < g) (hT : 20 * g < T) (p : Program)
    -- Branch 2 clock inputs
    (θ θ' : ℝ → ℝ) (N_clk δ_clk : ℝ) (hN_clk : 0 < N_clk) (hδ_clk : 0 < δ_clk)
    (hθ_left : θ (-δ_clk) = 0) (hθ_right : θ 0 = Real.pi / 2)
    (hθ_deriv : ∀ u ∈ Set.uIcc (-δ_clk) 0, HasDerivAt θ (θ' u) u)
    (hθ'_cont : ContinuousOn θ' (Set.uIcc (-δ_clk) 0))
    -- Branch 4 literal `1/(4N)` operational packet inputs (ZERO calibration oracle!)
    {N : ℕ} (hN : 2 ≤ N) {W₄ H₄ : Type*} [Fintype W₄] [DecidableEq W₄] [Fintype H₄] [DecidableEq H₄]
    (eW : Fin N ≃ Basis W₄) {g_op T_op : ℝ} (hg_op : 0 < g_op) (hT_op : 2 * g_op * ((N : ℝ) + 2) < T_op)
    {k₄ : ℕ} [Nonempty (Fin k₄)] (L₄ : Fin k₄ → ℕ) (word₄ : (i : Fin k₄) → NativeWord W₄ (L₄ i))
    (ρ₄ : ℝ) (hρ₄ : 0 ≤ ρ₄) (hslack₄ : ρ₄ < 1 / (16 * (Fintype.card (Basis W₄) : ℝ)))
    (cover₄ : ∀ U : {U : CMatrix (Basis W₄) (Basis W₄) // IsEncoding U},
      ∃ i, ∃ z : ℂ, ‖z‖ = 1 ∧ ‖nativeWordMatrix (word₄ i) - z • U.val‖ < ρ₄)
    -- Negative witness inputs
    (μ_neg : FiniteLaw H₄) (U_neg : H₄ → CMatrix (Basis W₄) (Basis W₄))
    (hU_neg : ∀ h, IsEncoding (U_neg h))
    (U_h : CMatrix (Basis W₄) (Basis W₄)) (hUh : IsEncoding U_h)
    (a₄ b₄ : Basis W₄) (hab₄ : a₄ ≠ b₄) (δ_neg : ℝ)
    (hclose_neg : ∀ h, ∃ z : ℂ, ‖z‖ = 1 ∧ ‖U_neg h - z • U_h‖ ≤ δ_neg)
    (hδ_neg : δ_neg ≤ 1 / (16 * (Fintype.card (Basis W₄) : ℝ))) :
    let N_eul := numerator g T p.score
    let D_eul := denominator g T
    let d_N := D_eul 1 / 2
    let m := physicalPacketHandleMean
    let S := physicalPacketAnnulusCov
    let N₄ : ℝ := (Fintype.card (Basis W₄) : ℝ)
    let v₄ := populationTest a₄ b₄
    let X_norm₄ : CMatrix (Basis W₄ × Basis W₄) (Basis W₄ × Basis W₄) :=
      (((2 * N₄)⁻¹ : ℝ) : ℂ) • HS.toMatrix v₄
    let Y_norm₄ : CMatrix (Basis W₄ × Basis W₄) (Basis W₄ × Basis W₄) :=
      (((2 * N₄)⁻¹ : ℝ) : ℂ) • HS.toMatrix (moment μ_neg U_neg hU_neg v₄ - haarTwo v₄)
    let ψ_tracked : (Fin 16 × Fin 2) × Fin 2 → ℂ :=
      (((freeBodyUnitary16 ⊗ₖ (1 : CMatrix (Fin 2) (Fin 2))) * physicalPacketSwap16) ⊗ₖ
        (1 : CMatrix (Fin 2) (Fin 2))) *ᵥ canonicalInitialState16
    let ψ_untracked : (Fin 16 × Fin 2) × Fin 2 → ℂ :=
      ((physicalPacketSwap16 * (freeBodyUnitary16 ⊗ₖ (1 : CMatrix (Fin 2) (Fin 2)))) ⊗ₖ
        (1 : CMatrix (Fin 2) (Fin 2))) *ᵥ canonicalInitialState16
    let ρ_body₀ : CMatrix (Fin 8) (Fin 8) :=
      ((1 / 2 : ℝ) : ℂ) • (canonicalIsometryQ0 * canonicalIsometryQ0ᴴ)
    let ρ_rad₀ : CMatrix (Fin 2) (Fin 2) :=
      fun a b => ∑ k : Fin 4, ρ_body₀ ⟨a.val * 4 + k.val, by omega⟩ ⟨b.val * 4 + k.val, by omega⟩
    ∃ (M8_8 M8_N C_quot K : ℝ) (g' T' τ : ℚ) (_ : 0 < g') (_ : 0 < τ)
      (plan : CurrentRootPlan N g' T' τ),
      0 ≤ M8_8 ∧ 0 ≤ M8_N ∧ 0 < d_N ∧ 1 ≤ K ∧ K_src ≤ K ∧
      ∀ {κ : ℝ} (hκ : 0 < κ) (hsrc : K_src ≤ κ), K ≤ κ →
        let μ₁ := PacketCircuit.law (dpp hκ hsrc).μ
        let r₁ : Prior → Fin 8 → ℝ := fun z => weights (N := 8) κ z.1
        let D₁ : Prior → ℝ := (accepts κ g T).indicator (fun _ => (1 : ℝ))
        let N₁ : Prior → ℝ := (accepts κ g T).indicator (fun z => p.score (issued κ z))
        let H_op := spectralBoxEvent (opWeights (N := N) κ)
        let source_op := ((dpp hκ hsrc).μ.comap ((↑) : H_op → Spectrum)).prod
          (vecGaussian (Fin N × (Fin N ⊕ Fin 2)))
        let E_op : Set (H_op × Sample (Fin N) (Fin 2)) :=
          {q | q.2 ∈ formation (opWeights (N := N) κ q.1) g_op T_op}
        let μ₄ := (source_op E_op)⁻¹ • source_op.restrict E_op
        let F₄ : H_op × Sample (Fin N) (Fin 2) → CMatrix (Basis W₄) (Basis W₄) :=
          fun q => opSquareFrameOn eW (opWeights (N := N) κ q.1)
        let B₄ : H_op × Sample (Fin N) (Fin 2) → CMatrix (Basis W₄) (Basis W₄) :=
          fun q => opFormedBasis eW q.2
        let U_0₄ : H_op × Sample (Fin N) (Fin 2) → Matrix.unitaryGroup (Basis W₄) ℂ :=
          fun q => canonicalFullGramUnitaryGroup (F₄ q) (B₄ q)
            (opSquareFrameOn_posDef eW hκ q.1) (opFormedBasis_isUnit eW q.2)
        let digits : H_op × Sample (Fin N) (Fin 2) → CurrentCoord N → ℤ :=
          fun q => encodeCurrentDigits plan.δ (physCurrentR κ q.1) (physCurrentA κ q) (physCurrentS κ q)
        let wordChoice : (CurrentCoord N → ℤ) → Fin k₄ :=
          currentWordFromDigits eW L₄ word₄ plan.c₀ plan.K plan.δ τ
        let D_x : H_op × Sample (Fin N) (Fin 2) → Matrix.unitaryGroup (Basis W₄) ℂ :=
          fun q => nativeGramWordUnitary L₄ word₄ (wordChoice (digits q))
        -- (A) Branch 4: Exact own formation mass, Haar pushforward, physical exposure, strict `< 1/(4 N₄)` diamond
        0 < source_op E_op ∧ source_op E_op ≠ ⊤ ∧ μ₄ E_opᶜ = 0 ∧
        μ₄.map U_0₄ = frameHaar ∧
        (∀ q ∈ E_op,
          B₄ q = Matrix.reindex eW eW (basisBlock q.2) ∧
          canonicalFullGramUnitary (opPhysicalFrameOn eW κ q.1) (B₄ q) =
            canonicalFullGramUnitary (F₄ q) (B₄ q)) ∧
        Measurable (wordChoice ∘ digits) ∧
        momentChannelDiamondDistance μ₄ 2 U_0₄ D_x < 1 / (4 * N₄) ∧
        (∀ (r : ℕ) (X : CMatrix (MomentIndex (Basis W₄) 2 × Fin r) (MomentIndex (Basis W₄) 2 × Fin r)),
          traceNorm X ≤ 1 →
          traceNorm (momentChannelAverage μ₄ 2 D_x X - momentChannelAverage frameHaar 2 id X) <
            1 / (4 * N₄)) ∧
        -- (B) Branch 1: Fubini link & boxed Euler return
        (∫ z, N₁ z ∂μ₁ = ∫ z in accepts κ g T, atTimes κ p δ z ∂μ₁) ∧
        (∫ z, N₁ z ∂μ₁ = ∫ s, N_eul (weights κ s) ∂(dpp hκ hsrc).μ) ∧
        (∫ z, D₁ z ∂μ₁ = μ₁.real (accepts κ g T)) ∧
        (∫ z, D₁ z ∂μ₁ = ∫ s, D_eul (weights κ s) ∂(dpp hκ hsrc).μ) ∧
        d_N / 2 ≤ ∫ ω in spectralBoxEvent r₁, D₁ ω ∂μ₁ ∧
        |(∫ ω in spectralBoxEvent r₁, N₁ ω ∂μ₁) / (∫ ω in spectralBoxEvent r₁, D₁ ω ∂μ₁) -
            N_eul 1 / D_eul 1 - κ ^ (-2 : ℤ) * eulerCoefficient N_eul D_eul m S| ≤
          (C_quot + 1024 * M8_8 / d_N) * κ ^ (-4 : ℤ) ∧
        -- (C) Branch 2: Junction work, controller cost & noncommuting packet clock
        N_clk * Real.pi / (8 * δ_clk) ≤ 2 * (N_clk / (4 * Real.pi)) * ∫ u in (-δ_clk)..0, (θ' u) ^ 2 ∧
        JTFiniteJunctionCost.controllerWork N_clk δ_clk =
          (10 / 7 : ℝ) * (N_clk * Real.pi / (8 * δ_clk)) ∧
        ambientHam16 * packetProj16 ≠ packetProj16 * ambientHam16 ∧
        (fun a b : Fin 2 => ∑ body : Fin 16, ∑ ref : Fin 2,
            ψ_tracked ((body, a), ref) * star (ψ_tracked ((body, b), ref))) =
          Matrix.diagonal ![((7 / 8 : ℝ) : ℂ), ((1 / 8 : ℝ) : ℂ)] ∧
        (fun a b : Fin 2 => ∑ body : Fin 16, ∑ ref : Fin 2,
            ψ_untracked ((body, a), ref) * star (ψ_untracked ((body, b), ref))) =
          Matrix.diagonal ![(1 : ℂ), (0 : ℂ)] ∧
        -- (D) Branch 3: EoW middle-bin isometry, stability & C2 Fredholm separation
        canonicalIsometryQ0ᴴ * canonicalIsometryQ0 = 1 ∧
        ρ_rad₀ = Matrix.diagonal ![((7 / 8 : ℝ) : ℂ), ((1 / 8 : ℝ) : ℂ)] ∧
        (Matrix.trace (ρ_rad₀ * ρ_rad₀)).re = 25 / 32 ∧
        0 < canonicalMiddleBinPStar ∧
        (∀ p : ℝ, (93 / 128 : ℝ) ≤ p → p ≤ 107 / 128 →
          (1 / 8 : ℝ) < p ^ (4 : ℕ) ∧ p ^ (4 : ℕ) < 1 / 2) ∧
        (∀ p : ℝ, p = 1 ∨ p = 1 / 2 → ¬ ((1 / 8 : ℝ) < p ^ (4 : ℕ) ∧ p ^ (4 : ℕ) < 1 / 2)) ∧
        c2FredholmQubit (4 / 7) (291 / 1232) = -17 / 308 ∧
        c2FredholmQubit (4 / 7) (1 / 4) = 0 ∧
        ((2 + 4 * 2 : ℝ) / (8 * 2 + 1) = 10 / 17 ∧ (10 / 17 : ℝ) ≠ 4 / 7) ∧
        -- (E) Branch 4b: Robust negative scrambling witness
        ¬ HSDesign μ_neg U_neg hU_neg (1 / 4) ∧
        traceNorm X_norm₄ = 1 ∧
        1 / (4 * N₄) < traceNorm Y_norm₄ := by
  intro N_eul D_eul d_N m S N₄ v₄ X_norm₄ Y_norm₄ ψ_tracked ψ_untracked ρ_body₀ ρ_rad₀
  obtain ⟨_, K_eul, C_quot, _, hK_eul_1, hK_eul_src, hEul⟩ :=
    euler_native_return bey bg ci hd hg hT p
  obtain ⟨M8_8, hM8_8, hMom8⟩ := canonical_eight_packet_eighth_moment ci
  obtain ⟨M8_N, K_op, g', T', τ, hg', hτ0, plan, hM8_N, hK_op_1, hK_op_src, hK_op_ci,
    _, _, _, _, hOpRet⟩ :=
    exact_current_bin_operational_return ci hN eW hg_op hT_op L₄ word₄ ρ₄ hρ₄ hslack₄ cover₄
  have hD1_pos : 0 < D_eul 1 :=
    (hEul (lt_of_lt_of_le zero_lt_one hK_eul_1) hK_eul_src le_rfl).2.2.1
  have hdN_pos : 0 < d_N := half_pos hD1_pos
  let K : ℝ := max (max K_eul K_op) (512 * M8_8 / d_N)
  have hK_eul_le : K_eul ≤ K := (le_max_left _ _).trans (le_max_left _ _)
  have hK_op_le : K_op ≤ K := (le_max_right _ _).trans (le_max_left _ _)
  have hK_1 : 1 ≤ K := hK_eul_1.trans hK_eul_le
  have hK_src : K_src ≤ K := hK_eul_src.trans hK_eul_le
  refine ⟨M8_8, M8_N, C_quot, K, g', T', τ, hg', hτ0, plan,
    hM8_8, hM8_N, hdN_pos, hK_1, hK_src, fun {κ} hκ hsrc hK => ?_⟩
  intro μ₁ r₁ D₁ N₁ H_op source_op E_op μ₄ F₄ B₄ U_0₄ digits wordChoice D_x
  have hκ1 : 1 ≤ κ := hK_1.trans hK
  have hκ_eul : K_eul ≤ κ := hK_eul_le.trans hK
  have hκ_op : K_op ≤ κ := hK_op_le.trans hK
  have hκ₀ : ci.κ₀ ≤ κ := hK_op_ci.trans hκ_op
  have hthr1 : 512 * M8_8 ≤ d_N * κ ^ (8 : ℕ) :=
    threshold_master_box hdN_pos (max_le hκ1 ((le_max_right _ _).trans hK))
  obtain ⟨_, _, _, hD_floor_raw, hEul_bd⟩ := hEul hκ hsrc hκ_eul
  obtain ⟨hi8, h8_spec⟩ := hMom8 hκ hsrc hκ₀
  obtain ⟨hprob1, hr_meas, hr8_int, h8_prior, hN_int, hD_int, hD_nn, hD_le, hN_le_D,
      hN_at, hN_fub, hD_real, hD_fub⟩ :=
    canonical_eight_packet_prior_fubini (dpp hκ hsrc).μ hκ hg p hi8 h8_spec
  haveI : IsProbabilityMeasure μ₁ := hprob1
  have h1 := jt_continuum_first_euler_box_preserved μ₁ r₁ N₁ D₁ κ M8_8 d_N
    (N_eul 1 / D_eul 1) (eulerCoefficient N_eul D_eul m S) C_quot
    hκ1 hM8_8 hdN_pos hr_meas hr8_int h8_prior hN_int hD_int hD_nn hD_le hN_le_D
    (hD_real.symm ▸ hD_floor_raw) (by rwa [hN_at, hD_real]) hthr1
  have h2a := jt_junction_general_h1_work_lower_bound θ θ' N_clk δ_clk hN_clk hδ_clk
    hθ_left hθ_right hθ_deriv hθ'_cont
  have h2b := canonical_noncommuting_packet_clock_witness
  have h3 := canonical_eow_middle_bin_isometry_and_stability
  have h4b := robust_negative_scrambling_witness μ_neg U_neg hU_neg U_h hUh a₄ b₄ hab₄ δ_neg hclose_neg
  obtain ⟨hpos_op, htop_op, hsupp, hU0_haar, hphys, hpick_m, hdiam, htr⟩ := hOpRet hκ hsrc hκ_op
  exact ⟨hpos_op, htop_op, hsupp, hU0_haar, hphys, hpick_m, hdiam, htr,
    hN_at, hN_fub, hD_real, hD_fub, h1.1, h1.2,
    h2a.2.1, h2a.2.2.1, h2b.2.2.1, h2b.2.2.2.2.2.2.1, h2b.2.2.2.2.2.2.2.2.1,
    h3.1, h3.2.1.1, h3.2.1.2, canonicalMiddleBinPStar_pos,
    fun p hlo hhi => ⟨(h3.2.2.1 p hlo hhi).1, (h3.2.2.1 p hlo hhi).2.1⟩,
    h3.2.2.2.2, by unfold c2FredholmQubit; norm_num, by unfold c2FredholmQubit; norm_num,
    ⟨by norm_num, by norm_num⟩,
    (h4b.2.2.2.2.2 hδ_neg).1, h4b.2.2.2.1, (h4b.2.2.2.2.2 hδ_neg).2.2.2⟩

end SixBirdsBH.Replica.Gravitational.CanonicalCurrent
