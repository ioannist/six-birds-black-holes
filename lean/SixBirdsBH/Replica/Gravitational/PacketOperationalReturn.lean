import SixBirdsBH.Replica.Gravitational.PacketOperationalMoments
import SixBirdsBH.Replica.Gravitational.CanonicalJtSourceReturn
import SixBirdsBH.Replica.Gravitational.JointRowRelabel

/-!
# Operational Haar Exposure, Canonical Boxed-Euler Fubini Bridge, and Master Return

Combines `PacketOperationalFrame`, `PacketOperationalMoments`, `PacketEulerReturn`,
`CanonicalFormedHaar`, and `CanonicalJtSourceReturn` on the single common-tail native-wall
DPP `(dpp hκ hsrc).μ` (`κ ≥ K_src ≥ 1`) while keeping the `1/(4N)` operational packet family
and the `1/(2N)` canonical eight-packet family strictly separate:
1. `operational_packet_box_Haar`: instantiates `CanonicalFormedHaar.operational_box_Haar`
   for the `1/(4N)` operational family (`1024 * M_{8,N} ≤ κ^8`, `2g(N+2) < T`), exporting
   positive finite own formation mass, normalized Haar pushforward, and pointwise physical
   exposure equality with `opPhysicalFrame`.
2. `operational_packet_joint_formed_Haar`: instantiates `CanonicalFormedHaar.joint_formed_Haar`
   retaining arbitrary Borel code-block conditions on the same `(B, C)` draw.
3. `canonical_eight_packet_prior_fubini`: links the indicator representation `(N₁, D₁)` on
   `Prior` / `PacketCircuit.law (dpp hκ hsrc).μ` to the clocked observable `atTimes` and
   spectral `numerator`/`denominator` integrals via `joint_integral` and `joint_mass`, and
   lifts the canonical eight-packet eighth moment `M_{8,8}` across the product prior.
4. `operational_and_canonical_master_return`: discharges all packet-dependent arguments of
   `prop_replica_iv_four_requirements_master_return` (Branch 1 on `Prior` with `d_N = D(1)/2`
   and `512 * M_{8,8} ≤ d_N * κ^8`; Branch 4 on the literal formed operational source on
   `Basis W₄` with `1024 * M_{8,N} ≤ κ^8`) and mechanically applies the unchanged master.
-/

noncomputable section

namespace SixBirdsBH.Replica.Gravitational.PacketOperational

open MeasureTheory Set Filter Real Matrix SixBirdsQGGR
open SixBirdsBH.Replica.Gravitational
open SixBirdsBH.Replica.Gravitational.CanonicalFormationBall
open SixBirdsBH.Replica.Gravitational.CanonicalFormedHaar
open SixBirdsBH.Replica.Gravitational.CanonicalPacketFrame
open SixBirdsBH.Replica.Gravitational.EulerGaussianReceiver
open SixBirdsBH.Replica.Gravitational.EulerRayJets
open SixBirdsBH.Replica.Gravitational.JtDysonAndEnsembleReturn
open SixBirdsBH.Replica.Gravitational.PacketCircuit
open SixBirdsBH.Replica.Gravitational.PacketCircuit.Realized
open SixBirdsBH.Replica.Gravitational.PacketNative
open SixBirdsBH.Replica.Gravitational.PacketBG
open SixBirdsBH.Replica.Gravitational.PacketEuler
open SixBirdsBH.Replica.Gravitational.BohrBeyRigidity
open SixBirdsBH.Replica.Gravitational.BohrThermalEmissionContinuumReturn
open SixBirdsBH.Replica.Scrambling
open SixBirdsBH.Evaporation
open SixBirdsBH.Limits.NativeWordSource
open SixBirdsBH.Closure.SourceIndependence.DesignFailure
open scoped Matrix MatrixOrder ComplexOrder Kronecker ENNReal Topology BigOperators Matrix.Norms.L2Operator

set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 1200

local instance opReturnMatrixMeas (P Q : Type*) : MeasurableSpace (CMatrix P Q) := borel _
local instance opReturnMatrixBorel (P Q : Type*) : BorelSpace (CMatrix P Q) := ⟨rfl⟩

/-! ### Section 1: Operational Haar Return and Formed Operational Basis on `Basis W₄` -/

section OperationalHaar

/-- Totalized basis block matching `basisBlock x` on every formed draw and `1` off invertibility. -/
def opSafeBasis {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
    (x : Sample I K) : CMatrix I I := by
  classical
  exact if IsUnit (basisBlock x) then basisBlock x else 1

theorem opSafeBasis_isUnit {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
    (x : Sample I K) : IsUnit (opSafeBasis x) := by
  classical
  by_cases h : IsUnit (basisBlock x) <;> simp [opSafeBasis, h]

theorem opSafeBasis_measurable {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K] :
    Measurable (opSafeBasis (I := I) (K := K)) := by
  classical
  have hcont : Continuous (basisBlock (I := I) (K := K)) :=
    continuous_matrix fun i j => PiLp.continuous_apply 2 _ (i, Sum.inl j)
  apply Measurable.ite _ hcont.measurable measurable_const
  simp only [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  exact (isClosed_singleton.preimage hcont.matrix_det).measurableSet.compl

theorem opBasis_isUnit_of_formation {I K : Type*} [Fintype I] [DecidableEq I]
    [Fintype K] [DecidableEq K] {r : I → ℝ} (hr : ∀ i, 0 ≤ r i) {g T : ℝ} (hg : 0 < g)
    {x : Sample I K} (hx : x ∈ formation r g T) : IsUnit (basisBlock x) := by
  let A := (basisBlock x)ᴴ * diagonal (fun i => (r i : ℂ)) * basisBlock x
  have h : (A - g • 1).PosSemidef := ((formation_iff_grams r hr x hg.le T).mp hx).1
  have hp : (g • (1 : Matrix I I ℂ)).PosDef := Matrix.PosDef.one.smul hg
  have hu : A.PosDef := by simpa using Matrix.PosDef.posSemidef_add h hp
  exact isUnit_of_mul_isUnit_right hu.isUnit

theorem opSafeBasis_eq_on_formation {I K : Type*} [Fintype I] [DecidableEq I]
    [Fintype K] [DecidableEq K] {r : I → ℝ} (hr : ∀ i, 0 ≤ r i) {g T : ℝ} (hg : 0 < g)
    {x : Sample I K} (hx : x ∈ formation r g T) :
    opSafeBasis x = basisBlock x := by
  classical
  simp [opSafeBasis, opBasis_isUnit_of_formation hr hg hx]

/-- Reindexed invertible operational basis block on `Basis W₄` agreeing literally with
`Matrix.reindex e e (basisBlock x)` on every formed draw. -/
def opFormedBasis {N : ℕ} {I : Type*} [Fintype I] [DecidableEq I] (e : Fin N ≃ I)
    (x : Sample (Fin N) (Fin 2)) : CMatrix I I :=
  Matrix.reindex e e (opSafeBasis x)

theorem opFormedBasis_isUnit {N : ℕ} {I : Type*} [Fintype I] [DecidableEq I] (e : Fin N ≃ I)
    (x : Sample (Fin N) (Fin 2)) : IsUnit (opFormedBasis e x) := by
  rw [Matrix.isUnit_iff_isUnit_det]
  have hdet : (opFormedBasis e x).det = (opSafeBasis x).det := Matrix.det_reindex_self e (opSafeBasis x)
  rw [hdet, ← Matrix.isUnit_iff_isUnit_det]
  exact opSafeBasis_isUnit x

theorem opFormedBasis_measurable {N : ℕ} {I : Type*} [Fintype I] [DecidableEq I] (e : Fin N ≃ I) :
    Measurable (opFormedBasis e) := by
  have hcont : Continuous (fun A : CMatrix (Fin N) (Fin N) => Matrix.reindex e e A) :=
    continuous_matrix fun i j => continuous_id.matrix_elem (e.symm i) (e.symm j)
  exact hcont.measurable.comp opSafeBasis_measurable

theorem opFormedBasis_eq_on_formation {N : ℕ} {I : Type*} [Fintype I] [DecidableEq I] (e : Fin N ≃ I)
    {r : Fin N → ℝ} (hr : ∀ i, 0 ≤ r i) {g T : ℝ} (hg : 0 < g)
    {x : Sample (Fin N) (Fin 2)} (hx : x ∈ formation r g T) :
    opFormedBasis e x = Matrix.reindex e e (basisBlock x) := by
  unfold opFormedBasis
  rw [opSafeBasis_eq_on_formation hr hg hx]

theorem opSquareFrame_posDef {N : ℕ} {κ : ℝ} (hκ : 0 < κ)
    (s : spectralBoxEvent (opWeights (N := N) κ)) :
    ((squareFrame (opWeights (N := N) κ s))ᴴ * squareFrame (opWeights (N := N) κ s)).PosDef :=
  opSquareFrame_gram _ (opWeights_nonneg hκ s) ▸
    Matrix.PosDef.diagonal (fun i => Complex.zero_lt_real.mpr
      (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) (s.property i).1))

theorem opSquareFrameOn_posDef {N : ℕ} {I : Type*} [Fintype I] [DecidableEq I] (e : Fin N ≃ I)
    {κ : ℝ} (hκ : 0 < κ) (s : spectralBoxEvent (opWeights (N := N) κ)) :
    ((opSquareFrameOn e (opWeights (N := N) κ s))ᴴ *
      opSquareFrameOn e (opWeights (N := N) κ s)).PosDef :=
  opSquareFrameOn_gram e _ (opWeights_nonneg hκ s) ▸
    Matrix.PosDef.diagonal (fun i => Complex.zero_lt_real.mpr
      (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) (s.property (e.symm i)).1))

/-- **Operational Box Haar Return (`1/(4N)` Operational Packet Family):**
For any fixed `N ≥ 2`, `0 < g`, `2g(N+2) < T`, establishes the separate threshold `K ≥ ci.κ₀`
with `1024 * M_{8,N} ≤ κ^8`, positive finite own joint formation mass, normalized Haar exposure,
and pointwise physical exposure equality with `opPhysicalFrame`. -/
theorem operational_packet_box_Haar (N : ℕ) (hN : 2 ≤ N)
    {K_src : ℝ} {dpp : ∀ {κ : ℝ} (hκ : 0 < κ), K_src ≤ κ → NativeLimitingDpp κ hκ}
    {rh : ∀ {lam : ℝ} (hl : 0 < lam), WeightedRHFixedEllExpansion lam hl}
    (ci : LimitingContourInterface dpp rh)
    {g T : ℝ} (hg : 0 < g) (hT : 2 * g * ((N : ℝ) + 2) < T) :
    ∃ M8 K : ℝ, 0 ≤ M8 ∧ 1 ≤ K ∧ K_src ≤ K ∧ ci.κ₀ ≤ K ∧
      ∀ {κ : ℝ} (hκ : 0 < κ) (hsrc : K_src ≤ κ), K ≤ κ →
        let r := opWeights (N := N) κ
        let H := spectralBoxEvent r
        let F (s : Spectrum) := squareFrame (r s)
        let source := ((dpp hκ hsrc).μ.comap ((↑) : H → Spectrum)).prod
          (vecGaussian (Fin N × (Fin N ⊕ Fin 2)))
        let E : Set (H × Sample (Fin N) (Fin 2)) := {p | p.2 ∈ formation (r p.1) g T}
        let U := fun p : H × Sample (Fin N) (Fin 2) =>
          exposure (F p.1) (opSquareFrame_posDef hκ p.1) p.2
        1024 * M8 ≤ κ ^ (8 : ℕ) ∧
        0 < source E ∧ source E ≠ ⊤ ∧
        ((source E)⁻¹ • source.restrict E).map U = frameHaar ∧
        (∀ (s : Spectrum) (B : CMatrix (Fin N) (Fin N)),
          canonicalFullGramUnitary (opPhysicalFrame κ s) B =
            canonicalFullGramUnitary (F s) B) := by
  letI : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  obtain ⟨M8, hM8, hmom⟩ := operational_family_eighth_moment N ci
  let K : ℝ := max ci.κ₀ (1024 * M8)
  have h1_ci : 1 ≤ ci.κ₀ := ci.hK_src.trans ci.hκ₀
  refine ⟨M8, K, hM8, h1_ci.trans (le_max_left _ _), ci.hκ₀.trans (le_max_left _ _),
    le_max_left _ _, fun {κ} hκ hsrc hK => ?_⟩
  have hκ₀ : ci.κ₀ ≤ κ := (le_max_left _ _).trans hK
  have hκ8 : 1024 * M8 ≤ κ ^ (8 : ℕ) :=
    threshold_operational_box (max_le (h1_ci.trans hκ₀) ((le_max_right _ _).trans hK))
  obtain ⟨hi, h8⟩ := hmom hκ hsrc hκ₀
  have hT' : 2 * g * (Fintype.card (Fin N ⊕ Fin 2) : ℝ) < T := by
    simpa [Fintype.card_sum, Nat.cast_add] using hT
  have hhaar := operational_box_Haar (dpp hκ hsrc).μ (opWeights (N := N) κ)
    (fun s => squareFrame (opWeights κ s)) (opSquareFrame_measurable κ)
    (opWeights_measurable κ) (fun s => opSquareFrame_gram _ (opWeights_nonneg hκ s))
    (Fin.castLEEmb hN) hκ hg hT' hi h8 hκ8
  exact ⟨hκ8, hhaar.1, hhaar.2.1, hhaar.2.2, fun s B => opPhysicalFrame_exposure_eq_squareFrame hκ s B⟩

/-- **Joint Formed Haar Return with Arbitrary Borel Code-Block Event (`1/(4N)` Operational Family):**
Preserves the exact same `(B, C)` Gaussian draw and spectral event `H' ⊆ spectralBoxEvent`. -/
theorem operational_packet_joint_formed_Haar (N : ℕ)
    {K_src : ℝ} {dpp : ∀ {κ : ℝ} (hκ : 0 < κ), K_src ≤ κ → NativeLimitingDpp κ hκ}
    {κ g T : ℝ} (hκ : 0 < κ) (hsrc : K_src ≤ κ) (hg : 0 < g)
    (H' : Set Spectrum) (hH' : MeasurableSet H')
    (hH'_sub : H' ⊆ spectralBoxEvent (opWeights (N := N) κ))
    (S : Set (CMatrix (Fin N) (Fin 2))) (hS : MeasurableSet S) :
    let r := opWeights (N := N) κ
    let F (s : Spectrum) := squareFrame (r s)
    let hF (s : H') : ((F s)ᴴ * F s).PosDef :=
      opSquareFrame_gram _ (opWeights_nonneg hκ s) ▸
        Matrix.PosDef.diagonal (fun i => Complex.zero_lt_real.mpr
          (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) ((hH'_sub s.property) i).1))
    let source := ((dpp hκ hsrc).μ.comap ((↑) : H' → Spectrum)).prod
      (vecGaussian (Fin N × (Fin N ⊕ Fin 2)))
    let E : Set (H' × Sample (Fin N) (Fin 2)) :=
      {p | p.2 ∈ formation (r p.1) g T ∧ codeBlock p.2 ∈ S}
    let U := fun p : H' × Sample (Fin N) (Fin 2) => exposure (F p.1) (hF p.1) p.2
    ((dpp hκ hsrc).μ.comap ((↑) : H' → Spectrum)).map ((↑) : H' → Spectrum) =
        (dpp hκ hsrc).μ.restrict H' ∧
      (source.restrict E).map U = source E • frameHaar := by
  have hpos : ∀ s ∈ H', ∀ i : Fin N, 0 < opWeights κ s i := fun s hs i =>
    lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) ((hH'_sub hs) i).1
  exact joint_formed_Haar (T := T) (dpp hκ hsrc).μ
    (fun s => squareFrame (opWeights κ s)) (opWeights (N := N) κ)
    (opSquareFrame_measurable κ) (measurable_pi_lambda _ (opWeights_measurable κ))
    (fun s => opSquareFrame_gram _ (opWeights_nonneg hκ s))
    H' hH' hpos hg S hS

end OperationalHaar

/-! ### Section 2: Canonical Eight-Packet Prior Fubini Bridge and Master Return -/

section HaarRelabelTransport

/-- Simultaneous basis reindexing preserves positive semidefiniteness. -/
theorem reindex_posSemidef {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (e : I ≃ J) {A : CMatrix I I} (hA : A.PosSemidef) :
    (Matrix.reindex e e A).PosSemidef :=
  hA.submatrix e.symm

/-- Simultaneous basis reindexing commutes with the positive matrix square root. -/
theorem reindex_cfc_sqrt {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (e : I ≃ J) {A : CMatrix I I} (hA : A.PosSemidef) :
    CFC.sqrt (Matrix.reindex e e A) = Matrix.reindex e e (CFC.sqrt A) := by
  have hA_nn : (0 : CMatrix I I) ≤ A := Matrix.nonneg_iff_posSemidef.mpr hA
  have hs_nn : (0 : CMatrix I I) ≤ CFC.sqrt A := CFC.sqrt_nonneg A
  have hreA_nn : (0 : CMatrix J J) ≤ Matrix.reindex e e A :=
    Matrix.nonneg_iff_posSemidef.mpr (reindex_posSemidef e hA)
  have hres_nn : (0 : CMatrix J J) ≤ Matrix.reindex e e (CFC.sqrt A) :=
    Matrix.nonneg_iff_posSemidef.mpr
      (reindex_posSemidef e (Matrix.nonneg_iff_posSemidef.mp hs_nn))
  refine (CFC.sqrt_eq_iff (Matrix.reindex e e A) (Matrix.reindex e e (CFC.sqrt A))
    hreA_nn hres_nn).mpr ?_
  change (CFC.sqrt A).submatrix e.symm e.symm * (CFC.sqrt A).submatrix e.symm e.symm =
    A.submatrix e.symm e.symm
  rw [Matrix.submatrix_mul_equiv (CFC.sqrt A) (CFC.sqrt A) e.symm e.symm e.symm,
    CFC.sqrt_mul_sqrt_self A hA_nn]

/-- Full canonical Gram unitary exposure commutes with simultaneous basis reindexing. -/
theorem reindex_canonicalFullGramUnitary
    {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (e : I ≃ J) (F B : CMatrix I I) :
    canonicalFullGramUnitary (Matrix.reindex e e F) (Matrix.reindex e e B) =
      Matrix.reindex e e (canonicalFullGramUnitary F B) := by
  have hmul : ∀ X Y : CMatrix I I,
      Matrix.reindex e e X * Matrix.reindex e e Y = Matrix.reindex e e (X * Y) := fun X Y =>
    Matrix.submatrix_mul_equiv X Y e.symm e.symm e.symm
  have hct : ∀ X : CMatrix I I, (Matrix.reindex e e X)ᴴ = Matrix.reindex e e Xᴴ := fun X =>
    (Matrix.conjTranspose_submatrix X e.symm e.symm).symm
  unfold canonicalFullGramUnitary
  dsimp only
  rw [hmul F B, hct (F * B), hmul (F * B)ᴴ (F * B), hmul (F * B)ᴴ F, hct F, hmul Fᴴ F,
    reindex_cfc_sqrt e (Matrix.posSemidef_conjTranspose_mul_self (F * B)),
    reindex_cfc_sqrt e (Matrix.posSemidef_conjTranspose_mul_self F),
    Matrix.inv_reindex, Matrix.inv_reindex,
    hmul, hmul]

/-- The reindexed diagonal operational square frame equals simultaneous reindexing of `squareFrame`. -/
theorem opSquareFrameOn_eq_reindex {N : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (e : Fin N ≃ I) (r : Fin N → ℝ) :
    opSquareFrameOn e r = Matrix.reindex e e (squareFrame r) := by
  ext a b
  simp [opSquareFrameOn, squareFrame, Matrix.reindex_apply, Matrix.submatrix_apply,
    Matrix.diagonal_apply, e.symm.injective.eq_iff]

/-- Pointwise commuting identity between the reindexed master exposure unitary on `I`
and the relabeled `Fin N` operational exposure unitary via `Joint.labelU e.symm`. -/
theorem opExposureOn_eq_labelU {N : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (e : Fin N ≃ I) {κ : ℝ} (hκ : 0 < κ)
    (q : spectralBoxEvent (opWeights (N := N) κ) × Sample (Fin N) (Fin 2)) :
    canonicalFullGramUnitaryGroup
        (opSquareFrameOn e (opWeights (N := N) κ q.1)) (opFormedBasis e q.2)
        (opSquareFrameOn_posDef e hκ q.1) (opFormedBasis_isUnit e q.2) =
      SixBirdsBH.Replica.Gravitational.Joint.labelU e.symm
        (exposure (squareFrame (opWeights (N := N) κ q.1))
          (opSquareFrame_posDef hκ q.1) q.2) := by
  apply Subtype.ext
  change canonicalFullGramUnitary (opSquareFrameOn e (opWeights (N := N) κ q.1)) (opFormedBasis e q.2) =
    (exposure (squareFrame (opWeights (N := N) κ q.1))
      (opSquareFrame_posDef hκ q.1) q.2).val.submatrix e.symm e.symm
  rw [opSquareFrameOn_eq_reindex,
    show opFormedBasis e q.2 = Matrix.reindex e e (opSafeBasis q.2) from rfl,
    reindex_canonicalFullGramUnitary]
  rfl

/-- Measurability of the `Fin N` operational exposure map on the boxed spectral-Gaussian space. -/
theorem opExposure_measurable {N : ℕ} {κ : ℝ} (hκ : 0 < κ) :
    Measurable (fun q : spectralBoxEvent (opWeights (N := N) κ) × Sample (Fin N) (Fin 2) =>
      exposure (squareFrame (opWeights (N := N) κ q.1)) (opSquareFrame_posDef hκ q.1) q.2) :=
  canonicalFullGramUnitaryGroup_measurable
    (fun q : spectralBoxEvent (opWeights (N := N) κ) × Sample (Fin N) (Fin 2) =>
      squareFrame (opWeights (N := N) κ q.1))
    (fun q : spectralBoxEvent (opWeights (N := N) κ) × Sample (Fin N) (Fin 2) =>
      opSafeBasis q.2)
    ((opSquareFrame_measurable κ).comp (measurable_subtype_coe.comp measurable_fst))
    (opSafeBasis_measurable.comp measurable_snd)
    (fun q => opSquareFrame_posDef hκ q.1)
    (fun q => opSafeBasis_isUnit q.2)

/-- Transporting the boxed-and-formed Haar pushforward from `Fin N` to `I` along `e : Fin N ≃ I`. -/
theorem opExposureOn_map_eq_frameHaar {N : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (e : Fin N ≃ I) {κ : ℝ} (hκ : 0 < κ)
    (μ : Measure (spectralBoxEvent (opWeights (N := N) κ) × Sample (Fin N) (Fin 2)))
    (hhaar : μ.map (fun q : spectralBoxEvent (opWeights (N := N) κ) × Sample (Fin N) (Fin 2) =>
      exposure (squareFrame (opWeights (N := N) κ q.1)) (opSquareFrame_posDef hκ q.1) q.2) =
      frameHaar) :
    μ.map (fun q : spectralBoxEvent (opWeights (N := N) κ) × Sample (Fin N) (Fin 2) =>
      canonicalFullGramUnitaryGroup
        (opSquareFrameOn e (opWeights (N := N) κ q.1)) (opFormedBasis e q.2)
        (opSquareFrameOn_posDef e hκ q.1) (opFormedBasis_isUnit e q.2)) =
      frameHaar := by
  have hfun :
      (fun q : spectralBoxEvent (opWeights (N := N) κ) × Sample (Fin N) (Fin 2) =>
        canonicalFullGramUnitaryGroup
          (opSquareFrameOn e (opWeights (N := N) κ q.1)) (opFormedBasis e q.2)
          (opSquareFrameOn_posDef e hκ q.1) (opFormedBasis_isUnit e q.2)) =
      SixBirdsBH.Replica.Gravitational.Joint.labelU e.symm ∘
        (fun q : spectralBoxEvent (opWeights (N := N) κ) × Sample (Fin N) (Fin 2) =>
          exposure (squareFrame (opWeights (N := N) κ q.1)) (opSquareFrame_posDef hκ q.1) q.2) :=
    funext (opExposureOn_eq_labelU e hκ)
  rw [hfun, ← Measure.map_map (SixBirdsBH.Replica.Gravitational.Joint.cont_label e.symm).measurable
    (opExposure_measurable hκ), hhaar,
    (SixBirdsBH.Replica.Gravitational.Joint.label_preserves e.symm).map_eq]

private theorem continuous_opMomentUnitary {I : Type*} [Fintype I] [DecidableEq I] (ν : ℕ) :
    Continuous (fun U : Matrix.unitaryGroup I ℂ => (momentUnitary U ν).val) := by
  induction ν with
  | zero => exact continuous_const
  | succ ν ih =>
    apply continuous_matrix
    intro p q
    exact (continuous_subtype_val.matrix_elem p.1 q.1).mul (ih.matrix_elem p.2 q.2)

private theorem continuous_opMomentConjugation {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] (ν : ℕ)
    (X : CMatrix (MomentIndex I ν × J) (MomentIndex I ν × J)) :
    Continuous (fun U : Matrix.unitaryGroup I ℂ => momentConjugation ν U X) := by
  have h : Continuous (fun U : Matrix.unitaryGroup I ℂ =>
      (momentUnitary U ν).val ⊗ₖ (1 : CMatrix J J)) := by
    apply continuous_matrix
    intro p q
    exact ((continuous_opMomentUnitary ν).matrix_elem p.1 q.1).mul continuous_const
  exact (h.mul continuous_const).mul h.matrix_conjTranspose

/-- Any measurable unitary random variable whose pushforward is normalized Haar has the literal
Haar moment-channel average on every finite reference system and test matrix. -/
theorem momentChannelAverage_eq_haar_of_map_eq_frameHaar
    {Ω I J : Type*} [MeasurableSpace Ω] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {μ : Measure Ω} {U : Ω → Matrix.unitaryGroup I ℂ}
    (hU : Measurable U) (hmap : μ.map U = frameHaar)
    (ν : ℕ) (X : CMatrix (MomentIndex I ν × J) (MomentIndex I ν × J)) :
    momentChannelAverage μ ν U X = momentChannelAverage frameHaar ν id X := by
  unfold momentChannelAverage
  simp only [id_eq]
  rw [← hmap, integral_map hU.aemeasurable
    (continuous_opMomentConjugation ν X).aestronglyMeasurable]

end HaarRelabelTransport

section MasterReturn

/-- **Product-Prior Fubini & Eighth-Moment Bridge (`Ω₁ = Prior`, `μ₁ = PacketCircuit.law μ_κ`):**
Links the indicator representation `(N₁, D₁)` on `Prior` to the clocked observable `atTimes`,
the spectral `numerator`/`denominator` integrals via `joint_integral`/`joint_mass`, and the
lifted canonical eight-packet eighth moment `M_{8,8}`. -/
theorem canonical_eight_packet_prior_fubini
    (μ : Measure Spectrum) [IsProbabilityMeasure μ]
    {κ g T δ M8 : ℝ} (hκ : 0 < κ) (hg : 0 < g) (p : Program)
    (hi : Integrable (fun s => ∑ i : Fin 8, (weights (N := 8) κ s i - 1) ^ (8 : ℕ)) μ)
    (h8 : ∫ s, (∑ i : Fin 8, (weights (N := 8) κ s i - 1) ^ (8 : ℕ)) ∂μ ≤ M8 * κ ^ (-8 : ℤ)) :
    let μ₁ := PacketCircuit.law μ
    let r₁ : Prior → Fin 8 → ℝ := fun z => weights (N := 8) κ z.1
    let D₁ : Prior → ℝ := (accepts κ g T).indicator (fun _ => (1 : ℝ))
    let N₁ : Prior → ℝ := (accepts κ g T).indicator (fun z => p.score (issued κ z))
    IsProbabilityMeasure μ₁ ∧
    (∀ i : Fin 8, Measurable (fun z : Prior => r₁ z i)) ∧
    Integrable (fun z : Prior => ∑ i : Fin 8, (r₁ z i - 1) ^ (8 : ℕ)) μ₁ ∧
    (∫ z, (∑ i : Fin 8, (r₁ z i - 1) ^ (8 : ℕ)) ∂μ₁ ≤ M8 * κ ^ (-8 : ℤ)) ∧
    Integrable N₁ μ₁ ∧ Integrable D₁ μ₁ ∧
    (∀ z, 0 ≤ D₁ z) ∧ (∀ z, D₁ z ≤ 1) ∧ (∀ z, |N₁ z| ≤ D₁ z) ∧
    (∫ z, N₁ z ∂μ₁ = ∫ z in accepts κ g T, atTimes κ p δ z ∂μ₁) ∧
    (∫ z, N₁ z ∂μ₁ = ∫ s, numerator g T p.score (weights κ s) ∂μ) ∧
    (∫ z, D₁ z ∂μ₁ = μ₁.real (accepts κ g T)) ∧
    (∫ z, D₁ z ∂μ₁ = ∫ s, denominator g T (weights κ s) ∂μ) := by
  intro μ₁ r₁ D₁ N₁
  letI : IsProbabilityMeasure (vecGaussian (Rows × Cols)) := isProbabilityMeasure_vecGaussian _
  have hprob : IsProbabilityMeasure μ₁ := by unfold μ₁ PacketCircuit.law; infer_instance
  obtain ⟨hi_meas, ha_meas⟩ := common_measurable κ g T
  obtain ⟨hscore_m, hscore_bd⟩ := score_bound p
  have hr8_int : Integrable (fun z : Prior => ∑ i : Fin 8, (r₁ z i - 1) ^ (8 : ℕ)) μ₁ :=
    hi.comp_fst (ν := vecGaussian (Rows × Cols))
  have hr8_eq : ∫ z, (∑ i : Fin 8, (r₁ z i - 1) ^ (8 : ℕ)) ∂μ₁ =
      ∫ s, (∑ i : Fin 8, (weights (N := 8) κ s i - 1) ^ (8 : ℕ)) ∂μ := by
    change ∫ z, (fun s => ∑ i : Fin 8, (weights (N := 8) κ s i - 1) ^ (8 : ℕ)) z.1
      ∂(μ.prod (vecGaussian (Rows × Cols))) = _
    rw [integral_prod _ hr8_int]
    simp only [r₁, integral_const, probReal_univ, one_smul]
  have hN_base : Integrable (fun z : Prior => p.score (issued κ z)) μ₁ :=
    Integrable.of_bound (hscore_m.comp hi_meas).aestronglyMeasurable 1
      (ae_of_all _ fun z => by simpa [Real.norm_eq_abs] using hscore_bd (issued κ z))
  have hN_int : Integrable N₁ μ₁ := hN_base.indicator ha_meas
  have hD_int : Integrable D₁ μ₁ := (integrable_const (1 : ℝ)).indicator ha_meas
  have hN_eq_set : ∫ z, N₁ z ∂μ₁ = ∫ z in accepts κ g T, p.score (issued κ z) ∂μ₁ :=
    integral_indicator ha_meas
  have hN_eq_at : ∫ z, N₁ z ∂μ₁ = ∫ z in accepts κ g T, atTimes κ p δ z ∂μ₁ := by
    rw [hN_eq_set, physical_numerator hκ hg T p δ μ]
    exact (setIntegral_congr_fun ha_meas (pointwise hκ hg p)).symm
  have hN_eq_fub : ∫ z, N₁ z ∂μ₁ = ∫ s, numerator g T p.score (weights κ s) ∂μ :=
    hN_eq_set.trans (joint_integral μ κ g T p.score hscore_m hscore_bd)
  have hD_eq_real : ∫ z, D₁ z ∂μ₁ = μ₁.real (accepts κ g T) := integral_indicator_one ha_meas
  have hD_eq_fub : ∫ z, D₁ z ∂μ₁ = ∫ s, denominator g T (weights κ s) ∂μ :=
    hD_eq_real.trans (joint_mass μ κ g T)
  refine ⟨hprob, fun i => (weights_measurable κ i).comp measurable_fst, hr8_int,
    hr8_eq.le.trans h8, hN_int, hD_int,
    fun z => by by_cases hz : z ∈ accepts κ g T <;> simp [D₁, hz],
    fun z => by by_cases hz : z ∈ accepts κ g T <;> simp [D₁, hz],
    fun z => by by_cases hz : z ∈ accepts κ g T <;> simp [N₁, D₁, hz, hscore_bd (issued κ z)],
    hN_eq_at, hN_eq_fub, hD_eq_real, hD_eq_fub⟩

/-- **Joint Operational Haar + Canonical Boxed-Euler Master Specialization:**
Discharges all packet-dependent arguments of `prop_replica_iv_four_requirements_master_return`
on the single common-tail native-wall DPP `(dpp hκ hsrc).μ` (`1 ≤ K_src ≤ K`):
- Branch 1 uses the `1/(2N)` canonical eight-packet family (`M_{8,8}`, `d_N = D(1)/2`,
  `512 * M_{8,8} ≤ d_N * κ^8`) on `Ω₁ = Prior`, `μ₁ = PacketCircuit.law (dpp hκ hsrc).μ`;
- Branch 4 uses the separate `1/(4N)` formed operational source (`M_{8,N}`, `1024 * M_{8,N} ≤ κ^8`,
  `2 * g_op * (N + 2) < T_op`) on `Ω₄ = H_op × Sample (Fin N) (Fin 2)` with its own normalizing mass
  and pointwise physical exposure identification, mechanically invoking the unchanged master. -/
theorem operational_and_canonical_master_return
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
    -- Branch 4 literal `1/(4N)` operational packet inputs & non-packet realizer/negative inputs
    {N : ℕ} (hN : 2 ≤ N) {W₄ H₄ : Type*} [Fintype W₄] [DecidableEq W₄] [Fintype H₄] [DecidableEq H₄]
    (eW : Fin N ≃ Basis W₄) {g_op T_op : ℝ} (hg_op : 0 < g_op) (hT_op : 2 * g_op * ((N : ℝ) + 2) < T_op)
    {k₄ : ℕ} (L₄ : Fin k₄ → ℕ) (word₄ : (i : Fin k₄) → NativeWord W₄ (L₄ i))
    (ρ₄ : ℝ) (hρ₄ : 0 < ρ₄) (hslack₄ : ρ₄ < 1 / (16 * (Fintype.card (Basis W₄) : ℝ)))
    (cover₄ : ∀ U : {U : CMatrix (Basis W₄) (Basis W₄) // IsEncoding U},
      ∃ i, ∃ z : ℂ, ‖z‖ = 1 ∧ ‖nativeWordMatrix (word₄ i) - z • U.val‖ < ρ₄)
    (U_hat₄ : ∀ κ : ℝ, (spectralBoxEvent (opWeights (N := N) κ) × Sample (Fin N) (Fin 2)) →
      Matrix.unitaryGroup (Basis W₄) ℂ)
    (hUhat₄ : ∀ κ : ℝ, Measurable (U_hat₄ κ))
    (G₄ : ∀ κ : ℝ, Set (spectralBoxEvent (opWeights (N := N) κ) × Sample (Fin N) (Fin 2)))
    (hG₄ : ∀ κ : ℝ, MeasurableSet (G₄ κ))
    (p_cal : ℝ) (hp_cal_budget : p_cal ≤ (3 / 2 : ℝ) * (1 / (16 * (Fintype.card (Basis W₄) : ℝ)) - ρ₄))
    (hcal₄ : ∀ κ : ℝ, ∀ ω ∈ G₄ κ, ∃ z : ℂ, ‖z‖ = 1 ∧
      ‖(U_hat₄ κ ω).val - z • canonicalFullGramUnitary
          (opSquareFrameOn eW (opWeights (N := N) κ ω.1)) (opFormedBasis eW ω.2)‖ ≤
        (1 / (16 * (Fintype.card (Basis W₄) : ℝ)) - ρ₄) / 4)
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
    ∃ M8_8 M8_N C_quot K : ℝ, 0 ≤ M8_8 ∧ 0 ≤ M8_N ∧ 0 < d_N ∧ 1 ≤ K ∧ K_src ≤ K ∧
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
        ((μ₄ (G₄ κ)ᶜ).toReal ≤ p_cal) →
        -- (A) Exact own formation mass, support on E_op, operational and master-carrier Haar pushforward,
        --     literal Haar moment-channel identification, and pointwise physical exposure
        0 < source_op E_op ∧ source_op E_op ≠ ⊤ ∧ μ₄ E_opᶜ = 0 ∧
        μ₄.map (fun q : H_op × Sample (Fin N) (Fin 2) =>
          exposure (squareFrame (opWeights (N := N) κ q.1)) (opSquareFrame_posDef hκ q.1) q.2) = frameHaar ∧
        (∀ q : H_op × Sample (Fin N) (Fin 2),
          U_0₄ q = SixBirdsBH.Replica.Gravitational.Joint.labelU eW.symm
            (exposure (squareFrame (opWeights (N := N) κ q.1)) (opSquareFrame_posDef hκ q.1) q.2)) ∧
        μ₄.map U_0₄ = frameHaar ∧
        (∀ (r : ℕ) (X : CMatrix (MomentIndex (Basis W₄) 2 × Fin r) (MomentIndex (Basis W₄) 2 × Fin r)),
          momentChannelAverage μ₄ 2 U_0₄ X = momentChannelAverage frameHaar 2 id X) ∧
        (∀ q ∈ E_op,
          B₄ q = Matrix.reindex eW eW (basisBlock q.2) ∧
          canonicalFullGramUnitary (opPhysicalFrameOn eW κ q.1) (B₄ q) =
            canonicalFullGramUnitary (F₄ q) (B₄ q)) ∧
        -- (B) Branch 1 Fubini OWN link & boxed Euler return from unchanged master
        (∫ z, N₁ z ∂μ₁ = ∫ z in accepts κ g T, atTimes κ p δ z ∂μ₁) ∧
        (∫ z, N₁ z ∂μ₁ = ∫ s, N_eul (weights κ s) ∂(dpp hκ hsrc).μ) ∧
        (∫ z, D₁ z ∂μ₁ = μ₁.real (accepts κ g T)) ∧
        (∫ z, D₁ z ∂μ₁ = ∫ s, D_eul (weights κ s) ∂(dpp hκ hsrc).μ) ∧
        d_N / 2 ≤ ∫ ω in spectralBoxEvent r₁, D₁ ω ∂μ₁ ∧
        |(∫ ω in spectralBoxEvent r₁, N₁ ω ∂μ₁) / (∫ ω in spectralBoxEvent r₁, D₁ ω ∂μ₁) -
            N_eul 1 / D_eul 1 - κ ^ (-2 : ℤ) * eulerCoefficient N_eul D_eul m S| ≤
          (C_quot + 1024 * M8_8 / d_N) * κ ^ (-4 : ℤ) ∧
        -- (C) Branch 4 native-word realizer & robust negative witness from unchanged master
        (∃ choice : Matrix.unitaryGroup (Basis W₄) ℂ → Fin k₄,
          Measurable choice ∧
          (∀ U V {z : ℂ}, ‖z‖ = 1 → V.val = z • U.val → choice V = choice U) ∧
          momentChannelDiamondDistance μ₄ 2 U_0₄
            (nativeGramWordUnitary L₄ word₄ ∘ choice ∘ U_hat₄ κ) ≤ 1 / (4 * N₄)) ∧
        ¬ HSDesign μ_neg U_neg hU_neg (1 / 4) ∧
        traceNorm X_norm₄ = 1 ∧
        1 / (4 * N₄) < traceNorm Y_norm₄ := by
  intro N_eul D_eul d_N m S N₄ v₄ X_norm₄ Y_norm₄
  obtain ⟨R₀, K_eul, C_quot, _, hK_eul_1, hK_eul_src, hEul⟩ :=
    euler_native_return bey bg ci hd hg hT p
  obtain ⟨M8_8, hM8_8, hMom8⟩ := canonical_eight_packet_eighth_moment ci
  obtain ⟨M8_N, K_op, hM8_N, hK_op_1, hK_op_src, hK_op_ci, hOp⟩ :=
    operational_packet_box_Haar N hN ci hg_op hT_op
  have hD1_pos : 0 < D_eul 1 :=
    (hEul (lt_of_lt_of_le zero_lt_one hK_eul_1) hK_eul_src le_rfl).2.2.1
  have hdN_pos : 0 < d_N := half_pos hD1_pos
  let K : ℝ := max (max K_eul K_op) (512 * M8_8 / d_N)
  have hK_eul_le : K_eul ≤ K := (le_max_left _ _).trans (le_max_left _ _)
  have hK_op_le : K_op ≤ K := (le_max_right _ _).trans (le_max_left _ _)
  have hK_1 : 1 ≤ K := hK_eul_1.trans hK_eul_le
  have hK_src : K_src ≤ K := hK_eul_src.trans hK_eul_le
  refine ⟨M8_8, M8_N, C_quot, K, hM8_8, hM8_N, hdN_pos, hK_1, hK_src,
    fun {κ} hκ hsrc hK => ?_⟩
  intro μ₁ r₁ D₁ N₁ H_op source_op E_op μ₄ F₄ B₄ U_0₄ hp_cal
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
  obtain ⟨_, hpos_op, htop_op, hhaar_op, _⟩ := hOp hκ hsrc hκ_op
  have hprob4 : IsProbabilityMeasure μ₄ :=
    ⟨by
      change ((source_op E_op)⁻¹ • source_op.restrict E_op) Set.univ = 1
      rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
      exact ENNReal.inv_mul_cancel hpos_op.ne' htop_op⟩
  haveI : IsProbabilityMeasure μ₄ := hprob4
  have hF₄_m : Measurable F₄ :=
    (opSquareFrameOn_measurable eW κ).comp (measurable_subtype_coe.comp measurable_fst)
  have hB₄_m : Measurable B₄ := (opFormedBasis_measurable eW).comp measurable_snd
  have hmaster := prop_replica_iv_four_requirements_master_return
    μ₁ r₁ N₁ D₁ κ M8_8 d_N (N_eul 1 / D_eul 1) (eulerCoefficient N_eul D_eul m S) C_quot
    hκ1 hM8_8 hdN_pos hr_meas hr8_int h8_prior hN_int hD_int hD_nn hD_le hN_le_D
    (hD_real.symm ▸ hD_floor_raw)
    (by rwa [hN_at, hD_real])
    hthr1
    θ θ' N_clk δ_clk hN_clk hδ_clk hθ_left hθ_right hθ_deriv hθ'_cont
    μ₄ F₄ B₄ hF₄_m hB₄_m (fun q => opSquareFrameOn_posDef eW hκ q.1) (fun q => opFormedBasis_isUnit eW q.2)
    L₄ word₄ ρ₄ hρ₄ hslack₄ cover₄ (U_hat₄ κ) (hUhat₄ κ) (G₄ κ) (hG₄ κ)
    p_cal hp_cal hp_cal_budget (hcal₄ κ)
    μ_neg U_neg hU_neg U_h hUh a₄ b₄ hab₄ δ_neg hclose_neg hδ_neg
  have hE_op_meas : MeasurableSet E_op :=
    (((measurable_pi_lambda _ (opWeights_measurable κ)).comp
      (measurable_subtype_coe.comp measurable_fst)).prodMk
      measurable_snd) (formation_closed g_op T_op).measurableSet
  have hU0_haar : μ₄.map U_0₄ = frameHaar := opExposureOn_map_eq_frameHaar eW hκ μ₄ hhaar_op
  have hU0_meas : Measurable U_0₄ :=
    canonicalFullGramUnitaryGroup_measurable F₄ B₄ hF₄_m hB₄_m
      (fun q => opSquareFrameOn_posDef eW hκ q.1) (fun q => opFormedBasis_isUnit eW q.2)
  refine ⟨hpos_op, htop_op,
    by
      rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply' hE_op_meas,
        Set.compl_inter_self, measure_empty, mul_zero],
    hhaar_op, fun q => opExposureOn_eq_labelU eW hκ q, hU0_haar,
    fun r X => momentChannelAverage_eq_haar_of_map_eq_frameHaar hU0_meas hU0_haar 2 X,
    fun q hq =>
      ⟨opFormedBasis_eq_on_formation eW (opWeights_nonneg hκ q.1) hg_op hq,
       opPhysicalFrameOn_exposure_eq_squareFrameOn eW hκ q.1 (B₄ q)⟩,
    hN_at, hN_fub, hD_real, hD_fub,
    hmaster.1.1, hmaster.1.2,
    hmaster.2.2.2.1, hmaster.2.2.2.2.1, hmaster.2.2.2.2.2.1, hmaster.2.2.2.2.2.2⟩

end MasterReturn

end SixBirdsBH.Replica.Gravitational.PacketOperational
