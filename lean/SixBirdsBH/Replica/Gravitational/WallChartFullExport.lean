import SixBirdsBH.Replica.Gravitational.WallChartFullPackage
import SixBirdsBH.Replica.Gravitational.WallOrbitReturn
import SixBirdsBH.Replica.Gravitational.WallDriftReturn

/-!
# M4B.3b-R Terminal Export: Cell Comparison, Bochner `C²`/Fubini, and Full Physical Response

Completes M4B.3b-R (4+1 layout):
1. `anchor_vs_slotRep_tuple_elim`: removes `offDiagMat` (`D^{-1/2} polyWallR^{4h}`), moves
   `γ → slotRep` (`J^{-2/3}`, no exponential head factor), and cancels `V` at frozen `slotRep`.
2. `m4b3br_full_physical_response_package` & `m4b3br_selected_physical_response_package`:
   dominated Bochner `C²` differentiation using uniform `maj0`, raw-dependent `Integrable` + Fubini,
   `δ₀ = 1/4` for `δ`-independent `(r_phys, C_phys, I_s, C_B)` and strictly head-independent Hessian,
   target translation under `D⁻² ‖c_target i‖ → 0`, direct comparison to `physMeanMap`, two-regime
   `B_good`/`B_all` ceiling, separate uncentered/centered budgets, and arbitrary `δ ∈ (0, 1/2)`
   sensitivity + growing-head whitened operator decorrelation.
-/

noncomputable section

namespace SixBirdsBH.Replica.Gravitational.WallChart

open Classical Matrix Filter MeasureTheory MeasureTheory.Measure Set Real ProbabilityTheory
open SixBirdsBH.Replica.Scrambling SixBirdsBH.Replica.Gravitational
open SixBirdsBH.Replica.Gravitational.WallInverse WallFactory WallCoarse
open BohrSpectralQuantiles BohrBeyEquilibrium BohrThermalEmissionContinuumReturn
open scoped BigOperators ENNReal NNReal Topology ComplexConjugate Matrix Matrix.Norms.L2Operator

set_option maxHeartbeats 6000000

local instance {I : Type*} : MeasurableSpace (Matrix I I ℂ) := borel _
local instance {I : Type*} : BorelSpace (Matrix I I ℂ) := ⟨rfl⟩
local instance {I : Type*} [Fintype I] [DecidableEq I] : CompactSpace (Matrix.unitaryGroup I ℂ) := matrixUnitary_compact
local instance {I : Type*} [Fintype I] [DecidableEq I] : IsProbabilityMeasure (frameHaar (I := I)) := isProbabilityMeasure_frameHaar
local instance {D : ℕ} : MeasurableSpace (Equiv.Perm (Fin D)) := ⊤
local instance {D : ℕ} : MeasurableSingletonClass (Equiv.Perm (Fin D)) := ⟨fun _ => trivial⟩
local instance {s h : ℕ} : MeasurableSpace (HsHead s h) := borel _
local instance {s h : ℕ} : BorelSpace (HsHead s h) := ⟨rfl⟩
local instance {s h : ℕ} : MeasurableSpace (HsOp s h) := borel _
local instance {s h : ℕ} : BorelSpace (HsOp s h) := ⟨rfl⟩
local instance {s h : ℕ} : MeasurableSpace (HsHead s h →L[ℝ] HsOp s h) := borel _
local instance {s h : ℕ} : BorelSpace (HsHead s h →L[ℝ] HsOp s h) := ⟨rfl⟩
private abbrev instContinuousENormExpOp2 {s h : ℕ} : ContinuousENorm (HsHead s h →L[ℝ] HsOp s h) :=
  @SeminormedAddGroup.toContinuousENorm (HsHead s h →L[ℝ] HsOp s h) _
attribute [local instance] instContinuousENormExpOp2

/-! ### Section 1: Measurability, Bochner Layer, Jensen `√`, Combinator, and `anchor_vs_slotRep` -/

private theorem aesm_of_hasFDerivAt {Ω E F : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [SecondCountableTopology F]
    {f : Ω → E → F} {f' : Ω → (E →L[ℝ] F)} {x₀ : E}
    (hf : ∀ᶠ x in 𝓝 x₀, AEStronglyMeasurable (fun ω => f ω x) μ) (hd : ∀ᵐ ω ∂μ, HasFDerivAt (f ω) (f' ω) x₀) :
    AEStronglyMeasurable f' μ := by
  let b := Module.finBasis ℝ E
  have hcoord (j : Fin (Module.finrank ℝ E)) : AEStronglyMeasurable (fun ω => f' ω (b j)) μ := by
    let p (n : ℕ) : E := x₀ + ((n : ℝ) + 1)⁻¹ • b j
    let g (n : ℕ) (ω : Ω) : F := if AEStronglyMeasurable (fun ω => f ω (p n)) μ then ((n : ℝ) + 1) • (f ω (p n) - f ω x₀) else 0
    have hinv : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
        (Eventually.of_forall fun n => ne_of_gt (by positivity))
    have hp_lim : Tendsto p atTop (𝓝 x₀) := by
      simpa [p] using tendsto_const_nhds.add ((tendsto_nhds_of_tendsto_nhdsWithin hinv).smul_const (b j))
    have hgm n : AEStronglyMeasurable (g n) μ := by
      dsimp only [g]; split_ifs with hn; exact (hn.sub hf.self_of_nhds).const_smul _; exact aestronglyMeasurable_const
    refine aestronglyMeasurable_of_tendsto_ae atTop hgm (hd.mono fun ω hω => ?_)
    have hline : HasDerivAt (fun t : ℝ => x₀ + t • b j) (b j) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (b j)).const_add x₀
    have hcomp := (hasDerivAt_iff_tendsto_slope_zero.mp
      ((by simpa [zero_smul, add_zero] using hω : HasFDerivAt (f ω) (f' ω) (x₀ + (0 : ℝ) • b j)).comp_hasDerivAt 0 hline)).comp hinv
    refine hcomp.congr' ((hp_lim.eventually hf).mono fun n hn => ?_)
    simp only [Function.comp_apply, g, if_pos hn, p, slope_def_module, inv_inv, add_zero, zero_add, zero_smul]
  have hsum : f' = fun ω => ∑ j, ContinuousLinearMap.smulRight (b.coord j).toContinuousLinearMap (f' ω (b j)) := by
    funext ω; ext v; simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smulRight_apply,
      LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply, ← map_smul, ← _root_.map_sum, b.sum_repr]
  rw [hsum]; exact Finset.aestronglyMeasurable_fun_sum _ fun j _ =>
    (ContinuousLinearMap.smulRightL ℝ E F (b.coord j).toContinuousLinearMap).continuous.comp_aestronglyMeasurable (hcoord j)

private theorem integrable_op2_of_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {s h : ℕ} {f : Ω → HsHead s h →L[ℝ] HsOp s h} {g : Ω → ℝ}
    (hf : AEStronglyMeasurable f μ) (hg : Integrable g μ) (hfg : ∀ᵐ ω ∂μ, ‖f ω‖ ≤ g ω) :
    Integrable f μ := by
  refine ⟨hf, lt_of_le_of_lt (lintegral_mono_ae (hfg.mono fun ω h => ?_)) hg.2⟩
  calc ‖f ω‖ₑ = ENNReal.ofReal ‖f ω‖ := (ofReal_norm_eq_enorm (f ω)).symm
    _ ≤ ENNReal.ofReal (g ω) := ENNReal.ofReal_le_ofReal h
    _ ≤ ENNReal.ofReal ‖g ω‖ := ENNReal.ofReal_le_ofReal (le_abs_self _)
    _ = ‖g ω‖ₑ := ofReal_norm_eq_enorm (g ω)

private theorem c2_integral_layer {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {s h : ℕ}
    {g0 : Ω → HsHead s h → HsHead s h} {g1 : Ω → HsHead s h → HsOp s h} {g2 : Ω → HsHead s h → (HsHead s h →L[ℝ] HsOp s h)} {r0 B : ℝ}
    (hB : 0 ≤ B) (hm0 : ∀ x, AEStronglyMeasurable (fun ω => g0 ω x) μ)
    (hbd : ∀ᵐ ω ∂μ, ∀ x, ‖x‖ ≤ r0 → ‖g0 ω x‖ ≤ B ∧ ‖g1 ω x‖ ≤ B ∧ ‖g2 ω x‖ ≤ B ∧
      (x ∈ Metric.ball 0 r0 → HasFDerivAt (g0 ω) (g1 ω x) x ∧ HasFDerivAt (g1 ω) (g2 ω x) x))
    {ξ : HsHead s h} (hξ : ξ ∈ Metric.ball 0 r0) :
    HasFDerivAt (fun x => ∫ ω, g0 ω x ∂μ) (∫ ω, g1 ω ξ ∂μ) ξ ∧
    HasFDerivAt (fun x => ∫ ω, g1 ω x ∂μ) (∫ ω, g2 ω ξ ∂μ) ξ ∧
    Integrable (fun ω => g0 ω ξ) μ ∧ Integrable (fun ω => g1 ω ξ) μ ∧ Integrable (fun ω => g2 ω ξ) μ ∧
    ‖∫ ω, g2 ω ξ ∂μ‖ ≤ B := by
  have hb_ae : ∀ᶠ x in 𝓝 ξ, x ∈ Metric.ball 0 r0 := Metric.isOpen_ball.mem_nhds hξ
  have hle : ∀ x ∈ Metric.ball (0 : HsHead s h) r0, ‖x‖ ≤ r0 := fun x hx => le_of_lt (mem_ball_zero_iff.mp hx)
  have hm1 : ∀ x ∈ Metric.ball 0 r0, AEStronglyMeasurable (fun ω => g1 ω x) μ := fun x hx =>
    aesm_of_hasFDerivAt (Eventually.of_forall hm0) (hbd.mono fun ω h => ((h x (hle x hx)).2.2.2 hx).1)
  have hm2 : AEStronglyMeasurable (fun ω => g2 ω ξ) μ :=
    aesm_of_hasFDerivAt (hb_ae.mono hm1) (hbd.mono fun ω h => ((h ξ (hle ξ hξ)).2.2.2 hξ).2)
  have hi0 : Integrable (fun ω => g0 ω ξ) μ := Integrable.of_bound (hm0 ξ) B (hbd.mono fun ω h => (h ξ (hle ξ hξ)).1)
  have hi1 : Integrable (fun ω => g1 ω ξ) μ := Integrable.of_bound (hm1 ξ hξ) B (hbd.mono fun ω h => (h ξ (hle ξ hξ)).2.1)
  have hi2 : Integrable (fun ω => g2 ω ξ) μ :=
    integrable_op2_of_bound hm2 (integrable_const B) (hbd.mono fun ω h => (h ξ (hle ξ hξ)).2.2.1)
  exact ⟨hasFDerivAt_integral_of_dominated_of_fderiv_le hb_ae (Eventually.of_forall hm0) hi0 (hm1 ξ hξ)
      (hbd.mono fun ω h x hx => (h x (hle x hx)).2.1) (integrable_const B) (hbd.mono fun ω h x hx => ((h x (hle x hx)).2.2.2 hx).1),
    hasFDerivAt_integral_of_dominated_of_fderiv_le hb_ae (hb_ae.mono hm1) hi1 hm2
      (hbd.mono fun ω h x hx => (h x (hle x hx)).2.2.1) (integrable_const B) (hbd.mono fun ω h x hx => ((h x (hle x hx)).2.2.2 hx).2),
    hi0, hi1, hi2, (norm_integral_le_of_norm_le_const (hbd.mono fun ω h => (h ξ (hle ξ hξ)).2.2.1)).trans (by rw [probReal_univ, mul_one])⟩

private theorem norm_integral_split' {Ω E : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Ω → E} {S : Set Ω} (hS : MeasurableSet S)
    {a b : ℝ} (ha : 0 ≤ a) (hgood : ∀ᵐ ω ∂μ, ω ∉ S → ‖f ω‖ ≤ a) (hall : ∀ᵐ ω ∂μ, ‖f ω‖ ≤ b) :
    ‖∫ ω, f ω ∂μ‖ ≤ a + b * μ.real S := by
  have hi : Integrable (fun ω => a + S.indicator (fun _ => b) ω) μ := (integrable_const a).add ((integrable_const b).indicator hS)
  refine (norm_integral_le_of_norm_le hi (by
    filter_upwards [hgood, hall] with ω hg ha'
    by_cases h : ω ∈ S; simp [Set.indicator_of_mem h]; linarith; simp [Set.indicator_of_notMem h, hg h])).trans_eq ?_
  rw [integral_add (integrable_const a) ((integrable_const b).indicator hS), integral_const, probReal_univ, one_smul,
    integral_indicator_const _ hS, smul_eq_mul, mul_comm]

private theorem integral_sqrt_le_sqrt_integral {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {g : Ω → ℝ} (hg : Integrable g μ) (hnn : ∀ ω, 0 ≤ g ω) {C : ℝ} (hC : 0 < C) (hle : (∫ ω, g ω ∂μ) ≤ C ^ 2) :
    (∫ ω, Real.sqrt (g ω) ∂μ) ≤ C := by
  have hsi : Integrable (fun ω => Real.sqrt (g ω)) μ := ((integrable_const (1 : ℝ)).add hg).mono'
    (Real.continuous_sqrt.comp_aestronglyMeasurable hg.1)
    (ae_of_all _ fun ω => by rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]; dsimp; nlinarith [sq_nonneg (Real.sqrt (g ω) - 1), Real.sq_sqrt (hnn ω)])
  have hpt ω : Real.sqrt (g ω) ≤ C / 2 + g ω / (2 * C) := by
    have : 0 ≤ (Real.sqrt (g ω) - C) ^ 2 := sq_nonneg _; rw [sub_sq, Real.sq_sqrt (hnn ω)] at this
    linarith [div_le_div_of_nonneg_right (by linarith : 2 * C * Real.sqrt (g ω) ≤ C ^ 2 + g ω) (by positivity : 0 ≤ 2 * C),
      show (2 * C * Real.sqrt (g ω)) / (2 * C) = Real.sqrt (g ω) by field_simp [hC.ne'],
      show C / 2 + g ω / (2 * C) = (C ^ 2 + g ω) / (2 * C) by field_simp [hC.ne']]
  calc ∫ ω, Real.sqrt (g ω) ∂μ ≤ ∫ ω, (C / 2 + g ω / (2 * C)) ∂μ := integral_mono hsi ((integrable_const _).add (hg.div_const _)) hpt
    _ = C / 2 + (∫ ω, g ω ∂μ) / (2 * C) := by rw [integral_add (integrable_const _) (hg.div_const _), integral_const, probReal_univ, one_smul, integral_div]
    _ ≤ C := by linarith [div_le_div_of_nonneg_right hle (by positivity : 0 ≤ 2 * C), show C / 2 + C ^ 2 / (2 * C) = C by field_simp [hC.ne']; ring]

private theorem norm_add4_le {E : Type*} [SeminormedAddCommGroup E] (a b c d : E) :
    ‖a + b + c + d‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ :=
  (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)

private theorem integral_add_list {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (g : Fin 16 → α → E) (ig : ∀ k, Integrable (g k) μ) :
    ∀ (p : α → E), Integrable p μ → ∀ (l : List (Fin 16)),
      Integrable (fun x => l.foldl (fun acc k => acc + g k x) (p x)) μ ∧
      (∫ x, l.foldl (fun acc k => acc + g k x) (p x) ∂μ) = l.foldl (fun acc k => acc + ∫ x, g k x ∂μ) (∫ x, p x ∂μ)
  | _, hp, [] => ⟨hp, rfl⟩
  | p, hp, k :: ks => by
    have ⟨hi, he⟩ := integral_add_list g ig (fun x => p x + g k x) (hp.add (ig k)) ks
    exact ⟨hi, he.trans (by rw [integral_add hp (ig k)]; rfl)⟩

private theorem integral_add16 {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (g : Fin 16 → α → E) (ig : ∀ k, Integrable (g k) μ) :
    (∫ x, ((g 0 x + g 1 x + g 2 x + g 3 x) + (g 4 x + g 5 x + g 6 x + g 7 x + g 8 x + g 9 x + g 10 x + g 11 x + g 12 x + g 13 x + g 14 x + g 15 x)) ∂μ) =
    ((∫ x, g 0 x ∂μ) + (∫ x, g 1 x ∂μ) + (∫ x, g 2 x ∂μ) + (∫ x, g 3 x ∂μ)) +
    ((∫ x, g 4 x ∂μ) + (∫ x, g 5 x ∂μ) + (∫ x, g 6 x ∂μ) + (∫ x, g 7 x ∂μ) + (∫ x, g 8 x ∂μ) + (∫ x, g 9 x ∂μ) + (∫ x, g 10 x ∂μ) + (∫ x, g 11 x ∂μ) + (∫ x, g 12 x ∂μ) + (∫ x, g 13 x ∂μ) + (∫ x, g 14 x ∂μ) + ∫ x, g 15 x ∂μ) := by
  have ⟨iA, eA⟩ := integral_add_list g ig (g 0) (ig 0) [1, 2, 3]
  have ⟨iB, eB⟩ := integral_add_list g ig (g 4) (ig 4) [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]
  exact (integral_add iA iB).trans (congrArg₂ (· + ·) eA eB)

private theorem sub_add4_add12_swap {G : Type} [AddCommGroup G]
    (a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 : G) :
    ((a1 + a2 + a3 + a4) + (c1 + c2 + c3 + c4 + c5 + c6 + c7 + c8 + c9 + c10 + c11 + c12)) -
    ((b1 + b2 + b3 + b4) + (d4 + d7 + d10 + d1 + d8 + d11 + d2 + d5 + d12 + d3 + d6 + d9)) =
    ((a1 - b1) + (a2 - b2) + (a3 - b3) + (a4 - b4)) +
    ((c1 - d1) + (c2 - d2) + (c3 - d3) + (c4 - d4) + (c5 - d5) + (c6 - d6) + (c7 - d7) + (c8 - d8) + (c9 - d9) + (c10 - d10) + (c11 - d11) + (c12 - d12)) := by abel

private def projHeadCLM (s h : ℕ) : (HeadIdx4 h → ℂ) →L[ℝ] HsHead s h :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => (HsHead.toSubEquiv s h).symm ⟨hermCyclicProj h v, hermCyclicProj_mem h v⟩
      map_add' := fun u v => by ext1; ext1; exact map_add (hermCyclicProj h) u v
      map_smul' := fun a u => by ext1; ext1; exact map_smul (hermCyclicProj h) a u }

private theorem cont_blockFrameConj {D : ℕ} {C : Type*} [Fintype C] [DecidableEq C]
    (sl : Fin D → C) (M : Matrix (Fin D) (Fin D) ℂ) (p q : Fin D) :
    Continuous (fun V : Joint.Frames (FibreOf sl) => blockFrameConj sl V M p q) := by
  have hU i j : Continuous (fun V : Joint.Frames (FibreOf sl) => blockFrameUnitary sl V i j) := by
    simp_rw [blockFrameUnitary_apply]; split_ifs
    · exact Continuous.matrix_elem (continuous_subtype_val.comp (continuous_apply (sl i))) _ _
    · exact continuous_const
  simp_rw [blockFrameConj, Matrix.mul_apply, Matrix.conjTranspose_apply]
  exact continuous_finset_sum _ fun a _ => (continuous_finset_sum _ fun b _ => (hU p b).mul continuous_const).mul (hU q a).star

private theorem chartBlocksDeriv2_symm {C : Type*} [Fintype C] [DecidableEq C]
    (E : C → Type*) [∀ u, Fintype (E u)] [∀ u, DecidableEq (E u)] (D : ℝ) {s h : ℕ}
    (Q : Matrix (Σ u, E u) (Σ u, E u) ℂ) (Z : HsHead s h →ₗ[ℝ] Matrix (Σ u, E u) (Σ u, E u) ℂ)
    (ξ η ζ : HsHead s h) : chartBlocksDeriv2 E D Q Z ξ η ζ = chartBlocksDeriv2 E D Q Z ξ ζ η := by
  ext i j
  simp only [chartBlocksDeriv2, chartAlphaDeriv2, chartBetaDeriv2, chartInvSqrtDeriv2, schurMul,
    Matrix.add_apply, Matrix.of_apply, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
    AddHom.coe_mk, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
  split_ifs <;> simp [chartCBilin_symm] <;> ring

private theorem comb_deriv_bounds {D s h : ℕ} {B₀ B₁ B₂ K : ℝ}
    (hB₀ : 1 ≤ B₀) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂) (hK : 0 ≤ K)
    (P_adm : Matrix (Fin D) (Fin D) ℂ → Bool → Prop)
    (Φ : (Fin 4 → Matrix (Fin D) (Fin D) ℂ) → (Fin 4 → Bool) → HsHead s h)
    (hΦ : ∀ M c (r : Fin 4 → ℝ), (∀ k, P_adm (M k) (c k)) → (∀ k, 0 ≤ r k) → (∀ k, ‖M k‖ ≤ r k) →
      (∀ k, c k = true → 1 ≤ r k) → ‖Φ M c‖ ≤ K * (r 0 * r 1 * r 2 * r 3))
    {M : Matrix (Fin D) (Fin D) ℂ} (hM : ‖M‖ ≤ B₀) (hPM : P_adm M true)
    {M' : HsHead s h → Matrix (Fin D) (Fin D) ℂ} (hM' : ∀ η, ‖M' η‖ ≤ B₁ * ‖η‖) (hPM' : ∀ η, P_adm (M' η) false)
    {M'' : HsHead s h → HsHead s h → Matrix (Fin D) (Fin D) ℂ}
    (hM'' : ∀ η ζ, ‖M'' η ζ‖ ≤ B₂ * ‖η‖ * ‖ζ‖) (hPM'' : ∀ η ζ, P_adm (M'' η ζ) false) :
    let Pm := B₀ ^ 4 + 4 * B₁ * B₀ ^ 3 + 4 * B₂ * B₀ ^ 3 + 12 * B₁ ^ 2 * B₀ ^ 2
    let S1 (A B C E : Matrix (Fin D) (Fin D) ℂ) b₀ b₁ b₂ b₃ := Φ ![A, B, C, E] ![b₀, b₁, b₂, b₃]
    ‖S1 M M M M true true true true‖ ≤ K * Pm ∧
    (∀ η, ‖S1 (M' η) M M M false true true true + S1 M (M' η) M M true false true true +
      S1 M M (M' η) M true true false true + S1 M M M (M' η) true true true false‖ ≤ K * Pm * ‖η‖) ∧
    (∀ ζ η, ‖(S1 (M'' η ζ) M M M false true true true + S1 M (M'' η ζ) M M true false true true +
      S1 M M (M'' η ζ) M true true false true + S1 M M M (M'' η ζ) true true true false) +
      (S1 (M' η) (M' ζ) M M false false true true + S1 (M' η) M (M' ζ) M false true false true +
       S1 (M' η) M M (M' ζ) false true true false + S1 (M' ζ) (M' η) M M false false true true +
       S1 M (M' η) (M' ζ) M true false false true + S1 M (M' η) M (M' ζ) true false true false +
       S1 (M' ζ) M (M' η) M false true false true + S1 M (M' ζ) (M' η) M true false false true +
       S1 M M (M' η) (M' ζ) true true false false + S1 (M' ζ) M M (M' η) false true true false +
       S1 M (M' ζ) M (M' η) true false true false + S1 M M (M' ζ) (M' η) true true false false)‖ ≤ K * Pm * ‖ζ‖ * ‖η‖) := by
  intro Pm S1
  have hB0 : 0 ≤ B₀ := by linarith
  have hb {A B C E : Matrix (Fin D) (Fin D) ℂ} {b₀ b₁ b₂ b₃ : Bool} {r₀ r₁ r₂ r₃ T : ℝ}
      (p0 : P_adm A b₀) (p1 : P_adm B b₁) (p2 : P_adm C b₂) (p3 : P_adm E b₃)
      (z0 : 0 ≤ r₀) (z1 : 0 ≤ r₁) (z2 : 0 ≤ r₂) (z3 : 0 ≤ r₃)
      (n0 : ‖A‖ ≤ r₀) (n1 : ‖B‖ ≤ r₁) (n2 : ‖C‖ ≤ r₂) (n3 : ‖E‖ ≤ r₃)
      (c0 : b₀ = true → 1 ≤ r₀) (c1 : b₁ = true → 1 ≤ r₁) (c2 : b₂ = true → 1 ≤ r₂) (c3 : b₃ = true → 1 ≤ r₃)
      (hT : r₀ * r₁ * r₂ * r₃ = T) : ‖S1 A B C E b₀ b₁ b₂ b₃‖ ≤ K * T := by
    rw [← hT]; exact hΦ ![A, B, C, E] ![b₀, b₁, b₂, b₃] ![r₀, r₁, r₂, r₃]
      (fun k => by fin_cases k <;> assumption) (fun k => by fin_cases k <;> assumption)
      (fun k => by fin_cases k <;> assumption) (fun k => by fin_cases k <;> assumption)
  have h1 {X : Matrix (Fin D) (Fin D) ℂ} {r : ℝ} (pX : P_adm X false) (zr : 0 ≤ r) (nX : ‖X‖ ≤ r) :
      ‖S1 X M M M false true true true + S1 M X M M true false true true +
       S1 M M X M true true false true + S1 M M M X true true true false‖ ≤ 4 * (K * (r * B₀ ^ 3)) := by
    have s0 := hb (T := r * B₀ ^ 3) pX hPM hPM hPM zr hB0 hB0 hB0 nX hM hM hM (by simp) (fun _ => hB₀) (fun _ => hB₀) (fun _ => hB₀) (by ring)
    have s1 := hb (T := r * B₀ ^ 3) hPM pX hPM hPM hB0 zr hB0 hB0 hM nX hM hM (fun _ => hB₀) (by simp) (fun _ => hB₀) (fun _ => hB₀) (by ring)
    have s2 := hb (T := r * B₀ ^ 3) hPM hPM pX hPM hB0 hB0 zr hB0 hM hM nX hM (fun _ => hB₀) (fun _ => hB₀) (by simp) (fun _ => hB₀) (by ring)
    have s3 := hb (T := r * B₀ ^ 3) hPM hPM hPM pX hB0 hB0 hB0 zr hM hM hM nX (fun _ => hB₀) (fun _ => hB₀) (fun _ => hB₀) (by simp) (by ring)
    exact (norm_add4_le _ _ _ _).trans (by linarith only [s0, s1, s2, s3])
  refine ⟨(hb (T := B₀ ^ 4) hPM hPM hPM hPM hB0 hB0 hB0 hB0 hM hM hM hM (fun _ => hB₀) (fun _ => hB₀) (fun _ => hB₀) (fun _ => hB₀) (by ring)).trans
    (by dsimp only [Pm]; nlinarith only [hK, show 0 ≤ 4 * B₁ * B₀ ^ 3 + 4 * B₂ * B₀ ^ 3 + 12 * B₁ ^ 2 * B₀ ^ 2 by positivity]),
    fun η => (h1 (hPM' η) (by positivity) (hM' η)).trans ((show 4 * (K * (B₁ * ‖η‖ * B₀ ^ 3)) = K * (4 * B₁ * B₀ ^ 3) * ‖η‖ by ring).le.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by dsimp only [Pm]; linarith only [show 0 ≤ B₀ ^ 4 + 4 * B₂ * B₀ ^ 3 + 12 * B₁ ^ 2 * B₀ ^ 2 by positivity]) hK) (norm_nonneg η))),
    fun ζ η => ?_⟩
  have hη := norm_nonneg η; have hζ := norm_nonneg ζ
  have hp {X Y : Matrix (Fin D) (Fin D) ℂ} {rx ry : ℝ} (pX : P_adm X false) (pY : P_adm Y false)
      (zx : 0 ≤ rx) (zy : 0 ≤ ry) (nX : ‖X‖ ≤ rx) (nY : ‖Y‖ ≤ ry) :
      ‖S1 X Y M M false false true true‖ ≤ K * (rx * ry * B₀ ^ 2) ∧ ‖S1 X M Y M false true false true‖ ≤ K * (rx * ry * B₀ ^ 2) ∧
      ‖S1 X M M Y false true true false‖ ≤ K * (rx * ry * B₀ ^ 2) ∧ ‖S1 M X Y M true false false true‖ ≤ K * (rx * ry * B₀ ^ 2) ∧
      ‖S1 M X M Y true false true false‖ ≤ K * (rx * ry * B₀ ^ 2) ∧ ‖S1 M M X Y true true false false‖ ≤ K * (rx * ry * B₀ ^ 2) :=
    ⟨hb pX pY hPM hPM zx zy hB0 hB0 nX nY hM hM (by simp) (by simp) (fun _ => hB₀) (fun _ => hB₀) (by ring),
     hb pX hPM pY hPM zx hB0 zy hB0 nX hM nY hM (by simp) (fun _ => hB₀) (by simp) (fun _ => hB₀) (by ring),
     hb pX hPM hPM pY zx hB0 hB0 zy nX hM hM nY (by simp) (fun _ => hB₀) (fun _ => hB₀) (by simp) (by ring),
     hb hPM pX pY hPM hB0 zx zy hB0 hM nX nY hM (fun _ => hB₀) (by simp) (by simp) (fun _ => hB₀) (by ring),
     hb hPM pX hPM pY hB0 zx hB0 zy hM nX hM nY (fun _ => hB₀) (by simp) (fun _ => hB₀) (by simp) (by ring),
     hb hPM hPM pX pY hB0 hB0 zx zy hM hM nX nY (fun _ => hB₀) (fun _ => hB₀) (by simp) (by simp) (by ring)⟩
  have a := hp (hPM' η) (hPM' ζ) (by positivity) (by positivity) (hM' η) (hM' ζ)
  have b := hp (hPM' ζ) (hPM' η) (by positivity) (by positivity) (hM' ζ) (hM' η)
  have h12 (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 : HsHead s h) (t : ℝ)
      (a1 : ‖x1‖ ≤ t) (a2 : ‖x2‖ ≤ t) (a3 : ‖x3‖ ≤ t) (a4 : ‖x4‖ ≤ t) (a5 : ‖x5‖ ≤ t) (a6 : ‖x6‖ ≤ t)
      (a7 : ‖x7‖ ≤ t) (a8 : ‖x8‖ ≤ t) (a9 : ‖x9‖ ≤ t) (a10 : ‖x10‖ ≤ t) (a11 : ‖x11‖ ≤ t) (a12 : ‖x12‖ ≤ t) :
      ‖x1 + x2 + x3 + x4 + x5 + x6 + x7 + x8 + x9 + x10 + x11 + x12‖ ≤ 12 * t := by
    linarith only [norm_add4_le (x1 + x2 + x3 + x4 + x5 + x6 + x7 + x8 + x9) x10 x11 x12,
      norm_add4_le (x1 + x2 + x3 + x4 + x5 + x6) x7 x8 x9,
      norm_add4_le (x1 + x2 + x3) x4 x5 x6, norm_add_le (x1 + x2) x3, norm_add_le x1 x2,
      a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12]
  have hq := h1 (hPM'' η ζ) (by positivity) (hM'' η ζ)
  have hr : ‖S1 (M' η) (M' ζ) M M false false true true + S1 (M' η) M (M' ζ) M false true false true +
      S1 (M' η) M M (M' ζ) false true true false + S1 (M' ζ) (M' η) M M false false true true +
      S1 M (M' η) (M' ζ) M true false false true + S1 M (M' η) M (M' ζ) true false true false +
      S1 (M' ζ) M (M' η) M false true false true + S1 M (M' ζ) (M' η) M true false false true +
      S1 M M (M' η) (M' ζ) true true false false + S1 (M' ζ) M M (M' η) false true true false +
      S1 M (M' ζ) M (M' η) true false true false + S1 M M (M' ζ) (M' η) true true false false‖ ≤ 12 * (K * (B₁ * ‖η‖ * (B₁ * ‖ζ‖) * B₀ ^ 2)) := by
    have b' : K * (B₁ * ‖ζ‖ * (B₁ * ‖η‖) * B₀ ^ 2) = K * (B₁ * ‖η‖ * (B₁ * ‖ζ‖) * B₀ ^ 2) := by ring
    exact h12 _ _ _ _ _ _ _ _ _ _ _ _ _ a.1 a.2.1 a.2.2.1 (b.1.trans_eq b') a.2.2.2.1 a.2.2.2.2.1
      (b.2.1.trans_eq b') (b.2.2.2.1.trans_eq b') a.2.2.2.2.2 (b.2.2.1.trans_eq b') (b.2.2.2.2.1.trans_eq b') (b.2.2.2.2.2.trans_eq b')
  have hpm : 4 * B₂ * B₀ ^ 3 + 12 * B₁ ^ 2 * B₀ ^ 2 ≤ Pm := by dsimp only [Pm]; linarith only [show 0 ≤ B₀ ^ 4 + 4 * B₁ * B₀ ^ 3 by positivity]
  have hsum : 4 * (K * (B₂ * ‖η‖ * ‖ζ‖ * B₀ ^ 3)) + 12 * (K * (B₁ * ‖η‖ * (B₁ * ‖ζ‖) * B₀ ^ 2)) =
      K * (4 * B₂ * B₀ ^ 3 + 12 * B₁ ^ 2 * B₀ ^ 2) * ‖ζ‖ * ‖η‖ := by ring
  exact (((norm_add_le _ _).trans (add_le_add hq hr)).trans_eq hsum).trans (by gcongr)

private theorem cont_rawA {lam : ℝ} (hl : 0 < lam) {D : ℕ} {C : Type*} [Fintype C] [DecidableEq C]
    (sl : Fin D → C) (s h : ℕ) (M : Fin 4 → Matrix (Fin D) (Fin D) ℂ) :
    Continuous (fun V : Joint.Frames (FibreOf sl) => rawFourCycleObs4 lam (classicalLocation hl) s h
      (offDiagMat (blockFrameConj sl V (M 0))) (offDiagMat (blockFrameConj sl V (M 1)))
      (offDiagMat (blockFrameConj sl V (M 2))) (offDiagMat (blockFrameConj sl V (M 3)))) := by
  simp_rw [← polyFourCycleObs4_eq_rawFourCycleObs4 hl (fun p => (raw_locations hl p).1) s h]
  have hcN k p q : Continuous (fun V : Joint.Frames (FibreOf sl) => offDiagMat (blockFrameConj sl V (M k)) p q) := by
    simp_rw [offDiagMat]; split_ifs
    · exact continuous_const
    · exact cont_blockFrameConj sl (M k) p q
  exact (projHeadCLM s h).continuous.comp (continuous_pi fun m => continuous_const.mul (continuous_finset_sum _ fun a _ =>
    continuous_finset_sum _ fun b _ => continuous_finset_sum _ fun u _ => continuous_finset_sum _ fun e _ =>
      (((continuous_const.mul (hcN 0 b a)).mul (hcN 1 u b)).mul (hcN 2 e u)).mul (hcN 3 a e)))

/-- Removes `offDiagMat` (`D^{-1/2} polyWallR^{4h}`), moves `γ → slotRep` (`J^{-2/3}`, no
exponential head factor), and cancels `V` identically at frozen `slotRep`. -/
theorem anchor_vs_slotRep_tuple_elim {lam : ℝ} (hl : 0 < lam) (s : ℕ) :
    ∃ C_v C_m : ℝ, 0 < C_v ∧ 0 < C_m ∧
      ∀ {D J₀ J : ℕ} (hD : 0 < D) (hJ₀ : 0 < J₀) (hJ : 0 < J), J₀ ∣ D → J ∣ D →
        ∀ (h : ℕ) (perm : Equiv.Perm (Fin D)) (M : Fin 4 → Matrix (Fin D) (Fin D) ℂ) (r : Fin 4 → ℝ),
          let sl := jointSlot D J₀ J hJ₀ hJ perm
          (∀ k, 0 ≤ r k) → (∀ k, ‖M k‖ ≤ r k) →
          (∀ k, (1 ≤ r k ∧ ∃ M₀, Joint.Core (asBlocks sl (M k)) (D : ℝ) M₀) ∨
            (∀ u i j, Joint.rows (asBlocks sl (M k)) u u i j = 0)) →
          let rawA (V : Joint.Frames (FibreOf sl)) := rawFourCycleObs4 lam (classicalLocation hl) s h
            (offDiagMat (blockFrameConj sl V (M 0))) (offDiagMat (blockFrameConj sl V (M 1)))
            (offDiagMat (blockFrameConj sl V (M 2))) (offDiagMat (blockFrameConj sl V (M 3)))
          Continuous rawA ∧
          ‖(∫ V, rawA V ∂Joint.joint (FibreOf sl)) - rawFourCycleObs4 lam (slotRep hl hJ₀ hJ perm) s h (M 0) (M 1) (M 2) (M 3)‖ ≤
            (C_v * ((h : ℝ) + 1) ^ (4 * s + 8) * polyWallR lam ^ (4 * h) * (D : ℝ) ^ (-(1 / 2 : ℝ)) +
             C_m * ((h : ℝ) + 1) ^ (4 * s + 11) * (J : ℝ) ^ (-(2 / 3 : ℝ))) * (r 0 * r 1 * r 2 * r 3) := by
  obtain ⟨C_pw, hCpw, hlift⟩ := polyFourCycleObs4_of_rankOne_bound hl s
  obtain ⟨_, C_lip, _, hClip, _, hraw_lip⟩ := rawFourCycleObs4_wall_bounds hl s
  refine ⟨32 * C_pw, C_lip * max (quantileWidthConst hl) 1 + 1, by positivity, by positivity, ?_⟩
  intro D J₀ J hD hJ₀ hJ hJ₀D hJD h perm M r sl hr_nn hM_le hdiag
  haveI : IsProbabilityMeasure (Joint.joint (FibreOf sl)) := by unfold Joint.joint; exact Measure.pi.instIsProbabilityMeasure _
  haveI : CompactSpace (Joint.Frames (FibreOf sl)) := Pi.compactSpace
  have hDp : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  let γ := classicalLocation hl (D := D)
  have hγ_r p : |γ p| ≤ bohrRawRadius lam := (raw_locations hl p).1
  have hγ_ord : order lam γ := fun p => (hγ_r p).trans (band_inside hl).le
  have hsr_ord : order lam (slotRep hl hJ₀ hJ perm) := fun p => (abs_le.mpr (slotRep_mem hl hJ₀ hJ perm p)).trans (band_inside hl).le
  let N (V : Joint.Frames (FibreOf sl)) (k : Fin 4) := offDiagMat (blockFrameConj sl V (M k))
  let B (V : Joint.Frames (FibreOf sl)) (k : Fin 4) := blockFrameConj sl V (M k)
  let DG (V : Joint.Frames (FibreOf sl)) (k : Fin 4) := Matrix.diagonal (Matrix.diag (B V k))
  have hcont : Continuous (fun V : Joint.Frames (FibreOf sl) => rawFourCycleObs4 lam γ s h (N V 0) (N V 1) (N V 2) (N V 3)) :=
    cont_rawA hl sl s h M
  refine ⟨hcont, ?_⟩
  let R4 := r 0 * r 1 * r 2 * r 3; let Pw := ((h : ℝ) + 1) ^ (4 * s + 8) * polyWallR lam ^ (4 * h)
  have hPw_nn : 0 ≤ Pw := mul_nonneg (by positivity) (pow_nonneg (zero_le_one.trans (polyWallR_ge_one hl)) _)
  have hN_le V k : ‖N V k‖ ≤ 2 * r k := (norm_offDiagMat_le _).trans (by rw [blockFrameConj_norm]; linarith [hM_le k])
  have hB_le V k : ‖B V k‖ ≤ r k := by dsimp only [B]; rw [blockFrameConj_norm]; exact hM_le k
  have hF_f0 X₀ X₁ X₂ X₃ : ‖polyFourCycleObs4 lam γ s h X₀ X₁ X₂ X₃‖ ≤ C_pw * Pw * (Real.sqrt ((D : ℝ)⁻¹ * frobSq X₀) * ‖X₁‖ * ‖X₂‖ * ‖X₃‖) :=
    (hlift h hγ_ord X₀ X₁ X₂ X₃ (K := Real.sqrt ((D : ℝ)⁻¹ * frobSq X₀) * ‖X₁‖ * ‖X₂‖ * ‖X₃‖) (by positivity)
      fun f₀ f₁ f₂ f₃ {_ _ _ _} hb0 hb1 hb2 hb3 hf0 hf1 hf2 hf3 =>
        (norm_rankOne_fourCycle_frob0 hD f₀ f₁ f₂ f₃ hb0 hb1 hb2 hb3 hf0 hf1 hf2 hf3 X₀ X₁ X₂ X₃).trans_eq (by ring)).trans_eq (by dsimp only [Pw]; ring)
  let dk (k : Fin 4) (V : Joint.Frames (FibreOf sl)) : ℝ := Real.sqrt ((D : ℝ)⁻¹ * frobSq (DG V k))
  have hdg_c k : Continuous (fun V => (D : ℝ)⁻¹ * frobSq (DG V k)) := continuous_const.mul
    (continuous_finset_sum _ fun p _ => continuous_finset_sum _ fun q _ => by
      simp_rw [DG, Matrix.diagonal_apply]; split_ifs
      · exact (cont_blockFrameConj sl (M k) p p).norm.pow 2
      · exact continuous_const)
  have hdk_int k : Integrable (dk k) (Joint.joint (FibreOf sl)) := (Real.continuous_sqrt.comp (hdg_c k)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hdk_le k : (∫ V, dk k V ∂Joint.joint (FibreOf sl)) ≤ (D : ℝ) ^ (-(1 / 2 : ℝ)) * r k := by
    rcases hdiag k with ⟨hr1, M₀, hcore⟩ | hzero
    · exact (integral_sqrt_le_sqrt_integral _ ((hdg_c k).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (fun _ => mul_nonneg (by positivity) (frobSq_nonneg _)) (C := (D : ℝ) ^ (-(1 / 2 : ℝ))) (by positivity) (by
          rw [integral_const_mul, ← Real.rpow_mul_natCast hDp.le, show -(1 / 2 : ℝ) * (2 : ℕ) = -1 by norm_num, Real.rpow_neg_one]
          exact mul_le_of_le_one_right (by positivity) (expected_frobSq_diag_blockFrameConj_le hD sl (M k) hcore))).trans (le_mul_of_one_le_right (by positivity) hr1)
    · have hz V : dk k V = 0 := by
        dsimp only [dk, DG]; have : Matrix.diagonal (Matrix.diag (B V k)) = 0 := sub_eq_self.mp (by rw [← offDiagMat_eq_sub_diag]; exact blockFrameConj_diag_zero_of_diag_block_zero sl V (M k) hzero)
        simp [this, frobSq]
      simp_rw [hz, integral_zero]; exact mul_nonneg (by positivity) (hr_nn k)
  let prod3 (k : Fin 4) : ℝ := match k with | 0 => r 1 * r 2 * r 3 | 1 => r 0 * r 2 * r 3 | 2 => r 0 * r 1 * r 3 | 3 => r 0 * r 1 * r 2
  let meshB := C_lip * ((h : ℝ) + 1) ^ (4 * s + 11) * (max (quantileWidthConst hl) 1 * (J : ℝ) ^ (-(2 / 3 : ℝ))) * R4
  have hpt V : ‖rawFourCycleObs4 lam γ s h (N V 0) (N V 1) (N V 2) (N V 3) -
      rawFourCycleObs4 lam (slotRep hl hJ₀ hJ perm) s h (M 0) (M 1) (M 2) (M 3)‖ ≤
      8 * C_pw * Pw * (∑ k : Fin 4, dk k V * prod3 k) + meshB := by
    rw [← rawFourCycleObs4_cell_frame_invariant hl hJ₀ hJ perm s h V (M 0) (M 1) (M 2) (M 3)]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (rawFourCycleObs4 lam γ s h (B V 0) (B V 1) (B V 2) (B V 3)) _).trans (add_le_add ?_ ?_)
    · rw [← polyFourCycleObs4_eq_rawFourCycleObs4 hl hγ_r, ← polyFourCycleObs4_eq_rawFourCycleObs4 hl hγ_r, polyFourCycleObs4_telescope4, Fin.sum_univ_four]
      have hnb k : frobSq (N V k - B V k) = frobSq (DG V k) := by rw [show N V k - B V k = -DG V k from by dsimp only [N, DG]; rw [offDiagMat_eq_sub_diag]; abel]; simp [frobSq]
      have hB2 k : ‖B V k‖ ≤ 2 * r k := by linarith [hB_le V k, hr_nn k]
      have ht {X Y Z} (k : Fin 4) {rx ry rz : ℝ} (hX : ‖X‖ ≤ 2 * rx) (hY : ‖Y‖ ≤ 2 * ry) (hZ : ‖Z‖ ≤ 2 * rz)
          (hpr : rx * ry * rz = prod3 k) (zx : 0 ≤ rx) (zy : 0 ≤ ry) (zz : 0 ≤ rz) :
          ‖polyFourCycleObs4 lam γ s h (N V k - B V k) X Y Z‖ ≤ 8 * C_pw * Pw * (dk k V * prod3 k) :=
        (hF_f0 _ _ _ _).trans (by rw [hnb k]; exact (mul_le_mul_of_nonneg_left (by gcongr : dk k V * ‖X‖ * ‖Y‖ * ‖Z‖ ≤ dk k V * (2 * rx) * (2 * ry) * (2 * rz)) (by positivity)).trans_eq (by rw [← hpr]; ring))
      have h0 := ht 0 (hN_le V 1) (hN_le V 2) (hN_le V 3) rfl (hr_nn 1) (hr_nn 2) (hr_nn 3)
      have h1 := ht 1 (hN_le V 2) (hN_le V 3) (hB2 0) (by dsimp only [prod3]; ring) (hr_nn 2) (hr_nn 3) (hr_nn 0)
      have h2 := ht 2 (hN_le V 3) (hB2 0) (hB2 1) (by dsimp only [prod3]; ring) (hr_nn 3) (hr_nn 0) (hr_nn 1)
      have h3 := ht 3 (hB2 0) (hB2 1) (hB2 2) rfl (hr_nn 0) (hr_nn 1) (hr_nn 2)
      refine (norm_add4_le _ _ _ _).trans ?_
      rw [← polyFourCycleObs4_cycle lam γ s h (B V 0) (N V 1 - B V 1) (N V 2) (N V 3),
        ← polyFourCycleObs4_cycle lam γ s h (B V 0) (B V 1) (N V 2 - B V 2) (N V 3),
        ← polyFourCycleObs4_cycle lam γ s h (B V 1) (N V 2 - B V 2) (N V 3) (B V 0),
        polyFourCycleObs4_cycle lam γ s h (N V 3 - B V 3) (B V 0) (B V 1) (B V 2)]
      linarith only [h0, h1, h2, h3]
    · have hsum : ∑ p : Fin D, |γ p - slotRep hl hJ₀ hJ perm p| ^ 2 ≤
          (D : ℝ) * (max (quantileWidthConst hl) 1 * (J : ℝ) ^ (-(2 / 3 : ℝ))) ^ 2 := by
        calc ∑ p : Fin D, |γ p - slotRep hl hJ₀ hJ perm p| ^ 2
            ≤ ∑ _p : Fin D, (max (quantileWidthConst hl) 1 * (J : ℝ) ^ (-(2 / 3 : ℝ))) ^ 2 :=
              Finset.sum_le_sum fun p _ => pow_le_pow_left₀ (abs_nonneg _)
                ((classicalLocation_sub_slotRep_le hl hD hJ₀ hJ hJ₀D hJD perm p).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))) 2
          _ = (D : ℝ) * (max (quantileWidthConst hl) 1 * (J : ℝ) ^ (-(2 / 3 : ℝ))) ^ 2 := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hd2 : Real.sqrt ((D : ℝ)⁻¹ * ∑ p : Fin D, |γ p - slotRep hl hJ₀ hJ perm p| ^ 2) ≤ max (quantileWidthConst hl) 1 * (J : ℝ) ^ (-(2 / 3 : ℝ)) :=
        Real.sqrt_le_iff.mpr ⟨by positivity, (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (inv_mul_cancel_left₀ hDp.ne' _)⟩
      have hpr4 : ‖B V 0‖ * ‖B V 1‖ * ‖B V 2‖ * ‖B V 3‖ ≤ R4 :=
        mul_le_mul (mul_le_mul (mul_le_mul (hB_le V 0) (hB_le V 1) (norm_nonneg _) (hr_nn 0)) (hB_le V 2) (norm_nonneg _) (mul_nonneg (hr_nn 0) (hr_nn 1))) (hB_le V 3) (norm_nonneg _) (mul_nonneg (mul_nonneg (hr_nn 0) (hr_nn 1)) (hr_nn 2))
      exact ((hraw_lip hD h hγ_ord hsr_ord (B V 0) (B V 1) (B V 2) (B V 3)).trans_eq (show _ = C_lip * ((h : ℝ) + 1) ^ (4 * s + 11) * Real.sqrt ((D : ℝ)⁻¹ * ∑ p : Fin D, |γ p - slotRep hl hJ₀ hJ perm p| ^ 2) * (‖B V 0‖ * ‖B V 1‖ * ‖B V 2‖ * ‖B V 3‖) by ring)).trans
        (mul_le_mul (mul_le_mul_of_nonneg_left hd2 (by positivity : 0 ≤ C_lip * ((h : ℝ) + 1) ^ (4 * s + 11))) hpr4 (by positivity) (by positivity))
  have hsi : Integrable (fun V => ∑ k : Fin 4, dk k V * prod3 k) (Joint.joint (FibreOf sl)) := integrable_finset_sum _ fun k _ => (hdk_int k).mul_const _
  rw [show (∫ V, rawFourCycleObs4 lam γ s h (N V 0) (N V 1) (N V 2) (N V 3) ∂Joint.joint (FibreOf sl)) -
      rawFourCycleObs4 lam (slotRep hl hJ₀ hJ perm) s h (M 0) (M 1) (M 2) (M 3) =
      ∫ V, (rawFourCycleObs4 lam γ s h (N V 0) (N V 1) (N V 2) (N V 3) -
        rawFourCycleObs4 lam (slotRep hl hJ₀ hJ perm) s h (M 0) (M 1) (M 2) (M 3)) ∂Joint.joint (FibreOf sl) by
    rw [integral_sub (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) (integrable_const _),
      integral_const, probReal_univ, one_smul]]
  refine (norm_integral_le_of_norm_le ((hsi.const_mul _).add (integrable_const _)) (ae_of_all _ hpt)).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add (hsi.const_mul _) (integrable_const _), integral_const, probReal_univ, one_smul, integral_const_mul,
    integral_finset_sum _ fun k _ => (hdk_int k).mul_const _, Fin.sum_univ_four]
  have hk k : (∫ V, dk k V * prod3 k ∂Joint.joint (FibreOf sl)) ≤ (D : ℝ) ^ (-(1 / 2 : ℝ)) * R4 := by
    have := hr_nn 0; have := hr_nn 1; have := hr_nn 2; have := hr_nn 3
    rw [integral_mul_const]; exact (mul_le_mul_of_nonneg_right (hdk_le k) (by fin_cases k <;> dsimp only [prod3] <;> positivity)).trans_eq (by match k with | 0 => dsimp only [prod3, R4]; ring | 1 => dsimp only [prod3, R4]; ring | 2 => dsimp only [prod3, R4]; ring | 3 => dsimp only [prod3, R4]; ring)
  have hR4 : 0 ≤ R4 := by have := hr_nn 0; have := hr_nn 1; have := hr_nn 2; have := hr_nn 3; positivity
  have hm1 := mul_le_mul_of_nonneg_left (show (∫ V, dk 0 V * prod3 0 ∂Joint.joint (FibreOf sl)) + (∫ V, dk 1 V * prod3 1 ∂Joint.joint (FibreOf sl)) + (∫ V, dk 2 V * prod3 2 ∂Joint.joint (FibreOf sl)) + (∫ V, dk 3 V * prod3 3 ∂Joint.joint (FibreOf sl)) ≤ 4 * ((D : ℝ) ^ (-(1 / 2 : ℝ)) * R4) by linarith only [hk 0, hk 1, hk 2, hk 3]) (by positivity : 0 ≤ 8 * C_pw * Pw)
  have hm2 : 0 ≤ ((h : ℝ) + 1) ^ (4 * s + 11) * (J : ℝ) ^ (-(2 / 3 : ℝ)) * R4 := by positivity
  refine (add_le_add hm1 le_rfl).trans ?_
  have hd : (32 * C_pw * ((h : ℝ) + 1) ^ (4 * s + 8) * polyWallR lam ^ (4 * h) * (D : ℝ) ^ (-(1 / 2 : ℝ)) + (C_lip * max (quantileWidthConst hl) 1 + 1) * ((h : ℝ) + 1) ^ (4 * s + 11) * (J : ℝ) ^ (-(2 / 3 : ℝ))) * (r 0 * r 1 * r 2 * r 3) -
      (8 * C_pw * Pw * (4 * ((D : ℝ) ^ (-(1 / 2 : ℝ)) * R4)) + meshB) = ((h : ℝ) + 1) ^ (4 * s + 11) * (J : ℝ) ^ (-(2 / 3 : ℝ)) * R4 := by dsimp only [meshB, Pw, R4]; ring
  linarith only [hm2, hd]

/-! ### Section 2: Sample-Level Dominated `C²`, Fubini, and Two-Regime Comparison -/

private theorem full_sample_c2_and_comp {lam b₀ : ℝ} (hl : 0 < lam) (h₀ : 0 < b₀)
    {s : ℕ} (hs : 2 ≤ s) (P : ℕ → ℝ → ℝ → ℝ) (hP_m : ∀ n, Measurable (Function.uncurry (P n)))
    (C_s C_all : ℝ) (hCs : 0 < C_s) (hCall : 0 < C_all) {A_star G_star : ℝ} (hA : 0 ≤ A_star) (hG : 0 ≤ G_star) :
    ∃ K_ch K_good K_g K_v K_m : ℝ, 0 < K_ch ∧ 0 < K_good ∧ 0 < K_g ∧ 0 < K_v ∧ 0 < K_m ∧
      ∀ {d : ℕ} (hd : 1 ≤ d) {J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J) (hJ₀D : J₀ ∣ 2 ^ d) (hJD : J ∣ 2 ^ d)
        (εH εOcc : ℝ) (nBar : Fin J₀ × Fin J → ℝ) (Q₀ : Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ) (h : ℕ)
        (wSpec : (Fin (2 ^ d) → ℝ) → Fin (2 ^ d) → ℝ) (hwm : Measurable wSpec),
        (∀ X : Fin (2 ^ d) → ℝ, order lam X →
          (∀ p, |wSpec X p| ≤ chamber lam) ∧ (∀ p q, |pairAmpScale hl h₀ P (wSpec X) p q| ≤ 2) ∧
          (∀ p q, |pairAmpScale hl h₀ P (wSpec X) p q - 1| ≤ C_s * ((2 ^ d : ℕ) : ℝ) ^ (-(7 / 4 : ℝ))) ∧
          (∀ p q, |wind lam (sourceImage lam b₀) X (wSpec X p) (wSpec X q)| ≤ C_all)) →
        let Mbar := selectedMbar lam; let r0 := chartFixedRadius A_star G_star; let D : ℝ := (2 ^ d : ℕ)
        let a0 (w : FactorySpace (2 ^ d) J₀) ξ := avgFullFourCycle hl h₀ P wSpec hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star w ξ
        let a1 (w : FactorySpace (2 ^ d) J₀) ξ := ∫ V, ∫ fld, sampleFullFourCycleDeriv1 hl h₀ P wSpec hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star w V fld ξ ∂fieldMeasure (2 ^ d) ∂Joint.joint (FibreOf (jointSlot (2 ^ d) J₀ J hJ₀ hJ w.2.2))
        let a2 (w : FactorySpace (2 ^ d) J₀) ξ := ∫ V, ∫ fld, sampleFullFourCycleDeriv2 hl h₀ P wSpec hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star w V fld ξ ∂fieldMeasure (2 ^ d) ∂Joint.joint (FibreOf (jointSlot (2 ^ d) J₀ J hJ₀ hJ w.2.2))
        (∀ w : FactorySpace (2 ^ d) J₀, order lam w.1 → ∀ ξ : HsHead s h, ‖ξ‖ ≤ r0 →
          let Bch := K_ch * D ^ 3 * ((h : ℝ) + 1) ^ (4 * s + 8) * chamberChebR lam ^ (4 * h)
          ‖a0 w ξ‖ ≤ Bch ∧ ‖a1 w ξ‖ ≤ Bch ∧ ‖a2 w ξ‖ ≤ Bch ∧
          (ξ ∈ Metric.ball 0 r0 → HasFDerivAt (a0 w) (a1 w ξ) ξ ∧ HasFDerivAt (a1 w) (a2 w ξ) ξ)) ∧
        (∀ (w w' : FactorySpace (2 ^ d) J₀) {ε_w d_w : ℝ}, 0 ≤ ε_w → 0 ≤ d_w →
          order lam w.1 → order lam (wSpec w.1) →
          (∀ p q, |wind lam (sourceImage lam b₀) w.1 (wSpec w.1 p) (wSpec w.1 q)| ≤ ε_w) →
          Real.sqrt (D⁻¹ * ∑ p : Fin (2 ^ d), |wSpec w.1 p - classicalLocation hl p| ^ 2) ≤ d_w →
          (C_s * D ^ (-(7 / 4 : ℝ)) + 2 * ε_w) * Real.sqrt D ≤ 1 →
          ∀ ξ ∈ Metric.ball (0 : HsHead s h) r0,
            ‖a2 w ξ‖ ≤ K_good * ((h : ℝ) + 1) ^ (4 * s + 8) * polyWallR lam ^ (4 * h) ∧
            let eg := K_g * ((h : ℝ) + 1) ^ (4 * s + 11) * polyWallR lam ^ (4 * h) * (D⁻¹ + ε_w + d_w)
            let ec := eg + K_v * ((h : ℝ) + 1) ^ (4 * s + 8) * polyWallR lam ^ (4 * h) * D ^ (-(1 / 2 : ℝ)) +
              K_m * ((h : ℝ) + 1) ^ (4 * s + 11) * (J : ℝ) ^ (-(2 / 3 : ℝ))
            ‖a0 w ξ - sampleFourCycle hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star w ξ‖ ≤ ec ∧
            ‖a1 w ξ - sampleFourCycleDeriv1 hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star w ξ‖ ≤ ec ∧
            ‖a2 w ξ - sampleFourCycleDeriv2 hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star w ξ‖ ≤ ec ∧
            (w'.2 = w.2 → order lam w'.1 → order lam (wSpec w'.1) →
              (∀ p q, |wind lam (sourceImage lam b₀) w'.1 (wSpec w'.1 p) (wSpec w'.1 q)| ≤ ε_w) →
              Real.sqrt (D⁻¹ * ∑ p : Fin (2 ^ d), |wSpec w'.1 p - classicalLocation hl p| ^ 2) ≤ d_w →
              ‖a0 w ξ - a0 w' ξ‖ ≤ 2 * eg ∧ ‖a1 w ξ - a1 w' ξ‖ ≤ 2 * eg)) := by
  obtain ⟨C_g, C_ch, C_good, hCg, hCch, hCgd, hfield⟩ := full_field_and_anchor_tuple_elim hl h₀ s P C_s C_all hCs hCall
  obtain ⟨C_v, C_m, hCv, hCm, hanch⟩ := anchor_vs_slotRep_tuple_elim hl s
  obtain ⟨C_Z, hCZ_pos, hCZ⟩ := chartTangent_head_uniform_opNorm_bounds hl hs
  let Mbar := selectedMbar lam; let M₀ : ℝ := max (Mbar + 1) 3; let r0 := chartFixedRadius A_star G_star
  let Z_star := C_Z * M₀ ^ 3; let K_C := G_star + A_star ^ 2
  let B₀ := max ((3 / 2 : ℝ) * ((1 + A_star * r0) * M₀ + 2 * (Z_star * r0))) (max M₀ 1)
  let B₁ := (27 / 8 : ℝ) * K_C * r0 * ((1 + A_star * r0) * M₀ + Z_star * r0) + (3 / 2 : ℝ) * (A_star * M₀ + 2 * Z_star)
  let B₂ := (729 / 32 : ℝ) * K_C ^ 2 * r0 ^ 2 * ((1 + A_star * r0) * M₀ + Z_star * r0) +
    (27 / 8 : ℝ) * K_C * ((1 + A_star * r0) * M₀ + Z_star * r0) + (27 / 4 : ℝ) * K_C * r0 * (A_star * M₀ + Z_star)
  have hr0_pos : 0 < r0 := chartFixedRadius_pos A_star G_star
  have hM₀_nn : 0 ≤ M₀ := by dsimp only [M₀]; positivity
  have hB₀_ge1 : 1 ≤ B₀ := (le_max_right _ _).trans (le_max_right _ _)
  have hB₁_nn : 0 ≤ B₁ := by dsimp only [B₁, K_C, Z_star]; positivity
  have hB₂_nn : 0 ≤ B₂ := by dsimp only [B₂, K_C, Z_star]; positivity
  let Pm := B₀ ^ 4 + 4 * B₁ * B₀ ^ 3 + 4 * B₂ * B₀ ^ 3 + 12 * B₁ ^ 2 * B₀ ^ 2
  refine ⟨C_ch * Pm, C_good * Pm, C_g * Pm, C_v * Pm, C_m * Pm, by dsimp only [Pm]; positivity,
    by dsimp only [Pm]; positivity, by dsimp only [Pm]; positivity, by dsimp only [Pm]; positivity, by dsimp only [Pm]; positivity, ?_⟩
  intro d hd J₀ J hJ₀ hJ hJ₀D hJD εH εOcc nBar Q₀ h wSpec hwm hX_all _ _ D a0 a1 a2
  have hDpos : 0 < 2 ^ d := Nat.two_pow_pos d
  haveI : IsProbabilityMeasure (fieldMeasure (2 ^ d)) := fieldMeasure_isProbability (2 ^ d)
  haveI : IsProbabilityMeasure softBohrUniform := soft_bohr_uniform_probability
  haveI : IsProbabilityMeasure (SoftClock.iid (Fin (2 ^ d))) := by unfold SoftClock.iid; exact Measure.pi.instIsProbabilityMeasure _
  haveI : IsProbabilityMeasure (SoftClock.iid (Sym2 (Fin (2 ^ d)))) := by unfold SoftClock.iid; exact Measure.pi.instIsProbabilityMeasure _
  have hae_ζ : ∀ᵐ fld : FieldSpace (2 ^ d) ∂fieldMeasure (2 ^ d), |fld.2.2| ≤ 2 := by
    have hmp : MeasurePreserving (fun fld : FieldSpace (2 ^ d) => fld.2.2) (fieldMeasure (2 ^ d)) softBohrUniform := by
      unfold fieldMeasure; exact MeasureTheory.measurePreserving_snd.comp MeasureTheory.measurePreserving_snd
    exact (hmp.quasiMeasurePreserving.ae softBohrUniform_ae_mem_Icc).mono fun fld hf => abs_le.mpr ⟨by linarith [hf.1], hf.2⟩
  let f0 w V fld ξ := sampleFullFourCycle hl h₀ P wSpec hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star w V fld ξ
  let f1 w V fld ξ := sampleFullFourCycleDeriv1 hl h₀ P wSpec hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star w V fld ξ
  let f2 w V fld ξ := sampleFullFourCycleDeriv2 hl h₀ P wSpec hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star w V fld ξ
  have hblk (U : Fin J₀ → Matrix.unitaryGroup (Fin (2 ^ d / J₀)) ℂ) (perm : Equiv.Perm (Fin (2 ^ d))) {ξ : HsHead s h} (hξ : ‖ξ‖ ≤ r0) :
      let sl := jointSlot (2 ^ d) J₀ J hJ₀ hJ perm; let Q_base := factoryBaseBlocks hJ₀ hJ Mbar εH εOcc nBar perm U Q₀
      let Z := chartZLin hl hJ₀ hJ perm (unblocks sl Q_base) s h
      let Qp := permChartMatrix hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star (fun _ => ξ.toSub.val) (0, U, perm)
      (‖Qp‖ ≤ B₀ ∧ ∃ M_c, Joint.Core (asBlocks sl Qp) D M_c) ∧
      ((goodAdmitted hJ₀ hJ Mbar εH εOcc nBar perm U Q₀ ∧ chartEventE hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star perm U) →
        let Mb := unblocks sl (chartBlocksMat (FibreOf sl) D Q_base Z ξ)
        (‖Mb‖ ≤ B₀ ∧ ∃ M_c, Joint.Core (asBlocks sl Mb) D M_c) ∧
        (∀ η, ‖unblocks sl (chartBlocksDeriv1 (FibreOf sl) D Q_base Z ξ η)‖ ≤ B₁ * ‖η‖) ∧
        (∀ η₁ η₂, ‖unblocks sl (chartBlocksDeriv2 (FibreOf sl) D Q_base Z ξ η₁ η₂)‖ ≤ B₂ * ‖η₁‖ * ‖η₂‖)) := by
    intro sl Q_base Z Qp
    obtain ⟨hQcore, hQnorm⟩ := factoryBaseBlocks_core hd hJ₀ hJ Mbar εH εOcc nBar perm U Q₀
    have hZb v : ‖Z v‖ ≤ Z_star * ‖v‖ := by
      rw [show ‖Z v‖ = ‖chartTangent hl hJ₀ hJ perm v.toSub.val (unblocks sl Q_base)‖ from l2_opNorm_asBlocks _ _]
      exact (hCZ hJ₀ hJ perm v.toSub.property).1 (isHermitian_unblocks sl hQcore.self_adjoint) |>.trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (by rwa [l2_opNorm_unblocks]) 3) hCZ_pos.le) (norm_nonneg v))
    have hcp := (permChartMatrix_chartCore hl hd hJ₀ hJ hJ₀D hJD Mbar εH εOcc nBar Q₀ hA hG hCZ_pos.le
      (fun _ => ξ.toSub.val) (0, U, perm) ξ.toSub.property hξ (fun Q hQ => (hCZ hJ₀ hJ perm ξ.toSub.property).1 hQ)).2
    have hgd (hc : goodAdmitted hJ₀ hJ Mbar εH εOcc nBar perm U Q₀ ∧ chartEventE hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star perm U) :
        let Mb := unblocks sl (chartBlocksMat (FibreOf sl) D Q_base Z ξ)
        (‖Mb‖ ≤ B₀ ∧ ∃ M_c, Joint.Core (asBlocks sl Mb) D M_c) ∧
        (∀ η, ‖unblocks sl (chartBlocksDeriv1 (FibreOf sl) D Q_base Z ξ η)‖ ≤ B₁ * ‖η‖) ∧
        (∀ η₁ η₂, ‖unblocks sl (chartBlocksDeriv2 (FibreOf sl) D Q_base Z ξ η₁ η₂)‖ ≤ B₂ * ‖η₁‖ * ‖η₂‖) := by
      have hA_norm (x : HsHead s h) : ‖schurMulCLM (E := FibreOf sl) (fun u v => chartALin (FibreOf sl) D Q_base Z u v x)‖ ≤ A_star * ‖x‖ := by
        by_cases hx0 : x = 0; · subst hx0; rw [show schurMulCLM (E := FibreOf sl) _ = 0 by ext1 A; ext p q; simp [schurMulCLM_apply, schurMul], ContinuousLinearMap.opNorm_zero, norm_zero, mul_zero]
        have hxp : 0 < ‖x‖ := norm_pos_iff.mpr hx0; let x₁ : HsHead s h := ‖x‖⁻¹ • x
        have hx₁ : hsNorm s x₁.toSub.val ≤ 1 := by change ‖x₁‖ ≤ 1; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hxp.le), inv_mul_cancel₀ hxp.ne']
        rw [show schurMulCLM (E := FibreOf sl) (fun u v => chartALin (FibreOf sl) D Q_base Z u v x) = ‖x‖ • schurMulCLM (E := FibreOf sl) (fun u v => chartALin (FibreOf sl) D Q_base Z u v x₁) by
          ext1 A; ext p q; simp only [ContinuousLinearMap.smul_apply, schurMulCLM_apply, Matrix.smul_apply, schurMul, Matrix.of_apply, Complex.real_smul, x₁, map_smul]; push_cast; field_simp [hxp.ne']]
        exact (ContinuousLinearMap.opNorm_smul_le _ _).trans (by rw [Real.norm_of_nonneg hxp.le]; exact (mul_le_mul_of_nonneg_left (hc.2 x₁.toSub.val x₁.toSub.property hx₁).1 hxp.le).trans_eq (mul_comm _ _))
      have hG_norm (x : HsHead s h) : ‖schurMulCLM (E := FibreOf sl) (fun u v => (chartGBilin (FibreOf sl) D Z u v x x : ℂ))‖ ≤ G_star * ‖x‖ ^ 2 := by
        by_cases hx0 : x = 0; · subst hx0; rw [show schurMulCLM (E := FibreOf sl) _ = 0 by ext1 A; ext p q; simp [schurMulCLM_apply, schurMul], ContinuousLinearMap.opNorm_zero, norm_zero, zero_pow two_ne_zero, mul_zero]
        have hxp : 0 < ‖x‖ := norm_pos_iff.mpr hx0; let x₁ : HsHead s h := ‖x‖⁻¹ • x
        have hx₁ : hsNorm s x₁.toSub.val ≤ 1 := by change ‖x₁‖ ≤ 1; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hxp.le), inv_mul_cancel₀ hxp.ne']
        rw [show schurMulCLM (E := FibreOf sl) (fun u v => (chartGBilin (FibreOf sl) D Z u v x x : ℂ)) = (‖x‖ ^ 2) • schurMulCLM (E := FibreOf sl) (fun u v => (chartGBilin (FibreOf sl) D Z u v x₁ x₁ : ℂ)) by
          ext1 A; ext p q; simp only [ContinuousLinearMap.smul_apply, schurMulCLM_apply, Matrix.smul_apply, schurMul, Matrix.of_apply, Complex.real_smul, x₁, map_smul, LinearMap.smul_apply, smul_eq_mul]; push_cast; field_simp [hxp.ne']]
        exact (ContinuousLinearMap.opNorm_smul_le _ _).trans (by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact (mul_le_mul_of_nonneg_left (hc.2 x₁.toSub.val x₁.toSub.property hx₁).2 (sq_nonneg _)).trans_eq (mul_comm _ _))
      obtain ⟨h0', h1', h2'⟩ := chartBlocks_c2_opNorm_bounds (FibreOf sl) D hM₀_nn hA hG (by positivity) hQcore hQnorm Z hZb hA_norm hG_norm hξ
      exact ⟨⟨(by rw [l2_opNorm_unblocks]; exact h0'.trans (le_max_left _ _)), _, by simpa [Qp, permChartMatrix, hc, chartBlocksMat, factorySlot, sl, Z, chartZLin, D, Q_base] using hcp⟩,
        fun η => by rw [l2_opNorm_unblocks]; exact h1' η, fun η₁ η₂ => by rw [l2_opNorm_unblocks]; exact h2' η₁ η₂⟩
    refine ⟨⟨?_, _, hcp⟩, hgd⟩
    unfold Qp permChartMatrix; dsimp only; split_ifs with hc
    · exact (hgd hc).1.1
    · have hqn : ‖unblocks sl Q_base‖ ≤ M₀ := by rw [l2_opNorm_unblocks]; exact hQnorm
      exact hqn.trans ((le_max_left _ _).trans (le_max_right _ _))
  have hlift_op {w : FactorySpace (2 ^ d) J₀} {ξ : HsHead s h} (hξ : ‖ξ‖ ≤ r0) {K : ℝ} (hK : 0 ≤ K)
      {F0 : HsHead s h} {F1 : HsOp s h} {F2 : HsHead s h →L[ℝ] HsOp s h}
      (Φ : (Fin 4 → Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ) → (Fin 4 → Bool) → HsHead s h)
      (P_adm : Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ → Bool → Prop)
      (hΦ : ∀ M c (r : Fin 4 → ℝ), (∀ k, P_adm (M k) (c k)) → (∀ k, 0 ≤ r k) → (∀ k, ‖M k‖ ≤ r k) →
        (∀ k, c k = true → 1 ≤ r k) → ‖Φ M c‖ ≤ K * (r 0 * r 1 * r 2 * r 3))
      (hPa_t : ∀ A, (∃ M_c, Joint.Core (asBlocks (jointSlot (2 ^ d) J₀ J hJ₀ hJ w.2.2) A) D M_c) → P_adm A true)
      (hPa_f : ∀ A, (∀ u i j, Joint.rows (asBlocks (jointSlot (2 ^ d) J₀ J hJ₀ hJ w.2.2) A) u u i j = 0) → P_adm A false)
      (e0 : F0 = Φ (fun _ => permChartMatrix hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star (fun _ => ξ.toSub.val) w) (fun _ => true))
      (e1 : (goodAdmitted hJ₀ hJ Mbar εH εOcc nBar w.2.2 w.2.1 Q₀ ∧ chartEventE hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star w.2.2 w.2.1) →
        let sl := jointSlot (2 ^ d) J₀ J hJ₀ hJ w.2.2; let Q_base := factoryBaseBlocks hJ₀ hJ Mbar εH εOcc nBar w.2.2 w.2.1 Q₀
        let Z := chartZLin hl hJ₀ hJ w.2.2 (unblocks sl Q_base) s h
        let Mb := unblocks sl (chartBlocksMat (FibreOf sl) D Q_base Z ξ)
        let M' η := unblocks sl (chartBlocksDeriv1 (FibreOf sl) D Q_base Z ξ η)
        let M'' η ζ := unblocks sl (chartBlocksDeriv2 (FibreOf sl) D Q_base Z ξ η ζ)
        (∀ η, F1 η = Φ ![M' η, Mb, Mb, Mb] ![false, true, true, true] + Φ ![Mb, M' η, Mb, Mb] ![true, false, true, true] +
          Φ ![Mb, Mb, M' η, Mb] ![true, true, false, true] + Φ ![Mb, Mb, Mb, M' η] ![true, true, true, false]) ∧
        (∀ ζ η, F2 ζ η = (Φ ![M'' η ζ, Mb, Mb, Mb] ![false, true, true, true] + Φ ![Mb, M'' η ζ, Mb, Mb] ![true, false, true, true] +
          Φ ![Mb, Mb, M'' η ζ, Mb] ![true, true, false, true] + Φ ![Mb, Mb, Mb, M'' η ζ] ![true, true, true, false]) +
          (Φ ![M' η, M' ζ, Mb, Mb] ![false, false, true, true] + Φ ![M' η, Mb, M' ζ, Mb] ![false, true, false, true] +
           Φ ![M' η, Mb, Mb, M' ζ] ![false, true, true, false] + Φ ![M' ζ, M' η, Mb, Mb] ![false, false, true, true] +
           Φ ![Mb, M' η, M' ζ, Mb] ![true, false, false, true] + Φ ![Mb, M' η, Mb, M' ζ] ![true, false, true, false] +
           Φ ![M' ζ, Mb, M' η, Mb] ![false, true, false, true] + Φ ![Mb, M' ζ, M' η, Mb] ![true, false, false, true] +
           Φ ![Mb, Mb, M' η, M' ζ] ![true, true, false, false] + Φ ![M' ζ, Mb, Mb, M' η] ![false, true, true, false] +
           Φ ![Mb, M' ζ, Mb, M' η] ![true, false, true, false] + Φ ![Mb, Mb, M' ζ, M' η] ![true, true, false, false])))
      (ez : ¬(goodAdmitted hJ₀ hJ Mbar εH εOcc nBar w.2.2 w.2.1 Q₀ ∧ chartEventE hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star w.2.2 w.2.1) → F1 = 0 ∧ F2 = 0) :
      ‖F0‖ ≤ K * Pm ∧ ‖F1‖ ≤ K * Pm ∧ ‖F2‖ ≤ K * Pm := by
    obtain ⟨⟨hQp, hQc⟩, hgd⟩ := hblk w.2.1 w.2.2 hξ
    refine ⟨(by rw [e0]; exact (hΦ _ _ (fun _ => B₀) (fun _ => hPa_t _ hQc) (fun _ => by linarith) (fun _ => hQp) (fun _ _ => hB₀_ge1)).trans (by dsimp only [Pm]; nlinarith only [hK, show 0 ≤ 4 * B₁ * B₀ ^ 3 + 4 * B₂ * B₀ ^ 3 + 12 * B₁ ^ 2 * B₀ ^ 2 by positivity])), ?_⟩
    by_cases hc : goodAdmitted hJ₀ hJ Mbar εH εOcc nBar w.2.2 w.2.1 Q₀ ∧ chartEventE hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star w.2.2 w.2.1
    · obtain ⟨⟨hb0, hbc⟩, hb1, hb2⟩ := hgd hc
      have hcb := comb_deriv_bounds hB₀_ge1 hB₁_nn hB₂_nn hK P_adm Φ hΦ hb0 (hPa_t _ hbc) hb1
        (fun η => hPa_f _ fun u i j => (chartBlocksDeriv_diag_block_zero _ _ _ _ ξ η η u i j).1) hb2
        (fun η ζ => hPa_f _ fun u i j => (chartBlocksDeriv_diag_block_zero _ _ _ _ ξ ζ η u i j).2)
      exact ⟨ContinuousLinearMap.opNorm_le_bound _ (by dsimp only [Pm]; positivity) fun η => by rw [(e1 hc).1 η]; exact hcb.2.1 η,
        ContinuousLinearMap.opNorm_le_bound _ (by dsimp only [Pm]; positivity) fun ζ =>
          ContinuousLinearMap.opNorm_le_bound _ (by dsimp only [Pm]; positivity) fun η => by rw [(e1 hc).2 ζ η]; exact hcb.2.2 ζ η⟩
    · rw [(ez hc).1, (ez hc).2, norm_zero]; exact ⟨by dsimp only [Pm]; positivity, by rw [ContinuousLinearMap.opNorm_zero]; dsimp only [Pm]; positivity⟩
  let hT_eq (w : FactorySpace (2 ^ d) J₀) V (fld : FieldSpace (2 ^ d)) (M : Fin 4 → Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ) (c : Fin 4 → Bool) k :=
    fullPhysLin hl h₀ P (jointSlot (2 ^ d) J₀ J hJ₀ hJ w.2.2) w.1 (wSpec w.1) V fld.1 (M k) + if c k then fullPhysConst hl h₀ hDpos (wSpec w.1) fld.2.1 fld.2.2 else 0
  let tup (w : FactorySpace (2 ^ d) J₀) V fld M c := polyFourCycleObs4 lam (wSpec w.1) s h (hT_eq w V fld M c 0) (hT_eq w V fld M c 1) (hT_eq w V fld M c 2) (hT_eq w V fld M c 3)
  have hcont_V (u : FactorySpace (2 ^ d) J₀) (fld : FieldSpace (2 ^ d))
      (M : Fin 4 → Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ) (c : Fin 4 → Bool) :
      Continuous (fun V : Joint.Frames (FibreOf (jointSlot (2 ^ d) J₀ J hJ₀ hJ u.2.2)) => tup u V fld M c) := by
    let sl := jointSlot (2 ^ d) J₀ J hJ₀ hJ u.2.2
    have hcT k p q : Continuous (fun V : Joint.Frames (FibreOf sl) => hT_eq u V fld M c k p q) := by
      have h1 : Continuous (fun V : Joint.Frames (FibreOf sl) => fullPhysLin hl h₀ P sl u.1 (wSpec u.1) V fld.1 (M k) p q) := by
        dsimp only [fullPhysLin]; refine continuous_const.mul ?_
        unfold offDiagMat; split_ifs
        · exact continuous_const
        · exact cont_blockFrameConj sl (M k) p q
      cases hck : c k <;> simp only [hT_eq, hck, ↓reduceIte, Bool.false_eq_true, Matrix.add_apply, Matrix.zero_apply, add_zero]
      · exact h1
      · exact h1.add continuous_const
    exact (projHeadCLM s h).continuous.comp (continuous_pi fun m => continuous_const.mul (continuous_finset_sum _ fun a _ =>
      continuous_finset_sum _ fun b _ => continuous_finset_sum _ fun u' _ => continuous_finset_sum _ fun e _ =>
        (((continuous_const.mul (hcT 0 b a)).mul (hcT 1 u' b)).mul (hcT 2 e u')).mul (hcT 3 a e)))
  have hf_int_all (w : FactorySpace (2 ^ d) J₀) (hwX : order lam w.1) (ξ : HsHead s h) (hξ : ‖ξ‖ ≤ r0) :
      let sl := jointSlot (2 ^ d) J₀ J hJ₀ hJ w.2.2
      let Bch := (C_ch * Pm) * D ^ 3 * ((h : ℝ) + 1) ^ (4 * s + 8) * chamberChebR lam ^ (4 * h)
      (∀ V, Integrable (f1 w V · ξ) (fieldMeasure (2 ^ d)) ∧ Integrable (f2 w V · ξ) (fieldMeasure (2 ^ d))) ∧
      ‖a0 w ξ‖ ≤ Bch ∧ ‖a1 w ξ‖ ≤ Bch ∧ ‖a2 w ξ‖ ≤ Bch ∧
      (∀ V, ‖∫ fld, f0 w V fld ξ ∂fieldMeasure (2 ^ d)‖ ≤ Bch ∧ ‖∫ fld, f1 w V fld ξ ∂fieldMeasure (2 ^ d)‖ ≤ Bch ∧ ‖∫ fld, f2 w V fld ξ ∂fieldMeasure (2 ^ d)‖ ≤ Bch) ∧
      (ξ ∈ Metric.ball 0 r0 → HasFDerivAt (a0 w) (a1 w ξ) ξ ∧ HasFDerivAt (a1 w) (a2 w ξ) ξ ∧
        Integrable (fun V => ∫ fld, f1 w V fld ξ ∂fieldMeasure (2 ^ d)) (Joint.joint (FibreOf sl)) ∧
        Integrable (fun V => ∫ fld, f2 w V fld ξ ∂fieldMeasure (2 ^ d)) (Joint.joint (FibreOf sl))) := by
    intro sl Bch
    haveI : IsProbabilityMeasure (Joint.joint (FibreOf sl)) := by unfold Joint.joint; exact Measure.pi.instIsProbabilityMeasure _
    obtain ⟨maj0, hmaj0_i, hmaj0_nn, hmaj0_le, hmaj0_pt⟩ := hfield hDpos h sl w.1 (wSpec w.1) (hX_all w.1 hwX).1 (hX_all w.1 hwX).2.1 (hX_all w.1 hwX).2.2.1 (hX_all w.1 hwX).2.2.2
    have hfm0 V ξ' : AEStronglyMeasurable (fun fld => f0 w V fld ξ') (fieldMeasure (2 ^ d)) := by
      let Mp := permChartMatrix hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star (fun _ => ξ'.toSub.val) w
      have hf0_eq : (fun fld => f0 w V fld ξ') = fun fld => tup w V fld (fun _ => Mp) (fun _ => true) :=
        funext fun fld => by simp only [f0, sampleFullFourCycle, tup, hT_eq, fullPhysMat, ↓reduceIte, Mp]
      rw [hf0_eq]; exact (hmaj0_pt V (fun _ => Mp) (fun _ => true) (fun _ => max ‖Mp‖ 1) (fun _ => by positivity) (fun _ => le_max_left _ _) (fun _ _ => le_max_right _ _)).1.aestronglyMeasurable
    have hfm1 V ξ' : AEStronglyMeasurable (fun fld => f1 w V fld ξ') (fieldMeasure (2 ^ d)) :=
      aesm_of_hasFDerivAt (Eventually.of_forall (hfm0 V)) (ae_of_all _ fun fld => hasFDerivAt_sampleFullFourCycle hl h₀ P hd wSpec hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star w V fld ξ')
    have hfm2 V ξ' : AEStronglyMeasurable (fun fld => f2 w V fld ξ') (fieldMeasure (2 ^ d)) :=
      aesm_of_hasFDerivAt (Eventually.of_forall (hfm1 V)) (ae_of_all _ fun fld => hasFDerivAt_sampleFullFourCycleDeriv1 hl h₀ P hd wSpec hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star w V fld ξ')
    have hfb V ξ' (hξ' : ‖ξ'‖ ≤ r0) : Integrable (f0 w V · ξ') (fieldMeasure (2 ^ d)) ∧ Integrable (f1 w V · ξ') (fieldMeasure (2 ^ d)) ∧
        Integrable (f2 w V · ξ') (fieldMeasure (2 ^ d)) ∧ ∀ fld, |fld.2.2| ≤ 2 → ‖f0 w V fld ξ'‖ ≤ maj0 fld * Pm ∧ ‖f1 w V fld ξ'‖ ≤ maj0 fld * Pm ∧ ‖f2 w V fld ξ'‖ ≤ maj0 fld * Pm := by
      have hpt fld hζ := hlift_op (w := w) hξ' (hmaj0_nn fld) (tup w V fld) (fun _ _ => True)
        (fun M c r _ hr hM hc => (hmaj0_pt V M c r hr hM hc).2.1 fld hζ) (fun _ _ => trivial) (fun _ _ => trivial)
        (F0 := f0 w V fld ξ') (F1 := f1 w V fld ξ') (F2 := f2 w V fld ξ')
        (by simp only [f0, sampleFullFourCycle, tup, hT_eq, fullPhysMat, ↓reduceIte])
        (fun hc => ⟨fun η => by simp only [f1, sampleFullFourCycleDeriv1, if_pos hc, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk, fullPhysLinCLM, fullPhysMat, tup, hT_eq, ↓reduceIte, Bool.false_eq_true, add_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]; rfl,
          fun ζ η => by simp only [f2, sampleFullFourCycleDeriv2, if_pos hc, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk, fullPhysLinCLM, fullPhysMat, tup, hT_eq, ↓reduceIte, Bool.false_eq_true, add_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]; rfl⟩)
        (fun hc => by simp only [f1, f2, sampleFullFourCycleDeriv1, sampleFullFourCycleDeriv2, if_neg hc, and_self])
      exact ⟨(hmaj0_i.mul_const Pm).mono' (hfm0 V ξ') (hae_ζ.mono fun f hf => (hpt f hf).1),
        (hmaj0_i.mul_const Pm).mono' (hfm1 V ξ') (hae_ζ.mono fun f hf => (hpt f hf).2.1),
        integrable_op2_of_bound (hfm2 V ξ') (hmaj0_i.mul_const Pm) (hae_ζ.mono fun f hf => (hpt f hf).2.2), hpt⟩
    have hV_bd V ξ' (hξ' : ‖ξ'‖ ≤ r0) : ‖∫ fld, f0 w V fld ξ' ∂fieldMeasure (2 ^ d)‖ ≤ Bch ∧
        ‖∫ fld, f1 w V fld ξ' ∂fieldMeasure (2 ^ d)‖ ≤ Bch ∧ ‖∫ fld, f2 w V fld ξ' ∂fieldMeasure (2 ^ d)‖ ≤ Bch := by
      have hml : (∫ fld, maj0 fld * Pm ∂fieldMeasure (2 ^ d)) ≤ Bch := by rw [integral_mul_const]; exact (mul_le_mul_of_nonneg_right hmaj0_le (by dsimp only [Pm]; positivity)).trans_eq (by dsimp only [Bch]; ring)
      exact ⟨(norm_integral_le_of_norm_le (hmaj0_i.mul_const Pm) (hae_ζ.mono fun f hf => ((hfb V ξ' hξ').2.2.2 f hf).1)).trans hml,
        (norm_integral_le_of_norm_le (hmaj0_i.mul_const Pm) (hae_ζ.mono fun f hf => ((hfb V ξ' hξ').2.2.2 f hf).2.1)).trans hml,
        (norm_integral_le_of_norm_le (hmaj0_i.mul_const Pm) (hae_ζ.mono fun f hf => ((hfb V ξ' hξ').2.2.2 f hf).2.2)).trans hml⟩
    have hV_cont (M : Fin 4 → Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ) (c : Fin 4 → Bool) :
        Continuous (fun V => ∫ fld, tup w V fld M c ∂fieldMeasure (2 ^ d)) := by
      have hp V := hmaj0_pt V M c (fun k => max ‖M k‖ 1) (fun _ => by positivity) (fun _ => le_max_left _ _) (fun _ _ => le_max_right _ _)
      exact continuous_of_dominated (F := fun V fld => tup w V fld M c)
        (fun V => (hp V).1.aestronglyMeasurable) (fun V => hae_ζ.mono fun fld hζ => (hp V).2.1 fld hζ)
        (hmaj0_i.mul_const _) (ae_of_all _ fun fld => hcont_V w fld M c)
    have hVm0 ξ' : AEStronglyMeasurable (fun V => ∫ fld, f0 w V fld ξ' ∂fieldMeasure (2 ^ d)) (Joint.joint (FibreOf sl)) := by
      let Mp := permChartMatrix hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star (fun _ => ξ'.toSub.val) w
      have hf0_eq : (fun V => ∫ fld, f0 w V fld ξ' ∂fieldMeasure (2 ^ d)) = fun V => ∫ fld, tup w V fld (fun _ => Mp) (fun _ => true) ∂fieldMeasure (2 ^ d) :=
        funext fun V => congrArg _ (funext fun fld => by simp only [f0, sampleFullFourCycle, tup, hT_eq, fullPhysMat, ↓reduceIte, Mp])
      rw [hf0_eq]; exact (hV_cont (fun _ => Mp) (fun _ => true)).aestronglyMeasurable
    have hVd V (ξ' : HsHead s h) (hξ' : ξ' ∈ Metric.ball 0 r0) := by
      have hle : ‖ξ'‖ ≤ r0 := le_of_lt (mem_ball_zero_iff.mp hξ')
      have hba : ∀ᶠ x in 𝓝 ξ', x ∈ Metric.ball 0 r0 := Metric.isOpen_ball.mem_nhds hξ'
      exact And.intro
        (hasFDerivAt_integral_of_dominated_of_fderiv_le hba (Eventually.of_forall (hfm0 V)) (hfb V ξ' hle).1 (hfm1 V ξ')
          (hae_ζ.mono fun f hf x hx => ((hfb V x (le_of_lt (mem_ball_zero_iff.mp hx))).2.2.2 f hf).2.1)
          (hmaj0_i.mul_const Pm) (ae_of_all _ fun f x _ => hasFDerivAt_sampleFullFourCycle hl h₀ P hd wSpec hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star w V f x))
        (hasFDerivAt_integral_of_dominated_of_fderiv_le hba (Eventually.of_forall (hfm1 V)) (hfb V ξ' hle).2.1 (hfm2 V ξ')
          (hae_ζ.mono fun f hf x hx => ((hfb V x (le_of_lt (mem_ball_zero_iff.mp hx))).2.2.2 f hf).2.2)
          (hmaj0_i.mul_const Pm) (ae_of_all _ fun f x _ => hasFDerivAt_sampleFullFourCycleDeriv1 hl h₀ P hd wSpec hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star w V f x))
    exact ⟨fun V => ⟨(hfb V ξ hξ).2.1, (hfb V ξ hξ).2.2.1⟩,
      (norm_integral_le_of_norm_le_const (ae_of_all _ fun V => (hV_bd V ξ hξ).1)).trans (by rw [probReal_univ, mul_one]),
      (norm_integral_le_of_norm_le_const (ae_of_all _ fun V => (hV_bd V ξ hξ).2.1)).trans (by rw [probReal_univ, mul_one]),
      (norm_integral_le_of_norm_le_const (ae_of_all _ fun V => (hV_bd V ξ hξ).2.2)).trans (by rw [probReal_univ, mul_one]),
      fun V => hV_bd V ξ hξ,
      fun hξb => by
        have h := c2_integral_layer (Joint.joint (FibreOf sl)) (by dsimp only [Bch, Pm]; exact mul_nonneg (by positivity) (pow_nonneg (zero_le_one.trans (chamberChebR_ge_one hl)) _)) hVm0
          (ae_of_all _ fun V x hx => ⟨(hV_bd V x hx).1, (hV_bd V x hx).2.1, (hV_bd V x hx).2.2, hVd V x⟩) hξb
        exact ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2.1⟩⟩
  refine ⟨fun w hwX ξ hξ => let h := hf_int_all w hwX ξ hξ; ⟨h.2.1, h.2.2.1, h.2.2.2.1, fun hb => ⟨(h.2.2.2.2.2 hb).1, (h.2.2.2.2.2 hb).2.1⟩⟩, ?_⟩
  -- Part (B): good-event bounds & centered/uncentered comparison via single anchor `anchT`
  intro w w' ε_w d_w hεw hdw hwX hwo hwind hd_w hdet ξ hξb
  have hξ : ‖ξ‖ ≤ r0 := le_of_lt (mem_ball_zero_iff.mp hξb)
  let sl := jointSlot (2 ^ d) J₀ J hJ₀ hJ w.2.2
  haveI : IsProbabilityMeasure (Joint.joint (FibreOf sl)) := by unfold Joint.joint; exact Measure.pi.instIsProbabilityMeasure _
  haveI : CompactSpace (Joint.Frames (FibreOf sl)) := Pi.compactSpace
  let avgT (u : FactorySpace (2 ^ d) J₀) (M : Fin 4 → Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ) (c : Fin 4 → Bool) := ∫ V, ∫ fld, tup u V fld M c ∂fieldMeasure (2 ^ d) ∂Joint.joint (FibreOf (jointSlot (2 ^ d) J₀ J hJ₀ hJ u.2.2))
  let anchT (M : Fin 4 → Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ) := ∫ V, rawFourCycleObs4 lam (classicalLocation hl) s h (offDiagMat (blockFrameConj sl V (M 0))) (offDiagMat (blockFrameConj sl V (M 1))) (offDiagMat (blockFrameConj sl V (M 2))) (offDiagMat (blockFrameConj sl V (M 3))) ∂Joint.joint (FibreOf sl)
  let srT (M : Fin 4 → Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ) := rawFourCycleObs4 lam (slotRep hl hJ₀ hJ w.2.2) s h (M 0) (M 1) (M 2) (M 3)
  have havg_eq (u : FactorySpace (2 ^ d) J₀) (huX : order lam u.1)
      (hc : goodAdmitted hJ₀ hJ Mbar εH εOcc nBar u.2.2 u.2.1 Q₀ ∧ chartEventE hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star u.2.2 u.2.1) :
      let slu := jointSlot (2 ^ d) J₀ J hJ₀ hJ u.2.2; let Q_base := factoryBaseBlocks hJ₀ hJ Mbar εH εOcc nBar u.2.2 u.2.1 Q₀
      let Z := chartZLin hl hJ₀ hJ u.2.2 (unblocks slu Q_base) s h
      let Mb := unblocks slu (chartBlocksMat (FibreOf slu) D Q_base Z ξ)
      let M' η := unblocks slu (chartBlocksDeriv1 (FibreOf slu) D Q_base Z ξ η)
      let M'' η ζ := unblocks slu (chartBlocksDeriv2 (FibreOf slu) D Q_base Z ξ η ζ)
      (∀ η, a1 u ξ η = avgT u ![M' η, Mb, Mb, Mb] ![false, true, true, true] + avgT u ![Mb, M' η, Mb, Mb] ![true, false, true, true] +
        avgT u ![Mb, Mb, M' η, Mb] ![true, true, false, true] + avgT u ![Mb, Mb, Mb, M' η] ![true, true, true, false]) ∧
      (∀ ζ η, a2 u ξ ζ η = (avgT u ![M'' η ζ, Mb, Mb, Mb] ![false, true, true, true] + avgT u ![Mb, M'' η ζ, Mb, Mb] ![true, false, true, true] +
        avgT u ![Mb, Mb, M'' η ζ, Mb] ![true, true, false, true] + avgT u ![Mb, Mb, Mb, M'' η ζ] ![true, true, true, false]) +
        (avgT u ![M' η, M' ζ, Mb, Mb] ![false, false, true, true] + avgT u ![M' η, Mb, M' ζ, Mb] ![false, true, false, true] +
         avgT u ![M' η, Mb, Mb, M' ζ] ![false, true, true, false] + avgT u ![M' ζ, M' η, Mb, Mb] ![false, false, true, true] +
         avgT u ![Mb, M' η, M' ζ, Mb] ![true, false, false, true] + avgT u ![Mb, M' η, Mb, M' ζ] ![true, false, true, false] +
         avgT u ![M' ζ, Mb, M' η, Mb] ![false, true, false, true] + avgT u ![Mb, M' ζ, M' η, Mb] ![true, false, false, true] +
         avgT u ![Mb, Mb, M' η, M' ζ] ![true, true, false, false] + avgT u ![M' ζ, Mb, Mb, M' η] ![false, true, true, false] +
         avgT u ![Mb, M' ζ, Mb, M' η] ![true, false, true, false] + avgT u ![Mb, Mb, M' ζ, M' η] ![true, true, false, false])) := by
    obtain ⟨maj_u, hmaj_ui, _, _, hpu⟩ := hfield hDpos h (jointSlot (2 ^ d) J₀ J hJ₀ hJ u.2.2) u.1 (wSpec u.1) (hX_all u.1 huX).1 (hX_all u.1 huX).2.1 (hX_all u.1 huX).2.2.1 (hX_all u.1 huX).2.2.2
    haveI : IsProbabilityMeasure (Joint.joint (FibreOf (jointSlot (2 ^ d) J₀ J hJ₀ hJ u.2.2))) := by unfold Joint.joint; exact Measure.pi.instIsProbabilityMeasure _
    haveI : CompactSpace (Joint.Frames (FibreOf (jointSlot (2 ^ d) J₀ J hJ₀ hJ u.2.2))) := Pi.compactSpace
    have hif V M c : Integrable (tup u V · M c) (fieldMeasure (2 ^ d)) := (hpu V M c (fun k => max ‖M k‖ 1) (fun _ => by positivity) (fun _ => le_max_left _ _) (fun _ _ => le_max_right _ _)).1
    have hiV M c : Integrable (fun V => ∫ fld, tup u V fld M c ∂fieldMeasure (2 ^ d)) (Joint.joint (FibreOf (jointSlot (2 ^ d) J₀ J hJ₀ hJ u.2.2))) :=
      (continuous_of_dominated (F := fun V fld => tup u V fld M c) (fun V => (hif V M c).aestronglyMeasurable)
        (fun V => hae_ζ.mono fun fld hζ => (hpu V M c (fun k => max ‖M k‖ 1) (fun _ => by positivity) (fun _ => le_max_left _ _) (fun _ _ => le_max_right _ _)).2.1 fld hζ)
        (hmaj_ui.mul_const _) (ae_of_all _ fun fld => hcont_V u fld M c)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hiu := hf_int_all u huX ξ hξ
    intro slu Qb Zu Mb M' M''
    have hadd4 {α : Type} [MeasurableSpace α] {μ : Measure α} (g1 g2 g3 g4 : α → HsHead s h) (i1 : Integrable g1 μ) (i2 : Integrable g2 μ) (i3 : Integrable g3 μ) (i4 : Integrable g4 μ) : (∫ x, g1 x + g2 x + g3 x + g4 x ∂μ) = (∫ x, g1 x ∂μ) + (∫ x, g2 x ∂μ) + (∫ x, g3 x ∂μ) + ∫ x, g4 x ∂μ := by
      have i12 : Integrable (fun x => g1 x + g2 x) μ := i1.add i2; have i123 : Integrable (fun x => g1 x + g2 x + g3 x) μ := i12.add i3
      rw [integral_add i123 i4, integral_add i12 i3, integral_add i1 i2]
    refine ⟨fun η => ?_, fun ζ η => ?_⟩
    · dsimp only [a1]; rw [ContinuousLinearMap.integral_apply (hiu.2.2.2.2.2 hξb).2.2.1]
      have h1p V fld : f1 u V fld ξ η = tup u V fld ![M' η, Mb, Mb, Mb] ![false, true, true, true] + tup u V fld ![Mb, M' η, Mb, Mb] ![true, false, true, true] + tup u V fld ![Mb, Mb, M' η, Mb] ![true, true, false, true] + tup u V fld ![Mb, Mb, Mb, M' η] ![true, true, true, false] := by
        simp only [f1, sampleFullFourCycleDeriv1, if_pos hc, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk, fullPhysLinCLM, fullPhysMat, tup, hT_eq, ↓reduceIte, Bool.false_eq_true, add_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]; rfl
      simp_rw [ContinuousLinearMap.integral_apply (hiu.1 _).1, h1p]
      rw [show (∫ V, ∫ fld, (tup u V fld ![M' η, Mb, Mb, Mb] ![false, true, true, true] + tup u V fld ![Mb, M' η, Mb, Mb] ![true, false, true, true] + tup u V fld ![Mb, Mb, M' η, Mb] ![true, true, false, true] + tup u V fld ![Mb, Mb, Mb, M' η] ![true, true, true, false]) ∂fieldMeasure (2 ^ d) ∂Joint.joint (FibreOf slu)) = ∫ V, ((∫ fld, tup u V fld ![M' η, Mb, Mb, Mb] ![false, true, true, true] ∂fieldMeasure (2 ^ d)) + (∫ fld, tup u V fld ![Mb, M' η, Mb, Mb] ![true, false, true, true] ∂fieldMeasure (2 ^ d)) + (∫ fld, tup u V fld ![Mb, Mb, M' η, Mb] ![true, true, false, true] ∂fieldMeasure (2 ^ d)) + ∫ fld, tup u V fld ![Mb, Mb, Mb, M' η] ![true, true, true, false] ∂fieldMeasure (2 ^ d)) ∂Joint.joint (FibreOf slu) from congrArg _ (funext fun V => hadd4 _ _ _ _ (hif V _ _) (hif V _ _) (hif V _ _) (hif V _ _))]
      exact hadd4 _ _ _ _ (hiV _ _) (hiV _ _) (hiV _ _) (hiV _ _)
    · dsimp only [a2, avgT]
      have hV2ζ : Integrable (fun V => (∫ fld, f2 u V fld ξ ∂fieldMeasure (2 ^ d)) ζ) (Joint.joint (FibreOf slu)) :=
        Integrable.of_bound ((ContinuousLinearMap.apply ℝ (HsOp s h) ζ).continuous.comp_aestronglyMeasurable (hiu.2.2.2.2.2 hξb).2.2.2.1) _ (ae_of_all _ fun V => (ContinuousLinearMap.le_opNorm _ ζ).trans (mul_le_mul_of_nonneg_right (hiu.2.2.2.2.1 V).2.2 (norm_nonneg ζ)))
      have hf2ζ V : Integrable (fun fld => f2 u V fld ξ ζ) (fieldMeasure (2 ^ d)) :=
        ⟨(ContinuousLinearMap.apply ℝ (HsOp s h) ζ).continuous.comp_aestronglyMeasurable (hiu.1 V).2.1,
          lt_of_le_of_lt ((lintegral_mono fun fld => (ofReal_norm_eq_enorm (f2 u V fld ξ ζ)).symm.trans_le ((ENNReal.ofReal_le_ofReal (ContinuousLinearMap.le_opNorm _ ζ)).trans_eq (by rw [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm_eq_enorm]))).trans_eq (lintegral_mul_const'' _ (hiu.1 V).2.1.enorm)) (ENNReal.mul_lt_top (hiu.1 V).2.2 ENNReal.ofReal_lt_top)⟩
      rw [ContinuousLinearMap.integral_apply (hiu.2.2.2.2.2 hξb).2.2.2, ContinuousLinearMap.integral_apply hV2ζ]
      simp_rw [ContinuousLinearMap.integral_apply (hiu.1 _).2, ContinuousLinearMap.integral_apply (hf2ζ _)]
      have h2p V fld : f2 u V fld ξ ζ η =
          (tup u V fld ![M'' η ζ, Mb, Mb, Mb] ![false, true, true, true] + tup u V fld ![Mb, M'' η ζ, Mb, Mb] ![true, false, true, true] + tup u V fld ![Mb, Mb, M'' η ζ, Mb] ![true, true, false, true] + tup u V fld ![Mb, Mb, Mb, M'' η ζ] ![true, true, true, false]) +
          (tup u V fld ![M' η, M' ζ, Mb, Mb] ![false, false, true, true] + tup u V fld ![M' η, Mb, M' ζ, Mb] ![false, true, false, true] + tup u V fld ![M' η, Mb, Mb, M' ζ] ![false, true, true, false] + tup u V fld ![M' ζ, M' η, Mb, Mb] ![false, false, true, true] + tup u V fld ![Mb, M' η, M' ζ, Mb] ![true, false, false, true] + tup u V fld ![Mb, M' η, Mb, M' ζ] ![true, false, true, false] + tup u V fld ![M' ζ, Mb, M' η, Mb] ![false, true, false, true] + tup u V fld ![Mb, M' ζ, M' η, Mb] ![true, false, false, true] + tup u V fld ![Mb, Mb, M' η, M' ζ] ![true, true, false, false] + tup u V fld ![M' ζ, Mb, Mb, M' η] ![false, true, true, false] + tup u V fld ![Mb, M' ζ, Mb, M' η] ![true, false, true, false] + tup u V fld ![Mb, Mb, M' ζ, M' η] ![true, true, false, false]) := by
        simp only [f2, sampleFullFourCycleDeriv2, if_pos hc, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk, fullPhysLinCLM, fullPhysMat, tup, hT_eq, ↓reduceIte, Bool.false_eq_true, add_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]; rfl
      simp_rw [h2p]
      let Ms : Fin 16 → Fin 4 → Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ :=
        ![![M'' η ζ, Mb, Mb, Mb], ![Mb, M'' η ζ, Mb, Mb], ![Mb, Mb, M'' η ζ, Mb], ![Mb, Mb, Mb, M'' η ζ],
          ![M' η, M' ζ, Mb, Mb], ![M' η, Mb, M' ζ, Mb], ![M' η, Mb, Mb, M' ζ], ![M' ζ, M' η, Mb, Mb],
          ![Mb, M' η, M' ζ, Mb], ![Mb, M' η, Mb, M' ζ], ![M' ζ, Mb, M' η, Mb], ![Mb, M' ζ, M' η, Mb],
          ![Mb, Mb, M' η, M' ζ], ![M' ζ, Mb, Mb, M' η], ![Mb, M' ζ, Mb, M' η], ![Mb, Mb, M' ζ, M' η]]
      let cs : Fin 16 → Fin 4 → Bool :=
        ![![false, true, true, true], ![true, false, true, true], ![true, true, false, true], ![true, true, true, false],
          ![false, false, true, true], ![false, true, false, true], ![false, true, true, false], ![false, false, true, true],
          ![true, false, false, true], ![true, false, true, false], ![false, true, false, true], ![true, false, false, true],
          ![true, true, false, false], ![false, true, true, false], ![true, false, true, false], ![true, true, false, false]]
      exact (congrArg _ (funext fun V => integral_add16 (fun k fld => tup u V fld (Ms k) (cs k)) (fun k => hif V _ _))).trans
        (integral_add16 (fun k V => ∫ fld, tup u V fld (Ms k) (cs k) ∂fieldMeasure (2 ^ d)) (fun k => hiV _ _))
  have havg_anch (u : FactorySpace (2 ^ d) J₀) (heq : u.2 = w.2) (huX : order lam u.1) (huo : order lam (wSpec u.1))
      (huw : ∀ p q, |wind lam (sourceImage lam b₀) u.1 (wSpec u.1 p) (wSpec u.1 q)| ≤ ε_w)
      (hud : Real.sqrt (D⁻¹ * ∑ p : Fin (2 ^ d), |wSpec u.1 p - classicalLocation hl p| ^ 2) ≤ d_w)
      (M : Fin 4 → Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ) (c : Fin 4 → Bool) (r : Fin 4 → ℝ) (hr : ∀ k, 0 ≤ r k) (hM : ∀ k, ‖M k‖ ≤ r k) (hc1 : ∀ k, c k = true → 1 ≤ r k) :
      ‖avgT u M c‖ ≤ C_good * ((h : ℝ) + 1) ^ (4 * s + 8) * polyWallR lam ^ (4 * h) * (r 0 * r 1 * r 2 * r 3) ∧
      ‖avgT u M c - anchT M‖ ≤ C_g * ((h : ℝ) + 1) ^ (4 * s + 11) * polyWallR lam ^ (4 * h) * (D⁻¹ + ε_w + d_w) * (r 0 * r 1 * r 2 * r 3) := by
    cases u with | mk uX u2 =>
    dsimp only at heq huX huo huw hud ⊢; subst heq
    obtain ⟨maj_u, hmaj_ui, _, _, hpu⟩ := hfield hDpos h sl uX (wSpec uX) (hX_all uX huX).1 (hX_all uX huX).2.1 (hX_all uX huX).2.2.1 (hX_all uX huX).2.2.2
    have hgd V := (hpu V M c r hr hM hc1).2.2.2 hεw hdw huo huw hud hdet
    have hiV : Integrable (fun V => ∫ fld, tup (uX, w.2) V fld M c ∂fieldMeasure (2 ^ d)) (Joint.joint (FibreOf sl)) :=
      (continuous_of_dominated (F := fun V fld => tup (uX, w.2) V fld M c) (fun V => (hpu V M c r hr hM hc1).1.aestronglyMeasurable)
        (fun V => hae_ζ.mono fun fld hζ => (hpu V M c r hr hM hc1).2.1 fld hζ)
        (hmaj_ui.mul_const _) (ae_of_all _ fun fld => hcont_V (uX, w.2) fld M c)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have ha_rw : avgT (uX, w.2) M c - anchT M = ∫ V, ((∫ fld, tup (uX, w.2) V fld M c ∂fieldMeasure (2 ^ d)) -
        rawFourCycleObs4 lam (classicalLocation hl) s h (offDiagMat (blockFrameConj sl V (M 0))) (offDiagMat (blockFrameConj sl V (M 1))) (offDiagMat (blockFrameConj sl V (M 2))) (offDiagMat (blockFrameConj sl V (M 3)))) ∂Joint.joint (FibreOf sl) :=
      (integral_sub hiV ((cont_rawA hl sl s h M).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).symm
    exact ⟨(norm_integral_le_of_norm_le_const (ae_of_all _ fun V => (hgd V).1)).trans (by rw [probReal_univ, mul_one]),
      by rw [ha_rw]; exact (norm_integral_le_of_norm_le_const (ae_of_all _ fun V => (hgd V).2)).trans (by rw [probReal_univ, mul_one])⟩
  have hPw_nn : 0 ≤ polyWallR lam ^ (4 * h) := pow_nonneg (zero_le_one.trans (polyWallR_ge_one hl)) _
  let K0 := C_g * ((h : ℝ) + 1) ^ (4 * s + 11) * polyWallR lam ^ (4 * h) * (D⁻¹ + ε_w + d_w)
  let K1 := C_v * ((h : ℝ) + 1) ^ (4 * s + 8) * polyWallR lam ^ (4 * h) * D ^ (-(1 / 2 : ℝ)) + C_m * ((h : ℝ) + 1) ^ (4 * s + 11) * (J : ℝ) ^ (-(2 / 3 : ℝ))
  have h0z (u : FactorySpace (2 ^ d) J₀) (hc : ¬(goodAdmitted hJ₀ hJ Mbar εH εOcc nBar u.2.2 u.2.1 Q₀ ∧ chartEventE hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star u.2.2 u.2.1)) :
      a1 u ξ = 0 ∧ a2 u ξ = 0 :=
    ⟨by dsimp only [a1]; exact integral_eq_zero_of_ae (ae_of_all _ fun V => integral_eq_zero_of_ae (ae_of_all _ fun fld => show sampleFullFourCycleDeriv1 hl h₀ P wSpec hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star u V fld ξ = 0 by simp only [sampleFullFourCycleDeriv1, if_neg hc])),
     by dsimp only [a2]; exact integral_eq_zero_of_ae (ae_of_all _ fun V => integral_eq_zero_of_ae (ae_of_all _ fun fld => show sampleFullFourCycleDeriv2 hl h₀ P wSpec hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star u V fld ξ = 0 by simp only [sampleFullFourCycleDeriv2, if_neg hc]))⟩
  have hgd_w := hlift_op (w := w) hξ (by positivity : 0 ≤ C_good * ((h : ℝ) + 1) ^ (4 * s + 8) * polyWallR lam ^ (4 * h))
    (avgT w) (fun _ _ => True) (fun M c r _ hr hM hc1 => (havg_anch w rfl hwX hwo hwind hd_w M c r hr hM hc1).1)
    (fun _ _ => trivial) (fun _ _ => trivial) (F0 := a0 w ξ) (F1 := a1 w ξ) (F2 := a2 w ξ) rfl
    (fun hc => havg_eq w hwX hc) (fun hc => h0z w hc)
  have hcmp_w := hlift_op (w := w) hξ (K := K0 + K1) (by dsimp only [K0, K1]; positivity)
    (fun M c => avgT w M c - srT M)
    (fun A b => (b = true → ∃ M_c, Joint.Core (asBlocks sl A) D M_c) ∧ (b = false → ∀ u i j, Joint.rows (asBlocks sl A) u u i j = 0))
    (fun M c r hp hr hM hc1 => by
      have ha := (havg_anch w rfl hwX hwo hwind hd_w M c r hr hM hc1).2
      have hb := (hanch hDpos hJ₀ hJ hJ₀D hJD h w.2.2 M r hr hM fun k => by cases hck : c k; exact Or.inr ((hp k).2 hck); exact Or.inl ⟨hc1 k hck, (hp k).1 hck⟩).2
      exact ((norm_sub_le_norm_sub_add_norm_sub _ (anchT M) _).trans (add_le_add ha hb)).trans_eq (by dsimp only [K0, K1]; ring))
    (fun A hA => ⟨fun _ => hA, by simp⟩) (fun A hA => ⟨by simp, fun _ => hA⟩)
    (F0 := a0 w ξ - sampleFourCycle hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star w ξ)
    (F1 := a1 w ξ - sampleFourCycleDeriv1 hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star w ξ)
    (F2 := a2 w ξ - sampleFourCycleDeriv2 hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star w ξ)
    (by have := (sampleRawFourCycle_eq_sampleFourCycle_slotRep hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star w ξ).1
        rw [← this, sampleRawFourCycle, ← rawFourCycleObs4_diag]; rfl)
    (fun hc => by
      have hs := sampleRawFourCycle_eq_sampleFourCycle_slotRep hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star w ξ
      refine ⟨fun η => by rw [ContinuousLinearMap.sub_apply, (havg_eq w hwX hc).1 η, ← hs.2.1]; simp only [sampleRawFourCycleDeriv1, if_pos hc, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk, srT, ← sub_add_sub_comm]; rfl,
        fun ζ η => by
          rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.sub_apply, (havg_eq w hwX hc).2 ζ η, ← hs.2.2, sampleRawFourCycleDeriv2, if_pos hc]
          simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk, srT, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
          dsimp only [D]
          rw [chartBlocksDeriv2_symm (FibreOf sl) ((2 ^ d : ℕ) : ℝ) _ _ ξ ζ η]
          exact sub_add4_add12_swap _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _⟩)
    (fun hc => ⟨by rw [(h0z w hc).1, sampleFourCycleDeriv1, if_neg hc, _root_.sub_self], by rw [(h0z w hc).2, sampleFourCycleDeriv2, if_neg hc, _root_.sub_self]⟩)
  refine ⟨hgd_w.2.2.trans_eq (by ring), hcmp_w.1.trans_eq (by dsimp only [K0, K1]; ring),
    hcmp_w.2.1.trans_eq (by dsimp only [K0, K1]; ring), hcmp_w.2.2.trans_eq (by dsimp only [K0, K1]; ring), ?_⟩
  intro heq hw'X hw'o hw'w hw'd
  cases w' with | mk w'X w'2 =>
  dsimp only at heq hw'X hw'o hw'w hw'd ⊢; subst heq
  have hdiff := hlift_op (w := w) hξ (by dsimp only [K0]; positivity : 0 ≤ 2 * K0)
    (fun M c => avgT w M c - avgT (w'X, w.2) M c) (fun _ _ => True)
    (fun M c r _ hr hM hc1 => by
      have ha := (havg_anch w rfl hwX hwo hwind hd_w M c r hr hM hc1).2
      have hb := (havg_anch (w'X, w.2) rfl hw'X hw'o hw'w hw'd M c r hr hM hc1).2
      rw [norm_sub_rev] at hb; exact ((norm_sub_le_norm_sub_add_norm_sub _ (anchT M) _).trans (add_le_add ha hb)).trans_eq (by dsimp only [K0]; ring))
    (fun _ _ => trivial) (fun _ _ => trivial)
    (F0 := a0 w ξ - a0 (w'X, w.2) ξ) (F1 := a1 w ξ - a1 (w'X, w.2) ξ) (F2 := a2 w ξ - a2 (w'X, w.2) ξ)
    (by dsimp only [a0, avgT, avgFullFourCycle, sampleFullFourCycle, tup, hT_eq, fullPhysMat]; simp only [↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]; rfl)
    (fun hc =>
      ⟨fun η => by rw [ContinuousLinearMap.sub_apply, (havg_eq w hwX hc).1 η, (havg_eq (w'X, w.2) hw'X hc).1 η]; simp only [← sub_add_sub_comm],
       fun ζ η => by rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.sub_apply, (havg_eq w hwX hc).2 ζ η, (havg_eq (w'X, w.2) hw'X hc).2 ζ η]; simp only [← sub_add_sub_comm]⟩)
    (fun hc => ⟨by rw [(h0z w hc).1, (h0z (w'X, w.2) hc).1, _root_.sub_self], by rw [(h0z w hc).2, (h0z (w'X, w.2) hc).2, _root_.sub_self]⟩)
  exact ⟨hdiff.1.trans_eq (by dsimp only [K0]; ring), hdiff.2.1.trans_eq (by dsimp only [K0]; ring)⟩

/-! ### Section 3: Master M4B.3b-R Physical Response Package & Selected Instantiation -/

abbrev FullPhysicalResponseProp {lam b₀ c : ℝ} (hl : 0 < lam) (h₀ : 0 < b₀) (s : ℕ) (hs : 3 ≤ s)
    (P : ℕ → ℝ → ℝ → ℝ) (wSpec : ∀ D, (Fin D → ℝ) → Fin D → ℝ) : Prop :=
  let A_star := effAStar hl (by omega : 2 ≤ s); let G_star := effGStar hl (by omega : 2 ≤ s)
    ∃ r_phys C_phys I_s C_B : ℝ,
      0 < r_phys ∧ 0 < C_phys ∧ 0 < I_s ∧ 0 < C_B ∧ r_phys ≤ chartFixedRadius A_star G_star / 2 ∧
      ∀ (L : ComplexLaboratory lam) (hSeq : ℕ → ℕ),
        Tendsto (fun i => (hSeq i : ℝ) / Real.log (((2 ^ L.N i : ℕ) : ℝ))) atTop (𝓝 0) →
        ∀ (c_target : ∀ i, HsHead s (hSeq i)),
          Tendsto (fun i => (((2 ^ L.N i : ℕ) : ℝ)⁻¹ ^ 2) * ‖c_target i‖) atTop (𝓝 0) →
          (∀ᶠ i in atTop,
            (∀ (ξ : (Fin (2 ^ L.N i) → ℝ) → HsHead s (hSeq i)), Measurable ξ →
              (∀ X, ‖ξ X‖ ≤ chartFixedRadius A_star G_star) →
              Integrable (fun w => avgFullFourCycle hl h₀ P (wSpec (2 ^ L.N i)) (effJ0_pos hl c L i) (effJ_pos hl c L i)
                (selectedMbar lam) (factoryHaarTol L.N i) (factoryOccTol L.N i) (effMeanCount hl c L i) (effQ0 hl c L i)
                s (hSeq i) A_star G_star w (ξ w.1)) (effFactoryMeasure hl c L i)) ∧
            ∀ ξ ∈ Metric.ball (0 : HsHead s (hSeq i)) (chartFixedRadius A_star G_star),
              HasFDerivAt (physFullMeanMap (c := c) hl h₀ P wSpec L s hSeq A_star G_star c_target i)
                (physFullMeanMapDeriv1 (c := c) hl h₀ P wSpec L s hSeq A_star G_star i ξ) ξ ∧
              HasFDerivAt (physFullMeanMapDeriv1 (c := c) hl h₀ P wSpec L s hSeq A_star G_star i)
                (physFullMeanMapDeriv2 (c := c) hl h₀ P wSpec L s hSeq A_star G_star i ξ) ξ ∧
              physFullMeanMapDeriv1 (c := c) hl h₀ P wSpec L s hSeq A_star G_star i ξ =
                ∫ X, condFullFourCycleDeriv1 (c := c) hl h₀ P wSpec L s hSeq A_star G_star i X ξ ∂law lam (2 ^ L.N i) ∧
              AEStronglyMeasurable (fun X => condFullFourCycleDeriv1 (c := c) hl h₀ P wSpec L s hSeq A_star G_star i X ξ) (law lam (2 ^ L.N i)) ∧
              physFullMeanMap (c := c) hl h₀ P wSpec L s hSeq A_star G_star c_target i ξ =
                (∫ X, condFullFourCycle (c := c) hl h₀ P wSpec L s hSeq A_star G_star i X ξ ∂law lam (2 ^ L.N i)) -
                  (HsHead.toSubEquiv s (hSeq i)).symm (nativeFourCycleTarget hl (hSeq i) 0) - (((2 ^ L.N i : ℕ) : ℝ)⁻¹ ^ 2) • c_target i ∧
              AEStronglyMeasurable (fun X => condFullFourCycle (c := c) hl h₀ P wSpec L s hSeq A_star G_star i X ξ) (law lam (2 ^ L.N i)) ∧
              (∀ X : Fin (2 ^ L.N i) → ℝ, order lam X →
                HasFDerivAt (condFullFourCycle (c := c) hl h₀ P wSpec L s hSeq A_star G_star i X)
                  (condFullFourCycleDeriv1 (c := c) hl h₀ P wSpec L s hSeq A_star G_star i X ξ) ξ ∧
                HasFDerivAt (condFullFourCycleDeriv1 (c := c) hl h₀ P wSpec L s hSeq A_star G_star i X)
                  (condFullFourCycleDeriv2 (c := c) hl h₀ P wSpec L s hSeq A_star G_star i X ξ) ξ ∧
                ‖condFullFourCycle (c := c) hl h₀ P wSpec L s hSeq A_star G_star i X ξ‖ ≤
                  C_B * ((2 ^ L.N i : ℕ) : ℝ) ^ 3 * ((hSeq i : ℝ) + 1) ^ (4 * s + 8) * chamberChebR lam ^ (4 * hSeq i) ∧
                ‖condFullFourCycleDeriv1 (c := c) hl h₀ P wSpec L s hSeq A_star G_star i X ξ‖ ≤
                  C_B * ((2 ^ L.N i : ℕ) : ℝ) ^ 3 * ((hSeq i : ℝ) + 1) ^ (4 * s + 8) * chamberChebR lam ^ (4 * hSeq i) ∧
                ‖condFullFourCycleDeriv2 (c := c) hl h₀ P wSpec L s hSeq A_star G_star i X ξ‖ ≤
                  C_B * ((2 ^ L.N i : ℕ) : ℝ) ^ 3 * ((hSeq i : ℝ) + 1) ^ (4 * s + 8) * chamberChebR lam ^ (4 * hSeq i) ∧
                (X ∉ rareParam hl (1 / 4) (2 ^ L.N i) →
                  ‖condFullFourCycleDeriv2 (c := c) hl h₀ P wSpec L s hSeq A_star G_star i X ξ‖ ≤
                    C_B * ((hSeq i : ℝ) + 1) ^ (4 * s + 8) * polyWallR lam ^ (4 * hSeq i)))) ∧
          Tendsto (fun i => ‖physFullMeanMap (c := c) hl h₀ P wSpec L s hSeq A_star G_star c_target i 0‖) atTop (𝓝 0) ∧
          Tendsto (fun i => ‖physFullMeanMapDeriv1 (c := c) hl h₀ P wSpec L s hSeq A_star G_star i 0 -
            cyclicTOpHs hl s (hSeq i) (effTheta hl c L i)‖) atTop (𝓝 0) ∧
          (∀ᶠ i in atTop, ∃ e : HsHead s (hSeq i) ≃L[ℝ] HsHead s (hSeq i),
            e.toContinuousLinearMap = physFullMeanMapDeriv1 (c := c) hl h₀ P wSpec L s hSeq A_star G_star i 0 ∧
            ‖e.symm.toContinuousLinearMap‖ ≤ 4 * I_s) ∧
          (∀ᶠ i in atTop, ∀ ξ : HsHead s (hSeq i), ‖ξ‖ ≤ r_phys →
            ‖physFullMeanMapDeriv2 (c := c) hl h₀ P wSpec L s hSeq A_star G_star i ξ‖ ≤ C_phys) ∧
          (∀ {δ : ℝ}, 0 < δ → δ < 1 / 2 →
            ∃ η : ℕ → ℝ, (∀ i, 0 ≤ η i) ∧ Tendsto (fun i => ((hSeq i : ℝ) + 1) * η i) atTop (𝓝 0) ∧
              (∀ ε : ℝ, 0 < ε → Tendsto (fun i => ((2 ^ L.N i : ℕ) : ℝ) ^ (1 - δ - ε) * ((hSeq i : ℝ) + 1) * η i) atTop (𝓝 0)) ∧
              (∀ᶠ i in atTop, ∀ ξ : HsHead s (hSeq i), ‖ξ‖ ≤ r_phys →
                ∀ X : Fin (2 ^ L.N i) → ℝ, order lam X → X ∉ rareParam hl δ (2 ^ L.N i) →
                  ‖condFullFourCycle (c := c) hl h₀ P wSpec L s hSeq A_star G_star i X ξ -
                    (∫ w, avgFullFourCycle hl h₀ P (wSpec (2 ^ L.N i)) (effJ0_pos hl c L i) (effJ_pos hl c L i)
                      (selectedMbar lam) (factoryHaarTol L.N i) (factoryOccTol L.N i) (effMeanCount hl c L i) (effQ0 hl c L i)
                      s (hSeq i) A_star G_star w ξ ∂effFactoryMeasure hl c L i)‖ ≤ η i ∧
                  ‖condFullFourCycleDeriv1 (c := c) hl h₀ P wSpec L s hSeq A_star G_star i X ξ -
                    physFullMeanMapDeriv1 (c := c) hl h₀ P wSpec L s hSeq A_star G_star i ξ‖ ≤ η i) ∧
              (∀ (ξSeq : ∀ i, HsHead s (hSeq i)), (∀ᶠ i in atTop, ‖ξSeq i‖ ≤ r_phys) →
                Tendsto (fun i => Real.sqrt (∑ a : Fin (hSeq i + 1), ∑ b : Fin (hSeq i + 1),
                  ‖(∫ X, (whitenedAug lam (2 ^ L.N i) (hSeq i) X a * whitenedAug lam (2 ^ L.N i) (hSeq i) X b) •
                      condFullFourCycleDeriv1 (c := c) hl h₀ P wSpec L s hSeq A_star G_star i X (ξSeq i) ∂law lam (2 ^ L.N i)) -
                    (if a = b then physFullMeanMapDeriv1 (c := c) hl h₀ P wSpec L s hSeq A_star G_star i (ξSeq i) else 0)‖ ^ 2))
                  atTop (𝓝 0)))

theorem m4b3br_full_physical_response_package (bey : BohrBeyRigidity.BeyTheorem24) (published : Closure.Approximate.MeckesConcentration.MeckesMeckesCor17)
    {lam b₀ c : ℝ} (hl : 0 < lam) (h₀ : 0 < b₀) (hc : 0 < c) {s : ℕ} (hs : 3 ≤ s)
    (P : ℕ → ℝ → ℝ → ℝ) (hP_m : ∀ n, Measurable (Function.uncurry (P n))) (hP_g : PairGrowth (chamber lam) P)
    (vD : ℕ → ℝ → ℝ) (hvD_m : ∀ D, Measurable (vD D)) (hvD_s : driftSmall lam vD) :
    FullPhysicalResponseProp (c := c) hl h₀ s hs P (fun D => displaced lam b₀ vD D) := by
  dsimp only [FullPhysicalResponseProp]
  let A_star := effAStar hl (by omega : 2 ≤ s); let G_star := effGStar hl (by omega : 2 ≤ s)
  let wSpec := fun D => displaced lam b₀ vD D
  have hs2 : 2 ≤ s := by omega
  have hA_nn : 0 ≤ A_star := (effAStar_pos hl hs2).le; have hG_nn : 0 ≤ G_star := (effGStar_pos hl hs2).le
  obtain ⟨r_cell, C_cell, hr_cell, hC_cell, hr_le_half, hcell_hess⟩ := physMeanMap_uniform_hessian (c := c) hl hc hs published
  obtain ⟨_, I_s, θ_star, _, _, _, hIs, hθ_star, _, _, hinv_nat⟩ := cyclicTOp_uniform_hs_inverse hl s
  obtain ⟨C_raw, _, hCraw, _, hraw_bd, _⟩ := sampleRawFourCycle_wall_bounds hl hs2 (le_trans zero_le_one (selectedMbar_ge_one lam)) hA_nn hG_nn
  obtain ⟨C_s, hCs, hps_ev⟩ := pairAmpScale_bounds hl h₀ hP_g
  obtain ⟨C_all, hCall, hwa_ev, hwg_ev⟩ := wind_shiftField_anchor_bound bey hl h₀ hvD_s
  obtain ⟨K_ch, K_good, K_g, K_v, K_m, hKch, hKgd, hKg, hKv, hKm, hsc⟩ := full_sample_c2_and_comp hl h₀ hs2 P hP_m C_s C_all hCs hCall hA_nn hG_nn
  let C_B := max K_ch K_good; let r0 := chartFixedRadius A_star G_star
  refine ⟨r_cell, C_cell + 1, I_s, C_B, hr_cell, by positivity, hIs, lt_of_lt_of_le hKch (le_max_left _ _), hr_le_half, ?_⟩
  intro L hSeq hsub c_target hct_lim
  let D : ℕ → ℕ := fun i => 2 ^ L.N i
  have hD_top : Tendsto D atTop atTop := by simpa [D, Quenched.dimension] using (Quenched.increasing L.size).tendsto_atTop
  have hDr_top : Tendsto (fun i => (D i : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hD_top
  have hN1_ev : ∀ᶠ i in atTop, 1 ≤ L.N i := (hD_top.eventually_ge_atTop 2).mono fun i h2 => Nat.pos_of_ne_zero fun h0 => by simp [D, h0] at h2
  have hD'lim : Tendsto (fun n => max 2 (D n)) atTop atTop := tendsto_atTop_mono (fun n => le_max_right 2 (D n)) hD_top
  have hD'eq : ∀ᶠ n in atTop, max 2 (D n) = D n := (hD_top.eventually_ge_atTop 2).mono fun _ h => max_eq_right h
  have hr0_pos : 0 < r0 := chartFixedRadius_pos A_star G_star
  have hr_le_R : r_cell ≤ r0 := hr_le_half.trans (by linarith)
  have hR_ch_ge1 : 1 ≤ chamberChebR lam ^ 4 := one_le_pow₀ (chamberChebR_ge_one hl)
  have hR_pw_ge1 : 1 ≤ polyWallR lam ^ 4 := one_le_pow₀ (polyWallR_ge_one hl)
  have hall_ev : ∀ᶠ i in atTop, 1 ≤ L.N i ∧ ∀ X : Fin (D i) → ℝ, order lam X →
      (∀ p, |wSpec (D i) X p| ≤ chamber lam) ∧ (∀ p q, |pairAmpScale hl h₀ P (wSpec (D i) X) p q| ≤ 2) ∧
      (∀ p q, |pairAmpScale hl h₀ P (wSpec (D i) X) p q - 1| ≤ C_s * (D i : ℝ) ^ (-(7 / 4 : ℝ))) ∧
      (∀ p q, |wind lam (sourceImage lam b₀) X (wSpec (D i) X p) (wSpec (D i) X q)| ≤ C_all) := by
    filter_upwards [hN1_ev, hD_top.eventually hwa_ev, hD_top.eventually hps_ev] with i hN1 hwa hps
    exact ⟨hN1, fun X hX => ⟨(hwa X hX).1, fun p q => (hps _ (hwa X hX).1 p q).1, fun p q => (hps _ (hwa X hX).1 p q).2,
      fun p q => (hwa X hX).2 _ _ ((hwa X hX).1 p) ((hwa X hX).1 q)⟩⟩
  have hlayer (i : ℕ) (hN1 : 1 ≤ L.N i) (hXa : ∀ X : Fin (D i) → ℝ, order lam X →
      (∀ p, |wSpec (D i) X p| ≤ chamber lam) ∧ (∀ p q, |pairAmpScale hl h₀ P (wSpec (D i) X) p q| ≤ 2) ∧
      (∀ p q, |pairAmpScale hl h₀ P (wSpec (D i) X) p q - 1| ≤ C_s * (D i : ℝ) ^ (-(7 / 4 : ℝ))) ∧
      (∀ p q, |wind lam (sourceImage lam b₀) X (wSpec (D i) X p) (wSpec (D i) X q)| ≤ C_all)) := by
    have hD2 : 2 ≤ D i := by simpa [D] using Nat.pow_le_pow_right (by norm_num) hN1
    haveI : IsProbabilityMeasure (effFactoryMeasure hl c L i) := effFactoryMeasure_isProbability hl c L hN1
    haveI : IsProbabilityMeasure (effInnerMeasure hl c L i) := effInnerMeasure_isProbability hl c L i
    haveI : IsProbabilityMeasure (law lam (D i)) := WallInverse.probability hl hD2
    let Bch := K_ch * (D i : ℝ) ^ 3 * ((hSeq i : ℝ) + 1) ^ (4 * s + 8) * chamberChebR lam ^ (4 * hSeq i)
    have hBch_nn : 0 ≤ Bch := by dsimp only [Bch]; exact mul_nonneg (by positivity) (pow_nonneg (zero_le_one.trans (chamberChebR_ge_one hl)) _)
    have hwm : Measurable (wSpec (D i)) := displaced_measurable hl b₀ (hvD_m (D i))
    have hsi := hsc hN1 (effJ0_pos hl c L i) (effJ_pos hl c L i) (effJ0_dvd hl c L i) (effJ_dvd hl c L i)
      (factoryHaarTol L.N i) (factoryOccTol L.N i) (effMeanCount hl c L i) (effQ0 hl c L i) (hSeq i) (wSpec (D i)) hwm hXa
    have h4 := fun ξ (hξ : ξ ∈ Metric.ball 0 r0) => c2_integral_layer (effFactoryMeasure hl c L i) hBch_nn
      (fun x => (sampleFullFourCycle_joint_measurable_rawDep hl h₀ P hP_m _ hwm (effJ0_pos hl c L i) (effJ_pos hl c L i) _ _ _ _ _ _ _ A_star G_star (fun _ => x) measurable_const).aestronglyMeasurable)
      ((ae_order_effFactoryMeasure hl c L hN1).mono fun w hw => hsi.1 w hw) hξ
    have h3 (X : Fin (D i) → ℝ) (hX : order lam X) := fun ξ (hξ : ξ ∈ Metric.ball 0 r0) => c2_integral_layer (effInnerMeasure hl c L i) hBch_nn
      (fun x => ((sampleFullFourCycle_joint_measurable_rawDep hl h₀ P hP_m _ hwm (effJ0_pos hl c L i) (effJ_pos hl c L i) _ _ _ _ _ _ _ A_star G_star (fun _ => x) measurable_const).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
      (ae_of_all _ fun uv => hsi.1 (X, uv) hX) hξ
    exact And.intro hsi (And.intro h4 (And.intro h3 hBch_nn))
  -- Helper: rate `(h+1)^p * R^(4h) * D^{-α} → 0`
  have hsub_kill (R α : ℝ) (hR : 1 ≤ R) (hα : 0 < α) (p : ℕ) :
      Tendsto (fun i => ((hSeq i : ℝ) + 1) ^ p * R ^ (4 * hSeq i) * (D i : ℝ) ^ (-α)) atTop (𝓝 0) :=
    (sublog_exp_mul_rpow_tendsto_zero hD_top hsub (one_le_pow₀ hR) hα p).congr fun i => by rw [← pow_mul, mul_comm 4]
  -- Helper: deterministic operator bound eventually holds for any `δ < 1/2`
  have hdet_of (δ C_δ : ℝ) (hδlt : δ < 1 / 2) :
      ∀ᶠ i in atTop, (C_s * (D i : ℝ) ^ (-(7 / 4 : ℝ)) + 2 * (C_δ * (D i : ℝ) ^ (-1 + δ))) * Real.sqrt (D i : ℝ) ≤ 1 := by
    have ha := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 5 / 4)).comp hDr_top |>.const_mul C_s
    have hb := (tendsto_rpow_neg_atTop (by linarith : (0 : ℝ) < 1 / 2 - δ)).comp hDr_top |>.const_mul (2 * C_δ)
    filter_upwards [(ha.add hb).eventually (Iic_mem_nhds (by simpa using zero_lt_one)), hD_top.eventually_ge_atTop 1] with i h1 hD1
    have hDp : (0 : ℝ) < D i := Nat.cast_pos.mpr hD1
    rw [Real.sqrt_eq_rpow, add_mul, mul_assoc, mul_assoc, mul_assoc, ← Real.rpow_add hDp, ← Real.rpow_add hDp]
    dsimp only [Function.comp_apply] at h1
    rw [show -(7 / 4 : ℝ) + 1 / 2 = -(5 / 4 : ℝ) by norm_num, show -1 + δ + 1 / 2 = -(1 / 2 - δ) by ring]
    linarith only [h1]
  -- Helper: exponential tail `D^3 * (h+1)^p * R^(4h) * (2 * D * exp(-D^cRig))` times `D^k` → 0
  have htail_kill (cRig k : ℝ) (hcRig : 0 < cRig) (R : ℝ) (hR : 1 ≤ R) (p : ℕ) :
      Tendsto (fun i => (D i : ℝ) ^ k * (((D i : ℝ) ^ 3 * ((hSeq i : ℝ) + 1) ^ p * R ^ (4 * hSeq i)) * (2 * ((D i : ℝ) * Real.exp (-(D i : ℝ) ^ cRig))))) atTop (𝓝 0) := by
    have ha := hsub_kill R 1 hR one_pos p
    have hb := (ward_rank_exponential_tail_tendsto hcRig (k + 5) hD'lim).const_mul 2
    have hab : Tendsto (fun i => ((hSeq i : ℝ) + 1) ^ p * R ^ (4 * hSeq i) * (D i : ℝ) ^ (-1 : ℝ) * (2 * ((max 2 (D i) : ℝ) ^ (k + 5) * Real.exp (-(max 2 (D i) : ℝ) ^ cRig)))) atTop (𝓝 0) := by
      simpa [mul_zero] using ha.mul hb
    refine hab.congr' ?_
    filter_upwards [hD_top.eventually_ge_atTop 2] with i hD2
    have hDp : (0 : ℝ) < D i := Nat.cast_pos.mpr (by omega)
    rw [show max (2 : ℝ) (D i : ℝ) = (D i : ℝ) from max_eq_right (Nat.ofNat_le_cast.mpr hD2)]
    have hrw : (D i : ℝ) ^ k * (D i : ℝ) ^ 3 * (D i : ℝ) = (D i : ℝ) ^ (-1 : ℝ) * (D i : ℝ) ^ (k + 5) := by
      rw [← Real.rpow_add hDp, ← Real.rpow_natCast (D i : ℝ) 3, ← Real.rpow_add hDp, ← Real.rpow_add_one hDp.ne']; congr 1; push_cast; ring
    linear_combination -(2 * ((hSeq i : ℝ) + 1) ^ p * R ^ (4 * hSeq i) * Real.exp (-(D i : ℝ) ^ cRig)) * hrw
  -- Fix `δ₀ = 1/4` for uncentered cell comparison `physFullMeanMap - physMeanMap → 0` (orders 0, 1, 2)
  obtain ⟨C_4, hC4, hwg_4⟩ := hwg_ev (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1 / 2)
  obtain ⟨cRig4, hcRig4, hTail4⟩ := ranked_tail_param bey hl (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1 / 2) (fun n => max 2 (D n)) (fun _ => le_max_left 2 _) hD'lim
  have hdet_4 := hdet_of (1 / 4) C_4 (by norm_num)
  let ε_cell (i : ℕ) : ℝ :=
    (K_g * ((hSeq i : ℝ) + 1) ^ (4 * s + 11) * polyWallR lam ^ (4 * hSeq i) * ((D i : ℝ)⁻¹ + 2 * C_4 * (D i : ℝ) ^ (-3 / 4 : ℝ)) +
     K_v * ((hSeq i : ℝ) + 1) ^ (4 * s + 8) * polyWallR lam ^ (4 * hSeq i) * (D i : ℝ) ^ (-(1 / 2 : ℝ)) +
     K_m * ((hSeq i : ℝ) + 1) ^ (4 * s + 11) * (effJ hl c L i : ℝ) ^ (-(2 / 3 : ℝ))) +
    (K_ch + C_raw) * ((D i : ℝ) ^ 3 * ((hSeq i : ℝ) + 1) ^ (4 * s + 8) * chamberChebR lam ^ (4 * hSeq i)) * (2 * ((D i : ℝ) * Real.exp (-(D i : ℝ) ^ cRig4)))
  have hε_lim : Tendsto ε_cell atTop (𝓝 0) := by
    have t1 : Tendsto (fun i => K_g * ((hSeq i : ℝ) + 1) ^ (4 * s + 11) * polyWallR lam ^ (4 * hSeq i) * (D i : ℝ)⁻¹) atTop (𝓝 0) :=
      (mul_zero K_g ▸ (hsub_kill (polyWallR lam) 1 (polyWallR_ge_one hl) one_pos (4 * s + 11)).const_mul K_g).congr fun i => by rw [Real.rpow_neg_one]; ring
    have t2 : Tendsto (fun i => K_g * ((hSeq i : ℝ) + 1) ^ (4 * s + 11) * polyWallR lam ^ (4 * hSeq i) * (2 * C_4 * (D i : ℝ) ^ (-3 / 4 : ℝ))) atTop (𝓝 0) :=
      (mul_zero (K_g * (2 * C_4)) ▸ (hsub_kill (polyWallR lam) (3 / 4) (polyWallR_ge_one hl) (by norm_num) (4 * s + 11)).const_mul (K_g * (2 * C_4))).congr fun i => by rw [show (-3 / 4 : ℝ) = -(3 / 4 : ℝ) by norm_num]; ring
    have t3 : Tendsto (fun i => K_v * ((hSeq i : ℝ) + 1) ^ (4 * s + 8) * polyWallR lam ^ (4 * hSeq i) * (D i : ℝ) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) :=
      (mul_zero K_v ▸ (hsub_kill (polyWallR lam) (1 / 2) (polyWallR_ge_one hl) (by norm_num) (4 * s + 8)).const_mul K_v).congr fun i => by ring
    have t4 := mul_zero K_m ▸ (effJ_rpow_neg_two_thirds_mul_poly_tendsto_zero hl hc L hSeq hsub (4 * s + 11)).const_mul K_m
    have t5 : Tendsto (fun i => (K_ch + C_raw) * ((D i : ℝ) ^ 3 * ((hSeq i : ℝ) + 1) ^ (4 * s + 8) * chamberChebR lam ^ (4 * hSeq i)) * (2 * ((D i : ℝ) * Real.exp (-(D i : ℝ) ^ cRig4)))) atTop (𝓝 0) :=
      (mul_zero (K_ch + C_raw) ▸ (htail_kill cRig4 0 hcRig4 (chamberChebR lam) (chamberChebR_ge_one hl) (4 * s + 8)).const_mul (K_ch + C_raw)).congr fun i => by rw [Real.rpow_zero, one_mul]; ring
    exact (((((t1.add t2).add t3).add t4).add t5).mono_right (by simp only [add_zero]; exact le_rfl)).congr fun i => by dsimp only [ε_cell]; ring
  have hcomp_ev : ∀ᶠ i in atTop, ∀ ξ : HsHead s (hSeq i), ‖ξ‖ ≤ r_cell →
      ‖physFullMeanMap (c := c) hl h₀ P wSpec L s hSeq A_star G_star (fun _ => 0) i ξ - physMeanMap (c := c) hl L s hSeq A_star G_star i ξ‖ ≤ ε_cell i ∧
      ‖physFullMeanMapDeriv1 (c := c) hl h₀ P wSpec L s hSeq A_star G_star i ξ - physMeanMapDeriv1 (c := c) hl L s hSeq A_star G_star i ξ‖ ≤ ε_cell i ∧
      ‖physFullMeanMapDeriv2 (c := c) hl h₀ P wSpec L s hSeq A_star G_star i ξ - physMeanMapDeriv2 (c := c) hl L s hSeq A_star G_star i ξ‖ ≤ ε_cell i := by
    filter_upwards [hall_ev, hD_top.eventually hwg_4, hdet_4, hTail4, hD'eq] with i ⟨hN1, hXa⟩ hwg hdet htail heq
    have hD2 : 2 ≤ D i := by simpa [D] using Nat.pow_le_pow_right (by norm_num) hN1
    have hD1 : (1 : ℝ) ≤ D i := by exact_mod_cast (by omega : 1 ≤ D i)
    haveI : IsProbabilityMeasure (effFactoryMeasure hl c L i) := effFactoryMeasure_isProbability hl c L hN1
    haveI : IsProbabilityMeasure (effInnerMeasure hl c L i) := effInnerMeasure_isProbability hl c L i
    haveI : IsProbabilityMeasure (law lam (D i)) := WallInverse.probability hl hD2
    obtain ⟨hsi, h4, _, _⟩ := hlayer i hN1 hXa
    have hE_m : MeasurableSet {w : FactorySpace (D i) (effJ0 hl c L i) | w.1 ∈ rareParam hl (1 / 4) (D i)} := measurable_fst (measurable_rareParam hl (1 / 4) (D i))
    have hE_pr : (effFactoryMeasure hl c L i).real {w | w.1 ∈ rareParam hl (1 / 4) (D i)} ≤ 2 * ((D i : ℝ) * Real.exp (-(D i : ℝ) ^ cRig4)) := by
      rw [effFactoryMeasure_eq_prod, show {w : FactorySpace (D i) (effJ0 hl c L i) | w.1 ∈ rareParam hl (1 / 4) (D i)} = rareParam hl (1 / 4) (D i) ×ˢ univ from by ext w; simp,
        Measure.real, Measure.prod_prod, measure_univ, mul_one]; generalize max 2 (D i) = m at htail heq; subst heq; exact htail
    intro ξ hξ
    have hξb : ξ ∈ Metric.ball 0 r0 := by rw [Metric.mem_ball, dist_zero_right]; linarith
    have hξR : ‖ξ‖ ≤ r0 := hξ.trans hr_le_R
    have hcr w : ‖sampleFourCycle hl (effJ0_pos hl c L i) (effJ_pos hl c L i) (selectedMbar lam) (factoryHaarTol L.N i) (factoryOccTol L.N i) (effMeanCount hl c L i) (effQ0 hl c L i) s (hSeq i) A_star G_star w ξ‖ ≤ C_raw * ((hSeq i : ℝ) + 1) ^ (4 * s + 8) ∧
        ‖sampleFourCycleDeriv1 hl (effJ0_pos hl c L i) (effJ_pos hl c L i) (selectedMbar lam) (factoryHaarTol L.N i) (factoryOccTol L.N i) (effMeanCount hl c L i) (effQ0 hl c L i) s (hSeq i) A_star G_star w ξ‖ ≤ C_raw * ((hSeq i : ℝ) + 1) ^ (4 * s + 8) ∧
        ‖sampleFourCycleDeriv2 hl (effJ0_pos hl c L i) (effJ_pos hl c L i) (selectedMbar lam) (factoryHaarTol L.N i) (factoryOccTol L.N i) (effMeanCount hl c L i) (effQ0 hl c L i) s (hSeq i) A_star G_star w ξ‖ ≤ C_raw * ((hSeq i : ℝ) + 1) ^ (4 * s + 8) := by
      have hs := sampleRawFourCycle_eq_sampleFourCycle_slotRep hl (effJ0_pos hl c L i) (effJ_pos hl c L i) (selectedMbar lam) (factoryHaarTol L.N i) (factoryOccTol L.N i) (effMeanCount hl c L i) (effQ0 hl c L i) s (hSeq i) A_star G_star w ξ
      rw [← hs.1, ← hs.2.1, ← hs.2.2]; exact hraw_bd hN1 _ _ _ _ _ _ _ _ (fun p => (abs_le.mpr (slotRep_mem hl _ _ w.2.2 p)).trans (band_inside hl).le) hξR
    let Ball := (K_ch + C_raw) * ((D i : ℝ) ^ 3 * ((hSeq i : ℝ) + 1) ^ (4 * s + 8) * chamberChebR lam ^ (4 * hSeq i))
    have hBall_ge : K_ch * (D i : ℝ) ^ 3 * ((hSeq i : ℝ) + 1) ^ (4 * s + 8) * chamberChebR lam ^ (4 * hSeq i) + C_raw * ((hSeq i : ℝ) + 1) ^ (4 * s + 8) ≤ Ball := by
      have h1 : (1 : ℝ) ≤ (D i : ℝ) ^ 3 := one_le_pow₀ hD1; have h2 : 1 ≤ chamberChebR lam ^ (4 * hSeq i) := one_le_pow₀ (chamberChebR_ge_one hl)
      dsimp only [Ball]; nlinarith [show 0 ≤ C_raw * ((hSeq i : ℝ) + 1) ^ (4 * s + 8) by positivity, show 1 ≤ (D i : ℝ) ^ 3 * chamberChebR lam ^ (4 * hSeq i) by nlinarith]
    have hpw_nn : 0 ≤ polyWallR lam ^ (4 * hSeq i) := pow_nonneg (zero_le_one.trans (polyWallR_ge_one hl)) _
    have hch_nn : 0 ≤ chamberChebR lam ^ (4 * hSeq i) := pow_nonneg (zero_le_one.trans (chamberChebR_ge_one hl)) _
    have hdo {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (f g : FactorySpace (D i) (effJ0 hl c L i) → F)
        (hf : Integrable f (effFactoryMeasure hl c L i)) (hg : Integrable g (effFactoryMeasure hl c L i))
        (hgd : ∀ w, order lam w.1 → w.1 ∉ rareParam hl (1 / 4) (D i) → ‖f w - g w‖ ≤
          K_g * ((hSeq i : ℝ) + 1) ^ (4 * s + 11) * polyWallR lam ^ (4 * hSeq i) * ((D i : ℝ)⁻¹ + C_4 * (D i : ℝ) ^ (-1 + 1 / 4 : ℝ) + C_4 * (D i : ℝ) ^ (-1 + 1 / 4 : ℝ)) +
          K_v * ((hSeq i : ℝ) + 1) ^ (4 * s + 8) * polyWallR lam ^ (4 * hSeq i) * (D i : ℝ) ^ (-(1 / 2 : ℝ)) + K_m * ((hSeq i : ℝ) + 1) ^ (4 * s + 11) * (effJ hl c L i : ℝ) ^ (-(2 / 3 : ℝ)))
        (hal : ∀ w, order lam w.1 → ‖f w‖ ≤ K_ch * (D i : ℝ) ^ 3 * ((hSeq i : ℝ) + 1) ^ (4 * s + 8) * chamberChebR lam ^ (4 * hSeq i) ∧ ‖g w‖ ≤ C_raw * ((hSeq i : ℝ) + 1) ^ (4 * s + 8)) :
        ‖(∫ w, f w ∂effFactoryMeasure hl c L i) - ∫ w, g w ∂effFactoryMeasure hl c L i‖ ≤ ε_cell i := by
      rw [← integral_sub hf hg]
      refine (norm_integral_split' _ hE_m (by positivity) ((ae_order_effFactoryMeasure hl c L hN1).mono fun w hw hnot => hgd w hw hnot)
        (b := Ball) ((ae_order_effFactoryMeasure hl c L hN1).mono fun w hw => (norm_sub_le _ _).trans (show ‖f w‖ + ‖g w‖ ≤ Ball by linarith only [(hal w hw).1, (hal w hw).2, hBall_ge]))).trans ?_
      dsimp only [ε_cell, Ball]; rw [show (-1 + 1 / 4 : ℝ) = -3 / 4 by norm_num]
      have hm := mul_le_mul_of_nonneg_left hE_pr (by positivity : 0 ≤ (K_ch + C_raw) * ((D i : ℝ) ^ 3 * ((hSeq i : ℝ) + 1) ^ (4 * s + 8) * chamberChebR lam ^ (4 * hSeq i)))
      have heq1 : K_g * ((hSeq i : ℝ) + 1) ^ (4 * s + 11) * polyWallR lam ^ (4 * hSeq i) * ((D i : ℝ)⁻¹ + C_4 * (D i : ℝ) ^ (-3 / 4 : ℝ) + C_4 * (D i : ℝ) ^ (-3 / 4 : ℝ)) = K_g * ((hSeq i : ℝ) + 1) ^ (4 * s + 11) * polyWallR lam ^ (4 * hSeq i) * ((D i : ℝ)⁻¹ + 2 * C_4 * (D i : ℝ) ^ (-3 / 4 : ℝ)) := by ring
      linarith only [hm, heq1]
    have hgb (w : FactorySpace (2 ^ L.N i) (effJ0 hl c L i)) (hw : order lam w.1) (hnot : w.1 ∉ rareParam hl (1 / 4) (D i)) :=
      have g := hwg w.1 hw hnot
      hsi.2 w w (by positivity) (by positivity) hw g.1 (fun p q => g.2.2.1 _ _ ((hXa w.1 hw).1 p) ((hXa w.1 hw).1 q)) g.2.1 hdet ξ hξb
    exact ⟨by unfold physFullMeanMap physMeanMap; simp only [smul_zero, sub_zero, sub_sub_sub_cancel_right]
              exact hdo (F := HsHead s (hSeq i)) _ _ (h4 ξ hξb).2.2.1 (Integrable.of_bound (sampleFourCycle_measurable hl _ _ _ _ _ _ _ _ _ _ _ ξ).aestronglyMeasurable _ (ae_of_all _ fun w => (hcr w).1))
                (fun w hw hn => (hgb w hw hn).2.1) (fun w hw => ⟨(hsi.1 w hw ξ hξR).1, (hcr w).1⟩),
      hdo (F := HsOp s (hSeq i)) _ _ (h4 ξ hξb).2.2.2.1 (Integrable.of_bound (sampleFourCycleDeriv1_measurable hl hN1 _ _ _ _ _ _ _ _ _ _ _ ξ).aestronglyMeasurable _ (ae_of_all _ fun w => (hcr w).2.1))
        (fun w hw hn => (hgb w hw hn).2.2.1) (fun w hw => ⟨(hsi.1 w hw ξ hξR).2.1, (hcr w).2.1⟩),
      hdo (F := HsHead s (hSeq i) →L[ℝ] HsOp s (hSeq i)) _ _ (h4 ξ hξb).2.2.2.2.1 (Integrable.of_bound (sampleFourCycleDeriv2_measurable hl hN1 _ _ _ _ _ _ _ _ _ _ _ ξ).aestronglyMeasurable _ (ae_of_all _ fun w => (hcr w).2.2))
        (fun w hw hn => (hgb w hw hn).2.2.2.1) (fun w hw => ⟨(hsi.1 w hw ξ hξR).2.2.1, (hcr w).2.2⟩)⟩
  obtain ⟨_, _, hcell_zero, hcell_deriv, _⟩ := cellDerivZero_uniform_hs_inverse (c := c) hl hc published L hs2 hSeq hsub
  have hphys_deriv : Tendsto (fun i => ‖physFullMeanMapDeriv1 (c := c) hl h₀ P wSpec L s hSeq A_star G_star i 0 - cyclicTOpHs hl s (hSeq i) (effTheta hl c L i)‖) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (hcomp_ev.mono fun i h => (norm_sub_le_norm_sub_add_norm_sub _ (physMeanMapDeriv1 (c := c) hl L s hSeq A_star G_star i 0) _).trans (add_le_add (h 0 (by simpa using hr_cell.le)).2.1 le_rfl))
      (by simpa using hε_lim.add hcell_deriv)
  refine ⟨?_, ?_, hphys_deriv, ?_, ?_, ?_⟩
  · -- (1) Raw-dependent `Integrable`, `C²` Bochner, Fubini, two-regime `condFullFourCycleDeriv2` ceiling
    filter_upwards [hall_ev, hD_top.eventually hwg_4, hdet_4] with i ⟨hN1, hXa⟩ hwg hdet
    have hD2 : 2 ≤ D i := by simpa [D] using Nat.pow_le_pow_right (by norm_num) hN1
    haveI : IsProbabilityMeasure (effFactoryMeasure hl c L i) := effFactoryMeasure_isProbability hl c L hN1
    haveI : IsProbabilityMeasure (effInnerMeasure hl c L i) := effInnerMeasure_isProbability hl c L i
    haveI : IsProbabilityMeasure (law lam (D i)) := WallInverse.probability hl hD2
    obtain ⟨hsi, h4, h3, _⟩ := hlayer i hN1 hXa
    have hwm : Measurable (wSpec (D i)) := displaced_measurable hl b₀ (hvD_m (D i))
    refine ⟨fun ξ hξm hξb => Integrable.of_bound (sampleFullFourCycle_joint_measurable_rawDep hl h₀ P hP_m _ hwm _ _ _ _ _ _ _ _ _ _ _ ξ hξm).aestronglyMeasurable _
        ((ae_order_effFactoryMeasure hl c L hN1).mono fun w hw => (hsi.1 w hw (ξ w.1) (hξb w.1)).1),
      fun ξ hξ => ?_⟩
    have hξR : ‖ξ‖ ≤ r0 := le_of_lt (mem_ball_zero_iff.mp hξ)
    exact ⟨((h4 ξ hξ).1.sub_const _).sub_const _, (h4 ξ hξ).2.1,
      MeasureTheory.integral_prod _ (show Integrable _ ((law lam (D i)).prod (effInnerMeasure hl c L i)) from (h4 ξ hξ).2.2.2.1),
      (show Integrable _ ((law lam (D i)).prod (effInnerMeasure hl c L i)) from (h4 ξ hξ).2.2.2.1).integral_prod_left.aestronglyMeasurable,
      physFullMeanMap_eq_integral_cond hl h₀ P wSpec L s hSeq A_star G_star c_target hN1 ξ (h4 ξ hξ).2.2.1,
      (show Integrable _ ((law lam (D i)).prod (effInnerMeasure hl c L i)) from (h4 ξ hξ).2.2.1).integral_prod_left.aestronglyMeasurable,
      fun X hX =>
        have hch_lift : K_ch * (D i : ℝ) ^ 3 * ((hSeq i : ℝ) + 1) ^ (4 * s + 8) * chamberChebR lam ^ (4 * hSeq i) ≤
            C_B * ((2 ^ L.N i : ℕ) : ℝ) ^ 3 * ((hSeq i : ℝ) + 1) ^ (4 * s + 8) * chamberChebR lam ^ (4 * hSeq i) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left K_ch K_good) (by positivity)) (by positivity)) (pow_nonneg (zero_le_one.trans (chamberChebR_ge_one hl)) _)
        ⟨(h3 X hX ξ hξ).1, (h3 X hX ξ hξ).2.1,
        (norm_integral_le_of_norm_le_const (ae_of_all _ fun uv => (hsi.1 (X, uv) hX ξ hξR).1)).trans (by rw [probReal_univ, mul_one]; exact hch_lift),
        (norm_integral_le_of_norm_le_const (ae_of_all _ fun uv => (hsi.1 (X, uv) hX ξ hξR).2.1)).trans (by rw [probReal_univ, mul_one]; exact hch_lift),
        (h3 X hX ξ hξ).2.2.2.2.2.trans hch_lift,
        fun hnot => have g := hwg X hX hnot
          (norm_integral_le_of_norm_le_const (ae_of_all _ fun uv => (hsi.2 (X, uv) (X, uv) (by positivity) (by positivity) hX g.1 (fun p q => g.2.2.1 _ _ ((hXa X hX).1 p) ((hXa X hX).1 q)) g.2.1 hdet ξ hξ).1)).trans
            (by rw [probReal_univ, mul_one]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right K_ch K_good) (by positivity)) (pow_nonneg (zero_le_one.trans (polyWallR_ge_one hl)) _))⟩⟩
  · -- (2) Zero-order convergence under `D⁻² ‖c_target i‖ → 0`
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ (by simpa using (hε_lim.add hcell_zero).add hct_lim)
    filter_upwards [hcomp_ev] with i h
    rw [show physFullMeanMap (c := c) hl h₀ P wSpec L s hSeq A_star G_star c_target i 0 = physFullMeanMap (c := c) hl h₀ P wSpec L s hSeq A_star G_star (fun _ => 0) i 0 - (((2 ^ L.N i : ℕ) : ℝ)⁻¹ ^ 2) • c_target i by unfold physFullMeanMap; simp only [smul_zero, sub_zero]]
    have h0 := (h 0 (by simpa using hr_cell.le)).1
    have htri := norm_le_insert' (physFullMeanMap (c := c) hl h₀ P wSpec L s hSeq A_star G_star (fun _ => 0) i 0) (physMeanMap (c := c) hl L s hSeq A_star G_star i 0)
    exact (norm_sub_le _ _).trans (by rw [norm_smul, Real.norm_of_nonneg (sq_nonneg _), inv_pow, Nat.cast_pow, Nat.cast_ofNat]; linarith only [h0, htri])
  · -- (3b) Uniform inverse `≤ 4 I_s`
    filter_upwards [eff_eq_selected_eventually hl hc L, (eff_theta_tendsto_zero hl hc L).eventually (Iic_mem_nhds hθ_star),
      hphys_deriv.eventually (Iic_mem_nhds (show (0 : ℝ) < (2 * (2 * I_s))⁻¹ by positivity))] with i heff hθ_le hpert
    obtain ⟨e_nat, he_eq, he_inv⟩ := (hinv_nat (hSeq i) (effTheta hl c L i) (by rw [heff.2.2.2.1]; exact (slowScheduleTheta_pos (selectedEpsilonTotal_pos hl L i) _).le) hθ_le).2.2.2
    let e_lin := (HsHead.toSubEquiv s (hSeq i)).trans (e_nat.trans (HsHead.toSubEquiv s (hSeq i)).symm)
    let e₀ : HsHead s (hSeq i) ≃L[ℝ] HsHead s (hSeq i) := ⟨e_lin, e_lin.toLinearMap.continuous_of_finiteDimensional, e_lin.symm.toLinearMap.continuous_of_finiteDimensional⟩
    obtain ⟨e, he1, he2⟩ := continuousLinearEquiv_of_pert e₀ (by positivity : 0 < 2 * I_s)
      (ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => he_inv v.toSub)
      (by rwa [show e₀.toContinuousLinearMap = cyclicTOpHs hl s (hSeq i) (effTheta hl c L i) by ext1 v; exact congrArg (HsHead.toSubEquiv s (hSeq i)).symm (he_eq v.toSub)])
    exact ⟨e, he1, he2.trans_eq (by ring)⟩
  · -- (4) Uniform physical Hessian on `‖ξ‖ ≤ r_phys`
    filter_upwards [hcell_hess L hSeq hsub, hcomp_ev, hε_lim.eventually (Iic_mem_nhds zero_lt_one)] with i hch hcomp hε1 ξ hξ
    linarith [hch ξ hξ, (hcomp ξ hξ).2.2, norm_le_insert' (physFullMeanMapDeriv2 (c := c) hl h₀ P wSpec L s hSeq A_star G_star i ξ) (physMeanMapDeriv2 (c := c) hl L s hSeq A_star G_star i ξ)]
  · -- (5) Arbitrary `δ ∈ (0, 1/2)` centered sensitivity & growing-head whitened operator decorrelation
    intro δ hδ0 hδlt
    obtain ⟨C_δ, hCδ, hwg_δ⟩ := hwg_ev hδ0 hδlt
    obtain ⟨cRig, hcRig, hTail⟩ := ranked_tail_param bey hl hδ0 hδlt (fun n => max 2 (D n)) (fun _ => le_max_left 2 _) hD'lim
    have hdet_δ := hdet_of δ C_δ hδlt
    let η (i : ℕ) : ℝ := 2 * K_g * ((hSeq i : ℝ) + 1) ^ (4 * s + 11) * polyWallR lam ^ (4 * hSeq i) * ((D i : ℝ)⁻¹ + 2 * C_δ * (D i : ℝ) ^ (-1 + δ)) +
      (2 * K_ch) * ((D i : ℝ) ^ 3 * ((hSeq i : ℝ) + 1) ^ (4 * s + 8) * chamberChebR lam ^ (4 * hSeq i)) * (2 * ((D i : ℝ) * Real.exp (-(D i : ℝ) ^ cRig)))
    have hη_nn i : 0 ≤ η i := by dsimp only [η]; have := pow_nonneg (zero_le_one.trans (polyWallR_ge_one hl)) (4 * hSeq i); have := pow_nonneg (zero_le_one.trans (chamberChebR_ge_one hl)) (4 * hSeq i); positivity
    have hη_rate (ε : ℝ) (hε : 0 < ε) : Tendsto (fun i => (D i : ℝ) ^ (1 - δ - ε) * ((hSeq i : ℝ) + 1) * η i) atTop (𝓝 0) := by
      have t1 := (hsub_kill (polyWallR lam) (δ + ε) (polyWallR_ge_one hl) (by linarith) (4 * s + 12)).const_mul (2 * K_g)
      have t2 := (hsub_kill (polyWallR lam) ε (polyWallR_ge_one hl) hε (4 * s + 12)).const_mul (2 * K_g * (2 * C_δ))
      have t3 := (htail_kill cRig (1 - δ - ε) hcRig (chamberChebR lam) (chamberChebR_ge_one hl) (4 * s + 9)).const_mul (2 * K_ch)
      refine (((t1.add t2).add t3).mono_right (by simp only [mul_zero, add_zero]; exact le_rfl)).congr' ((hD_top.eventually_ge_atTop 1).mono fun i hD1 => ?_)
      have hDp : (0 : ℝ) < D i := Nat.cast_pos.mpr hD1; dsimp only [η]
      have p1 : (D i : ℝ) ^ (1 - δ - ε) * (D i : ℝ)⁻¹ = (D i : ℝ) ^ (-(δ + ε)) := by rw [← Real.rpow_neg_one, ← Real.rpow_add hDp]; congr 1; ring
      have p2 : (D i : ℝ) ^ (1 - δ - ε) * (D i : ℝ) ^ (-1 + δ) = (D i : ℝ) ^ (-ε) := by rw [← Real.rpow_add hDp]; congr 1; ring
      have h12 : ((hSeq i : ℝ) + 1) ^ (4 * s + 12) = ((hSeq i : ℝ) + 1) * ((hSeq i : ℝ) + 1) ^ (4 * s + 11) := by rw [← pow_succ']
      have h9 : ((hSeq i : ℝ) + 1) ^ (4 * s + 9) = ((hSeq i : ℝ) + 1) * ((hSeq i : ℝ) + 1) ^ (4 * s + 8) := by rw [← pow_succ']
      rw [h12, h9, ← p1, ← p2]; ring
    have hη_lim : Tendsto (fun i => ((hSeq i : ℝ) + 1) * η i) atTop (𝓝 0) :=
      squeeze_zero' (Eventually.of_forall fun i => mul_nonneg (by positivity) (hη_nn i))
        ((hD_top.eventually_ge_atTop 1).mono fun i hD1 => (le_mul_of_one_le_left (mul_nonneg (by positivity) (hη_nn i)) (Real.one_le_rpow (Nat.one_le_cast.mpr hD1) (by linarith))).trans_eq (mul_assoc _ _ _).symm)
        (hη_rate ((1 - δ) / 2) (by linarith))
    have hsens : ∀ᶠ i in atTop, ∀ ξ : HsHead s (hSeq i), ‖ξ‖ ≤ r_cell →
        ∀ X : Fin (D i) → ℝ, order lam X → X ∉ rareParam hl δ (D i) →
          ‖condFullFourCycle (c := c) hl h₀ P wSpec L s hSeq A_star G_star i X ξ -
            (∫ w, avgFullFourCycle hl h₀ P (wSpec (D i)) (effJ0_pos hl c L i) (effJ_pos hl c L i) (selectedMbar lam) (factoryHaarTol L.N i) (factoryOccTol L.N i) (effMeanCount hl c L i) (effQ0 hl c L i) s (hSeq i) A_star G_star w ξ ∂effFactoryMeasure hl c L i)‖ ≤ η i ∧
          ‖condFullFourCycleDeriv1 (c := c) hl h₀ P wSpec L s hSeq A_star G_star i X ξ -
            physFullMeanMapDeriv1 (c := c) hl h₀ P wSpec L s hSeq A_star G_star i ξ‖ ≤ η i := by
      filter_upwards [hall_ev, hD_top.eventually hwg_δ, hdet_δ, hTail, hD'eq] with i ⟨hN1, hXa⟩ hwg hdet htail heq
      have hD2 : 2 ≤ D i := by simpa [D] using Nat.pow_le_pow_right (by norm_num) hN1
      haveI : IsProbabilityMeasure (effFactoryMeasure hl c L i) := effFactoryMeasure_isProbability hl c L hN1
      haveI : IsProbabilityMeasure (effInnerMeasure hl c L i) := effInnerMeasure_isProbability hl c L i
      haveI : IsProbabilityMeasure (law lam (D i)) := WallInverse.probability hl hD2
      obtain ⟨hsi, h4, h3, _⟩ := hlayer i hN1 hXa
      intro ξ hξ X hX hXnot
      have hξb : ξ ∈ Metric.ball 0 r0 := by rw [Metric.mem_ball, dist_zero_right]; linarith
      have hξR : ‖ξ‖ ≤ r0 := hξ.trans hr_le_R
      have gX := hwg X hX hXnot
      have hE_pr : (law lam (D i)).real (rareParam hl δ (D i)) ≤ 2 * ((D i : ℝ) * Real.exp (-(D i : ℝ) ^ cRig)) := by generalize max 2 (D i) = m at htail heq; subst heq; exact htail
      have hdo {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (f : (Fin (D i) → ℝ) → F) (hf : Integrable f (law lam (D i)))
          (hgd : ∀ Y, order lam Y → Y ∉ rareParam hl δ (D i) → ‖f X - f Y‖ ≤ 2 * K_g * ((hSeq i : ℝ) + 1) ^ (4 * s + 11) * polyWallR lam ^ (4 * hSeq i) * ((D i : ℝ)⁻¹ + 2 * C_δ * (D i : ℝ) ^ (-1 + δ)))
          (hal : ∀ Y, order lam Y → ‖f Y‖ ≤ K_ch * (D i : ℝ) ^ 3 * ((hSeq i : ℝ) + 1) ^ (4 * s + 8) * chamberChebR lam ^ (4 * hSeq i)) :
          ‖f X - ∫ Y, f Y ∂law lam (D i)‖ ≤ η i := by
        rw [show f X - ∫ Y, f Y ∂law lam (D i) = ∫ Y, (f X - f Y) ∂law lam (D i) by rw [integral_sub (integrable_const _) hf, integral_const, probReal_univ, one_smul]]
        refine (norm_integral_split' _ (measurable_rareParam hl δ (D i)) (by have := pow_nonneg (zero_le_one.trans (polyWallR_ge_one hl)) (4 * hSeq i); positivity)
          ((inside lam (D i)).mono hgd) ((inside lam (D i)).mono fun Y hY => (norm_sub_le _ _).trans (show ‖f X‖ + ‖f Y‖ ≤ 2 * K_ch * ((D i : ℝ) ^ 3 * ((hSeq i : ℝ) + 1) ^ (4 * s + 8) * chamberChebR lam ^ (4 * hSeq i)) by linarith only [hal X hX, hal Y hY]))).trans ?_
        dsimp only [η]; nlinarith [mul_le_mul_of_nonneg_left hE_pr (by have := pow_nonneg (zero_le_one.trans (chamberChebR_ge_one hl)) (4 * hSeq i); positivity : 0 ≤ 2 * K_ch * ((D i : ℝ) ^ 3 * ((hSeq i : ℝ) + 1) ^ (4 * s + 8) * chamberChebR lam ^ (4 * hSeq i)))]
      exact ⟨by rw [avgFullFourCycle_fubini_rawDep hl h₀ P wSpec L s hSeq A_star G_star hN1 (fun _ => ξ) (h4 ξ hξb).2.2.1]
                exact hdo (F := HsHead s (hSeq i)) (fun Y => condFullFourCycle (c := c) hl h₀ P wSpec L s hSeq A_star G_star i Y ξ)
                  (show Integrable _ ((law lam (D i)).prod (effInnerMeasure hl c L i)) from (h4 ξ hξb).2.2.1).integral_prod_left
                  (fun Y hY hYnot => by
                    have h3X := (h3 X hX ξ hξb).2.2.1; have h3Y := (h3 Y hY ξ hξb).2.2.1
                    dsimp only [Function.comp_def, id_eq, avgFullFourCycle] at h3X h3Y ⊢; unfold condFullFourCycle; rw [← integral_sub h3X h3Y]
                    exact (norm_integral_le_of_norm_le_const (ae_of_all _ fun uv => have gY := hwg Y hY hYnot
                      ((hsi.2 (X, uv) (Y, uv) (by positivity) (by positivity) hX gX.1 (fun p q => gX.2.2.1 _ _ ((hXa X hX).1 p) ((hXa X hX).1 q)) gX.2.1 hdet ξ hξb).2.2.2.2 rfl hY gY.1 (fun p q => gY.2.2.1 _ _ ((hXa Y hY).1 p) ((hXa Y hY).1 q)) gY.2.1).1.trans_eq (show _ = 2 * K_g * ((hSeq i : ℝ) + 1) ^ (4 * s + 11) * polyWallR lam ^ (4 * hSeq i) * ((D i : ℝ)⁻¹ + 2 * C_δ * (D i : ℝ) ^ (-1 + δ)) by ring))).trans (by rw [probReal_univ, mul_one]))
                  (fun Y hY => (norm_integral_le_of_norm_le_const (ae_of_all _ fun uv => (hsi.1 (Y, uv) hY ξ hξR).1)).trans (by rw [probReal_univ, mul_one])),
        by rw [show physFullMeanMapDeriv1 (c := c) hl h₀ P wSpec L s hSeq A_star G_star i ξ = _ from MeasureTheory.integral_prod _ (show Integrable _ ((law lam (D i)).prod (effInnerMeasure hl c L i)) from (h4 ξ hξb).2.2.2.1)]
           exact hdo (F := HsOp s (hSeq i)) (fun Y => condFullFourCycleDeriv1 (c := c) hl h₀ P wSpec L s hSeq A_star G_star i Y ξ)
             (show Integrable _ ((law lam (D i)).prod (effInnerMeasure hl c L i)) from (h4 ξ hξb).2.2.2.1).integral_prod_left
             (fun Y hY hYnot => by
               dsimp only; unfold condFullFourCycleDeriv1; rw [← integral_sub (h3 X hX ξ hξb).2.2.2.1 (h3 Y hY ξ hξb).2.2.2.1]
               exact (norm_integral_le_of_norm_le_const (ae_of_all _ fun uv => have gY := hwg Y hY hYnot
                 ((hsi.2 (X, uv) (Y, uv) (by positivity) (by positivity) hX gX.1 (fun p q => gX.2.2.1 _ _ ((hXa X hX).1 p) ((hXa X hX).1 q)) gX.2.1 hdet ξ hξb).2.2.2.2 rfl hY gY.1 (fun p q => gY.2.2.1 _ _ ((hXa Y hY).1 p) ((hXa Y hY).1 q)) gY.2.1).2.trans_eq (show _ = 2 * K_g * ((hSeq i : ℝ) + 1) ^ (4 * s + 11) * polyWallR lam ^ (4 * hSeq i) * ((D i : ℝ)⁻¹ + 2 * C_δ * (D i : ℝ) ^ (-1 + δ)) by ring))).trans (by rw [probReal_univ, mul_one]))
             (fun Y hY => (norm_integral_le_of_norm_le_const (ae_of_all _ fun uv => (hsi.1 (Y, uv) hY ξ hξR).2.1)).trans (by rw [probReal_univ, mul_one]))⟩
    refine ⟨η, hη_nn, hη_lim, hη_rate, hsens, fun ξSeq hξSeq => ?_⟩
    refine whitenedAug_operator_decorrelation_dep bey hl hδ0 hδlt hD_top hsub (E := fun i => HsOp s (hSeq i))
      (G := fun i X => condFullFourCycleDeriv1 (c := c) hl h₀ P wSpec L s hSeq A_star G_star i X (ξSeq i))
      (A := fun i => physFullMeanMapDeriv1 (c := c) hl h₀ P wSpec L s hSeq A_star G_star i (ξSeq i))
      η (2 * K_ch) 4 (by positivity) (by norm_num) ?_ ?_
      (hsens.and hξSeq |>.mono fun i ⟨hs', hξ⟩ X hX hn => (hs' (ξSeq i) hξ X hX hn).2) (Eventually.of_forall hη_nn) hη_lim
    · filter_upwards [hall_ev, hξSeq] with i ⟨hN1, hXa⟩ hξ
      exact (hlayer i hN1 hXa).2.1 (ξSeq i) (by rw [Metric.mem_ball, dist_zero_right]; linarith) |>.2.2.2.1.integral_prod_left.aestronglyMeasurable
    · filter_upwards [hall_ev, hξSeq, (hsub_kill (chamberChebR lam) 1 (chamberChebR_ge_one hl) one_pos (4 * s + 8)).eventually (Iic_mem_nhds zero_lt_one), hD_top.eventually_ge_atTop 1] with i ⟨hN1, hXa⟩ hξ hpk hD1 X hX
      haveI : IsProbabilityMeasure (effFactoryMeasure hl c L i) := effFactoryMeasure_isProbability hl c L hN1
      haveI : IsProbabilityMeasure (effInnerMeasure hl c L i) := effInnerMeasure_isProbability hl c L i
      have hDp : (0 : ℝ) < D i := Nat.cast_pos.mpr hD1
      have hle : ((hSeq i : ℝ) + 1) ^ (4 * s + 8) * chamberChebR lam ^ (4 * hSeq i) ≤ D i := by
        rw [Real.rpow_neg_one] at hpk
        exact (inv_mul_cancel_right₀ hDp.ne' _).symm.trans_le ((mul_le_mul_of_nonneg_right hpk hDp.le).trans_eq (one_mul _))
      have hsi := (hlayer i hN1 hXa).1
      have hG : ‖condFullFourCycleDeriv1 (c := c) hl h₀ P wSpec L s hSeq A_star G_star i X (ξSeq i)‖ ≤ K_ch * (D i : ℝ) ^ 3 * ((hSeq i : ℝ) + 1) ^ (4 * s + 8) * chamberChebR lam ^ (4 * hSeq i) :=
        (norm_integral_le_of_norm_le_const (ae_of_all _ fun uv => (hsi.1 (X, uv) hX (ξSeq i) (hξ.trans hr_le_R)).2.1)).trans (by rw [probReal_univ, mul_one])
      have hA : ‖physFullMeanMapDeriv1 (c := c) hl h₀ P wSpec L s hSeq A_star G_star i (ξSeq i)‖ ≤ K_ch * (D i : ℝ) ^ 3 * ((hSeq i : ℝ) + 1) ^ (4 * s + 8) * chamberChebR lam ^ (4 * hSeq i) :=
        (norm_integral_le_of_norm_le_const ((ae_order_effFactoryMeasure hl c L hN1).mono fun w hw => (hsi.1 w hw (ξSeq i) (hξ.trans hr_le_R)).2.1)).trans (by rw [probReal_univ, mul_one])
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have hbm := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 2 * K_ch * (D i : ℝ) ^ 3)
      have hsum_eq : K_ch * (D i : ℝ) ^ 3 * ((hSeq i : ℝ) + 1) ^ (4 * s + 8) * chamberChebR lam ^ (4 * hSeq i) + K_ch * (D i : ℝ) ^ 3 * ((hSeq i : ℝ) + 1) ^ (4 * s + 8) * chamberChebR lam ^ (4 * hSeq i) = 2 * K_ch * (D i : ℝ) ^ 3 * (((hSeq i : ℝ) + 1) ^ (4 * s + 8) * chamberChebR lam ^ (4 * hSeq i)) := by ring
      have hd4_eq : 2 * K_ch * (D i : ℝ) ^ 3 * (D i : ℝ) = 2 * K_ch * (D i : ℝ) ^ 4 := by ring
      linarith only [hG, hA, hbm, hsum_eq, hd4_eq]

/-- Selected-source instantiation of `m4b3br_full_physical_response_package` at
`P = physicalSourcePoly` and `wSpec = torusSpectrum hl b₀ (wpProfile w l b₀)`. -/
theorem m4b3br_selected_physical_response_package (bey : BohrBeyRigidity.BeyTheorem24)
    (published : Closure.Approximate.MeckesConcentration.MeckesMeckesCor17)
    {lam b₀ c : ℝ} (hl : 0 < lam) (h₀ : 0 < b₀) (hc : 0 < c) {s : ℕ} (hs : 3 ≤ s)
    {N : Type*} [MeasurableSpace N] (w : Kernel ℝ N) (l : N → ℕ → ℝ) (nc : ResCollarSpec b₀ N l)
    (hm : Measurable l) (hvol : ∀ L, b₀ ≤ L → w L univ = ENNReal.ofReal (wpVolume L))
    (hg : ∀ L, b₀ ≤ L → ∀ᵐ X ∂w L, (∀ i, b₀ ≤ l X i) → marked b₀ L (l X)) :
    FullPhysicalResponseProp (c := c) hl h₀ s hs (physicalSourcePoly lam b₀ hl w l nc)
      (fun D => torusSpectrum hl b₀ (wpProfile w l b₀) D) :=
  m4b3br_full_physical_response_package bey published hl h₀ hc hs
    (physicalSourcePoly lam b₀ hl w l nc) (physicalSourcePoly_measurable lam b₀ hl w l nc)
    (physicalSourcePoly_pairGrowth hl h₀ w l nc hm hvol hg)
    (torusDrift lam (torusCoeff hl b₀ (wpProfile w l b₀))) (drift_measurable hl _)
    (drift_small hl (coeff_growth hl h₀ (wp_meas h₀ w l hm hg) (by linarith [packing_pos h₀]) (wp_price h₀ w l hvol hg)))

end SixBirdsBH.Replica.Gravitational.WallChart
