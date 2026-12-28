import SixBirdsBH.Replica.Gravitational.WallPinchComparison
import SixBirdsBH.Replica.Gravitational.WallRootReturn

/-!
# M4C.1 File 4: Terminal M4C.1 Connected-Trace Return (`WallPinchReturn`)

Assembles `WallPinchWords`, `WallPinchCut`, and `WallPinchComparison` on the exact same
tag-independent selected witness from `WallRoot.m4b4_selected_physical_root_return`:

1. Defines `pinchGoodEvent` (`goodAdmitted ∧ chartEventE ∧ pureCellConcEvent12` at tolerance
   `D_i^{-3/8}`) and proves its measurability and superpolynomial complement decay under
   `effFactoryMeasure`.
2. Proves the uniform pointwise rate comparison on `pinchGoodEvent` with rate `D_i^{-1/8}`
   (`m4c1_rateC_sub_pinchConnected_fast_tendsto_zero`), preserving `n_v + 1`, empirical occupancy
   `p_emp`, and unapproximated physical weights `weightMean (chartTriple ...)`.
3. Integrates against `effFactoryMeasure`, pricing the failed-branch complement separately via
   `trace_bound` and superpolynomial decay, to yield `m4c1_avgTrace_sub_pinchConnected_tendsto_zero`
   and the direct selected-witness return `m4c1_selected_physical_root_return`.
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
open SixBirdsBH.Replica.Gravitational.WallRoot
open SixBirdsBH.Closure.Approximate.MeckesConcentration
open BohrSpectralQuantiles BohrBeyEquilibrium BohrThermalEmissionContinuumReturn

set_option maxHeartbeats 1200000

local instance instPinchRetMeasMat {I : Type*} : MeasurableSpace (Matrix I I ℂ) := borel _
local instance instPinchRetBorelMat {I : Type*} : BorelSpace (Matrix I I ℂ) := ⟨rfl⟩
local instance instPinchRetCompactU {I : Type*} [Fintype I] [DecidableEq I] :
    CompactSpace (Matrix.unitaryGroup I ℂ) := matrixUnitary_compact
local instance instPinchRetProbHaar {I : Type*} [Fintype I] [DecidableEq I] :
    IsProbabilityMeasure (frameHaar (I := I)) := isProbabilityMeasure_frameHaar
local instance instPinchRetMeasPerm {D : ℕ} : MeasurableSpace (Equiv.Perm (Fin D)) := ⊤
local instance instPinchRetSingPerm {D : ℕ} : MeasurableSingletonClass (Equiv.Perm (Fin D)) := ⟨fun _ => trivial⟩

section DefinitionsAndMeasurability

/-- Admitted M4C.1 sample event `goodAdmitted ∧ chartEventE ∧ pureCellConcEvent12` on `FactorySpace`. -/
def pinchGoodEvent {lam c : ℝ} (hl : 0 < lam) (L : ComplexLaboratory lam)
    {s : ℕ} (hs : 2 ≤ s) (hSeq : ℕ → ℕ) (i : ℕ) :
    Set (FactorySpace (2 ^ L.N i) (effJ0 hl c L i)) :=
  {w | goodAdmitted (effJ0_pos hl c L i) (effJ_pos hl c L i)
      (selectedMbar lam) (factoryHaarTol L.N i) (factoryOccTol L.N i)
      (effMeanCount hl c L i) w.2.2 w.2.1 (effQ0 hl c L i) ∧
    chartEventE hl (effJ0_pos hl c L i) (effJ_pos hl c L i)
      (selectedMbar lam) (factoryHaarTol L.N i) (factoryOccTol L.N i)
      (effMeanCount hl c L i) (effQ0 hl c L i) s (hSeq i)
      (effAStar hl hs) (effGStar hl hs) w.2.2 w.2.1 ∧
    pureCellConcEvent12 (effJ0_pos hl c L i) (effJ_pos hl c L i)
      (effJ0_dvd hl c L i) w.2.2 (effQ0 hl c L i)
      (((2 ^ L.N i : ℕ) : ℝ) ^ (-(3 / 8 : ℝ))) w.2.1}

/-- Connected empirical contraction corresponding to `rateC p Y (factorySlot w) (permChartMatrix w) lam`. -/
def pinchConnectedRateC {lam c : ℝ} (hl : 0 < lam) (L : ComplexLaboratory lam)
    {h : ℕ} (p : Tags) (i : ℕ) (Y : Fin (2 ^ L.N i) → ℝ)
    (ξ : (Fin (2 ^ L.N i) → ℝ) → HeadIdx4 h → ℂ)
    (w : FactorySpace (2 ^ L.N i) (effJ0 hl c L i)) : ℝ :=
  let hJ₀ := effJ0_pos hl c L i
  let hJ := effJ_pos hl c L i
  let sl := jointSlot (2 ^ L.N i) (effJ0 hl c L i) (effJ hl c L i) hJ₀ hJ w.2.2
  let D : ℝ := ((2 ^ L.N i : ℕ) : ℝ)
  let p_emp : Fin (effJ0 hl c L i) × Fin (effJ hl c L i) → ℝ :=
    fun u => Joint.size (FibreOf sl u) / D
  let E_r := realizedEdges hl hJ₀ hJ (selectedMbar lam) (factoryHaarTol L.N i)
    (factoryOccTol L.N i) (effMeanCount hl c L i) (effQ0 hl c L i) (ξ w.1) w.2.2 w.2.1
  pinchConnectedGamma hl hJ (chartTriple Y p (rankEquiv sl) lam) D p_emp
    (coarseMoment (effJ0_dvd hl c L i) (effQ0 hl c L i)) E_r

/-- Measurability of a function on `FactorySpace D J₀` by fixing the discrete permutation `perm`. -/
theorem measurable_of_fixed_perm {D J₀ : ℕ} {α : Type*} [MeasurableSpace α]
    (f : FactorySpace D J₀ → α)
    (hf : ∀ perm : Equiv.Perm (Fin D),
      Measurable fun xu : (Fin D → ℝ) × (Fin J₀ → Matrix.unitaryGroup (Fin (D / J₀)) ℂ) =>
        f (xu.1, xu.2, perm)) :
    Measurable f := by
  intro s hs
  have heq : f ⁻¹' s = ⋃ perm : Equiv.Perm (Fin D),
      (fun w : FactorySpace D J₀ => (w.1, w.2.1)) ⁻¹'
        ((fun xu => f (xu.1, xu.2, perm)) ⁻¹' s) ∩
      (fun w : FactorySpace D J₀ => w.2.2) ⁻¹' ({perm} : Set (Equiv.Perm (Fin D))) := by
    ext ⟨X, U₀, perm⟩
    simp
  rw [heq]
  exact MeasurableSet.iUnion fun perm =>
    ((hf perm hs).preimage (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).inter
      ((measurable_snd.comp measurable_snd) (measurableSet_singleton perm))

private theorem continuous_matrix_entry_of {I J α : Type*} [TopologicalSpace α]
    [Fintype I] [Fintype J] {f : α → Matrix I J ℂ} (hf : Continuous f) (i : I) (j : J) :
    Continuous fun a => f a i j := by
  have hrow : Continuous fun M : Matrix I J ℂ => M i := continuous_apply i
  have hent : Continuous fun M : Matrix I J ℂ => M i j := (continuous_apply j).comp hrow
  exact hent.comp hf

private theorem measurable_matrix_entry_of {I α : Type*} [MeasurableSpace α]
    [Fintype I] {f : α → Matrix I I ℂ} (hf : Measurable f) (i j : I) :
    Measurable fun a => f a i j :=
  (continuous_matrix_entry_of continuous_id i j).measurable.comp hf

/-- Measurability of `{w | goodAdmitted ... w.2.2 w.2.1 Q₀}` on `FactorySpace (2^d) J₀`. -/
theorem factorySpace_goodAdmitted_measurableSet {d J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J)
    (Mbar εH εOcc : ℝ) (nBar : Fin J₀ × Fin J → ℝ)
    (Q₀ : Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ) :
    MeasurableSet {w : FactorySpace (2 ^ d) J₀ |
      goodAdmitted hJ₀ hJ Mbar εH εOcc nBar w.2.2 w.2.1 Q₀} := by
  let Uset (perm : Equiv.Perm (Fin (2 ^ d))) :
      Set (Fin J₀ → Matrix.unitaryGroup (Fin (2 ^ d / J₀)) ℂ) :=
    {U₀ | goodAdmitted hJ₀ hJ Mbar εH εOcc nBar perm U₀ Q₀}
  have hU_meas : ∀ perm, MeasurableSet (Uset perm) := by
    intro perm
    by_cases href : refAdmitted (2 ^ d) J₀ J Mbar εH εOcc Q₀
    · by_cases hocc : occAdmitted hJ₀ hJ εOcc nBar perm
      · let s := jointSlot (2 ^ d) J₀ J hJ₀ hJ perm
        let Y (U₀ : Fin J₀ → Matrix.unitaryGroup (Fin (2 ^ d / J₀)) ℂ) :=
          asBlocks s (conjugateSample href.2.1 perm U₀ Q₀)
        have hYc : Continuous Y := by
          have hc := conjugateSample_continuous href.2.1 perm Q₀
          exact continuous_pi fun p => continuous_pi fun q =>
            continuous_matrix_entry_of hc (rankEquiv s p) (rankEquiv s q)
        have hbm : ∀ u, Continuous fun U₀ => blockMean (Y U₀) u := by
          intro u; unfold blockMean Joint.rows
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply]
          exact (Complex.continuous_re.comp
            (continuous_finset_sum _ fun i _ => continuous_matrix_entry_of hYc ⟨u, i⟩ ⟨u, i⟩)).div_const _
        have hYc' : ∀ p q, Continuous fun U₀ => centerBlocks (Y U₀) p q := by
          intro p q; unfold centerBlocks
          simp only [Matrix.sub_apply, diagBlocks, Matrix.of_apply]
          refine (continuous_matrix_entry_of hYc p q).sub ?_
          split_ifs with hpq
          · simp only [Matrix.smul_apply, smul_eq_mul]
            exact (Complex.continuous_ofReal.comp (hbm p.1)).mul continuous_const
          · exact continuous_const
        have hcf : ∀ u v, Continuous fun U₀ => calibFactor (FibreOf s) ((2 ^ d : ℕ) : ℝ) (centerBlocks (Y U₀)) u v := by
          intro u v; unfold calibFactor
          split_ifs
          · refine Real.continuous_sqrt.comp (Continuous.div_const ?_ _)
            unfold Joint.mass Joint.gram Joint.rows
            simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.submatrix_apply,
              Matrix.conjTranspose_apply]
            exact Complex.continuous_re.comp (continuous_finset_sum _ fun i _ =>
              continuous_finset_sum _ fun j _ =>
                (hYc' ⟨u, i⟩ ⟨v, j⟩).mul (continuous_star.comp (hYc' ⟨u, i⟩ ⟨v, j⟩)))
          · exact continuous_const
        have hset : Uset perm =
            (⋂ u, (fun U₀ => |blockMean (Y U₀) u|) ⁻¹' Set.Iic εH) ∩
            (⋂ u, ⋂ v, if 0 < prescribedMass (FibreOf s) ((2 ^ d : ℕ) : ℝ) u v then
              (fun U₀ => |calibFactor (FibreOf s) ((2 ^ d : ℕ) : ℝ) (centerBlocks (Y U₀)) u v - 1|) ⁻¹' Set.Iic εH
              else Set.univ) := by
          ext U₀; simp only [Uset, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter,
            Set.mem_preimage, Set.mem_Iic, goodAdmitted, haarAdmitted]
          constructor
          · rintro ⟨_, _, h1, h2⟩
            exact ⟨fun u => h1 u, fun u v => by split_ifs with hmv <;> [exact h2 u v hmv; exact Set.mem_univ _]⟩
          · rintro ⟨h1, h2⟩
            refine ⟨href, hocc, fun u => h1 u, fun u v hmv => ?_⟩
            have h2' := h2 u v; rwa [if_pos hmv] at h2'
        rw [hset]
        refine MeasurableSet.inter (MeasurableSet.iInter fun u => (hbm u).abs.measurable measurableSet_Iic)
          (MeasurableSet.iInter fun u => MeasurableSet.iInter fun v => ?_)
        split_ifs
        · exact ((hcf u v).sub continuous_const).abs.measurable measurableSet_Iic
        · exact MeasurableSet.univ
      · have hemp : Uset perm = ∅ := by ext U₀; simp only [Uset, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]; rintro ⟨_, ho, _⟩; exact hocc ho
        rw [hemp]; exact MeasurableSet.empty
    · have hemp : Uset perm = ∅ := by ext U₀; simp only [Uset, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]; rintro ⟨hr, _⟩; exact href hr
      rw [hemp]; exact MeasurableSet.empty
  have hS : {w : FactorySpace (2 ^ d) J₀ | goodAdmitted hJ₀ hJ Mbar εH εOcc nBar w.2.2 w.2.1 Q₀} =
      ⋃ perm, Set.univ ×ˢ (Uset perm ×ˢ ({perm} : Set (Equiv.Perm (Fin (2 ^ d))))) := by
    ext ⟨X, U₀, perm⟩; simp [Uset]
  rw [hS]
  exact MeasurableSet.iUnion fun perm =>
    MeasurableSet.univ.prod ((hU_meas perm).prod (measurableSet_singleton perm))

theorem pinchGoodEvent_measurableSet {lam c : ℝ} (hl : 0 < lam) (L : ComplexLaboratory lam)
    {s : ℕ} (hs : 2 ≤ s) (hSeq : ℕ → ℕ) (i : ℕ) :
    MeasurableSet (pinchGoodEvent (c := c) hl L hs hSeq i) :=
  (factorySpace_goodAdmitted_measurableSet (effJ0_pos hl c L i) (effJ_pos hl c L i) _ _ _ _ _).inter <|
    (measurableSet_chartEventE hl (effJ0_pos hl c L i) (effJ_pos hl c L i) _ _ _ _ _ _ _ _ _).inter
      (factorySpace_pureCellConcEventUpTo_measurableSet 12 (effJ0_pos hl c L i) (effJ_pos hl c L i)
        (effJ0_dvd hl c L i) _ _)

/-- Measurability of `rateC p (g w.1) (factorySlot w) (q0 w) lam` on `FactorySpace D J₀`. -/
theorem factorySpace_rateC_measurable {lam : ℝ} (hl : 0 < lam) {D J₀ J : ℕ}
    (hJ₀ : 0 < J₀) (hJ : 0 < J) (p : Tags)
    (h₁ : Measurable p.χ₁) (h₂ : Measurable p.χ₂)
    {g : (Fin D → ℝ) → Fin D → ℝ} (hg : Measurable g)
    {q0 : FactorySpace D J₀ → Matrix (Fin D) (Fin D) ℂ} (hq : Measurable q0) :
    Measurable fun w : FactorySpace D J₀ =>
      rateC p (g w.1) (factorySlot hJ₀ hJ w) (q0 w) lam := by
  refine measurable_of_fixed_perm _ fun perm => ?_
  let s := jointSlot D J₀ J hJ₀ hJ perm
  have h1 : Measurable fun xu : (Fin D → ℝ) × (Fin J₀ → Matrix.unitaryGroup (Fin (D / J₀)) ℂ) =>
      g xu.1 := hg.comp measurable_fst
  have hqe : ∀ a b : Fin D, Measurable fun xu : (Fin D → ℝ) × (Fin J₀ → Matrix.unitaryGroup (Fin (D / J₀)) ℂ) =>
      q0 (xu.1, xu.2, perm) a b := fun a b =>
    measurable_matrix_entry_of (hq.comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))) a b
  have hgram : ∀ u v (i j : FibreOf s v),
      Measurable fun xu : (Fin D → ℝ) × (Fin J₀ → Matrix.unitaryGroup (Fin (D / J₀)) ℂ) =>
        Joint.gram (Joint.rows (asBlocks s (q0 (xu.1, xu.2, perm))) v u) i j := by
    intro u v i j; unfold Joint.gram Joint.rows asBlocks
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.conjTranspose_apply]
    exact Finset.measurable_sum _ fun r _ => (hqe _ _).mul (continuous_star.measurable.comp (hqe _ _))
  have hmass : ∀ u v, Measurable fun xu : (Fin D → ℝ) × (Fin J₀ → Matrix.unitaryGroup (Fin (D / J₀)) ℂ) =>
      Joint.mass (Joint.rows (asBlocks s (q0 (xu.1, xu.2, perm))) v u) := by
    intro u v; unfold Joint.mass; simp only [Matrix.trace, Matrix.diag_apply]
    exact Complex.continuous_re.measurable.comp (Finset.measurable_sum _ fun i _ => hgram u v i i)
  unfold rateC weightedTrace Joint.gamma factorySlot; dsimp only
  refine Finset.measurable_sum _ fun b _ => Finset.measurable_sum _ fun a _ =>
    Finset.measurable_sum _ fun c _ => ?_
  by_cases hne : a ≠ b ∧ c ≠ b ∧ a ≠ c
  · simp only [if_pos hne]
    have hw : Measurable fun xu : (Fin D → ℝ) × (Fin J₀ → Matrix.unitaryGroup (Fin (D / J₀)) ℂ) =>
        Joint.weightMean (chartTriple (g xu.1) p (rankEquiv s) lam) b a c := by
      unfold Joint.weightMean
      exact (Finset.measurable_sum _ fun j _ => Finset.measurable_sum _ fun i _ =>
        Finset.measurable_sum _ fun k _ => triple_meas hl p s h1 h₁ h₂ b j a c i k).div_const _
    have hc : Measurable fun xu : (Fin D → ℝ) × (Fin J₀ → Matrix.unitaryGroup (Fin (D / J₀)) ℂ) =>
        Joint.cumulant (asBlocks s (q0 (xu.1, xu.2, perm))) ((D : ℕ) : ℝ) b a c := by
      unfold Joint.cumulant Joint.cross; simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      exact (Complex.continuous_re.measurable.comp (Finset.measurable_sum _ fun i _ =>
        Finset.measurable_sum _ fun j _ => (hgram a b i j).mul (hgram c b j i))).sub measurable_const
    exact (hw.mul hc).div_const _
  · simp only [if_neg hne]; exact measurable_const

/-- Measurability of `pinchConnectedRateC` on `FactorySpace (2^L.N i) (effJ0 i)` whenever `g` and `ξ`
are measurable and `p.χ₁, p.χ₂` are measurable. -/
theorem pinchConnectedRateC_measurable {lam c : ℝ} (hl : 0 < lam) (L : ComplexLaboratory lam)
    {h : ℕ} (p : Tags) (h₁ : Measurable p.χ₁) (h₂ : Measurable p.χ₂) (i : ℕ)
    {g : (Fin (2 ^ L.N i) → ℝ) → Fin (2 ^ L.N i) → ℝ} (hg : Measurable g)
    {ξ : (Fin (2 ^ L.N i) → ℝ) → HeadIdx4 h → ℂ} (hξ : Measurable ξ) :
    Measurable fun w : FactorySpace (2 ^ L.N i) (effJ0 hl c L i) =>
      pinchConnectedRateC hl L p i (g w.1) ξ w := by
  let hJ₀ := effJ0_pos hl c L i
  let hJ := effJ_pos hl c L i
  let D := ((2 ^ L.N i : ℕ) : ℝ)
  let Q₀ := effQ0 hl c L i
  refine measurable_of_fixed_perm _ fun perm => ?_
  let sl := jointSlot (2 ^ L.N i) (effJ0 hl c L i) (effJ hl c L i) hJ₀ hJ perm
  let Ω := (Fin (2 ^ L.N i) → ℝ) × (Fin (effJ0 hl c L i) → Matrix.unitaryGroup (Fin (2 ^ L.N i / effJ0 hl c L i)) ℂ)
  have hQbase_e : ∀ a b, Measurable fun xu : Ω =>
      factoryBaseBlocks hJ₀ hJ (selectedMbar lam) (factoryHaarTol L.N i) (factoryOccTol L.N i)
        (effMeanCount hl c L i) perm xu.2 Q₀ a b := by
    have hq0m := permChartMatrix_measurable hl hJ₀ hJ (selectedMbar lam) (factoryHaarTol L.N i)
      (factoryOccTol L.N i) (effMeanCount hl c L i) Q₀ 0 0 1 1 (fun _ => 0) measurable_const
    intro a b
    have heq : ∀ xu : Ω, factoryBaseBlocks hJ₀ hJ (selectedMbar lam) (factoryHaarTol L.N i)
        (factoryOccTol L.N i) (effMeanCount hl c L i) perm xu.2 Q₀ a b =
        permChartMatrix hl hJ₀ hJ (selectedMbar lam) (factoryHaarTol L.N i)
          (factoryOccTol L.N i) (effMeanCount hl c L i) Q₀ 0 0 1 1 (fun _ => 0) (xu.1, xu.2, perm)
          (rankEquiv sl a) (rankEquiv sl b) := by
      intro xu; rw [permChartMatrix_zero]; unfold factoryBaseMat unblocks
      dsimp only [sl]; rw [Matrix.submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    simp_rw [heq]
    exact measurable_matrix_entry_of
      (hq0m.comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))) _ _
  have hdress_m : ∀ a b c' e : Fin (effJ0 hl c L i) × Fin (effJ hl c L i),
      Measurable fun xu : Ω => cellDressedTensor hl hJ (ξ xu.1) a b c' e := by
    intro a b c' e; unfold cellDressedTensor profileVal
    exact measurable_const.mul (Finset.measurable_sum _ fun m _ =>
      ((measurable_pi_apply m).comp (hξ.comp measurable_fst)).mul measurable_const)
  have hZ_e : ∀ a b, Measurable fun xu : Ω =>
      asBlocks sl (chartTangent hl hJ₀ hJ perm (ξ xu.1)
        (unblocks sl (factoryBaseBlocks hJ₀ hJ (selectedMbar lam) (factoryHaarTol L.N i)
          (factoryOccTol L.N i) (effMeanCount hl c L i) perm xu.2 Q₀))) a b := by
    have hq0m : Measurable fun xu : Ω =>
        unblocks sl (factoryBaseBlocks hJ₀ hJ (selectedMbar lam) (factoryHaarTol L.N i)
          (factoryOccTol L.N i) (effMeanCount hl c L i) perm xu.2 Q₀) := by
      have hm : Measurable fun xu : Ω =>
          permChartMatrix hl hJ₀ hJ (selectedMbar lam) (factoryHaarTol L.N i)
            (factoryOccTol L.N i) (effMeanCount hl c L i) Q₀ 0 0 1 1 (fun _ => 0) (xu.1, xu.2, perm) :=
        (permChartMatrix_measurable hl hJ₀ hJ (selectedMbar lam) (factoryHaarTol L.N i)
          (factoryOccTol L.N i) (effMeanCount hl c L i) Q₀ 0 0 1 1 (fun _ => 0) measurable_const).comp
          (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))
      convert hm using 1; funext xu; rw [permChartMatrix_zero]; rfl
    have hZm : Measurable fun xu : Ω =>
        chartTangent hl hJ₀ hJ perm (ξ xu.1)
          (unblocks sl (factoryBaseBlocks hJ₀ hJ (selectedMbar lam) (factoryHaarTol L.N i)
            (factoryOccTol L.N i) (effMeanCount hl c L i) perm xu.2 Q₀)) :=
      physicalFourCycleGrad_measurable
        (fun i₁ i₂ i₃ i₄ => by
          convert hdress_m (sl i₁) (sl i₂) (sl i₃) (sl i₄) using 1
          funext xu; exact (chartProfileTensor_eq_cellDressed hl hJ₀ hJ perm (ξ xu.1) i₁ i₂ i₃ i₄))
        hq0m
    intro a b
    exact measurable_matrix_entry_of hZm (rankEquiv sl a) (rankEquiv sl b)
  let Qb : Ω → Matrix (Σ u, FibreOf sl u) (Σ u, FibreOf sl u) ℂ := fun xu =>
    factoryBaseBlocks hJ₀ hJ (selectedMbar lam) (factoryHaarTol L.N i) (factoryOccTol L.N i)
      (effMeanCount hl c L i) perm xu.2 Q₀
  let Zb : Ω → Matrix (Σ u, FibreOf sl u) (Σ u, FibreOf sl u) ℂ := fun xu =>
    asBlocks sl (chartTangent hl hJ₀ hJ perm (ξ xu.1) (unblocks sl (Qb xu)))
  have hpc_m : ∀ u v, Measurable fun xu : Ω => projCoeff (FibreOf sl) D (Qb xu) (Zb xu) u v := by
    intro u v; unfold projCoeff hsInner Joint.rows
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.submatrix_apply, Matrix.conjTranspose_apply]
    split_ifs
    · exact (Finset.measurable_sum _ fun j _ => Finset.measurable_sum _ fun i' _ =>
        (continuous_star.measurable.comp (hQbase_e ⟨u, i'⟩ ⟨v, j⟩)).mul (hZ_e ⟨u, i'⟩ ⟨v, j⟩)).div_const _
    · exact measurable_const
  have hpt_m : ∀ p q, Measurable fun xu : Ω => projTang (FibreOf sl) D (Qb xu) (Zb xu) p q := by
    intro p q; unfold projTang; simp only [Matrix.of_apply]
    split_ifs
    · exact (hZ_e p q).sub ((hpc_m p.1 q.1).mul (hQbase_e p q))
    · exact measurable_const
  have hcurv_m : ∀ u v, Measurable fun xu : Ω => projCurve (FibreOf sl) D (Qb xu) (Zb xu) u v := by
    intro u v; unfold projCurve; split_ifs
    · unfold Joint.mass Joint.gram Joint.rows
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.submatrix_apply, Matrix.conjTranspose_apply]
      exact (Complex.continuous_re.measurable.comp (Finset.measurable_sum _ fun i' _ =>
        Finset.measurable_sum _ fun j _ =>
          (hpt_m ⟨u, i'⟩ ⟨v, j⟩).mul (continuous_star.measurable.comp (hpt_m ⟨u, i'⟩ ⟨v, j⟩)))).div_const _
    · exact measurable_const
  have hden_m : ∀ u v, Measurable fun xu : Ω =>
      (((Real.sqrt (1 + projCurve (FibreOf sl) D (Qb xu) (Zb xu) u v))⁻¹ : ℝ) : ℂ) := fun u v =>
    Complex.continuous_ofReal.measurable.comp ((Real.continuous_sqrt.measurable.comp (measurable_const.add (hcurv_m u v))).inv)
  have hα_m : ∀ u v, Measurable fun xu : Ω => chartAlpha (FibreOf sl) D (Qb xu) (Zb xu) u v := by
    intro u v; unfold chartAlpha measA; split_ifs
    · exact (hden_m u v).mul (measurable_const.sub (hpc_m u v))
    · exact measurable_const
  have hβ_m : ∀ u v, Measurable fun xu : Ω => chartBeta (FibreOf sl) D (Qb xu) (Zb xu) u v := by
    intro u v; unfold chartBeta; split_ifs
    · exact hden_m u v
    · exact measurable_const
  have hE_m : ∀ (b : Bool) (u v : Fin (effJ0 hl c L i) × Fin (effJ hl c L i))
      (aux : EdgeAux b (effJ0 hl c L i) (effJ hl c L i)),
      Measurable fun xu : Ω =>
        let Q_base := factoryBaseBlocks hJ₀ hJ (selectedMbar lam) (factoryHaarTol L.N i)
          (factoryOccTol L.N i) (effMeanCount hl c L i) perm xu.2 Q₀
        let Z_blk := asBlocks sl (chartTangent hl hJ₀ hJ perm (ξ xu.1) (unblocks sl Q_base))
        edgeFactorWeight hl hJ b
          (if b then chartBeta (FibreOf sl) D Q_base Z_blk else chartAlpha (FibreOf sl) D Q_base Z_blk)
          (if b then ξ xu.1 else 0) u v aux := by
    intro b u v aux; cases b
    · simpa [edgeFactorWeight] using hα_m u v
    · simpa [edgeFactorWeight] using (measurable_const.mul (hβ_m u v)).mul (hdress_m u aux.1 aux.2 v)
  unfold pinchConnectedRateC pinchConnectedGamma; dsimp only
  refine Finset.measurable_sum _ fun v _ => Finset.measurable_sum _ fun u _ => Finset.measurable_sum _ fun w _ => ?_
  by_cases hne : u ≠ v ∧ w ≠ v ∧ u ≠ w
  · simp only [if_pos hne]
    refine (Measurable.mul ?_ (measurable_const.mul (Complex.continuous_re.measurable.comp ?_))).div_const _
    · unfold Joint.weightMean
      exact (Finset.measurable_sum _ fun j _ => Finset.measurable_sum _ fun i' _ =>
        Finset.measurable_sum _ fun k _ =>
          triple_meas hl p sl (hg.comp measurable_fst) h₁ h₂ v j u w i' k).div_const _
    · unfold fourEdgeFlatTriplePred realizedEdges
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      have hterm_m : ∀ (b₁ b₂ b₃ b₄ : Bool),
          Measurable fun xu : Ω =>
            let Q_base := factoryBaseBlocks hJ₀ hJ (selectedMbar lam) (factoryHaarTol L.N i)
              (factoryOccTol L.N i) (effMeanCount hl c L i) perm xu.2 Q₀
            let Z_blk := asBlocks sl (chartTangent hl hJ₀ hJ perm (ξ xu.1) (unblocks sl Q_base))
            let cOf (b : Bool) := if b then chartBeta (FibreOf sl) D Q_base Z_blk else chartAlpha (FibreOf sl) D Q_base Z_blk
            let zOf (b : Bool) := if b then ξ xu.1 else 0
            ∑ aux₄ : EdgeAux b₄ _ _, edgeFactorWeight hl hJ b₄ (cOf b₄) (zOf b₄) v u aux₄ *
            ∑ aux₃ : EdgeAux b₃ _ _, edgeFactorWeight hl hJ b₃ (cOf b₃) (zOf b₃) u v aux₃ *
            ∑ aux₂ : EdgeAux b₂ _ _, edgeFactorWeight hl hJ b₂ (cOf b₂) (zOf b₂) v w aux₂ *
            ∑ aux₁ : EdgeAux b₁ _ _, edgeFactorWeight hl hJ b₁ (cOf b₁) (zOf b₁) w v aux₁ *
              geodesicWordMeanFlatProbPred (fun z => Joint.size (FibreOf sl z) / D)
                (coarseMoment (effJ0_dvd hl c L i) Q₀) (DistinctCorners b₁ b₂ b₃ b₄)
                (fourEdgeWord hJ b₁ b₂ b₃ b₄ v w v u aux₁ aux₂ aux₃ aux₄) := fun b₁ b₂ b₃ b₄ =>
        Finset.measurable_sum _ fun aux₄ _ => (hE_m b₄ v u aux₄).mul <|
        Finset.measurable_sum _ fun aux₃ _ => (hE_m b₃ u v aux₃).mul <|
        Finset.measurable_sum _ fun aux₂ _ => (hE_m b₂ v w aux₂).mul <|
        Finset.measurable_sum _ fun aux₁ _ => (hE_m b₁ w v aux₁).mul measurable_const
      refine Measurable.add (Measurable.add (Measurable.add (Measurable.add ?_ ?_) (Measurable.add ?_ ?_))
          (Measurable.add (Measurable.add ?_ ?_) (Measurable.add ?_ ?_)))
        (Measurable.add (Measurable.add (Measurable.add ?_ ?_) (Measurable.add ?_ ?_))
          (Measurable.add (Measurable.add ?_ ?_) (Measurable.add ?_ ?_))) <;>
        exact hterm_m _ _ _ _
  · simp only [if_neg hne]; exact measurable_const

theorem weightMean_chartTriple_abs_le {lam : ℝ} (hl : 0 < lam) {d : ℕ} (hd : 0 < d)
    {C : Type*} [Fintype C] [DecidableEq C] (sl : Fin d → C)
    (p : Tags) (hΦ : 0 < p.Φ) (hΩ : 0 < p.Ω) {A R m : ℝ} (hp : BareBound lam p A R m)
    {Y : Fin d → ℝ} (hY : ∀ k, |Y k| ≤ chamber lam) (v u r : C) :
    |Joint.weightMean (chartTriple Y p (rankEquiv sl) lam) v u r| ≤ billing A R m := by
  have hw := price_window Y p hΩ (rankEquiv sl) hd hY hp (span_nn hl p hΦ)
    (chamber_mesh hl p hΦ hY (rankEquiv sl))
  have hpt : ∀ j i k, |chartTriple Y p (rankEquiv sl) lam v j u r i k| ≤ billing A R m := by
    intro j i k
    rw [chartTriple, Joint.filterWeight, Joint.physical, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (response_pair hw _ _)).trans (hw.weight _ _ _ _ _ _)
  unfold Joint.weightMean
  set den := Joint.size (FibreOf sl u) * Joint.size (FibreOf sl v) * Joint.size (FibreOf sl r)
  by_cases hden : den = 0
  · rw [hden, div_zero, abs_zero]; exact hp.nn_bill
  · have hden_pos : 0 < den := lt_of_le_of_ne (by dsimp [den, Joint.size]; positivity) (Ne.symm hden)
    rw [abs_div, abs_of_pos hden_pos, div_le_iff₀ hden_pos]
    calc |∑ j, ∑ i, ∑ k, chartTriple Y p (rankEquiv sl) lam v j u r i k|
        ≤ ∑ _j : FibreOf sl v, ∑ _i : FibreOf sl u, ∑ _k : FibreOf sl r, billing A R m :=
          (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun j _ =>
          (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun i _ =>
          (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun k _ => hpt j i k
      _ = billing A R m * den := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, den, Joint.size]; ring

end DefinitionsAndMeasurability

section MainM4C1Return

/-- **Uniform Pointwise M4C.1 Comparison on `pinchGoodEvent` (`D_i^{-1/8}` rate):**
on `pinchGoodEvent`, `rateC` agrees with `pinchConnectedRateC` up to `billing A R m * D_i^{-1/8}`
uniformly over all admissible `Y` in the chamber and all `ω ∈ pinchGoodEvent`, while the
complement decays superpolynomially. -/
theorem m4c1_rateC_sub_pinchConnected_fast_tendsto_zero (published : MeckesMeckesCor17)
    {lam c : ℝ} (hl : 0 < lam) (hc : 0 < c) {s : ℕ} (hs : 2 ≤ s)
    (L : ComplexLaboratory lam) (hSeq : ℕ → ℕ)
    (ξ_coeff : ∀ i, (Fin (2 ^ L.N i) → ℝ) → HeadIdx4 (hSeq i) → ℂ)
    (hξ_hc : ∀ i X, IsHermCyclic (hSeq i) (ξ_coeff i X))
    (hξ_rad : ∀ i X, hsNorm s (ξ_coeff i X) ≤ chartFixedRadius (effAStar hl hs) (effGStar hl hs)) :
    (∀ r : ℕ, Tendsto (fun i =>
      (((2 ^ L.N i : ℕ) : ℝ) ^ r) *
        (effFactoryMeasure hl c L i (pinchGoodEvent (c := c) hl L hs hSeq i)ᶜ).toReal)
      atTop (𝓝 0)) ∧
    (∀ (p : Tags), 0 < p.Φ → 0 < p.Ω → ContDiff ℝ 2 p.χ₁ → ContDiff ℝ 2 p.χ₂ →
      ∃ B_p : ℝ, 0 ≤ B_p ∧
        (∀ i (Y : Fin (2 ^ L.N i) → ℝ) (Q : Matrix (Fin (2 ^ L.N i)) (Fin (2 ^ L.N i)) ℂ)
          (sl : Fin (2 ^ L.N i) → Fin (effJ0 hl c L i) × Fin (effJ hl c L i)) (M : ℝ),
          (∀ k, |Y k| ≤ chamber lam) → chartCore sl Q (effJ hl c L i) M →
          |rateC p Y sl Q lam| ≤ (Fintype.card (Fin (effJ0 hl c L i) × Fin (effJ hl c L i)) : ℝ) *
            (B_p * (1 + M))) ∧
        ∀ᶠ i in atTop, ∀ ω ∈ pinchGoodEvent (c := c) hl L hs hSeq i,
          ∀ Y : Fin (2 ^ L.N i) → ℝ, (∀ k, |Y k| ≤ chamber lam) →
            |rateC p Y (factorySlot (effJ0_pos hl c L i) (effJ_pos hl c L i) ω)
              (permChartMatrix hl (effJ0_pos hl c L i) (effJ_pos hl c L i)
                (selectedMbar lam) (factoryHaarTol L.N i) (factoryOccTol L.N i)
                (effMeanCount hl c L i) (effQ0 hl c L i) s (hSeq i)
                (effAStar hl hs) (effGStar hl hs) (ξ_coeff i) ω) lam -
              pinchConnectedRateC hl L p i Y (ξ_coeff i) ω| ≤
              B_p * ((2 ^ L.N i : ℕ) : ℝ) ^ (-(1 / 8 : ℝ))) := by
  refine ⟨fun r => eff_goodAdmitted_chartEventE_pure12_compl_superpoly hl hs published hc L hSeq r, ?_⟩
  let A_star := effAStar hl hs
  let G_star := effGStar hl hs
  have hA_nn : 0 ≤ A_star := (effAStar_pos hl hs).le
  have hG_nn : 0 ≤ G_star := (effGStar_pos hl hs).le
  let r_s := chartFixedRadius A_star G_star
  let Mbar := selectedMbar lam
  have hMbar1 : 1 ≤ Mbar := selectedMbar_ge_one lam
  obtain ⟨C_Z, hCZ_pos, hCZ⟩ := chartTangent_head_uniform_opNorm_bounds hl hs
  obtain ⟨C_dress, hCd_pos, hdress_r1⟩ := cellDressedTensor_hasRank1Approx hl hs
  obtain ⟨M₀, hM0_1, hM0_bd⟩ := normCumulantArray_le_deg12_of_disc hl
  choose Cwf Pwf hCwf_nn hCwf using fun k : Fin 13 => wordErrBound_le_poly Mbar hMbar1 k.val
  let C_w : ℝ := ∑ k : Fin 13, Cwf k + 1
  let P_w : ℕ := ∑ k : Fin 13, Pwf k
  let C_rc : ℝ := (∑ k : Fin 13, (Fintype.card (RootedCactus k.val) : ℝ)) + 1
  let M_blk : ℝ := 2 * (Mbar + 1) + C_Z * (Mbar + 1) ^ 3 * r_s
  let C_cal : ℝ := (2 + 3 * C_Z * (Mbar + 1) ^ 2 * r_s) * (2 * Mbar + 3)
  let C_2 : ℝ := 2 * M_blk * C_cal + 12 * (2 + 4 * C_dress * r_s) ^ 2
  let C_4 : ℝ := 4 * M_blk ^ 3 * C_cal + 48 * (2 + 4 * C_dress * r_s) ^ 4
  let C_tot : ℝ := C_4 + 2 * C_2 + C_2 ^ 2 + 1
  have hr_nn0 : 0 ≤ r_s := (chartFixedRadius_pos A_star G_star).le
  have hCw_nn : 0 ≤ C_w := add_nonneg (Finset.sum_nonneg fun k _ => hCwf_nn k) zero_le_one
  have hCrc_nn : 0 ≤ C_rc := add_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) zero_le_one
  have hMblk_nn0 : 0 ≤ M_blk := add_nonneg (mul_nonneg zero_le_two (by linarith only [hMbar1]))
    (mul_nonneg (mul_nonneg hCZ_pos.le (pow_nonneg (by linarith only [hMbar1]) 3)) hr_nn0)
  have hCcal_nn0 : 0 ≤ C_cal := mul_nonneg
    (add_nonneg zero_le_two (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCZ_pos.le) (pow_nonneg (by linarith only [hMbar1]) 2)) hr_nn0))
    (by linarith only [hMbar1])
  have hC2_nn0 : 0 ≤ C_2 := add_nonneg (mul_nonneg (mul_nonneg zero_le_two hMblk_nn0) hCcal_nn0)
    (mul_nonneg (by norm_num) (sq_nonneg _))
  have hC4_nn0 : 0 ≤ C_4 := add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hMblk_nn0 3)) hCcal_nn0)
    (mul_nonneg (by norm_num) (pow_nonneg (add_nonneg zero_le_two (mul_nonneg (mul_nonneg (by norm_num) hCd_pos.le) hr_nn0)) 4))
  have hCtot_nn0 : 0 ≤ C_tot := add_nonneg (add_nonneg (add_nonneg hC4_nn0 (mul_nonneg zero_le_two hC2_nn0)) (sq_nonneg _)) zero_le_one
  let c₀ : ℝ := 1 - Real.exp (-mehlerLowerConst lam)
  have hc₀ : 0 < c₀ := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mehlerLowerConst_pos hl)))
  have hD_top : Tendsto (fun i => (2 ^ L.N i : ℕ)) atTop atTop := by
    simpa [Quenched.dimension] using (Quenched.increasing L.size).tendsto_atTop
  have hDr_top : Tendsto (fun i => ((2 ^ L.N i : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hD_top
  have hη_w_pos : (0 : ℝ) < 1 / (8 * ((P_w : ℝ) + 1)) := by positivity
  have hll_ev : ∀ᶠ i in atTop,
      Real.log (Real.log (((2 ^ L.N i : ℕ) : ℝ) + Real.exp (Real.exp 2))) ≤
        ((2 ^ L.N i : ℕ) : ℝ) ^ (1 / 64 : ℝ) := by
    have hlog : Tendsto (fun D : ℝ => Real.log (D + Real.exp (Real.exp 2)) / D ^ (1 / 64 : ℝ)) atTop (𝓝 0) := by
      have h1 := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 64)).tendsto_div_nhds_zero.comp
        (tendsto_id.atTop_add (tendsto_const_nhds (x := Real.exp (Real.exp 2))))
      have h2 : Tendsto (fun D : ℝ => ((D + Real.exp (Real.exp 2)) / D) ^ (1 / 64 : ℝ)) atTop (𝓝 1) := by
        have ha : Tendsto (fun D : ℝ => 1 + Real.exp (Real.exp 2) / D) atTop (𝓝 (1 + 0)) :=
          tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
        rw [add_zero] at ha
        have hb : Tendsto (fun D : ℝ => (D + Real.exp (Real.exp 2)) / D) atTop (𝓝 1) :=
          ha.congr' (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with D hD; field_simp [hD.ne'])
        simpa using (Real.continuousAt_rpow_const (1 : ℝ) (1 / 64 : ℝ) (Or.inl one_ne_zero)).tendsto.comp hb
      have hm := h1.mul h2; rw [zero_mul] at hm
      refine hm.congr' (by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with D hD
        dsimp only [Function.comp_apply, id_eq]
        rw [Real.div_rpow (by positivity) hD.le]
        field_simp [(Real.rpow_pos_of_pos (by positivity : 0 < D + Real.exp (Real.exp 2)) _).ne',
          (Real.rpow_pos_of_pos hD _).ne'])
    filter_upwards [(hlog.comp hDr_top).eventually (Iio_mem_nhds zero_lt_one),
      hDr_top.eventually (eventually_gt_atTop (1 : ℝ))] with i hi hD1
    have hlt : Real.log (((2 ^ L.N i : ℕ) : ℝ) + Real.exp (Real.exp 2)) < ((2 ^ L.N i : ℕ) : ℝ) ^ (1 / 64 : ℝ) :=
      (div_lt_one (Real.rpow_pos_of_pos (by linarith) _)).mp hi
    exact (Real.log_le_self (Real.log_nonneg (by
      linarith [Real.exp_pos (Real.exp 2), Real.add_one_le_exp (Real.exp 2)]))).trans hlt.le
  have hmain_ev : ∀ᶠ i in atTop,
      let D : ℝ := ((2 ^ L.N i : ℕ) : ℝ)
      let K : ℝ := (Fintype.card (Fin (effJ0 hl c L i) × Fin (effJ hl c L i)) : ℝ)
      let nStar : ℝ := D ^ (61 / 64 : ℝ)
      let ε_w : ℝ := 3 * D ^ (-(3 / 8 : ℝ))
      let δ_cal : ℝ := (2 + 3 * C_Z * (Mbar + 1) ^ 2 * r_s) * ((2 * Mbar + 3) * K * factoryHaarTol L.N i)
      let δ_2 : ℝ := 2 * M_blk * δ_cal + 4 * (2 + 4 * C_dress * r_s) ^ 2 * K ^ 4 * ε_w
      let δ_4 : ℝ := 4 * M_blk ^ 3 * δ_cal + 16 * (2 + 4 * C_dress * r_s) ^ 4 * K ^ 8 * ε_w
      1 ≤ L.N i ∧
      0 < 2 ^ L.N i / effJ0 hl c L i ∧
      (∀ perm U₀, goodAdmitted (effJ0_pos hl c L i) (effJ_pos hl c L i) Mbar
          (factoryHaarTol L.N i) (factoryOccTol L.N i) (effMeanCount hl c L i) perm U₀ (effQ0 hl c L i) →
        ∀ u, nStar ≤ Joint.size (FibreOf (jointSlot (2 ^ L.N i) (effJ0 hl c L i) (effJ hl c L i)
          (effJ0_pos hl c L i) (effJ_pos hl c L i) perm) u)) ∧
      (∀ α : Fin 2 → Fin (effJ0 hl c L i),
        ‖normCumulantArray (effJ0 hl c L i) (coarseMoment (effJ0_dvd hl c L i) (effQ0 hl c L i)) 2 α - 1‖ ≤
          D ^ (-(3 / 2 : ℝ))) ∧
      (∀ r' : ℕ, r' ≤ 12 → ∀ α : Fin r' → Fin (effJ0 hl c L i),
        ‖normCumulantArray (effJ0 hl c L i) (coarseMoment (effJ0_dvd hl c L i) (effQ0 hl c L i)) r' α‖ ≤
          M₀ * (effJ0 hl c L i : ℝ) ^ 11) ∧
      (∀ k : ℕ, 1 ≤ k → k + 1 ≤ 12 →
        D ^ (-(3 / 8 : ℝ)) + wordErrBound (effJ0 hl c L i) Mbar (k + 1) / ((2 ^ L.N i / effJ0 hl c L i : ℕ) : ℝ) ^ 2 +
          (Fintype.card (RootedCactus (k + 1)) : ℝ) * (((k : ℝ) + 1) * (M₀ * (effJ0 hl c L i : ℝ) ^ 11) ^ (k + 1) * D ^ (-(3 / 2 : ℝ))) ≤
          ε_w) ∧
      K ^ 3 * (D / nStar) * (δ_4 + 2 * δ_2 + (D / nStar) * δ_2 ^ 2) ≤ D ^ (-(1 / 8 : ℝ)) := by
    filter_upwards [prefixReady_eventually hl hc L, selectedQ0_refAdmitted_eventually hl hc L,
      eff_eq_selected_eventually hl hc L,
      (selectedEpsilonTotal_tendsto_zero hl L).eventually (Iic_mem_nhds zero_lt_one),
      eff_card_joint_rpow_le_eventually hl hc L (by norm_num : (0 : ℝ) < 1 / 64),
      eff_card_joint_rpow_le_eventually hl hc L (by norm_num : (0 : ℝ) < 1 / 256),
      eff_card_joint_rpow_le_eventually hl hc L hη_w_pos,
      hll_ev, hD_top.eventually (eventually_ge_atTop 2),
      hDr_top.eventually (eventually_ge_atTop (max (max 256 ((4 / c₀) ^ (64 : ℕ)))
        (max ((max C_w (12 * C_rc * M₀ ^ 12)) ^ (8 : ℕ)) (C_tot ^ (64 : ℕ)))))]
      with i hpr hsel heff hε1 hK64 hK256 hKw hll64 hD2 hDbig
    let D : ℝ := ((2 ^ L.N i : ℕ) : ℝ)
    let J₀ : ℕ := effJ0 hl c L i
    let J : ℕ := effJ hl c L i
    let hJ₀ : 0 < J₀ := effJ0_pos hl c L i
    let hJ : 0 < J := effJ_pos hl c L i
    let hJ₀D : J₀ ∣ 2 ^ L.N i := effJ0_dvd hl c L i
    let hJD : J ∣ 2 ^ L.N i := effJ_dvd hl c L i
    let K : ℝ := (Fintype.card (Fin J₀ × Fin J) : ℝ)
    let nStar : ℝ := D ^ (61 / 64 : ℝ)
    have hDnat : 0 < 2 ^ L.N i := Nat.two_pow_pos _
    have hDpos : 0 < D := Nat.cast_pos.mpr hDnat
    have hD1 : (1 : ℝ) ≤ D := by
      have : (2 : ℝ) ≤ D := by dsimp [D]; exact_mod_cast hD2
      linarith only [this]
    have hK_eq : K = (J₀ : ℝ) * (J : ℝ) := by
      dsimp [K]; rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.cast_mul]
    have hK_pos : 0 < K := by rw [hK_eq]; positivity
    have hJ0_leK : (J₀ : ℝ) ≤ K := by
      rw [hK_eq]; exact le_mul_of_one_le_right (Nat.cast_nonneg _) (by exact_mod_cast Nat.succ_le_of_lt hJ)
    have hJ0_ge1 : (1 : ℝ) ≤ (J₀ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hJ₀
    have hJ0_14 : (J₀ : ℝ) ≤ D ^ (1 / 4 : ℝ) :=
      (hJ0_leK.trans hK64).trans (Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num))
    have hn0_ge : D ^ (3 / 4 : ℝ) ≤ ((2 ^ L.N i / J₀ : ℕ) : ℝ) := by
      rw [Nat.cast_div hJ₀D (by positivity)]
      calc D ^ (3 / 4 : ℝ) = D / D ^ (1 / 4 : ℝ) := by
            rw [eq_div_iff (by positivity), ← Real.rpow_add hDpos]; norm_num
        _ ≤ D / (J₀ : ℝ) := div_le_div_of_nonneg_left hDpos.le (by positivity) hJ0_14
    have hn0_pos : 0 < 2 ^ L.N i / J₀ := by
      have : (1 : ℝ) ≤ ((2 ^ L.N i / J₀ : ℕ) : ℝ) := (Real.one_le_rpow hD1 (by norm_num)).trans hn0_ge
      exact_mod_cast (lt_of_lt_of_le zero_lt_one this)
    have hd1 : 1 ≤ L.N i := by
      by_contra h0
      have h0' : L.N i = 0 := by omega
      rw [h0'] at hD2; norm_num at hD2
    have hD256 : (256 : ℝ) ≤ D := (le_max_left _ _).trans ((le_max_left _ _).trans hDbig)
    have hDc0 : (4 / c₀) ^ (64 : ℕ) ≤ D := (le_max_right _ _).trans ((le_max_left _ _).trans hDbig)
    have hDcw : (max C_w (12 * C_rc * M₀ ^ 12)) ^ 8 ≤ D := (le_max_left _ _).trans ((le_max_right _ _).trans hDbig)
    have hDct : C_tot ^ (64 : ℕ) ≤ D := (le_max_right _ _).trans ((le_max_right _ _).trans hDbig)
    have hcal : CoarseBlockCalibrated hJ₀D (effQ0 hl c L i) := by
      obtain ⟨hdiv_s, hcal_s⟩ := hsel.2
      have hgen : ∀ {a b : ℕ} (hab : a = b) (ha : a ∣ 2 ^ L.N i) (hb : b ∣ 2 ^ L.N i),
          CoarseBlockCalibrated hb (selectedQ0 hl c L i) → CoarseBlockCalibrated ha (effQ0 hl c L i) := by
        intro _ _ hab _ _ h'; subst hab; exact h'
      exact hgen heff.2.1 hJ₀D hdiv_s hcal_s
    have hdisc1 : coarseArrayDiscrepancy J₀ (coarseMoment hJ₀D (effQ0 hl c L i)) (nativeCoarseMoment hl hJ₀) ≤ 1 := by
      have hgen : ∀ {a b : ℕ} (hab : a = b) (ha0 : 0 < a) (hb0 : 0 < b) (ha : a ∣ 2 ^ L.N i) (hb : b ∣ 2 ^ L.N i),
          coarseArrayDiscrepancy b (coarseMoment hb (selectedQ0 hl c L i)) (nativeCoarseMoment hl hb0) ≤ selectedEpsilonTotal hl L i →
          coarseArrayDiscrepancy a (coarseMoment ha (effQ0 hl c L i)) (nativeCoarseMoment hl ha0) ≤ selectedEpsilonTotal hl L i := by
        intro _ _ hab _ _ _ _ h'; subst hab; exact h'
      refine (hgen heff.2.1 hJ₀ (Nat.two_pow_pos _) hJ₀D (by simpa [Quenched.dimension] using hpr.2.1.choose) ?_).trans hε1
      have hdiv_sel : 2 ^ selectedStage hl L i ∣ Quenched.dim (L.N i) := hpr.2.1.choose
      have hq_eq : selectedQ0 hl c L i =
          reindexDim (Quenched.dimension (L.N i)) (calRef hdiv_sel (recRef lam (slot L.cfrozen.toFrozen i))) := by
        unfold selectedQ0; rw [dif_pos hpr]
      have hm_eq : coarseMoment (by simpa [Quenched.dimension] using hdiv_sel) (selectedQ0 hl c L i) =
          coarseMoment hdiv_sel (calRef hdiv_sel (recRef lam (slot L.cfrozen.toFrozen i))) := by
        funext αs; rw [hq_eq]
        have hre : ∀ {D₁ D₂ : ℕ} (h1 : D₁ = D₂) (ha : 2 ^ selectedStage hl L i ∣ D₁)
            (hb : 2 ^ selectedStage hl L i ∣ D₂) (Q : CMatrix (Fin D₁) (Fin D₁)),
            coarseMoment hb (reindexDim h1 Q) αs = coarseMoment ha Q αs := by
          intro _ _ h1 _ _ _; subst h1; rfl
        exact hre (Quenched.dimension (L.N i)) hdiv_sel _ _
      rw [hm_eq]; unfold selectedEpsilonTotal; dsimp only; rw [dif_pos hdiv_sel]
      exact (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
    have hD_inv8 : max C_w (12 * C_rc * M₀ ^ 12) ≤ D ^ (1 / 8 : ℝ) := by
      have hmx_nn : 0 ≤ max C_w (12 * C_rc * M₀ ^ 12) := le_max_of_le_left hCw_nn
      have h1 := Real.rpow_le_rpow (pow_nonneg hmx_nn 8) hDcw (by norm_num : (0 : ℝ) ≤ 1 / 8)
      rwa [← Real.rpow_natCast _ 8, ← Real.rpow_mul hmx_nn, show ((8 : ℕ) : ℝ) * (1 / 8) = 1 by norm_num, Real.rpow_one] at h1
    refine ⟨hd1, hn0_pos, ?_, ?_, fun r' hr' α => hM0_bd hJ₀ (coarseMoment hJ₀D (effQ0 hl c L i)) hdisc1 r' hr' α, ?_, ?_⟩
    · intro perm U₀ hgood u
      have hoh : factoryOccTol L.N i ≤ 1 / 2 := by
        unfold factoryOccTol
        have h1 : (2 : ℝ) ≤ D ^ (1 / 8 : ℝ) := by
          have h2 := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ (2 : ℝ) ^ (8 : ℕ)) (by norm_num; linarith only [hD256] : (2 : ℝ) ^ 8 ≤ D) (by norm_num : (0 : ℝ) ≤ 1 / 8)
          rwa [← Real.rpow_natCast (2 : ℝ) 8, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), show ((8 : ℕ) : ℝ) * (1 / 8) = 1 by norm_num, Real.rpow_one] at h2
        change D ^ (-(1 / 8 : ℝ)) ≤ 1 / 2
        rw [Real.rpow_neg hDpos.le]
        exact (inv_le_comm₀ (Real.rpow_pos_of_pos hDpos _) (by norm_num)).mpr (by norm_num; exact h1)
      have hb0 : 0 < selectedB hl L i := slowScheduleB_pos (selectedEpsilonTotal_pos hl L i) _
      have hb1 : selectedB hl L i ≤ 1 := slowScheduleB_le_one (selectedEpsilonTotal_pos hl L i) _
      have hτ0 : 0 < selectedTau L i := slowScheduleTau_pos _
      have hθ1 : selectedTau L i * selectedB hl L i ≤ 1 := by
        rw [selectedTau, selectedB, slowSchedule_tau_mul_b]
        exact slowScheduleTheta_le_one (selectedEpsilonTotal_pos hl L i) _
      have hθlo : (Real.log (Real.log (D + Real.exp (Real.exp 2))))⁻¹ ≤ selectedTau L i * selectedB hl L i := by
        rw [selectedTau, selectedB, slowSchedule_tau_mul_b]
        simpa [D, Quenched.dimension] using slowScheduleTheta_ge_inv_loglog (selectedEpsilonTotal hl L i) (Quenched.dim (L.N i))
      have hhalf_gen : ∀ {a b : ℕ} (ha : a = 2 ^ selectedStage hl L i) (hb : b = slotsAt c (2 ^ L.N i) (2 ^ selectedStage hl L i))
          (ha0 : 0 < a) (hb0' : 0 < b) {bv τv : ℝ} (hbv : bv = selectedB hl L i) (hτv : τv = selectedTau L i)
          (ho : occAdmitted ha0 hb0' (factoryOccTol L.N i)
            (interchangeMeanCount ha0 hb0' (physicalInterchangeMeasure lam bv τv (2 ^ L.N i))) perm)
          (u' : Fin a × Fin b),
          c₀ * D * (selectedTau L i * selectedB hl L i) / (2 * K) ≤ (Fintype.card (FibreOf (jointSlot (2 ^ L.N i) a b ha0 hb0' perm) u') : ℝ) := by
        intro a b ha hb ha0 hb0' bv τv hbv hτv ho ⟨α, β⟩
        subst ha; subst hb; subst hbv; subst hτv
        have h1 := physical_card_fibreOf_ge_half hl (selectedB hl L) (selectedTau L) L.N (selectedStage hl L) i
          hb0 hb1 hτ0 hθ1 hsel.1.2.1 hsel.1.2.2.1 hoh ho α β
        have hKe : K = ((2 ^ selectedStage hl L i : ℕ) : ℝ) * (slotsAt c (2 ^ L.N i) (2 ^ selectedStage hl L i) : ℝ) := by
          rw [hK_eq, show (J₀ : ℝ) = ((2 ^ selectedStage hl L i : ℕ) : ℝ) by dsimp only [J₀]; exact_mod_cast heff.2.1,
            show (J : ℝ) = (slotsAt c (2 ^ L.N i) (2 ^ selectedStage hl L i) : ℝ) by dsimp only [J]; exact_mod_cast heff.2.2.1]
        rw [hKe, ← div_div, div_right_comm]; exact h1
      have hhalf := hhalf_gen heff.2.1 heff.2.2.1 hJ₀ hJ heff.2.2.2.2.1 heff.2.2.2.2.2 hgood.choose_spec.1 u
      have hll_pos : 0 < Real.log (Real.log (D + Real.exp (Real.exp 2))) := by
        have h1 : Real.exp 2 < D + Real.exp (Real.exp 2) := by linarith only [Real.add_one_le_exp (Real.exp 2), Real.exp_pos 2, hDpos]
        exact Real.log_pos (by linarith only [Real.log_lt_log (Real.exp_pos 2) h1, Real.log_exp 2])
      have hθ_ge : (D ^ (1 / 64 : ℝ))⁻¹ ≤ selectedTau L i * selectedB hl L i := (inv_anti₀ hll_pos hll64).trans hθlo
      have hDb1 : 4 / c₀ ≤ D ^ (1 / 64 : ℝ) := by
        have h1 := Real.rpow_le_rpow (by positivity) hDc0 (by norm_num : (0 : ℝ) ≤ 1 / 64)
        rwa [← Real.rpow_natCast _ 64, ← Real.rpow_mul (by positivity), show ((64 : ℕ) : ℝ) * (1 / 64) = 1 by norm_num, Real.rpow_one] at h1
      have hnS_le : nStar ≤ c₀ * D * (selectedTau L i * selectedB hl L i) / (2 * K) := by
        have h1 : c₀ * (D ^ (1 / 64 : ℝ))⁻¹ * D ≤ c₀ * D * (selectedTau L i * selectedB hl L i) := by
          have hm := mul_le_mul_of_nonneg_left hθ_ge (mul_nonneg hc₀.le hDpos.le); linarith only [hm]
        refine le_trans ?_ (div_le_div_of_nonneg_right h1 (by positivity))
        rw [le_div_iff₀ (by positivity)]
        have h2 : 4 ≤ c₀ * D ^ (1 / 64 : ℝ) := by linarith only [(div_le_iff₀ hc₀).mp hDb1]
        have h3 : nStar * (2 * K) ≤ 2 * D ^ (62 / 64 : ℝ) := by
          calc nStar * (2 * K) ≤ nStar * (2 * D ^ (1 / 64 : ℝ)) := by gcongr
            _ = 2 * (D ^ (61 / 64 : ℝ) * D ^ (1 / 64 : ℝ)) := by dsimp [nStar]; ring
            _ = 2 * D ^ (62 / 64 : ℝ) := by rw [← Real.rpow_add hDpos]; norm_num
        have hex : D ^ (63 / 64 : ℝ) = D ^ (62 / 64 : ℝ) * D ^ (1 / 64 : ℝ) := by
          rw [← Real.rpow_add hDpos]; norm_num
        have hex2 : (D ^ (1 / 64 : ℝ))⁻¹ * D = D ^ (63 / 64 : ℝ) := by
          rw [← Real.rpow_neg hDpos.le]; conv_lhs => arg 2; rw [← Real.rpow_one D]
          rw [← Real.rpow_add hDpos]; norm_num
        calc nStar * (2 * K) ≤ 2 * D ^ (62 / 64 : ℝ) := h3
          _ ≤ (c₀ * D ^ (1 / 64 : ℝ)) * D ^ (62 / 64 : ℝ) :=
              mul_le_mul_of_nonneg_right (by linarith only [h2]) (Real.rpow_nonneg hDpos.le _)
          _ = c₀ * ((D ^ (1 / 64 : ℝ))⁻¹ * D) := by rw [hex2, hex]; ring
          _ = c₀ * (D ^ (1 / 64 : ℝ))⁻¹ * D := by ring
      exact hnS_le.trans hhalf
    · intro α
      have h12 := (coarseBlockCalibrated_cumulant1_and_2 hDnat hJ₀ hJ₀D hcal).2 α
      rw [h12, sub_sub_cancel_left, norm_neg]
      split_ifs
      · rw [norm_inv, norm_pow, Complex.norm_real, Real.norm_of_nonneg (Nat.cast_nonneg _)]
        have hsq : D ^ (3 / 2 : ℝ) ≤ ((2 ^ L.N i / J₀ : ℕ) : ℝ) ^ 2 := by
          calc D ^ (3 / 2 : ℝ) = (D ^ (3 / 4 : ℝ)) ^ 2 := by rw [← Real.rpow_natCast, ← Real.rpow_mul hDpos.le]; norm_num
            _ ≤ _ := pow_le_pow_left₀ (Real.rpow_nonneg hDpos.le _) hn0_ge 2
        rw [Real.rpow_neg hDpos.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hDpos _) hsq
      · rw [norm_zero]; exact Real.rpow_nonneg hDpos.le _
    · intro k hk1 hk12
      let kf : Fin 13 := ⟨k + 1, by omega⟩
      have hP_le : Pwf kf ≤ P_w := Finset.single_le_sum (f := fun j : Fin 13 => Pwf j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ kf)
      have hC_le : Cwf kf ≤ C_w := le_add_of_le_of_nonneg (Finset.single_le_sum (f := fun j : Fin 13 => Cwf j) (fun j _ => hCwf_nn j) (Finset.mem_univ kf)) zero_le_one
      have hJ0_P : (J₀ : ℝ) ^ P_w ≤ D ^ (1 / 8 : ℝ) := by
        calc (J₀ : ℝ) ^ P_w ≤ (D ^ (1 / (8 * ((P_w : ℝ) + 1)))) ^ P_w :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) (hJ0_leK.trans hKw) P_w
          _ = D ^ ((1 / (8 * ((P_w : ℝ) + 1))) * (P_w : ℝ)) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hDpos.le]
          _ ≤ D ^ (1 / 8 : ℝ) := by
              refine Real.rpow_le_rpow_of_exponent_le hD1 ?_
              have hPw_pos : (0 : ℝ) < 8 * ((P_w : ℝ) + 1) := mul_pos (by norm_num) (Nat.cast_add_one_pos P_w)
              rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ hPw_pos (by norm_num)]; linarith only []
      have hw_le : wordErrBound J₀ Mbar (k + 1) / ((2 ^ L.N i / J₀ : ℕ) : ℝ) ^ 2 ≤ D ^ (-(3 / 8 : ℝ)) := by
        have hb := (hCwf kf J₀ hJ₀).trans <| mul_le_mul hC_le ((pow_le_pow_right₀ hJ0_ge1 hP_le).trans hJ0_P) (pow_nonneg (Nat.cast_nonneg _) _) hCw_nn
        have hsq : D ^ (3 / 2 : ℝ) ≤ ((2 ^ L.N i / J₀ : ℕ) : ℝ) ^ 2 := by
          calc D ^ (3 / 2 : ℝ) = (D ^ (3 / 4 : ℝ)) ^ 2 := by rw [← Real.rpow_natCast, ← Real.rpow_mul hDpos.le]; norm_num
            _ ≤ _ := pow_le_pow_left₀ (Real.rpow_nonneg hDpos.le _) hn0_ge 2
        calc _ ≤ (C_w * D ^ (1 / 8 : ℝ)) / D ^ (3 / 2 : ℝ) := div_le_div₀ (mul_nonneg hCw_nn (Real.rpow_nonneg hDpos.le _)) hb (Real.rpow_pos_of_pos hDpos _) hsq
          _ ≤ (D ^ (1 / 8 : ℝ) * D ^ (1 / 8 : ℝ)) / D ^ (3 / 2 : ℝ) :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans hD_inv8) (Real.rpow_nonneg hDpos.le _)) (Real.rpow_nonneg hDpos.le _)
          _ = D ^ (-(5 / 4 : ℝ)) := by rw [← Real.rpow_add hDpos, ← Real.rpow_sub hDpos]; norm_num
          _ ≤ D ^ (-(3 / 8 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num)
      have hrc_le : (Fintype.card (RootedCactus (k + 1)) : ℝ) ≤ C_rc :=
        le_add_of_le_of_nonneg (Finset.single_le_sum (f := fun j : Fin 13 => (Fintype.card (RootedCactus j.val) : ℝ)) (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ kf)) zero_le_one
      have hJ0_132 : (J₀ : ℝ) ^ 132 ≤ D := by
        calc (J₀ : ℝ) ^ 132 ≤ (D ^ (1 / 256 : ℝ)) ^ 132 := pow_le_pow_left₀ (Nat.cast_nonneg _) (hJ0_leK.trans hK256) 132
          _ = D ^ (132 / 256 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hDpos.le]; norm_num
          _ ≤ D := (Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num : (132 / 256 : ℝ) ≤ 1)).trans_eq (Real.rpow_one D)
      have hMc_le : (M₀ * (J₀ : ℝ) ^ 11) ^ (k + 1) ≤ M₀ ^ 12 * D := by
        calc (M₀ * (J₀ : ℝ) ^ 11) ^ (k + 1) ≤ (M₀ * (J₀ : ℝ) ^ 11) ^ 12 :=
              pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le hM0_1 (one_le_pow₀ hJ0_ge1)) hk12
          _ = M₀ ^ 12 * (J₀ : ℝ) ^ 132 := by rw [mul_pow, ← pow_mul]
          _ ≤ M₀ ^ 12 * D := mul_le_mul_of_nonneg_left hJ0_132 (by positivity)
      have hk12r : ((k : ℝ) + 1) ≤ 12 := by exact_mod_cast hk12
      have hfl_le : (Fintype.card (RootedCactus (k + 1)) : ℝ) * (((k : ℝ) + 1) * (M₀ * (J₀ : ℝ) ^ 11) ^ (k + 1) * D ^ (-(3 / 2 : ℝ))) ≤
          D ^ (-(3 / 8 : ℝ)) := by
        calc _ ≤ C_rc * (12 * (M₀ ^ 12 * D) * D ^ (-(3 / 2 : ℝ))) := by gcongr
          _ = (12 * C_rc * M₀ ^ 12) * (D * D ^ (-(3 / 2 : ℝ))) := by ring
          _ ≤ D ^ (1 / 8 : ℝ) * (D * D ^ (-(3 / 2 : ℝ))) := by
              gcongr; exact (le_max_right _ _).trans hD_inv8
          _ = D ^ (-(3 / 8 : ℝ)) := by
              conv_lhs => arg 2; arg 1; rw [← Real.rpow_one D]
              rw [← Real.rpow_add hDpos, ← Real.rpow_add hDpos]; norm_num
      linarith only [hw_le, hfl_le]
    · -- Final error `≤ C_tot * D^{-9/64} ≤ D^{-1/8}`
      have hCT_le : C_tot ≤ D ^ (1 / 64 : ℝ) := by
        have h1 := Real.rpow_le_rpow (pow_nonneg hCtot_nn0 64) hDct (by norm_num : (0 : ℝ) ≤ 1 / 64)
        rwa [← Real.rpow_natCast _ 64, ← Real.rpow_mul hCtot_nn0,
          show ((64 : ℕ) : ℝ) * (1 / 64) = 1 by norm_num, Real.rpow_one] at h1
      have hK_eps : K * factoryHaarTol L.N i ≤ D ^ (-(15 / 64 : ℝ)) := by
        unfold factoryHaarTol
        calc K * D ^ (-(1 / 4 : ℝ)) ≤ D ^ (1 / 64 : ℝ) * D ^ (-(1 / 4 : ℝ)) := by gcongr
          _ = D ^ (-(15 / 64 : ℝ)) := by rw [← Real.rpow_add hDpos]; norm_num
      have hK4_w : K ^ 4 * D ^ (-(3 / 8 : ℝ)) ≤ D ^ (-(15 / 64 : ℝ)) := by
        calc K ^ 4 * D ^ (-(3 / 8 : ℝ)) ≤ (D ^ (1 / 64 : ℝ)) ^ 4 * D ^ (-(3 / 8 : ℝ)) := by gcongr
          _ = D ^ (-(20 / 64 : ℝ)) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hDpos.le, ← Real.rpow_add hDpos]; norm_num
          _ ≤ D ^ (-(15 / 64 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num)
      have hK8_w : K ^ 8 * D ^ (-(3 / 8 : ℝ)) ≤ D ^ (-(15 / 64 : ℝ)) := by
        calc K ^ 8 * D ^ (-(3 / 8 : ℝ)) ≤ (D ^ (1 / 64 : ℝ)) ^ 8 * D ^ (-(3 / 8 : ℝ)) := by gcongr
          _ = D ^ (-(16 / 64 : ℝ)) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hDpos.le, ← Real.rpow_add hDpos]; norm_num
          _ ≤ D ^ (-(15 / 64 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num)
      have hdn : D / nStar = D ^ (3 / 64 : ℝ) := by
        dsimp [nStar]; conv_lhs => arg 1; rw [← Real.rpow_one D]
        rw [← Real.rpow_sub hDpos]; norm_num
      have hδcal_le : (2 + 3 * C_Z * (Mbar + 1) ^ 2 * r_s) * ((2 * Mbar + 3) * K * factoryHaarTol L.N i) ≤
          C_cal * D ^ (-(15 / 64 : ℝ)) := by
        rw [show (2 + 3 * C_Z * (Mbar + 1) ^ 2 * r_s) * ((2 * Mbar + 3) * K * factoryHaarTol L.N i) =
            C_cal * (K * factoryHaarTol L.N i) by dsimp [C_cal]; ring]
        exact mul_le_mul_of_nonneg_left hK_eps hCcal_nn0
      set δ_cal := (2 + 3 * C_Z * (Mbar + 1) ^ 2 * r_s) * ((2 * Mbar + 3) * K * factoryHaarTol L.N i)
      set δ_2 := 2 * M_blk * δ_cal + 4 * (2 + 4 * C_dress * r_s) ^ 2 * K ^ 4 * (3 * D ^ (-(3 / 8 : ℝ)))
      set δ_4 := 4 * M_blk ^ 3 * δ_cal + 16 * (2 + 4 * C_dress * r_s) ^ 4 * K ^ 8 * (3 * D ^ (-(3 / 8 : ℝ)))
      have hr_nn : 0 ≤ r_s := hr_nn0
      have hMblk_nn : 0 ≤ M_blk := hMblk_nn0
      have hδ2_le : δ_2 ≤ C_2 * D ^ (-(15 / 64 : ℝ)) := by
        have h1 : 4 * (2 + 4 * C_dress * r_s) ^ 2 * K ^ 4 * (3 * D ^ (-(3 / 8 : ℝ))) =
            12 * (2 + 4 * C_dress * r_s) ^ 2 * (K ^ 4 * D ^ (-(3 / 8 : ℝ))) := by ring
        dsimp only [δ_2, C_2]; rw [h1, add_mul]
        have ha := mul_le_mul_of_nonneg_left hδcal_le (mul_nonneg zero_le_two hMblk_nn)
        have hb := mul_le_mul_of_nonneg_left hK4_w (mul_nonneg (by norm_num : (0 : ℝ) ≤ 12) (sq_nonneg (2 + 4 * C_dress * r_s)))
        linarith only [ha, hb]
      have hδ4_le : δ_4 ≤ C_4 * D ^ (-(15 / 64 : ℝ)) := by
        have h1 : 16 * (2 + 4 * C_dress * r_s) ^ 4 * K ^ 8 * (3 * D ^ (-(3 / 8 : ℝ))) =
            48 * (2 + 4 * C_dress * r_s) ^ 4 * (K ^ 8 * D ^ (-(3 / 8 : ℝ))) := by ring
        dsimp only [δ_4, C_4]; rw [h1, add_mul]
        have ha := mul_le_mul_of_nonneg_left hδcal_le (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (pow_nonneg hMblk_nn 3))
        have hb := mul_le_mul_of_nonneg_left hK8_w (mul_nonneg (by norm_num : (0 : ℝ) ≤ 48) (pow_nonneg (add_nonneg zero_le_two (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hCd_pos.le) hr_nn)) 4))
        linarith only [ha, hb]
      have hδcal_nn : 0 ≤ δ_cal := mul_nonneg
        (add_nonneg zero_le_two (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCZ_pos.le) (pow_nonneg (by linarith only [hMbar1]) 2)) hr_nn))
        (mul_nonneg (mul_nonneg (by linarith only [hMbar1]) hK_pos.le) (factoryHaarTol_nonneg L.N i))
      have hδ2_nn : 0 ≤ δ_2 := add_nonneg (mul_nonneg (mul_nonneg zero_le_two hMblk_nn) hδcal_nn)
        (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (pow_nonneg hK_pos.le 4)) (mul_nonneg (by norm_num) (Real.rpow_nonneg hDpos.le _)))
      have hsq_le : (D / nStar) * δ_2 ^ 2 ≤ C_2 ^ 2 * D ^ (-(15 / 64 : ℝ)) := by
        calc (D / nStar) * δ_2 ^ 2 ≤ D ^ (3 / 64 : ℝ) * (C_2 * D ^ (-(15 / 64 : ℝ))) ^ 2 := by
              rw [hdn]; gcongr
          _ = C_2 ^ 2 * D ^ (-(27 / 64 : ℝ)) := by
              rw [mul_pow, ← Real.rpow_natCast (D ^ (-(15 / 64 : ℝ))) 2, ← Real.rpow_mul hDpos.le,
                mul_left_comm, ← Real.rpow_add hDpos]; norm_num
          _ ≤ C_2 ^ 2 * D ^ (-(15 / 64 : ℝ)) :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num)) (sq_nonneg C_2)
      have hK3_le : K ^ 3 * (D / nStar) ≤ D ^ (6 / 64 : ℝ) := by
        calc K ^ 3 * (D / nStar) ≤ (D ^ (1 / 64 : ℝ)) ^ 3 * D ^ (3 / 64 : ℝ) := by rw [hdn]; gcongr
          _ = D ^ (6 / 64 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hDpos.le, ← Real.rpow_add hDpos]; norm_num
      have hsum_le : δ_4 + 2 * δ_2 + (D / nStar) * δ_2 ^ 2 ≤ C_tot * D ^ (-(15 / 64 : ℝ)) := by
        have hdp : 0 ≤ D ^ (-(15 / 64 : ℝ)) := Real.rpow_nonneg hDpos.le _
        dsimp only [C_tot]; linarith only [hδ4_le, hδ2_le, hsq_le, hdp]
      have hδ4_nn : 0 ≤ δ_4 := add_nonneg
        (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (pow_nonneg hMblk_nn 3)) hδcal_nn)
        (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 16)
          (pow_nonneg (add_nonneg zero_le_two (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hCd_pos.le) hr_nn)) 4))
          (pow_nonneg hK_pos.le 8)) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) (Real.rpow_nonneg hDpos.le _)))
      have hsum_nn : 0 ≤ δ_4 + 2 * δ_2 + (D / nStar) * δ_2 ^ 2 :=
        add_nonneg (add_nonneg hδ4_nn (mul_nonneg zero_le_two hδ2_nn))
          (mul_nonneg (div_nonneg hDpos.le (Real.rpow_nonneg hDpos.le _)) (sq_nonneg δ_2))
      calc K ^ 3 * (D / nStar) * (δ_4 + 2 * δ_2 + (D / nStar) * δ_2 ^ 2)
          ≤ D ^ (6 / 64 : ℝ) * (C_tot * D ^ (-(15 / 64 : ℝ))) :=
            mul_le_mul hK3_le hsum_le hsum_nn (Real.rpow_nonneg hDpos.le _)
        _ ≤ D ^ (6 / 64 : ℝ) * (D ^ (1 / 64 : ℝ) * D ^ (-(15 / 64 : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hCT_le (Real.rpow_nonneg hDpos.le _)) (Real.rpow_nonneg hDpos.le _)
        _ = D ^ (-(1 / 8 : ℝ)) := by rw [← Real.rpow_add hDpos, ← Real.rpow_add hDpos]; norm_num
  intro p hΦ hΩ h₁ h₂
  obtain ⟨A, R, m, hp⟩ := bare_bound hl p h₁ h₂
  refine ⟨billing A R m, hp.nn_bill, ?_, ?_⟩
  · intro i Y Q sl M hY hQ
    exact trace_bound hl p hΦ (Nat.two_pow_pos _) hY hΩ hp hQ.2 (rankEquiv sl)
  · filter_upwards [hmain_ev] with i ⟨hd1, hn0, hsize, hm2, hmbd, hεw, herr⟩ ω hω Y hY
    have hD_nat : 0 < 2 ^ L.N i := Nat.two_pow_pos _
    have hDpos : (0 : ℝ) < ((2 ^ L.N i : ℕ) : ℝ) := Nat.cast_pos.mpr hD_nat
    have hcmp := gamma_permChartMatrix_sub_pinchConnected_le published hl hd1
      (effJ0_pos hl c L i) (effJ_pos hl c L i) (effJ0_dvd hl c L i) (effJ_dvd hl c L i) hn0
      hMbar1 (factoryHaarTol_nonneg L.N i) (Real.rpow_pos_of_pos hDpos _) (Real.rpow_nonneg hDpos.le _)
      (Real.rpow_nonneg hDpos.le _)
      (one_le_mul_of_one_le_of_one_le hM0_1 (one_le_pow₀ (show (1 : ℝ) ≤ (effJ0 hl c L i : ℝ) by exact_mod_cast Nat.succ_le_of_lt (effJ0_pos hl c L i))))
      hCZ_pos.le hCd_pos.le hA_nn hG_nn hp.nn_bill (effMeanCount hl c L i) hm2 hmbd ω (ξ_coeff i)
      (hξ_hc i ω.1) (hξ_rad i ω.1)
      (fun Q hQ => (hCZ _ _ ω.2.2 (hξ_hc i ω.1)).1 hQ)
      (fun Q₁ Q₂ hQ₁ hQ₂ => (hCZ _ _ ω.2.2 (hξ_hc i ω.1)).2 hQ₁ hQ₂)
      (fun a b c' e => (hdress_r1 (effJ_pos hl c L i) (ξ_coeff i ω.1)).norm_le ![a, b, c', e])
      hω.1 hω.2.1 hω.2.2 (hsize ω.2.2 ω.2.1 hω.1)
      (3 * ((2 ^ L.N i : ℕ) : ℝ) ^ (-(3 / 8 : ℝ))) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) (Real.rpow_nonneg hDpos.le _)) hεw
      (chartTriple Y p (rankEquiv (jointSlot (2 ^ L.N i) (effJ0 hl c L i) (effJ hl c L i)
        (effJ0_pos hl c L i) (effJ_pos hl c L i) ω.2.2)) lam)
      (fun v u r _ => weightMean_chartTriple_abs_le hl hD_nat _ p hΦ hΩ hp hY v u r)
    refine hcmp.trans ?_
    dsimp only [M_blk, r_s] at herr
    have herr'' := mul_le_mul_of_nonneg_left herr hp.nn_bill
    rwa [← mul_assoc (billing A R m), ← mul_assoc (billing A R m)] at herr''

/-- **Integrated `avgTrace` Comparison (M4C.1 Terminal Theorem):**
for any measurable `g` staying in `[-chamber lam, chamber lam]` a.e., and any measurable admissible
profile sequence `ξ_coeff`, `avgTrace p (μ i) (g i) ... - ∫ ω in pinchGoodEvent i, pinchConnectedRateC ... → 0`. -/
theorem m4c1_avgTrace_sub_pinchConnected_tendsto_zero (published : MeckesMeckesCor17)
    {lam c : ℝ} (hl : 0 < lam) (hc : 0 < c) {s : ℕ} (hs : 2 ≤ s)
    (L : ComplexLaboratory lam) (hSeq : ℕ → ℕ)
    (g : ∀ i, (Fin (2 ^ L.N i) → ℝ) → Fin (2 ^ L.N i) → ℝ) (hg_meas : ∀ i, Measurable (g i))
    (hg_ch : ∀ᶠ i in atTop, ∀ᵐ X ∂WallInverse.law lam (2 ^ L.N i), ∀ k, |g i X k| ≤ chamber lam)
    (ξ_coeff : ∀ i, (Fin (2 ^ L.N i) → ℝ) → HeadIdx4 (hSeq i) → ℂ)
    (hξ_meas : ∀ i, Measurable (ξ_coeff i))
    (hξ_hc : ∀ i X, IsHermCyclic (hSeq i) (ξ_coeff i X))
    (hξ_rad : ∀ i X, hsNorm s (ξ_coeff i X) ≤ chartFixedRadius (effAStar hl hs) (effGStar hl hs))
    (p : Tags) (hΦ : 0 < p.Φ) (hΩ : 0 < p.Ω) (h₁ : ContDiff ℝ 2 p.χ₁) (h₂ : ContDiff ℝ 2 p.χ₂) :
    let μ := effFactoryMeasure hl c L
    let slotFn : ∀ i, FactorySpace (2 ^ L.N i) (effJ0 hl c L i) →
        Fin (2 ^ L.N i) → Fin (effJ0 hl c L i) × Fin (effJ hl c L i) :=
      fun i => factorySlot (effJ0_pos hl c L i) (effJ_pos hl c L i)
    let q0 : ∀ i, FactorySpace (2 ^ L.N i) (effJ0 hl c L i) →
        Matrix (Fin (2 ^ L.N i)) (Fin (2 ^ L.N i)) ℂ :=
      fun i => permChartMatrix hl (effJ0_pos hl c L i) (effJ_pos hl c L i)
        (selectedMbar lam) (factoryHaarTol L.N i) (factoryOccTol L.N i)
        (effMeanCount hl c L i) (effQ0 hl c L i) s (hSeq i)
        (effAStar hl hs) (effGStar hl hs) (ξ_coeff i)
    Tendsto (fun i =>
      avgTrace p (μ i) (g i) lam (fun w => w.1) (slotFn i) (q0 i) -
      ∫ ω in pinchGoodEvent (c := c) hl L hs hSeq i,
        pinchConnectedRateC hl L p i (g i ω.1) (ξ_coeff i) ω ∂μ i)
      atTop (𝓝 0) := by
  intro μ slotFn q0
  obtain ⟨hsup, hpt_all⟩ := m4c1_rateC_sub_pinchConnected_fast_tendsto_zero published hl hc hs L hSeq ξ_coeff hξ_hc hξ_rad
  obtain ⟨B_p, hBp_nn, htr_bd, hpt_ev⟩ := hpt_all p hΦ hΩ h₁ h₂
  obtain ⟨C_Z, hCZ_pos, hCZ⟩ := chartTangent_head_uniform_opNorm_bounds hl hs
  let A_star := effAStar hl hs
  let G_star := effGStar hl hs
  let M_ceil := (factoryNormCeil (selectedMbar lam) (A_star * chartFixedRadius A_star G_star)
    (C_Z * (max (selectedMbar lam + 1) 3) ^ 3 * chartFixedRadius A_star G_star)) ^ 2
  have hMceil_nn : 0 ≤ M_ceil := sq_nonneg _
  have hD_top : Tendsto (fun i => (2 ^ L.N i : ℕ)) atTop atTop := by
    simpa [Quenched.dimension] using (Quenched.increasing L.size).tendsto_atTop
  have hDr_top : Tendsto (fun i => ((2 ^ L.N i : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hD_top
  have hlim1 : Tendsto (fun i => B_p * ((2 ^ L.N i : ℕ) : ℝ) ^ (-(1 / 8 : ℝ))) atTop (𝓝 0) := by
    simpa [mul_zero] using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp hDr_top).const_mul B_p
  have hlim2 : Tendsto (fun i => (B_p * (1 + M_ceil)) *
      (((2 ^ L.N i : ℕ) : ℝ) ^ 1 * (μ i (pinchGoodEvent (c := c) hl L hs hSeq i)ᶜ).toReal)) atTop (𝓝 0) := by
    simpa [mul_zero] using (hsup 1).const_mul (B_p * (1 + M_ceil))
  have hdom : Tendsto (fun i => B_p * ((2 ^ L.N i : ℕ) : ℝ) ^ (-(1 / 8 : ℝ)) +
      (B_p * (1 + M_ceil)) * (((2 ^ L.N i : ℕ) : ℝ) ^ 1 *
        (μ i (pinchGoodEvent (c := c) hl L hs hSeq i)ᶜ).toReal)) atTop (𝓝 0) := by
    simpa [add_zero] using hlim1.add hlim2
  refine squeeze_zero_norm' ?_ hdom
  filter_upwards [hpt_ev, hg_ch, eff_card_joint_rpow_le_eventually hl hc L zero_lt_one,
    hD_top.eventually (eventually_ge_atTop 2)] with i hpti hchi hK_leD hD2
  have hd1 : 1 ≤ L.N i := by
    by_contra h0
    have h0' : L.N i = 0 := by omega
    rw [h0'] at hD2; norm_num at hD2
  haveI : IsProbabilityMeasure (μ i) := effFactoryMeasure_isProbability hl c L hd1
  let G := pinchGoodEvent (c := c) hl L hs hSeq i
  have hGm : MeasurableSet G := pinchGoodEvent_measurableSet hl L hs hSeq i
  have hraw : MeasurePreserving (factoryRaw (D := 2 ^ L.N i) (J₀ := effJ0 hl c L i))
      (μ i) (WallInverse.law lam (2 ^ L.N i)) :=
    factoryRaw_measurePreserving lam (physicalInterchangeRate_nonneg _ _) _
  have hch_ae : ∀ᵐ ω ∂μ i, ∀ k, |g i ω.1 k| ≤ chamber lam := hraw.quasiMeasurePreserving.ae hchi
  have hQ_pt : ∀ ω, chartCore (slotFn i ω) (q0 i ω) (effJ hl c L i) M_ceil := fun ω =>
    permChartMatrix_chartCore hl hd1 (effJ0_pos hl c L i) (effJ_pos hl c L i)
      (effJ0_dvd hl c L i) (effJ_dvd hl c L i) _ _ _ _ _ (effAStar_pos hl hs).le (effGStar_pos hl hs).le
      hCZ_pos.le (ξ_coeff i) ω (hξ_hc i ω.1) (hξ_rad i ω.1)
      (fun Q hQ => (hCZ _ _ ω.2.2 (hξ_hc i ω.1)).1 hQ)
  let K : ℝ := (Fintype.card (Fin (effJ0 hl c L i) × Fin (effJ hl c L i)) : ℝ)
  let D : ℝ := ((2 ^ L.N i : ℕ) : ℝ)
  let fR : FactorySpace (2 ^ L.N i) (effJ0 hl c L i) → ℝ :=
    fun ω => rateC p (g i ω.1) (slotFn i ω) (q0 i ω) lam
  let fC : FactorySpace (2 ^ L.N i) (effJ0 hl c L i) → ℝ :=
    fun ω => pinchConnectedRateC hl L p i (g i ω.1) (ξ_coeff i) ω
  have hq_m : Measurable (q0 i) :=
    permChartMatrix_measurable hl _ _ _ _ _ _ _ _ _ _ _ (ξ_coeff i) (hξ_meas i)
  have hfR_m : Measurable fR :=
    factorySpace_rateC_measurable hl _ _ p h₁.continuous.measurable h₂.continuous.measurable (hg_meas i) hq_m
  have hfC_m : Measurable fC :=
    pinchConnectedRateC_measurable hl L p h₁.continuous.measurable h₂.continuous.measurable i (hg_meas i) (hξ_meas i)
  have hfR_ae : ∀ᵐ ω ∂μ i, ‖fR ω‖ ≤ K * (B_p * (1 + M_ceil)) :=
    hch_ae.mono fun ω hω => htr_bd i (g i ω.1) (q0 i ω) (slotFn i ω) M_ceil hω (hQ_pt ω)
  have hfR_int : Integrable fR (μ i) :=
    Integrable.of_bound hfR_m.aestronglyMeasurable (K * (B_p * (1 + M_ceil))) hfR_ae
  have hfC_ae : ∀ᵐ ω ∂(μ i).restrict G, ‖fC ω‖ ≤ K * (B_p * (1 + M_ceil)) + B_p * D ^ (-(1 / 8 : ℝ)) := by
    filter_upwards [ae_restrict_mem hGm, ae_restrict_of_ae hch_ae, ae_restrict_of_ae hfR_ae] with ω hωG hωch hωR
    have hd := hpti ω hωG (g i ω.1) hωch
    rw [Real.norm_eq_abs] at hωR ⊢
    linarith [abs_sub_abs_le_abs_sub (fC ω) (fR ω), abs_sub_comm (fR ω) (fC ω)]
  have hfC_int : Integrable fC ((μ i).restrict G) :=
    Integrable.of_bound hfC_m.aestronglyMeasurable _ hfC_ae
  have hsplit : avgTrace p (μ i) (g i) lam (fun w => w.1) (slotFn i) (q0 i) - ∫ ω in G, fC ω ∂μ i =
      (∫ ω in G, (fR ω - fC ω) ∂μ i) + ∫ ω in Gᶜ, fR ω ∂μ i := by
    change (∫ ω, fR ω ∂μ i) - ∫ ω in G, fC ω ∂μ i = _
    rw [← integral_add_compl hGm hfR_int, integral_sub hfR_int.integrableOn hfC_int]; ring
  rw [hsplit]
  have h1 : ‖∫ ω in G, (fR ω - fC ω) ∂μ i‖ ≤ B_p * D ^ (-(1 / 8 : ℝ)) := by
    have hbd : ∀ᵐ ω ∂(μ i).restrict G, ‖fR ω - fC ω‖ ≤ B_p * D ^ (-(1 / 8 : ℝ)) := by
      filter_upwards [ae_restrict_mem hGm, ae_restrict_of_ae hch_ae] with ω hωG hωch
      exact hpti ω hωG (g i ω.1) hωch
    refine (norm_integral_le_of_norm_le_const hbd).trans ?_
    exact mul_le_of_le_one_right (by positivity) (by
      rw [Measure.real, Measure.restrict_apply_univ]
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact prob_le_one))
  have h2 : ‖∫ ω in Gᶜ, fR ω ∂μ i‖ ≤ (B_p * (1 + M_ceil)) * (D ^ 1 * (μ i Gᶜ).toReal) := by
    refine (norm_integral_le_of_norm_le_const (ae_restrict_of_ae hfR_ae)).trans ?_
    rw [Measure.real, Measure.restrict_apply_univ, pow_one]
    have hKD : K ≤ D := by simpa [K, D, Real.rpow_one] using hK_leD
    calc K * (B_p * (1 + M_ceil)) * (μ i Gᶜ).toReal
        ≤ D * (B_p * (1 + M_ceil)) * (μ i Gᶜ).toReal := by gcongr
      _ = (B_p * (1 + M_ceil)) * (D * (μ i Gᶜ).toReal) := by ring
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

/-- **Direct M4C.1 Instantiation on the Selected M4B.4 Witness:**
obtains the exact tag-independent witness from `m4b4_selected_physical_root_return` and pairs it
with the integrated M4C.1 connected-trace comparison and superpolynomial complement decay. -/
theorem m4c1_selected_physical_root_return (bey : BohrBeyRigidity.BeyTheorem24)
    (published : MeckesMeckesCor17) {lam b₀ c : ℝ} (hl : 0 < lam) (h₀ : 0 < b₀) (hc : 0 < c)
    (L : ComplexLaboratory lam)
    {N : Type*} [MeasurableSpace N] (w : Kernel ℝ N) (l : N → ℕ → ℝ) (nc : ResCollarSpec b₀ N l)
    (hm : Measurable l) (hvol : ∀ len, b₀ ≤ len → w len univ = ENNReal.ofReal (wpVolume len))
    (hg : ∀ len, b₀ ≤ len → ∀ᵐ X ∂w len, (∀ j, b₀ ≤ l X j) → marked b₀ len (l X))
    (td : FourPrimaryTargetData lam b₀) :
    let s := physicalHeadSobolev
    let hSeq : ℕ → ℕ := fun i => ceilHead (2 ^ L.N i)
    let A_star := effAStar hl (by decide : 2 ≤ s)
    let G_star := effGStar hl (by decide : 2 ≤ s)
    let wSpec := fun D => torusSpectrum hl b₀ (wpProfile w l b₀) D
    ∃ (ξ_b : ∀ i, HsHead s (hSeq i)) (v_star : ∀ i, AugHead s (hSeq i)),
      let ξ_total : ∀ i, (Fin (2 ^ L.N i) → ℝ) → HsHead s (hSeq i) := fun i X =>
        ξ_b i + (((2 ^ L.N i : ℕ) : ℝ)⁻¹) • augEval (lam := lam) X (v_star i)
      let ξ_coeff : ∀ i, (Fin (2 ^ L.N i) → ℝ) → HeadIdx4 (hSeq i) → ℂ :=
        fun i X => (ξ_total i X).toSub.val
      let μ := effFactoryMeasure hl c L
      let slotFn : ∀ i, FactorySpace (2 ^ L.N i) (effJ0 hl c L i) →
          Fin (2 ^ L.N i) → Fin (effJ0 hl c L i) × Fin (effJ hl c L i) :=
        fun i => factorySlot (effJ0_pos hl c L i) (effJ_pos hl c L i)
      let q0 : ∀ i, FactorySpace (2 ^ L.N i) (effJ0 hl c L i) →
          Matrix (Fin (2 ^ L.N i)) (Fin (2 ^ L.N i)) ℂ :=
        fun i => permChartMatrix hl (effJ0_pos hl c L i) (effJ_pos hl c L i)
          (selectedMbar lam) (factoryHaarTol L.N i) (factoryOccTol L.N i)
          (effMeanCount hl c L i) (effQ0 hl c L i) s (hSeq i) A_star G_star (ξ_coeff i)
      (∀ r : ℕ, Tendsto (fun i =>
        (((2 ^ L.N i : ℕ) : ℝ) ^ r) *
          (μ i (pinchGoodEvent (c := c) hl L (by decide : 2 ≤ s) hSeq i)ᶜ).toReal)
        atTop (𝓝 0)) ∧
      Tendsto (fun i => ‖ξ_b i‖) atTop (𝓝 0) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ X : Fin (2 ^ L.N i) → ℝ,
        ‖ξ_total i X - ξ_b i‖ ≤ ((2 ^ L.N i : ℕ) : ℝ) ^ (-(7 / 8 : ℝ) + ε)) ∧
      (∀ (p : Tags), 0 < p.Φ → 0 < p.Ω → ContDiff ℝ 2 p.χ₁ → ContDiff ℝ 2 p.χ₂ →
        Tendsto (fun i =>
          avgTrace p (μ i) (wSpec (2 ^ L.N i)) lam factoryRaw (slotFn i) (q0 i) -
          ∫ ω in pinchGoodEvent (c := c) hl L (by decide : 2 ≤ s) hSeq i,
            pinchConnectedRateC hl L p i (wSpec (2 ^ L.N i) ω.1) (ξ_coeff i) ω ∂μ i)
          atTop (𝓝 0)) := by
  obtain ⟨ξ_b, v_star, _, hξ_meas, hξ_hc, hξ_rad, hξb_lim, hdisp, _, _, _, _, hspec, _⟩ :=
    m4b4_selected_physical_root_return bey published hl h₀ hc L w l nc hm hvol hg td
  refine ⟨ξ_b, v_star,
    eff_goodAdmitted_chartEventE_pure12_compl_superpoly hl (by decide : 2 ≤ physicalHeadSobolev) published hc L _ ,
    hξb_lim, hdisp, fun p hΦ hΩ h₁ h₂ => ?_⟩
  exact m4c1_avgTrace_sub_pinchConnected_tendsto_zero published hl hc (by decide : 2 ≤ physicalHeadSobolev)
    L _ (fun i => torusSpectrum hl b₀ (wpProfile w l b₀) (2 ^ L.N i))
    (fun i => displaced_measurable hl b₀ (drift_measurable hl _ (2 ^ L.N i)))
    (hspec.mono fun i hi => hi.mono fun X hX => hX.2)
    _ hξ_meas hξ_hc hξ_rad p hΦ hΩ h₁ h₂

end MainM4C1Return

end SixBirdsBH.Replica.Gravitational.WallChart
