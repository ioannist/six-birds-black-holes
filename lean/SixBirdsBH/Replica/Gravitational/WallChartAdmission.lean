import SixBirdsBH.Replica.Gravitational.WallChartNativeInverse
import SixBirdsBH.Replica.Gravitational.WallGramReturn

/-!
# M4B.3 Permanent Admission, All-`D` Deterministic Prefix, Measured Coefficients, and Superpolynomial Concentration

Implements §4 of the M4B.3 specification together with Gate 1 Q6 Transfer #2 (the all-`D`
deterministic prefix with explicit `J₀ = J = 1`, `θ = 1`, and `sylvesterRef` on `¬ prefixReady`):

1. **Section 1 (All-`D` Deterministic Prefix):** defines `effStage`, `effJ0`, `effJ`, `effTheta`,
   `effB`, `effTau`, `effQ0`, `effMeanCount`, `effFactoryMeasure`, proves `effJ0_dvd`, `effJ_dvd`
   for all `i`, exact prefix reduction on `¬ prefixReady`, eventual coincidence with the M4B.1
   selected stage/schedule, and `effStages` matching `WallWidthSchedule.Stages`.
2. **Section 2 (Cell Representatives, Physical Profile Tensor, and Head-Independent `Z_*` Bounds):**
   defines `newCellRep` from `coarseEndpoint`, `profileVal`, `chartProfileTensor`, and
   `chartTangent = physicalFourCycleGrad (chartProfileTensor ...)`, proves zero-profile vanishing,
   real linearity, cyclic/reverse-conjugate symmetry on `IsHermCyclic h`, exact factor-four
   reduction via `physicalFourCycleGrad_factor_four`, head-independent operator norm ceiling `Z_*`
   via `nativeG4_chebRep` (`s ≥ 2`), and `Q₁ - Q₂` cubic telescoping.
3. **Section 3 (Measured Coefficients, Permanent Measurable Event `chartEventE`, Fixed Radius `r_s`,
   Permanent Chart Switch `permChartMatrix`, and Direct WIDTH Return):**
   defines `measA` and `measGamma`, proves the exact complex projection identity
   `projCurve = measGamma - |measA|^2`, Schur conjugation isometry
   `‖schurMulCLM (star c)‖ = ‖schurMulCLM c‖`, measurability of the `(perm, U₀)`-only event
   `chartEventE` (independent of both `X` and `ξ`), fixed radius `r_s` implying literal
   `chartAdmitted`, unconditional `chartCore` and measurability of `permChartMatrix`, and direct
   WIDTH return through `physical_gram_width_return` / `physical_gram_width_posterior` preserving
   both the all-`D` prefix and the permanent switch.
4. **Section 4 (Pure-Cell `k = 4`/`k = 6` Trace-Word Expansion, Native/Geodesic Schur Norm Bounds,
   and Superpolynomial Decay of `(goodAdmitted ∩ chartEventE)^c`).**
-/

noncomputable section

namespace SixBirdsBH.Replica.Gravitational.WallChart

open Classical Matrix Filter MeasureTheory MeasureTheory.Measure Set Real ProbabilityTheory Polynomial.Chebyshev
open scoped ENNReal NNReal Topology BigOperators ComplexConjugate Matrix.Norms.L2Operator
open SixBirdsQGGR
open SixBirdsBH.Replica
open SixBirdsBH.Replica.Scrambling
open SixBirdsBH.Replica.Gravitational
open SixBirdsBH.Replica.Gravitational.Quenched
open SixBirdsBH.Replica.Gravitational.Pinch
open SixBirdsBH.Replica.Gravitational.SourceLimit
open SixBirdsBH.Replica.Gravitational.SoftClock
open SixBirdsBH.Replica.Gravitational.TwinRecord
open SixBirdsBH.Replica.Gravitational.HardRecord
open SixBirdsBH.Replica.Gravitational.MarkedLimit
open SixBirdsBH.Replica.Gravitational.WallInverse
open SixBirdsBH.Replica.Gravitational.WallFactory
open SixBirdsBH.Replica.Gravitational.WallCoarse
open SixBirdsBH.Closure.Approximate.MeckesConcentration
open BohrSpectralQuantiles BohrBeyEquilibrium BohrThermalEmissionContinuumReturn

set_option maxHeartbeats 1200000

local instance {I : Type*} : MeasurableSpace (Matrix I I ℂ) := borel _
local instance {I : Type*} : BorelSpace (Matrix I I ℂ) := ⟨rfl⟩
local instance {I : Type*} [Fintype I] [DecidableEq I] :
    CompactSpace (Matrix.unitaryGroup I ℂ) := matrixUnitary_compact
local instance {I : Type*} [Fintype I] [DecidableEq I] :
    IsProbabilityMeasure (frameHaar (I := I)) := isProbabilityMeasure_frameHaar
local instance {D : ℕ} : MeasurableSpace (Equiv.Perm (Fin D)) := ⊤
local instance {D : ℕ} : MeasurableSingletonClass (Equiv.Perm (Fin D)) := ⟨fun _ => trivial⟩

private theorem l2_opNorm_le_of_power {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] (A : Matrix I J ℂ) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ x : EuclideanSpace ℂ J, Joint.power (A *ᵥ fun j => x j) ≤ M ^ 2 * ‖x‖ ^ 2) :
    ‖A‖ ≤ M := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hM fun x => ?_
  have hsq : ‖((Matrix.toEuclideanLin (𝕜 := ℂ) (m := I) (n := J)).trans
      LinearMap.toContinuousLinearMap A) x‖ ^ 2 ≤ (M * ‖x‖) ^ 2 := by
    have hlhs : ‖((Matrix.toEuclideanLin (𝕜 := ℂ) (m := I) (n := J)).trans
        LinearMap.toContinuousLinearMap A) x‖ ^ 2 = Joint.power (A *ᵥ fun j => x j) := by
      simp only [EuclideanSpace.norm_sq_eq, Joint.power, Complex.normSq_eq_norm_sq]
      rfl
    rw [hlhs, mul_pow]
    exact h x
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM (norm_nonneg x))).mp hsq

/-! ### Section 1: All-`D` Deterministic Prefix (Gate 1 Q6 Transfer #2) -/

section DeterministicPrefix

/-- Effective coarse stage index: `selectedStage` when `prefixReady`, `0` (`J₀ = 1`) on the prefix. -/
def effStage {l : ℝ} (h : 0 < l) (c : ℝ) (L : ComplexLaboratory l) (i : ℕ) : ℕ :=
  effectiveStage h c L i

/-- Effective coarse cell count `J₀`: `2^(selectedStage)` when `prefixReady`, `1` on the prefix. -/
def effJ0 {l : ℝ} (h : 0 < l) (c : ℝ) (L : ComplexLaboratory l) (i : ℕ) : ℕ :=
  2 ^ effStage h c L i

/-- Effective fine cell count `J`: `slotsAt c (2^L.N i) (2^selectedStage)` when `prefixReady`,
explicitly `1` on the deterministic prefix (avoiding `slotsAt c D 1 > 1`). -/
def effJ {l : ℝ} (h : 0 < l) (c : ℝ) (L : ComplexLaboratory l) (i : ℕ) : ℕ :=
  if prefixReady h c L i then
    slotsAt c (2 ^ L.N i) (2 ^ selectedStage h L i)
  else 1

/-- Effective slow-schedule `θ`: `selectedTheta` when `prefixReady`, `1` on the prefix. -/
def effTheta {l : ℝ} (h : 0 < l) (c : ℝ) (L : ComplexLaboratory l) (i : ℕ) : ℝ :=
  effectiveTheta h c L i

/-- Effective swap-rate parameter `b`: `selectedB` when `prefixReady`, `1` on the prefix. -/
def effB {l : ℝ} (h : 0 < l) (c : ℝ) (L : ComplexLaboratory l) (i : ℕ) : ℝ :=
  if prefixReady h c L i then selectedB h L i else 1

/-- Effective interchange rate `τ`: `selectedTau` when `prefixReady`, `1` on the prefix. -/
def effTau {l : ℝ} (h : 0 < l) (c : ℝ) (L : ComplexLaboratory l) (i : ℕ) : ℝ :=
  if prefixReady h c L i then selectedTau L i else 1

/-- Effective coarse reference matrix `Q₀`: `selectedQ0` (calibrated on `prefixReady`,
`sylvesterRef (L.N i)` on the prefix). -/
def effQ0 {l : ℝ} (h : 0 < l) (c : ℝ) (L : ComplexLaboratory l) (i : ℕ) :
    CMatrix (Fin (2 ^ L.N i)) (Fin (2 ^ L.N i)) :=
  selectedQ0 h c L i

theorem effJ0_pos {l : ℝ} (h : 0 < l) (c : ℝ) (L : ComplexLaboratory l) (i : ℕ) :
    0 < effJ0 h c L i :=
  Nat.two_pow_pos _

theorem effJ_pos {l : ℝ} (h : 0 < l) (c : ℝ) (L : ComplexLaboratory l) (i : ℕ) :
    0 < effJ h c L i := by
  unfold effJ
  split_ifs
  · exact slotsAt_pos (Nat.two_pow_pos _)
  · exact Nat.one_pos

theorem effJ0_dvd {l : ℝ} (h : 0 < l) (c : ℝ) (L : ComplexLaboratory l) (i : ℕ) :
    effJ0 h c L i ∣ 2 ^ L.N i := by
  unfold effJ0 effStage effectiveStage
  by_cases hp : prefixReady h c L i
  · rw [if_pos hp]
    simpa [Quenched.dimension] using hp.2.1.choose
  · rw [if_neg hp, pow_zero]
    exact one_dvd _

theorem effJ_dvd {l : ℝ} (h : 0 < l) (c : ℝ) (L : ComplexLaboratory l) (i : ℕ) :
    effJ h c L i ∣ 2 ^ L.N i := by
  unfold effJ
  by_cases hp : prefixReady h c L i
  · rw [if_pos hp]; exact hp.2.2.1
  · rw [if_neg hp]; exact one_dvd _

theorem effB_pos {l : ℝ} (h : 0 < l) (c : ℝ) (L : ComplexLaboratory l) (i : ℕ) :
    0 < effB h c L i := by
  unfold effB
  split_ifs
  · exact slowScheduleB_pos (selectedEpsilonTotal_pos h L i) _
  · exact zero_lt_one

theorem effTau_pos {l : ℝ} (h : 0 < l) (c : ℝ) (L : ComplexLaboratory l) (i : ℕ) :
    0 < effTau h c L i := by
  unfold effTau
  split_ifs
  · exact slowScheduleTau_pos _
  · exact zero_lt_one

/-- Effective expected occupancy counts `n̄_u` on `Fin (effJ0) × Fin (effJ)`. -/
def effMeanCount {l : ℝ} (h : 0 < l) (c : ℝ) (L : ComplexLaboratory l) (i : ℕ)
    (u : Fin (effJ0 h c L i) × Fin (effJ h c L i)) : ℝ :=
  interchangeMeanCount (effJ0_pos h c L i) (effJ_pos h c L i)
    (physicalInterchangeMeasure l (effB h c L i) (effTau h c L i) (2 ^ L.N i)) u

/-- All-`D` physical product probability measure on `FactorySpace (2^L.N i) (effJ0 h c L i)`. -/
def effFactoryMeasure {l : ℝ} (h : 0 < l) (c : ℝ) (L : ComplexLaboratory l) (i : ℕ) :
    Measure (FactorySpace (2 ^ L.N i) (effJ0 h c L i)) :=
  factoryMeasure l (2 ^ L.N i) (effJ0 h c L i)
    (physicalInterchangeRate (effTau h c L i) (physicalSwapRates l (effB h c L i) (2 ^ L.N i)))
    (physicalSwapRates l (effB h c L i) (2 ^ L.N i))

theorem effFactoryMeasure_isProbability {l : ℝ} (h : 0 < l) (c : ℝ) (L : ComplexLaboratory l)
    {i : ℕ} (hd : 1 ≤ L.N i) :
    IsProbabilityMeasure (effFactoryMeasure h c L i) := by
  have hD2 : 2 ≤ 2 ^ L.N i := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ L.N i := Nat.pow_le_pow_right (by norm_num) hd
  exact factoryMeasure_isProbability h hD2
    (physicalInterchangeRate_nonneg (effTau h c L i) (physicalSwapRates l (effB h c L i) (2 ^ L.N i)))
    (physicalSwapRates l (effB h c L i) (2 ^ L.N i))

/-- Exact prefix behavior on `¬ prefixReady`: `effJ0 = 1`, `effJ = 1`, `effTheta = 1`,
`effQ0 = sylvesterRef (L.N i)`. -/
theorem eff_of_not_prefixReady {l : ℝ} (h : 0 < l) (c : ℝ) (L : ComplexLaboratory l)
    {i : ℕ} (hnp : ¬ prefixReady h c L i) :
    effStage h c L i = 0 ∧
    effJ0 h c L i = 1 ∧
    effJ h c L i = 1 ∧
    effTheta h c L i = 1 ∧
    effQ0 h c L i = sylvesterRef (L.N i) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold effStage effectiveStage; rw [if_neg hnp]
  · unfold effJ0 effStage effectiveStage; rw [if_neg hnp, pow_zero]
  · unfold effJ; rw [if_neg hnp]
  · unfold effTheta effectiveTheta; rw [if_neg hnp]
  · unfold effQ0 selectedQ0; rw [dif_neg hnp]

/-- On `prefixReady`, all effective parameters agree identically with the M4B.1 selected stage and schedule. -/
theorem eff_of_prefixReady {l : ℝ} (h : 0 < l) (c : ℝ) (L : ComplexLaboratory l)
    {i : ℕ} (hp : prefixReady h c L i) :
    effStage h c L i = selectedStage h L i ∧
    effJ0 h c L i = 2 ^ selectedStage h L i ∧
    effJ h c L i = slotsAt c (2 ^ L.N i) (2 ^ selectedStage h L i) ∧
    effTheta h c L i = selectedTheta h L i ∧
    effB h c L i = selectedB h L i ∧
    effTau h c L i = selectedTau L i := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold effStage effectiveStage; rw [if_pos hp]
  · unfold effJ0 effStage effectiveStage; rw [if_pos hp]
  · unfold effJ; rw [if_pos hp]
  · unfold effTheta effectiveTheta; rw [if_pos hp]
  · unfold effB; rw [if_pos hp]
  · unfold effTau; rw [if_pos hp]

/-- Eventual coincidence of the all-`D` effective parameters with the M4B.1 selected stage and schedule. -/
theorem eff_eq_selected_eventually {l c : ℝ} (h : 0 < l) (hc : 0 < c) (L : ComplexLaboratory l) :
    ∀ᶠ i in atTop,
      effStage h c L i = selectedStage h L i ∧
      effJ0 h c L i = 2 ^ selectedStage h L i ∧
      effJ h c L i = slotsAt c (2 ^ L.N i) (2 ^ selectedStage h L i) ∧
      effTheta h c L i = selectedTheta h L i ∧
      effB h c L i = selectedB h L i ∧
      effTau h c L i = selectedTau L i :=
  (prefixReady_eventually h hc L).mono fun _ hp => eff_of_prefixReady h c L hp

/-- The all-`D` effective schedule `(effJ0, effJ)` satisfies `WallWidthSchedule.Stages`. -/
theorem effStages {l c : ℝ} (h : 0 < l) (hc : 0 < c) (L : ComplexLaboratory l) :
    Stages c (fun i => 2 ^ L.N i) (effJ0 h c L) (effJ h c L)
      (fun i => Fin (effJ0 h c L i) × Fin (effJ h c L i)) := by
  filter_upwards [prefixReady_eventually h hc L] with i hp
  obtain ⟨_, hJ0, hJ, _, _, _⟩ := eff_of_prefixReady h c L hp
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact_mod_cast Nat.succ_le_of_lt (effJ0_pos h c L i)
  · rw [hJ0]
    simpa [Quenched.dimension] using hp.2.1.choose_spec.1
  · rw [hJ, hJ0]
    exact slots_real c (2 ^ L.N i) (2 ^ selectedStage h L i)
  · unfold Joint.size
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.cast_mul]

end DeterministicPrefix

/-! ### Section 2: Cell Representatives, Physical Profile Tensor, and Head-Independent `Z_*` Bounds -/

section ProfileTensor

/-- Midpoint representative of fine quantile cell `b : Fin J` inside `[-bohrRawRadius lam, bohrRawRadius lam]`. -/
def newCellRep {lam : ℝ} (hl : 0 < lam) {J : ℕ} (hJ : 0 < J) (b : Fin J) : ℝ :=
  (coarseEndpoint hl hJ b.val b.isLt.le + coarseEndpoint hl hJ (b.val + 1) b.isLt) / 2

theorem newCellRep_mem {lam : ℝ} (hl : 0 < lam) {J : ℕ} (hJ : 0 < J) (b : Fin J) :
    newCellRep hl hJ b ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) := by
  have h1 := coarseEndpoint_mem hl hJ b.val b.isLt.le
  have h2 := coarseEndpoint_mem hl hJ (b.val + 1) b.isLt
  unfold newCellRep
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- Fine-cell representative of index `p : Fin D` under `jointSlot D J₀ J hJ₀ hJ perm`. -/
def slotRep {lam : ℝ} (hl : 0 < lam) {D J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J)
    (perm : Equiv.Perm (Fin D)) (p : Fin D) : ℝ :=
  newCellRep hl hJ (jointSlot D J₀ J hJ₀ hJ perm p).2

theorem slotRep_mem {lam : ℝ} (hl : 0 < lam) {D J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J)
    (perm : Equiv.Perm (Fin D)) (p : Fin D) :
    slotRep hl hJ₀ hJ perm p ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) :=
  newCellRep_mem hl hJ _

/-- Complex evaluation of a degree-`≤ h` head profile `ξ : HeadIdx4 h → ℂ` at `(x₀, x₁, x₂, x₃)`. -/
def profileVal (lam : ℝ) {h : ℕ} (ξ : HeadIdx4 h → ℂ) (x₀ x₁ x₂ x₃ : ℝ) : ℂ :=
  ∑ m : HeadIdx4 h, ξ m * ((orthoBasis4 lam m.val ![x₀, x₁, x₂, x₃] : ℝ) : ℂ)

theorem profileVal_zero (lam : ℝ) {h : ℕ} (x₀ x₁ x₂ x₃ : ℝ) :
    profileVal lam (0 : HeadIdx4 h → ℂ) x₀ x₁ x₂ x₃ = 0 := by
  simp [profileVal]

theorem profileVal_add (lam : ℝ) {h : ℕ} (ξ η : HeadIdx4 h → ℂ) (x₀ x₁ x₂ x₃ : ℝ) :
    profileVal lam (ξ + η) x₀ x₁ x₂ x₃ =
      profileVal lam ξ x₀ x₁ x₂ x₃ + profileVal lam η x₀ x₁ x₂ x₃ := by
  simp [profileVal, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem profileVal_smul_real (lam : ℝ) {h : ℕ} (r : ℝ) (ξ : HeadIdx4 h → ℂ) (x₀ x₁ x₂ x₃ : ℝ) :
    profileVal lam (r • ξ) x₀ x₁ x₂ x₃ = (r : ℂ) * profileVal lam ξ x₀ x₁ x₂ x₃ := by
  simp [profileVal, Pi.smul_apply, Complex.real_smul, mul_assoc, Finset.mul_sum]

theorem profileVal_cyclic (lam : ℝ) {h : ℕ} {ξ : HeadIdx4 h → ℂ} (hξ : IsHermCyclic h ξ)
    (x₀ x₁ x₂ x₃ : ℝ) :
    profileVal lam ξ x₀ x₁ x₂ x₃ = profileVal lam ξ x₁ x₂ x₃ x₀ := by
  symm
  unfold profileVal
  rw [← (cycHead4 h).sum_comp]
  refine Finset.sum_congr rfl fun m _ => ?_
  have h1 : ξ (cycHead4 h m) = ξ m := hξ.1 m
  have h2 : orthoBasis4 lam (cycHead4 h m).val ![x₁, x₂, x₃, x₀] = orthoBasis4 lam m.val ![x₀, x₁, x₂, x₃] := by
    unfold orthoBasis4
    rw [Fin.prod_univ_four, Fin.prod_univ_four]
    simp only [cycHead4, cycShift4, Equiv.coe_fn_mk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    ring
  rw [h1, h2]

theorem profileVal_revConj (lam : ℝ) {h : ℕ} {ξ : HeadIdx4 h → ℂ} (hξ : IsHermCyclic h ξ)
    (x₀ x₁ x₂ x₃ : ℝ) :
    star (profileVal lam ξ x₃ x₂ x₁ x₀) = profileVal lam ξ x₀ x₁ x₂ x₃ := by
  unfold profileVal
  rw [star_sum, ← (revHead4 h).sum_comp]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [StarMul.star_mul, Complex.star_def, Complex.conj_ofReal]
  have h1 : conj (ξ (revHead4 h m)) = ξ m := by
    rw [hξ.2 m, Complex.conj_conj]
  have h2 : orthoBasis4 lam (revHead4 h m).val ![x₃, x₂, x₁, x₀] = orthoBasis4 lam m.val ![x₀, x₁, x₂, x₃] := by
    unfold orthoBasis4
    rw [Fin.prod_univ_four, Fin.prod_univ_four]
    simp only [revHead4, revShift4, Equiv.coe_fn_mk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    ring
  rw [h1, h2, mul_comm]

/-- Cell-level dressed four-index profile `G(x_u,x_v) G(x_v,x_w) G(x_w,x_t) G(x_t,x_u) ξ(x_u,x_v,x_w,x_t)`. -/
def cellDressedTensor {lam : ℝ} (hl : 0 < lam) {J₀ J : ℕ} (hJ : 0 < J) {h : ℕ}
    (ξ : HeadIdx4 h → ℂ) (u₁ u₂ u₃ u₄ : Fin J₀ × Fin J) : ℂ :=
  let x₁ := newCellRep hl hJ u₁.2
  let x₂ := newCellRep hl hJ u₂.2
  let x₃ := newCellRep hl hJ u₃.2
  let x₄ := newCellRep hl hJ u₄.2
  ((nativeGKernel lam x₁ x₂ * nativeGKernel lam x₂ x₃ *
    nativeGKernel lam x₃ x₄ * nativeGKernel lam x₄ x₁ : ℝ) : ℂ) *
    profileVal lam ξ x₁ x₂ x₃ x₄

/-- Physical cyclic four-edge tensor on `Fin D` induced by `ξ : HeadIdx4 h → ℂ`. -/
def chartProfileTensor {lam : ℝ} (hl : 0 < lam) {D J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J)
    (perm : Equiv.Perm (Fin D)) {h : ℕ} (ξ : HeadIdx4 h → ℂ) :
    Fin D → Fin D → Fin D → Fin D → ℂ :=
  physicalEdgeTensor
    (fun p q => ((nativeGKernel lam (slotRep hl hJ₀ hJ perm p) (slotRep hl hJ₀ hJ perm q) : ℝ) : ℂ))
    (fun p q r t => profileVal lam ξ
      (slotRep hl hJ₀ hJ perm p) (slotRep hl hJ₀ hJ perm q)
      (slotRep hl hJ₀ hJ perm r) (slotRep hl hJ₀ hJ perm t))

theorem chartProfileTensor_eq_cellDressed {lam : ℝ} (hl : 0 < lam) {D J₀ J : ℕ}
    (hJ₀ : 0 < J₀) (hJ : 0 < J) (perm : Equiv.Perm (Fin D)) {h : ℕ}
    (ξ : HeadIdx4 h → ℂ) (i j k l : Fin D) :
    chartProfileTensor hl hJ₀ hJ perm ξ i j k l =
      cellDressedTensor hl hJ ξ
        (jointSlot D J₀ J hJ₀ hJ perm i) (jointSlot D J₀ J hJ₀ hJ perm j)
        (jointSlot D J₀ J hJ₀ hJ perm k) (jointSlot D J₀ J hJ₀ hJ perm l) := by
  simp only [chartProfileTensor, physicalEdgeTensor, cellDressedTensor, slotRep]
  push_cast
  ring

theorem chartProfileTensor_zero {lam : ℝ} (hl : 0 < lam) {D J₀ J : ℕ}
    (hJ₀ : 0 < J₀) (hJ : 0 < J) (perm : Equiv.Perm (Fin D)) {h : ℕ} :
    chartProfileTensor hl hJ₀ hJ perm (0 : HeadIdx4 h → ℂ) = fun _ _ _ _ => 0 := by
  funext i j k l
  simp [chartProfileTensor, physicalEdgeTensor, profileVal_zero]

theorem chartProfileTensor_add {lam : ℝ} (hl : 0 < lam) {D J₀ J : ℕ}
    (hJ₀ : 0 < J₀) (hJ : 0 < J) (perm : Equiv.Perm (Fin D)) {h : ℕ}
    (ξ η : HeadIdx4 h → ℂ) (i j k l : Fin D) :
    chartProfileTensor hl hJ₀ hJ perm (ξ + η) i j k l =
      chartProfileTensor hl hJ₀ hJ perm ξ i j k l +
      chartProfileTensor hl hJ₀ hJ perm η i j k l := by
  simp [chartProfileTensor, physicalEdgeTensor, profileVal_add, mul_add]

theorem chartProfileTensor_smul_real {lam : ℝ} (hl : 0 < lam) {D J₀ J : ℕ}
    (hJ₀ : 0 < J₀) (hJ : 0 < J) (perm : Equiv.Perm (Fin D)) {h : ℕ}
    (r : ℝ) (ξ : HeadIdx4 h → ℂ) (i j k l : Fin D) :
    chartProfileTensor hl hJ₀ hJ perm (r • ξ) i j k l =
      (r : ℂ) * chartProfileTensor hl hJ₀ hJ perm ξ i j k l := by
  simp only [chartProfileTensor, physicalEdgeTensor, profileVal_smul_real]
  ring

theorem chartProfileTensor_cyclic {lam : ℝ} (hl : 0 < lam) {D J₀ J : ℕ}
    (hJ₀ : 0 < J₀) (hJ : 0 < J) (perm : Equiv.Perm (Fin D)) {h : ℕ}
    {ξ : HeadIdx4 h → ℂ} (hξ : IsHermCyclic h ξ) (i j k l : Fin D) :
    chartProfileTensor hl hJ₀ hJ perm ξ i j k l =
      chartProfileTensor hl hJ₀ hJ perm ξ j k l i := by
  simp only [chartProfileTensor, physicalEdgeTensor]
  rw [profileVal_cyclic lam hξ]
  ring

theorem chartProfileTensor_revConj {lam : ℝ} (hl : 0 < lam) {D J₀ J : ℕ}
    (hJ₀ : 0 < J₀) (hJ : 0 < J) (perm : Equiv.Perm (Fin D)) {h : ℕ}
    {ξ : HeadIdx4 h → ℂ} (hξ : IsHermCyclic h ξ) (i j k l : Fin D) :
    star (chartProfileTensor hl hJ₀ hJ perm ξ l k j i) =
      chartProfileTensor hl hJ₀ hJ perm ξ i j k l := by
  simp only [chartProfileTensor, physicalEdgeTensor, StarMul.star_mul, Complex.star_def,
    Complex.conj_ofReal]
  have h1 := profileVal_revConj lam hξ
    (slotRep hl hJ₀ hJ perm i) (slotRep hl hJ₀ hJ perm j)
    (slotRep hl hJ₀ hJ perm k) (slotRep hl hJ₀ hJ perm l)
  simp only [Complex.star_def] at h1
  rw [h1]
  have hs : ∀ x y, nativeGKernel lam x y = nativeGKernel lam y x := fun x y => by
    unfold nativeGKernel; rw [bohrMehlerKernel_symm]
  rw [hs (slotRep hl hJ₀ hJ perm l) (slotRep hl hJ₀ hJ perm k),
    hs (slotRep hl hJ₀ hJ perm k) (slotRep hl hJ₀ hJ perm j),
    hs (slotRep hl hJ₀ hJ perm j) (slotRep hl hJ₀ hJ perm i),
    hs (slotRep hl hJ₀ hJ perm i) (slotRep hl hJ₀ hJ perm l)]
  ring

/-- Physical cubic gradient tangent `Z_ξ = physicalFourCycleGrad (chartProfileTensor ... ξ) Q`. -/
def chartTangent {lam : ℝ} (hl : 0 < lam) {D J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J)
    (perm : Equiv.Perm (Fin D)) {h : ℕ} (ξ : HeadIdx4 h → ℂ)
    (Q : Matrix (Fin D) (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ :=
  physicalFourCycleGrad (chartProfileTensor hl hJ₀ hJ perm ξ) Q

theorem chartTangent_isHermitian {lam : ℝ} (hl : 0 < lam) {D J₀ J : ℕ}
    (hJ₀ : 0 < J₀) (hJ : 0 < J) (perm : Equiv.Perm (Fin D)) {h : ℕ}
    (ξ : HeadIdx4 h → ℂ) (Q : Matrix (Fin D) (Fin D) ℂ) :
    (chartTangent hl hJ₀ hJ perm ξ Q).IsHermitian :=
  physicalFourCycleGrad_isHermitian _ Q

theorem chartTangent_zero {lam : ℝ} (hl : 0 < lam) {D J₀ J : ℕ}
    (hJ₀ : 0 < J₀) (hJ : 0 < J) (perm : Equiv.Perm (Fin D)) {h : ℕ}
    (Q : Matrix (Fin D) (Fin D) ℂ) :
    chartTangent hl hJ₀ hJ perm (0 : HeadIdx4 h → ℂ) Q = 0 := by
  unfold chartTangent
  rw [chartProfileTensor_zero]
  unfold physicalFourCycleGrad
  have hz : ∀ r : Fin 4, tensorCubicTerm (cyclicShift4 (fun _ _ _ _ : Fin D => (0 : ℂ)) r) Q = 0 := by
    intro r
    have hr : cyclicShift4 (fun _ _ _ _ : Fin D => (0 : ℂ)) r = fun _ _ _ _ => 0 := by
      fin_cases r <;> rfl
    rw [hr]; ext i l; simp [tensorCubicTerm]
  simp [hz]

theorem chartTangent_add {lam : ℝ} (hl : 0 < lam) {D J₀ J : ℕ}
    (hJ₀ : 0 < J₀) (hJ : 0 < J) (perm : Equiv.Perm (Fin D)) {h : ℕ}
    (ξ η : HeadIdx4 h → ℂ) (Q : Matrix (Fin D) (Fin D) ℂ) :
    chartTangent hl hJ₀ hJ perm (ξ + η) Q =
      chartTangent hl hJ₀ hJ perm ξ Q + chartTangent hl hJ₀ hJ perm η Q := by
  unfold chartTangent
  have h1 : chartProfileTensor hl hJ₀ hJ perm (ξ + η) =
      fun i j k l => chartProfileTensor hl hJ₀ hJ perm ξ i j k l +
        chartProfileTensor hl hJ₀ hJ perm η i j k l := by
    funext i j k l; exact chartProfileTensor_add hl hJ₀ hJ perm ξ η i j k l
  rw [h1]
  exact physicalFourCycleGrad_add _ _ Q

theorem chartTangent_smul_real {lam : ℝ} (hl : 0 < lam) {D J₀ J : ℕ}
    (hJ₀ : 0 < J₀) (hJ : 0 < J) (perm : Equiv.Perm (Fin D)) {h : ℕ}
    (r : ℝ) (ξ : HeadIdx4 h → ℂ) (Q : Matrix (Fin D) (Fin D) ℂ) :
    chartTangent hl hJ₀ hJ perm (r • ξ) Q =
      r • chartTangent hl hJ₀ hJ perm ξ Q := by
  unfold chartTangent physicalFourCycleGrad
  have hsh : ∀ k : Fin 4,
      tensorCubicTerm (cyclicShift4 (chartProfileTensor hl hJ₀ hJ perm (r • ξ)) k) Q =
        ((r : ℝ) : ℂ) • tensorCubicTerm (cyclicShift4 (chartProfileTensor hl hJ₀ hJ perm ξ) k) Q := by
    intro k
    ext i l
    simp only [tensorCubicTerm, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun t _ => ?_
    have hc : cyclicShift4 (chartProfileTensor hl hJ₀ hJ perm (r • ξ)) k i j t l =
        (r : ℂ) * cyclicShift4 (chartProfileTensor hl hJ₀ hJ perm ξ) k i j t l := by
      fin_cases k <;> simp only [cyclicShift4, chartProfileTensor_smul_real]
    rw [hc]; ring
  ext i l
  simp only [hsh, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    Matrix.smul_apply, Matrix.sum_apply, Matrix.add_apply, smul_eq_mul, Complex.real_smul,
    Finset.mul_sum]
  ring

/-- Exact factor-four reduction on Hermitian `Q` and Hermitian-cyclic `ξ`. -/
theorem chartTangent_eq_four_mul {lam : ℝ} (hl : 0 < lam) {D J₀ J : ℕ}
    (hJ₀ : 0 < J₀) (hJ : 0 < J) (perm : Equiv.Perm (Fin D)) {h : ℕ}
    {ξ : HeadIdx4 h → ℂ} (hξ : IsHermCyclic h ξ) {Q : Matrix (Fin D) (Fin D) ℂ}
    (hQ : Q.IsHermitian) :
    chartTangent hl hJ₀ hJ perm ξ Q =
      (4 : ℂ) • tensorCubicTerm (chartProfileTensor hl hJ₀ hJ perm ξ) Q :=
  physicalFourCycleGrad_factor_four _ hQ
    (chartProfileTensor_cyclic hl hJ₀ hJ perm hξ)
    (chartProfileTensor_revConj hl hJ₀ hJ perm hξ)

/-- Head-independent `ℓ¹`-weighted embedding constant for `s ≥ 2`:
`∑_{m : HeadIdx4 h} ‖ξ m‖ * (qHermiteConst lam)^4 * ∏ (m_i + 1) ≤ C_emb * hsNorm s ξ`. -/
theorem head_l1_weight_le_hsNorm {lam : ℝ} (hl : 0 < lam) {s : ℕ} (hs : 2 ≤ s) :
    ∃ C_emb : ℝ, 0 < C_emb ∧ ∀ (h : ℕ) (ξ : HeadIdx4 h → ℂ),
      (∑ m : HeadIdx4 h, ‖ξ m‖ * ((qHermiteConst lam) ^ 4 * ∏ i : Fin 4, ((m.val i : ℝ) + 1))) ≤
        C_emb * hsNorm s ξ := by
  have h1d_sum : Summable (fun n : ℕ => (((n : ℝ) + 1) ^ (s - 1))⁻¹ ^ 2) := by
    have hnat : Summable (fun n : ℕ => ((n : ℝ) ^ (2 * (s - 1)))⁻¹) :=
      Real.summable_nat_pow_inv.mpr (by omega : 1 < 2 * (s - 1))
    have hshift : Summable (fun n : ℕ => (((n + 1 : ℕ) : ℝ) ^ (2 * (s - 1)))⁻¹) :=
      hnat.comp_injective Nat.succ_injective
    refine hshift.congr fun n => ?_
    rw [inv_pow, ← pow_mul, mul_comm (s - 1) 2, Nat.cast_add, Nat.cast_one]
  let S1 := ∑' n : ℕ, (((n : ℝ) + 1) ^ (s - 1))⁻¹ ^ 2
  have hS1_nn : 0 ≤ S1 := tsum_nonneg fun _ => sq_nonneg _
  let C_emb := (qHermiteConst lam) ^ 4 * Real.sqrt (S1 ^ 4) + 1
  refine ⟨C_emb, by positivity, fun h ξ => ?_⟩
  have hrew : (∑ m : HeadIdx4 h, ‖ξ m‖ * ((qHermiteConst lam) ^ 4 * ∏ i : Fin 4, ((m.val i : ℝ) + 1))) =
      ∑ m : HeadIdx4 h, (((qHermiteConst lam) ^ 4 * ∏ i : Fin 4, (((m.val i : ℝ) + 1) ^ (s - 1))⁻¹)) *
        (stdWeight s m.val * ‖ξ m‖) := by
    refine Finset.sum_congr rfl fun m _ => ?_
    unfold stdWeight
    have hprod : (∏ i : Fin 4, (((m.val i : ℝ) + 1) ^ (s - 1))⁻¹) * (∏ i : Fin 4, ((m.val i : ℝ) + 1) ^ s) =
        ∏ i : Fin 4, ((m.val i : ℝ) + 1) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      have hpos : (0 : ℝ) < (m.val i : ℝ) + 1 := by positivity
      have hpow : ((m.val i : ℝ) + 1) ^ s = ((m.val i : ℝ) + 1) ^ (s - 1) * ((m.val i : ℝ) + 1) := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      rw [hpow, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hpos.ne'), one_mul]
    calc ‖ξ m‖ * ((qHermiteConst lam) ^ 4 * ∏ i : Fin 4, ((m.val i : ℝ) + 1))
        = (qHermiteConst lam) ^ 4 * ((∏ i : Fin 4, (((m.val i : ℝ) + 1) ^ (s - 1))⁻¹) *
            (∏ i : Fin 4, ((m.val i : ℝ) + 1) ^ s)) * ‖ξ m‖ := by rw [hprod]; ring
      _ = _ := by ring
  rw [hrew]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun m : HeadIdx4 h => (qHermiteConst lam) ^ 4 * ∏ i : Fin 4, (((m.val i : ℝ) + 1) ^ (s - 1))⁻¹)
    (fun m : HeadIdx4 h => stdWeight s m.val * ‖ξ m‖)
  have hwt_sq : (∑ m : HeadIdx4 h, ((qHermiteConst lam) ^ 4 * ∏ i : Fin 4, (((m.val i : ℝ) + 1) ^ (s - 1))⁻¹) ^ 2) ≤
      ((qHermiteConst lam) ^ 4) ^ 2 * S1 ^ 4 := by
    have hpt : ∀ m : HeadIdx4 h,
        ((qHermiteConst lam) ^ 4 * ∏ i : Fin 4, (((m.val i : ℝ) + 1) ^ (s - 1))⁻¹) ^ 2 =
        ((qHermiteConst lam) ^ 4) ^ 2 * ∏ i : Fin 4, (((m.val i : ℝ) + 1) ^ (s - 1))⁻¹ ^ 2 := fun m => by
      rw [mul_pow, Finset.prod_pow]
    simp_rw [hpt, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    let emb : HeadIdx4 h → (Fin 4 → Fin (h + 1)) := fun n i =>
      ⟨n.val i, Nat.lt_succ_of_le (le_trans
        (Finset.single_le_sum (f := fun j : Fin 4 => n.val j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
        (by simpa [Fin.sum_univ_four] using mem_headIdx4Finset_iff.mp n.property))⟩
    have hemb_inj : Function.Injective emb := fun n₁ n₂ heq =>
      Subtype.ext (funext fun i => congrArg Fin.val (congrFun heq i))
    let g (b : ℕ) : ℝ := (((b : ℝ) + 1) ^ (s - 1))⁻¹ ^ 2
    calc ∑ m : HeadIdx4 h, ∏ i : Fin 4, g (m.val i)
        = ∑ x ∈ Finset.univ.image emb, ∏ i : Fin 4, g (x i).val :=
          (Finset.sum_image (f := fun x : Fin 4 → Fin (h + 1) => ∏ i : Fin 4, g (x i).val)
            fun _ _ _ _ heq => hemb_inj heq).symm
      _ ≤ ∑ x : Fin 4 → Fin (h + 1), ∏ i : Fin 4, g (x i).val :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ =>
            Finset.prod_nonneg fun _ _ => sq_nonneg _
      _ = ∏ _i : Fin 4, ∑ b : Fin (h + 1), g b.val :=
          (Fintype.prod_sum fun (_ : Fin 4) (b : Fin (h + 1)) => g b.val).symm
      _ ≤ ∏ _i : Fin 4, S1 := Finset.prod_le_prod (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) fun _ _ => by
          rw [Fin.sum_univ_eq_sum_range (f := g) (h + 1)]
          exact h1d_sum.sum_le_tsum _ fun _ _ => sq_nonneg _
      _ = S1 ^ 4 := by rw [Finset.prod_const, Finset.card_fin]
  have hsum_nn : 0 ≤ ∑ m : HeadIdx4 h,
      ((qHermiteConst lam) ^ 4 * ∏ i : Fin 4, (((m.val i : ℝ) + 1) ^ (s - 1))⁻¹) * (stdWeight s m.val * ‖ξ m‖) :=
    Finset.sum_nonneg fun m _ => mul_nonneg (mul_nonneg (pow_nonneg (qHermiteConst_pos hl).le _)
      (Finset.prod_nonneg fun _ _ => by positivity)) (mul_nonneg (stdWeight_pos s m.val).le (norm_nonneg _))
  have hnorm_eq : (∑ m : HeadIdx4 h, (stdWeight s m.val * ‖ξ m‖) ^ 2) = hsNormSq s ξ := by
    unfold hsNormSq; refine Finset.sum_congr rfl fun m _ => by rw [mul_pow]
  rw [hnorm_eq] at hcs
  calc ∑ m : HeadIdx4 h, _
      = Real.sqrt ((∑ m : HeadIdx4 h, _) ^ 2) := (Real.sqrt_sq hsum_nn).symm
    _ ≤ Real.sqrt ((((qHermiteConst lam) ^ 4) ^ 2 * S1 ^ 4) * hsNormSq s ξ) :=
        Real.sqrt_le_sqrt (hcs.trans (mul_le_mul_of_nonneg_right hwt_sq (hsNormSq_nonneg s ξ)))
    _ = ((qHermiteConst lam) ^ 4 * Real.sqrt (S1 ^ 4)) * hsNorm s ξ := by
        unfold hsNorm
        rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (sq_nonneg _),
          Real.sqrt_sq (pow_nonneg (qHermiteConst_pos hl).le _)]
    _ ≤ C_emb * hsNorm s ξ :=
        mul_le_mul_of_nonneg_right (by dsimp only [C_emb]; linarith) (Real.sqrt_nonneg _)

/-- Operator norm bound for a separated diagonal cubic contraction:
`‖tensorCubicTerm (separatedTensor d₀ d₁ d₂ d₃) Q‖ ≤ B₀ B₁ B₂ B₃ ‖Q‖^3`. -/
theorem tensorCubicTerm_separated_opNorm_le {I : Type*} [Fintype I] [DecidableEq I]
    (d₀ d₁ d₂ d₃ : I → ℂ) {B₀ B₁ B₂ B₃ : ℝ}
    (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂) (hB₃ : 0 ≤ B₃)
    (hd₀ : ∀ i, ‖d₀ i‖ ≤ B₀) (hd₁ : ∀ i, ‖d₁ i‖ ≤ B₁)
    (hd₂ : ∀ i, ‖d₂ i‖ ≤ B₂) (hd₃ : ∀ i, ‖d₃ i‖ ≤ B₃)
    (Q : Matrix I I ℂ) :
    ‖tensorCubicTerm (separatedTensor d₀ d₁ d₂ d₃) Q‖ ≤ B₀ * B₁ * B₂ * B₃ * ‖Q‖ ^ 3 := by
  rw [tensorCubicTerm_separated_eq]
  have hD₀ : ‖Matrix.diagonal d₀‖ ≤ B₀ := by
    rw [Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg hB₀]; exact hd₀
  have hD₁ : ‖Matrix.diagonal d₁‖ ≤ B₁ := by
    rw [Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg hB₁]; exact hd₁
  have hD₂ : ‖Matrix.diagonal d₂‖ ≤ B₂ := by
    rw [Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg hB₂]; exact hd₂
  have hD₃ : ‖Matrix.diagonal d₃‖ ≤ B₃ := by
    rw [Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg hB₃]; exact hd₃
  have hQ : 0 ≤ ‖Q‖ := norm_nonneg Q
  calc ‖Matrix.diagonal d₀ * Q * Matrix.diagonal d₁ * Q * Matrix.diagonal d₂ * Q * Matrix.diagonal d₃‖
      ≤ ‖Matrix.diagonal d₀ * Q * Matrix.diagonal d₁ * Q * Matrix.diagonal d₂ * Q‖ * ‖Matrix.diagonal d₃‖ :=
        Matrix.l2_opNorm_mul _ _
    _ ≤ (‖Matrix.diagonal d₀ * Q * Matrix.diagonal d₁ * Q * Matrix.diagonal d₂‖ * ‖Q‖) * ‖Matrix.diagonal d₃‖ :=
        mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
    _ ≤ ((‖Matrix.diagonal d₀ * Q * Matrix.diagonal d₁ * Q‖ * ‖Matrix.diagonal d₂‖) * ‖Q‖) * ‖Matrix.diagonal d₃‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) hQ) (norm_nonneg _)
    _ ≤ (((‖Matrix.diagonal d₀ * Q * Matrix.diagonal d₁‖ * ‖Q‖) * ‖Matrix.diagonal d₂‖) * ‖Q‖) * ‖Matrix.diagonal d₃‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)) hQ) (norm_nonneg _)
    _ ≤ ((((‖Matrix.diagonal d₀ * Q‖ * ‖Matrix.diagonal d₁‖) * ‖Q‖) * ‖Matrix.diagonal d₂‖) * ‖Q‖) * ‖Matrix.diagonal d₃‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) hQ) (norm_nonneg _)) hQ) (norm_nonneg _)
    _ ≤ (((((‖Matrix.diagonal d₀‖ * ‖Q‖) * ‖Matrix.diagonal d₁‖) * ‖Q‖) * ‖Matrix.diagonal d₂‖) * ‖Q‖) * ‖Matrix.diagonal d₃‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _)
            (norm_nonneg _)) hQ) (norm_nonneg _)) hQ) (norm_nonneg _)
    _ ≤ (((((B₀ * ‖Q‖) * B₁) * ‖Q‖) * B₂) * ‖Q‖) * B₃ := by
        refine mul_le_mul ?_ hD₃ (norm_nonneg _) (by positivity)
        refine mul_le_mul_of_nonneg_right ?_ hQ
        refine mul_le_mul ?_ hD₂ (norm_nonneg _) (by positivity)
        refine mul_le_mul_of_nonneg_right ?_ hQ
        refine mul_le_mul ?_ hD₁ (norm_nonneg _) (by positivity)
        exact mul_le_mul_of_nonneg_right hD₀ hQ
    _ = B₀ * B₁ * B₂ * B₃ * ‖Q‖ ^ 3 := by ring

/-- Cubic operator telescoping for separated diagonal contractions:
`‖tensorCubicTerm (separatedTensor d₀ d₁ d₂ d₃) Q₁ - tensorCubicTerm ... Q₂‖ ≤ B₀ B₁ B₂ B₃ (‖Q₁‖^2 + ‖Q₁‖‖Q₂‖ + ‖Q₂‖^2) ‖Q₁ - Q₂‖`. -/
theorem tensorCubicTerm_separated_sub_opNorm_le {I : Type*} [Fintype I] [DecidableEq I]
    (d₀ d₁ d₂ d₃ : I → ℂ) {B₀ B₁ B₂ B₃ : ℝ}
    (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂) (hB₃ : 0 ≤ B₃)
    (hd₀ : ∀ i, ‖d₀ i‖ ≤ B₀) (hd₁ : ∀ i, ‖d₁ i‖ ≤ B₁)
    (hd₂ : ∀ i, ‖d₂ i‖ ≤ B₂) (hd₃ : ∀ i, ‖d₃ i‖ ≤ B₃)
    (Q₁ Q₂ : Matrix I I ℂ) :
    ‖tensorCubicTerm (separatedTensor d₀ d₁ d₂ d₃) Q₁ -
        tensorCubicTerm (separatedTensor d₀ d₁ d₂ d₃) Q₂‖ ≤
      B₀ * B₁ * B₂ * B₃ * (‖Q₁‖ ^ 2 + ‖Q₁‖ * ‖Q₂‖ + ‖Q₂‖ ^ 2) * ‖Q₁ - Q₂‖ := by
  rw [tensorCubicTerm_separated_eq, tensorCubicTerm_separated_eq]
  let D₀ := Matrix.diagonal d₀
  let D₁ := Matrix.diagonal d₁
  let D₂ := Matrix.diagonal d₂
  let D₃ := Matrix.diagonal d₃
  have hD₀ : ‖D₀‖ ≤ B₀ := by rw [Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg hB₀]; exact hd₀
  have hD₁ : ‖D₁‖ ≤ B₁ := by rw [Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg hB₁]; exact hd₁
  have hD₂ : ‖D₂‖ ≤ B₂ := by rw [Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg hB₂]; exact hd₂
  have hD₃ : ‖D₃‖ ≤ B₃ := by rw [Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg hB₃]; exact hd₃
  have htel : D₀ * Q₁ * D₁ * Q₁ * D₂ * Q₁ * D₃ - D₀ * Q₂ * D₁ * Q₂ * D₂ * Q₂ * D₃ =
      D₀ * (Q₁ - Q₂) * D₁ * Q₁ * D₂ * Q₁ * D₃ +
      D₀ * Q₂ * D₁ * (Q₁ - Q₂) * D₂ * Q₁ * D₃ +
      D₀ * Q₂ * D₁ * Q₂ * D₂ * (Q₁ - Q₂) * D₃ := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, sub_add_sub_cancel]
  have hmul7 : ∀ A B C : Matrix I I ℂ,
      ‖D₀ * A * D₁ * B * D₂ * C * D₃‖ ≤ B₀ * B₁ * B₂ * B₃ * (‖A‖ * ‖B‖ * ‖C‖) := fun A B C => by
    have hA := norm_nonneg A; have hB := norm_nonneg B; have hC := norm_nonneg C
    calc ‖D₀ * A * D₁ * B * D₂ * C * D₃‖
        ≤ ‖D₀ * A * D₁ * B * D₂ * C‖ * ‖D₃‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖D₀ * A * D₁ * B * D₂‖ * ‖C‖) * ‖D₃‖ := mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
      _ ≤ ((‖D₀ * A * D₁ * B‖ * ‖D₂‖) * ‖C‖) * ‖D₃‖ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) hC) (norm_nonneg _)
      _ ≤ (((‖D₀ * A * D₁‖ * ‖B‖) * ‖D₂‖) * ‖C‖) * ‖D₃‖ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)) hC) (norm_nonneg _)
      _ ≤ ((((‖D₀ * A‖ * ‖D₁‖) * ‖B‖) * ‖D₂‖) * ‖C‖) * ‖D₃‖ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) hB) (norm_nonneg _)) hC) (norm_nonneg _)
      _ ≤ (((((‖D₀‖ * ‖A‖) * ‖D₁‖) * ‖B‖) * ‖D₂‖) * ‖C‖) * ‖D₃‖ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)) hB) (norm_nonneg _)) hC) (norm_nonneg _)
      _ ≤ (((((B₀ * ‖A‖) * B₁) * ‖B‖) * B₂) * ‖C‖) * B₃ := by
          refine mul_le_mul ?_ hD₃ (norm_nonneg _) (by positivity)
          refine mul_le_mul_of_nonneg_right ?_ hC
          refine mul_le_mul ?_ hD₂ (norm_nonneg _) (by positivity)
          refine mul_le_mul_of_nonneg_right ?_ hB
          refine mul_le_mul ?_ hD₁ (norm_nonneg _) (by positivity)
          exact mul_le_mul_of_nonneg_right hD₀ hA
      _ = B₀ * B₁ * B₂ * B₃ * (‖A‖ * ‖B‖ * ‖C‖) := by ring
  rw [htel]
  calc ‖D₀ * (Q₁ - Q₂) * D₁ * Q₁ * D₂ * Q₁ * D₃ + D₀ * Q₂ * D₁ * (Q₁ - Q₂) * D₂ * Q₁ * D₃ +
          D₀ * Q₂ * D₁ * Q₂ * D₂ * (Q₁ - Q₂) * D₃‖
      ≤ ‖D₀ * (Q₁ - Q₂) * D₁ * Q₁ * D₂ * Q₁ * D₃‖ +
        ‖D₀ * Q₂ * D₁ * (Q₁ - Q₂) * D₂ * Q₁ * D₃‖ +
        ‖D₀ * Q₂ * D₁ * Q₂ * D₂ * (Q₁ - Q₂) * D₃‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ B₀ * B₁ * B₂ * B₃ * (‖Q₁ - Q₂‖ * ‖Q₁‖ * ‖Q₁‖) +
        B₀ * B₁ * B₂ * B₃ * (‖Q₂‖ * ‖Q₁ - Q₂‖ * ‖Q₁‖) +
        B₀ * B₁ * B₂ * B₃ * (‖Q₂‖ * ‖Q₂‖ * ‖Q₁ - Q₂‖) := by
          linarith [hmul7 (Q₁ - Q₂) Q₁ Q₁, hmul7 Q₂ (Q₁ - Q₂) Q₁, hmul7 Q₂ Q₂ (Q₁ - Q₂)]
    _ = B₀ * B₁ * B₂ * B₃ * (‖Q₁‖ ^ 2 + ‖Q₁‖ * ‖Q₂‖ + ‖Q₂‖ ^ 2) * ‖Q₁ - Q₂‖ := by ring

/-- **Head-Independent Cubic Tangent Operator Norm Bound (`Z_*`) & `Q₁ - Q₂` Telescoping:**
via the absolutely convergent 4D Chebyshev expansion `nativeG4_chebRep hl` and the Sobolev
embedding `s ≥ 2`, there exists `C_Z > 0` depending ONLY on `(lam, s)` (independent of `D, J₀, J, h, perm`)
such that for all Hermitian `Q, Q₁, Q₂` and `IsHermCyclic h ξ`:
- `‖chartTangent hl hJ₀ hJ perm ξ Q‖ ≤ C_Z * ‖Q‖^3 * hsNorm s ξ`,
- `‖chartTangent hl hJ₀ hJ perm ξ Q₁ - chartTangent hl hJ₀ hJ perm ξ Q₂‖ ≤ C_Z * (‖Q₁‖^2 + ‖Q₁‖‖Q₂‖ + ‖Q₂‖^2) * ‖Q₁ - Q₂‖ * hsNorm s ξ`. -/
theorem chartTangent_head_uniform_opNorm_bounds {lam : ℝ} (hl : 0 < lam) {s : ℕ} (hs : 2 ≤ s) :
    ∃ C_Z : ℝ, 0 < C_Z ∧
      ∀ {D J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J) (perm : Equiv.Perm (Fin D))
        {h : ℕ} {ξ : HeadIdx4 h → ℂ} (hξ : IsHermCyclic h ξ),
        (∀ {Q : Matrix (Fin D) (Fin D) ℂ}, Q.IsHermitian →
          ‖chartTangent hl hJ₀ hJ perm ξ Q‖ ≤ C_Z * ‖Q‖ ^ 3 * hsNorm s ξ) ∧
        (∀ {Q₁ Q₂ : Matrix (Fin D) (Fin D) ℂ}, Q₁.IsHermitian → Q₂.IsHermitian →
          ‖chartTangent hl hJ₀ hJ perm ξ Q₁ - chartTangent hl hJ₀ hJ perm ξ Q₂‖ ≤
            C_Z * (‖Q₁‖ ^ 2 + ‖Q₁‖ * ‖Q₂‖ + ‖Q₂‖ ^ 2) * ‖Q₁ - Q₂‖ * hsNorm s ξ) := by
  obtain ⟨C_emb, hCemb, hemb⟩ := head_l1_weight_le_hsNorm hl hs
  let cG := nativeG4_chebRep hl
  have hR1 : 1 < chebR lam := chebR_gt_one hl
  have hR0 : 0 < chebR lam := lt_trans zero_lt_one hR1
  have hcG_nn : 0 ≤ cG.norm := cG.norm_nonneg hR0.le
  let C_Z : ℝ := 4 * (cG.norm + 1) * C_emb
  refine ⟨C_Z, by positivity, fun {D J₀ J} hJ₀ hJ perm {h} {ξ} hξ => ?_⟩
  let a := bohrRawRadius lam
  have ha : 0 < a := (bohr_raw_radius_lt_wall hl).1
  -- Helper: approximate `G_4` on the finite set of points `slotRep` by a finite partial sum of `cG.coeff`,
  -- whose separated cubic contractions are bounded uniformly by `cG.norm * C_emb * ...`!
  have hT_bound : ∀ (Q₁ Q₂ : Matrix (Fin D) (Fin D) ℂ) (ε : ℝ), 0 < ε →
      (‖tensorCubicTerm (chartProfileTensor hl hJ₀ hJ perm ξ) Q₁‖ ≤
        (cG.norm + 1) * C_emb * ‖Q₁‖ ^ 3 * hsNorm s ξ + ε) ∧
      (‖tensorCubicTerm (chartProfileTensor hl hJ₀ hJ perm ξ) Q₁ -
        tensorCubicTerm (chartProfileTensor hl hJ₀ hJ perm ξ) Q₂‖ ≤
        (cG.norm + 1) * C_emb * (‖Q₁‖ ^ 2 + ‖Q₁‖ * ‖Q₂‖ + ‖Q₂‖ ^ 2) * ‖Q₁ - Q₂‖ * hsNorm s ξ + ε) := by
    intro Q₁ Q₂ ε hε
    let rad := bohrRawRadius lam
    let hM_Q : ℝ := max ‖Q₁‖ ‖Q₂‖ + 1
    have hM_Q_pos : 0 < hM_Q := by dsimp only [hM_Q]; positivity
    have hQ1_le : ‖Q₁‖ ≤ hM_Q := by dsimp only [hM_Q]; linarith [le_max_left ‖Q₁‖ ‖Q₂‖]
    have hQ2_le : ‖Q₂‖ ≤ hM_Q := by dsimp only [hM_Q]; linarith [le_max_right ‖Q₁‖ ‖Q₂‖]
    have hqH_nn : 0 ≤ qHermiteConst lam := (qHermiteConst_pos hl).le
    have hhs_nn : 0 ≤ hsNorm s ξ := Real.sqrt_nonneg _
    have hsum_coeff : Summable (fun α : Fin 4 → ℕ => |cG.coeff α|) :=
      cG.summable_weighted.of_nonneg_of_le (fun _ => abs_nonneg _) fun α =>
        le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ hR1.le)
    have htsum_le : (∑' α : Fin 4 → ℕ, |cG.coeff α|) ≤ cG.norm := by
      refine hsum_coeff.tsum_le_tsum (fun α => ?_) cG.summable_weighted
      have hpow_ge : (1 : ℝ) ≤ (chebR lam) ^ (∑ i : Fin 4, α i) :=
        one_le_pow₀ hR1.le
      exact le_mul_of_one_le_right (abs_nonneg _) hpow_ge
    let scale : ℝ := (2 * ((D : ℝ) ^ 4 + 1) * (C_emb * hsNorm s ξ + 1) * hM_Q ^ 3) + 1
    have hscale_pos : 0 < scale := by positivity
    let δ : ℝ := ε / scale
    have hδ : 0 < δ := div_pos hε hscale_pos
    -- Pick a finite set `S : Finset (Fin 4 → ℕ)` capturing `cG.coeff` up to `δ` in `ℓ¹`
    obtain ⟨S, hS⟩ := (Metric.tendsto_atTop.mp hsum_coeff.hasSum) δ hδ
    let G4_S (x₀ x₁ x₂ x₃ : ℝ) : ℝ :=
      ∑ α ∈ S, cG.coeff α * ∏ i : Fin 4, (Polynomial.Chebyshev.T ℝ (α i : ℤ)).eval ((![x₀, x₁, x₂, x₃] : Fin 4 → ℝ) i / rad)
    have hG4_err : ∀ x₀ x₁ x₂ x₃ : ℝ,
        x₀ ∈ Set.Icc (-rad) rad → x₁ ∈ Set.Icc (-rad) rad →
        x₂ ∈ Set.Icc (-rad) rad → x₃ ∈ Set.Icc (-rad) rad →
        |nativeGKernel lam x₀ x₁ * nativeGKernel lam x₁ x₂ *
          nativeGKernel lam x₂ x₃ * nativeGKernel lam x₃ x₀ - G4_S x₀ x₁ x₂ x₃| ≤ δ := by
      intro x₀ x₁ x₂ x₃ hx₀ hx₁ hx₂ hx₃
      let xs : Fin 4 → ℝ := ![x₀, x₁, x₂, x₃]
      have hxs : ∀ i : Fin 4, xs i ∈ Set.Icc (-rad) rad := fun i => by
        fin_cases i; exact hx₀; exact hx₁; exact hx₂; exact hx₃
      have hsum_t : Summable (fun α : Fin 4 → ℕ =>
          cG.coeff α * ∏ i : Fin 4, (Polynomial.Chebyshev.T ℝ (α i : ℤ)).eval (xs i / rad)) :=
        cG.summable_eval hl hR1.le hxs
      let Sc : Set (Fin 4 → ℕ) := (S : Set (Fin 4 → ℕ))ᶜ
      have hdiff : nativeGKernel lam x₀ x₁ * nativeGKernel lam x₁ x₂ *
            nativeGKernel lam x₂ x₃ * nativeGKernel lam x₃ x₀ - G4_S x₀ x₁ x₂ x₃ =
          ∑' α : Sc,
            cG.coeff α.val * ∏ i : Fin 4, (Polynomial.Chebyshev.T ℝ (α.val i : ℤ)).eval (xs i / rad) := by
        have h1 : nativeGKernel lam x₀ x₁ * nativeGKernel lam x₁ x₂ *
            nativeGKernel lam x₂ x₃ * nativeGKernel lam x₃ x₀ =
            ∑' α : Fin 4 → ℕ, cG.coeff α * ∏ i : Fin 4, (Polynomial.Chebyshev.T ℝ (α i : ℤ)).eval (xs i / rad) :=
          cG.eq_eval xs hxs
        have hsplit := hsum_t.sum_add_tsum_compl (s := S)
        have hG4 : G4_S x₀ x₁ x₂ x₃ =
            ∑ α ∈ S, cG.coeff α * ∏ i : Fin 4, (Polynomial.Chebyshev.T ℝ (α i : ℤ)).eval (xs i / rad) := rfl
        rw [h1, hG4, ← hsplit]; ring
      rw [hdiff]
      have hpt : ∀ α : Fin 4 → ℕ,
          |cG.coeff α * ∏ i : Fin 4, (Polynomial.Chebyshev.T ℝ (α i : ℤ)).eval (xs i / rad)| ≤ |cG.coeff α| := fun α => by
        rw [abs_mul, Finset.abs_prod]
        refine mul_le_of_le_one_right (abs_nonneg _) (Finset.prod_le_one (fun _ _ => abs_nonneg _) fun i _ => ?_)
        exact abs_eval_T_real_le_one (α i : ℤ) (by
          rw [abs_div, abs_of_pos ha, div_le_one ha, abs_le]; exact hxs i)
      have hs_abs : Summable (fun α : Sc =>
          |cG.coeff α.val * ∏ i : Fin 4, (Polynomial.Chebyshev.T ℝ (α.val i : ℤ)).eval (xs i / rad)|) :=
        (hsum_coeff.subtype Sc).of_nonneg_of_le (fun _ => abs_nonneg _) fun α => hpt α.val
      have h1 := norm_tsum_le_tsum_norm (hs_abs.congr fun _ => (Real.norm_eq_abs _).symm)
      simp only [Real.norm_eq_abs] at h1
      have h2 := h1.trans (hs_abs.tsum_le_tsum (fun α => hpt α.val) (hsum_coeff.subtype Sc))
      have h3 : (∑' α : Sc, |cG.coeff α.val|) =
          (∑' α : Fin 4 → ℕ, |cG.coeff α|) - ∑ α ∈ S, |cG.coeff α| := by
        linarith [hsum_coeff.sum_add_tsum_compl (s := S)]
      have hSlt := hS S (Finset.Subset.refl S)
      rw [Real.dist_eq] at hSlt
      exact h2.trans (by rw [h3]; linarith [(abs_lt.mp hSlt).1])
    -- Build the finite separated approximation `κ_S` of `chartProfileTensor`
    let term (α : Fin 4 → ℕ) (m : HeadIdx4 h) : Fin D → Fin D → Fin D → Fin D → ℂ :=
      separatedTensor
        (fun i => (((cG.coeff α : ℝ) : ℂ) * ξ m) *
          (((Polynomial.Chebyshev.T ℝ (α 0 : ℤ)).eval (slotRep hl hJ₀ hJ perm i / rad) *
            orthoQHermite lam (m.val 0) (slotRep hl hJ₀ hJ perm i) : ℝ) : ℂ))
        (fun j => (((Polynomial.Chebyshev.T ℝ (α 1 : ℤ)).eval (slotRep hl hJ₀ hJ perm j / rad) *
            orthoQHermite lam (m.val 1) (slotRep hl hJ₀ hJ perm j) : ℝ) : ℂ))
        (fun k => (((Polynomial.Chebyshev.T ℝ (α 2 : ℤ)).eval (slotRep hl hJ₀ hJ perm k / rad) *
            orthoQHermite lam (m.val 2) (slotRep hl hJ₀ hJ perm k) : ℝ) : ℂ))
        (fun l => (((Polynomial.Chebyshev.T ℝ (α 3 : ℤ)).eval (slotRep hl hJ₀ hJ perm l / rad) *
            orthoQHermite lam (m.val 3) (slotRep hl hJ₀ hJ perm l) : ℝ) : ℂ))
    let κ_S : Fin D → Fin D → Fin D → Fin D → ℂ :=
      fun i j k l => ∑ α ∈ S, ∑ m : HeadIdx4 h, term α m i j k l
    have hκ_S_eq : ∀ i j k l : Fin D, κ_S i j k l =
        ((G4_S (slotRep hl hJ₀ hJ perm i) (slotRep hl hJ₀ hJ perm j)
          (slotRep hl hJ₀ hJ perm k) (slotRep hl hJ₀ hJ perm l) : ℝ) : ℂ) *
        profileVal lam ξ (slotRep hl hJ₀ hJ perm i) (slotRep hl hJ₀ hJ perm j)
          (slotRep hl hJ₀ hJ perm k) (slotRep hl hJ₀ hJ perm l) := fun i j k l => by
      dsimp only [κ_S, G4_S, profileVal, term, separatedTensor]
      rw [Complex.ofReal_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Fin.prod_univ_four]; unfold orthoBasis4; rw [Fin.prod_univ_four]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons, Complex.ofReal_mul]
      ring
    -- Operator norm of `tensorCubicTerm κ_S` and its difference `Q₁ - Q₂`
    have hTC_S : ∀ Q : Matrix (Fin D) (Fin D) ℂ,
        tensorCubicTerm κ_S Q = ∑ α ∈ S, ∑ m : HeadIdx4 h, tensorCubicTerm (term α m) Q := fun Q => by
      ext i l
      simp only [tensorCubicTerm, κ_S, Matrix.of_apply, Matrix.sum_apply, Finset.sum_mul]
      trans (∑ j : Fin D, ∑ α ∈ S, ∑ k : Fin D, ∑ m : HeadIdx4 h, term α m i j k l * Q i j * Q j k * Q k l)
      · refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun α _ => ?_
        trans (∑ j : Fin D, ∑ m : HeadIdx4 h, ∑ k : Fin D, term α m i j k l * Q i j * Q j k * Q k l)
        · refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
        · exact Finset.sum_comm
    have hS_sum_le : (∑ α ∈ S, |cG.coeff α|) ≤ cG.norm :=
      (hsum_coeff.sum_le_tsum S fun _ _ => abs_nonneg _).trans htsum_le
    have hterm_diags : ∀ (α : Fin 4 → ℕ) (m : HeadIdx4 h),
        (∀ i : Fin D, ‖(((cG.coeff α : ℝ) : ℂ) * ξ m) *
          (((Polynomial.Chebyshev.T ℝ (α 0 : ℤ)).eval (slotRep hl hJ₀ hJ perm i / rad) *
            orthoQHermite lam (m.val 0) (slotRep hl hJ₀ hJ perm i) : ℝ) : ℂ)‖ ≤
          |cG.coeff α| * ‖ξ m‖ * (qHermiteConst lam * ((m.val 0 : ℝ) + 1))) ∧
        (∀ r : Fin 4, ∀ i : Fin D, ‖(((Polynomial.Chebyshev.T ℝ (α r : ℤ)).eval (slotRep hl hJ₀ hJ perm i / rad) *
            orthoQHermite lam (m.val r) (slotRep hl hJ₀ hJ perm i) : ℝ) : ℂ)‖ ≤
          qHermiteConst lam * ((m.val r : ℝ) + 1)) := fun α m => by
      have h1 : ∀ r : Fin 4, ∀ i : Fin D,
          ‖(((Polynomial.Chebyshev.T ℝ (α r : ℤ)).eval (slotRep hl hJ₀ hJ perm i / rad) *
            orthoQHermite lam (m.val r) (slotRep hl hJ₀ hJ perm i) : ℝ) : ℂ)‖ ≤
          qHermiteConst lam * ((m.val r : ℝ) + 1) := fun r i => by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
        have ht : |(Polynomial.Chebyshev.T ℝ (α r : ℤ)).eval (slotRep hl hJ₀ hJ perm i / rad)| ≤ 1 :=
          abs_eval_T_real_le_one (α r : ℤ) (by
            rw [abs_div, abs_of_pos ha, div_le_one ha, abs_le]; exact slotRep_mem hl hJ₀ hJ perm i)
        have ho := orthoQHermite_abs_le hl (m.val r) (slotRep_mem hl hJ₀ hJ perm i)
        calc _ ≤ 1 * (qHermiteConst lam * ((m.val r : ℝ) + 1)) :=
              mul_le_mul ht ho (abs_nonneg _) zero_le_one
          _ = _ := one_mul _
      refine ⟨fun i => ?_, h1⟩
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (h1 0 i) (mul_nonneg (abs_nonneg _) (norm_nonneg _))
    have hnorm_S : ‖tensorCubicTerm κ_S Q₁‖ ≤ cG.norm * C_emb * ‖Q₁‖ ^ 3 * hsNorm s ξ := by
      rw [hTC_S]
      refine (norm_sum_le _ _).trans ?_
      have hinner : ∀ α ∈ S, ‖∑ m : HeadIdx4 h, tensorCubicTerm (term α m) Q₁‖ ≤
          |cG.coeff α| * (C_emb * hsNorm s ξ) * ‖Q₁‖ ^ 3 := fun α _ => by
        refine (norm_sum_le _ _).trans ?_
        have hpt : ∀ m : HeadIdx4 h, ‖tensorCubicTerm (term α m) Q₁‖ ≤
            (|cG.coeff α| * ‖Q₁‖ ^ 3) * (‖ξ m‖ * ((qHermiteConst lam) ^ 4 * ∏ i : Fin 4, ((m.val i : ℝ) + 1))) := fun m => by
          have hb := tensorCubicTerm_separated_opNorm_le _ _ _ _
            (by positivity : 0 ≤ |cG.coeff α| * ‖ξ m‖ * (qHermiteConst lam * ((m.val 0 : ℝ) + 1)))
            (by positivity : 0 ≤ qHermiteConst lam * ((m.val 1 : ℝ) + 1))
            (by positivity : 0 ≤ qHermiteConst lam * ((m.val 2 : ℝ) + 1))
            (by positivity : 0 ≤ qHermiteConst lam * ((m.val 3 : ℝ) + 1))
            (hterm_diags α m).1 ((hterm_diags α m).2 1) ((hterm_diags α m).2 2) ((hterm_diags α m).2 3) Q₁
          refine hb.trans_eq ?_
          rw [Fin.prod_univ_four]; ring
        calc ∑ m : HeadIdx4 h, ‖tensorCubicTerm (term α m) Q₁‖
            ≤ ∑ m : HeadIdx4 h, (|cG.coeff α| * ‖Q₁‖ ^ 3) *
                (‖ξ m‖ * ((qHermiteConst lam) ^ 4 * ∏ i : Fin 4, ((m.val i : ℝ) + 1))) :=
              Finset.sum_le_sum fun m _ => hpt m
          _ = (|cG.coeff α| * ‖Q₁‖ ^ 3) * ∑ m : HeadIdx4 h,
                ‖ξ m‖ * ((qHermiteConst lam) ^ 4 * ∏ i : Fin 4, ((m.val i : ℝ) + 1)) :=
              (Finset.mul_sum _ _ _).symm
          _ ≤ (|cG.coeff α| * ‖Q₁‖ ^ 3) * (C_emb * hsNorm s ξ) :=
              mul_le_mul_of_nonneg_left (hemb h ξ) (by positivity)
          _ = |cG.coeff α| * (C_emb * hsNorm s ξ) * ‖Q₁‖ ^ 3 := by ring
      calc ∑ α ∈ S, ‖∑ m : HeadIdx4 h, tensorCubicTerm (term α m) Q₁‖
          ≤ ∑ α ∈ S, |cG.coeff α| * ((C_emb * hsNorm s ξ) * ‖Q₁‖ ^ 3) :=
            Finset.sum_le_sum fun α hα => (hinner α hα).trans_eq (by ring)
        _ = (∑ α ∈ S, |cG.coeff α|) * ((C_emb * hsNorm s ξ) * ‖Q₁‖ ^ 3) := (Finset.sum_mul _ _ _).symm
        _ ≤ cG.norm * ((C_emb * hsNorm s ξ) * ‖Q₁‖ ^ 3) :=
            mul_le_mul_of_nonneg_right hS_sum_le (by positivity)
        _ = cG.norm * C_emb * ‖Q₁‖ ^ 3 * hsNorm s ξ := by ring
    have hsub_S : ‖tensorCubicTerm κ_S Q₁ - tensorCubicTerm κ_S Q₂‖ ≤
        cG.norm * C_emb * (‖Q₁‖ ^ 2 + ‖Q₁‖ * ‖Q₂‖ + ‖Q₂‖ ^ 2) * ‖Q₁ - Q₂‖ * hsNorm s ξ := by
      rw [hTC_S Q₁, hTC_S Q₂, ← Finset.sum_sub_distrib]
      refine (norm_sum_le _ _).trans ?_
      have hinner : ∀ α ∈ S,
          ‖(∑ m : HeadIdx4 h, tensorCubicTerm (term α m) Q₁) -
            (∑ m : HeadIdx4 h, tensorCubicTerm (term α m) Q₂)‖ ≤
          |cG.coeff α| * (C_emb * hsNorm s ξ) * (‖Q₁‖ ^ 2 + ‖Q₁‖ * ‖Q₂‖ + ‖Q₂‖ ^ 2) * ‖Q₁ - Q₂‖ := fun α _ => by
        rw [← Finset.sum_sub_distrib]
        refine (norm_sum_le _ _).trans ?_
        have hpt : ∀ m : HeadIdx4 h, ‖tensorCubicTerm (term α m) Q₁ - tensorCubicTerm (term α m) Q₂‖ ≤
            (|cG.coeff α| * (‖Q₁‖ ^ 2 + ‖Q₁‖ * ‖Q₂‖ + ‖Q₂‖ ^ 2) * ‖Q₁ - Q₂‖) *
              (‖ξ m‖ * ((qHermiteConst lam) ^ 4 * ∏ i : Fin 4, ((m.val i : ℝ) + 1))) := fun m => by
          have hb := tensorCubicTerm_separated_sub_opNorm_le _ _ _ _
            (by positivity : 0 ≤ |cG.coeff α| * ‖ξ m‖ * (qHermiteConst lam * ((m.val 0 : ℝ) + 1)))
            (by positivity : 0 ≤ qHermiteConst lam * ((m.val 1 : ℝ) + 1))
            (by positivity : 0 ≤ qHermiteConst lam * ((m.val 2 : ℝ) + 1))
            (by positivity : 0 ≤ qHermiteConst lam * ((m.val 3 : ℝ) + 1))
            (hterm_diags α m).1 ((hterm_diags α m).2 1) ((hterm_diags α m).2 2) ((hterm_diags α m).2 3) Q₁ Q₂
          refine hb.trans_eq ?_
          rw [Fin.prod_univ_four]; ring
        calc ∑ m : HeadIdx4 h, ‖tensorCubicTerm (term α m) Q₁ - tensorCubicTerm (term α m) Q₂‖
            ≤ ∑ m : HeadIdx4 h, (|cG.coeff α| * (‖Q₁‖ ^ 2 + ‖Q₁‖ * ‖Q₂‖ + ‖Q₂‖ ^ 2) * ‖Q₁ - Q₂‖) *
                (‖ξ m‖ * ((qHermiteConst lam) ^ 4 * ∏ i : Fin 4, ((m.val i : ℝ) + 1))) :=
              Finset.sum_le_sum fun m _ => hpt m
          _ = (|cG.coeff α| * (‖Q₁‖ ^ 2 + ‖Q₁‖ * ‖Q₂‖ + ‖Q₂‖ ^ 2) * ‖Q₁ - Q₂‖) * ∑ m : HeadIdx4 h,
                ‖ξ m‖ * ((qHermiteConst lam) ^ 4 * ∏ i : Fin 4, ((m.val i : ℝ) + 1)) :=
              (Finset.mul_sum _ _ _).symm
          _ ≤ (|cG.coeff α| * (‖Q₁‖ ^ 2 + ‖Q₁‖ * ‖Q₂‖ + ‖Q₂‖ ^ 2) * ‖Q₁ - Q₂‖) * (C_emb * hsNorm s ξ) :=
              mul_le_mul_of_nonneg_left (hemb h ξ) (by positivity)
          _ = _ := by ring
      calc ∑ α ∈ S, _
          ≤ ∑ α ∈ S, |cG.coeff α| * ((C_emb * hsNorm s ξ) * (‖Q₁‖ ^ 2 + ‖Q₁‖ * ‖Q₂‖ + ‖Q₂‖ ^ 2) * ‖Q₁ - Q₂‖) :=
            Finset.sum_le_sum fun α hα => (hinner α hα).trans_eq (by ring)
        _ = (∑ α ∈ S, |cG.coeff α|) * ((C_emb * hsNorm s ξ) * (‖Q₁‖ ^ 2 + ‖Q₁‖ * ‖Q₂‖ + ‖Q₂‖ ^ 2) * ‖Q₁ - Q₂‖) :=
            (Finset.sum_mul _ _ _).symm
        _ ≤ cG.norm * ((C_emb * hsNorm s ξ) * (‖Q₁‖ ^ 2 + ‖Q₁‖ * ‖Q₂‖ + ‖Q₂‖ ^ 2) * ‖Q₁ - Q₂‖) :=
            mul_le_mul_of_nonneg_right hS_sum_le (by positivity)
        _ = _ := by ring
    -- Remainder bound `‖tensorCubicTerm (κ - κ_S) Q‖ ≤ ε / 2` for `‖Q‖ ≤ hM_Q` via Frobenius ≤ opNorm!
    have hrem : ∀ Q : Matrix (Fin D) (Fin D) ℂ, ‖Q‖ ≤ hM_Q →
        ‖tensorCubicTerm (chartProfileTensor hl hJ₀ hJ perm ξ) Q - tensorCubicTerm κ_S Q‖ ≤ ε / 2 := by
      intro Q hQle
      have hprof_le : ∀ i j k l : Fin D,
          ‖profileVal lam ξ (slotRep hl hJ₀ hJ perm i) (slotRep hl hJ₀ hJ perm j)
            (slotRep hl hJ₀ hJ perm k) (slotRep hl hJ₀ hJ perm l)‖ ≤ C_emb * hsNorm s ξ := fun i j k l => by
        unfold profileVal
        refine (norm_sum_le _ _).trans ?_
        have hpt : ∀ m : HeadIdx4 h,
            ‖ξ m * ((orthoBasis4 lam m.val ![slotRep hl hJ₀ hJ perm i, slotRep hl hJ₀ hJ perm j,
              slotRep hl hJ₀ hJ perm k, slotRep hl hJ₀ hJ perm l] : ℝ) : ℂ)‖ ≤
            ‖ξ m‖ * ((qHermiteConst lam) ^ 4 * ∏ r : Fin 4, ((m.val r : ℝ) + 1)) := fun m => by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          unfold orthoBasis4; rw [Finset.abs_prod]
          calc ∏ r : Fin 4, |orthoQHermite lam (m.val r) (![slotRep hl hJ₀ hJ perm i, slotRep hl hJ₀ hJ perm j,
                  slotRep hl hJ₀ hJ perm k, slotRep hl hJ₀ hJ perm l] r)|
              ≤ ∏ r : Fin 4, (qHermiteConst lam * ((m.val r : ℝ) + 1)) :=
                Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun r _ =>
                  orthoQHermite_abs_le hl (m.val r) (by fin_cases r <;> exact slotRep_mem hl hJ₀ hJ perm _)
            _ = (qHermiteConst lam) ^ 4 * ∏ r : Fin 4, ((m.val r : ℝ) + 1) := by
                rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
        exact (Finset.sum_le_sum fun m _ => hpt m).trans (hemb h ξ)
      have hentry_Q : ∀ p q : Fin D, ‖Q p q‖ ≤ hM_Q := fun p q => by
        have h1 := SourceLimit.col_sum Q q
        have h2 : ‖Q p q‖ ^ 2 ≤ ∑ i : Fin D, ‖Q i q‖ ^ 2 :=
          Finset.single_le_sum (fun i _ => sq_nonneg ‖Q i q‖) (Finset.mem_univ p)
        exact ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (h2.trans h1)).trans hQle
      have hentry_diff : ∀ i l : Fin D,
          ‖(tensorCubicTerm (chartProfileTensor hl hJ₀ hJ perm ξ) Q - tensorCubicTerm κ_S Q) i l‖ ≤
            (D : ℝ) ^ 2 * (δ * (C_emb * hsNorm s ξ) * hM_Q ^ 3) := fun i l => by
        simp only [Matrix.sub_apply, tensorCubicTerm, Matrix.of_apply, ← Finset.sum_sub_distrib]
        refine (norm_sum_le _ _).trans ?_
        calc ∑ j : Fin D, ‖∑ k : Fin D, (chartProfileTensor hl hJ₀ hJ perm ξ i j k l * Q i j * Q j k * Q k l -
                κ_S i j k l * Q i j * Q j k * Q k l)‖
            ≤ ∑ _j : Fin D, (D : ℝ) * (δ * (C_emb * hsNorm s ξ) * hM_Q ^ 3) := by
              refine Finset.sum_le_sum fun j _ => (norm_sum_le _ _).trans ?_
              calc ∑ k : Fin D, ‖chartProfileTensor hl hJ₀ hJ perm ξ i j k l * Q i j * Q j k * Q k l -
                      κ_S i j k l * Q i j * Q j k * Q k l‖
                  ≤ ∑ _k : Fin D, δ * (C_emb * hsNorm s ξ) * hM_Q ^ 3 := by
                    refine Finset.sum_le_sum fun k _ => ?_
                    rw [show chartProfileTensor hl hJ₀ hJ perm ξ i j k l * Q i j * Q j k * Q k l -
                        κ_S i j k l * Q i j * Q j k * Q k l =
                        (chartProfileTensor hl hJ₀ hJ perm ξ i j k l - κ_S i j k l) * (Q i j * Q j k * Q k l) by ring,
                      norm_mul, norm_mul, norm_mul]
                    have hd_eq : chartProfileTensor hl hJ₀ hJ perm ξ i j k l - κ_S i j k l =
                        (((nativeGKernel lam (slotRep hl hJ₀ hJ perm i) (slotRep hl hJ₀ hJ perm j) *
                            nativeGKernel lam (slotRep hl hJ₀ hJ perm j) (slotRep hl hJ₀ hJ perm k) *
                            nativeGKernel lam (slotRep hl hJ₀ hJ perm k) (slotRep hl hJ₀ hJ perm l) *
                            nativeGKernel lam (slotRep hl hJ₀ hJ perm l) (slotRep hl hJ₀ hJ perm i) -
                          G4_S (slotRep hl hJ₀ hJ perm i) (slotRep hl hJ₀ hJ perm j)
                            (slotRep hl hJ₀ hJ perm k) (slotRep hl hJ₀ hJ perm l) : ℝ) : ℂ)) *
                        profileVal lam ξ (slotRep hl hJ₀ hJ perm i) (slotRep hl hJ₀ hJ perm j)
                          (slotRep hl hJ₀ hJ perm k) (slotRep hl hJ₀ hJ perm l) := by
                      rw [hκ_S_eq]; simp only [chartProfileTensor, physicalEdgeTensor]; push_cast; ring
                    have hκ_bd : ‖chartProfileTensor hl hJ₀ hJ perm ξ i j k l - κ_S i j k l‖ ≤
                        δ * (C_emb * hsNorm s ξ) := by
                      rw [hd_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs]
                      exact mul_le_mul (hG4_err _ _ _ _ (slotRep_mem hl hJ₀ hJ perm i)
                        (slotRep_mem hl hJ₀ hJ perm j) (slotRep_mem hl hJ₀ hJ perm k)
                        (slotRep_mem hl hJ₀ hJ perm l)) (hprof_le i j k l) (norm_nonneg _) hδ.le
                    have hQ3 : ‖Q i j‖ * ‖Q j k‖ * ‖Q k l‖ ≤ hM_Q ^ 3 := by
                      calc ‖Q i j‖ * ‖Q j k‖ * ‖Q k l‖
                          ≤ hM_Q * hM_Q * hM_Q :=
                            mul_le_mul (mul_le_mul (hentry_Q i j) (hentry_Q j k) (norm_nonneg _) hM_Q_pos.le)
                              (hentry_Q k l) (norm_nonneg _) (by positivity)
                        _ = hM_Q ^ 3 := by ring
                    exact mul_le_mul hκ_bd hQ3 (by positivity) (by positivity)
                _ = (D : ℝ) * (δ * (C_emb * hsNorm s ξ) * hM_Q ^ 3) := by
                    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          _ = (D : ℝ) ^ 2 * (δ * (C_emb * hsNorm s ξ) * hM_Q ^ 3) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      let B_e := (D : ℝ) ^ 2 * (δ * (C_emb * hsNorm s ξ) * hM_Q ^ 3)
      have hB_e_nn : 0 ≤ B_e := by dsimp only [B_e]; positivity
      have hop_le : ‖tensorCubicTerm (chartProfileTensor hl hJ₀ hJ perm ξ) Q - tensorCubicTerm κ_S Q‖ ≤
          (D : ℝ) * B_e := by
        let Mdiff := tensorCubicTerm (chartProfileTensor hl hJ₀ hJ perm ξ) Q - tensorCubicTerm κ_S Q
        refine l2_opNorm_le_of_power Mdiff (by positivity) fun x => ?_
        unfold Joint.power
        have hrow : ∀ i : Fin D, Complex.normSq ((Mdiff *ᵥ fun j => x j) i) ≤ (D : ℝ) * B_e ^ 2 * ‖x‖ ^ 2 := fun i => by
          rw [Complex.normSq_eq_norm_sq, Matrix.mulVec, dotProduct]
          have htri : ‖∑ j : Fin D, Mdiff i j * x j‖ ≤ ∑ j : Fin D, B_e * ‖x j‖ :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => by
              rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hentry_diff i j) (norm_nonneg _))
          have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin D))
            (fun _ => B_e) (fun j => ‖x j‖)
          have hsq : ‖∑ j : Fin D, Mdiff i j * x j‖ ^ 2 ≤ (∑ j : Fin D, B_e * ‖x j‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) htri 2
          refine hsq.trans (hcs.trans ?_)
          have hxsq : (∑ j : Fin D, ‖x j‖ ^ 2) = ‖x‖ ^ 2 := (EuclideanSpace.norm_sq_eq x).symm
          rw [hxsq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        calc ∑ i : Fin D, Complex.normSq ((Mdiff *ᵥ fun j => x j) i)
            ≤ ∑ _i : Fin D, (D : ℝ) * B_e ^ 2 * ‖x‖ ^ 2 := Finset.sum_le_sum fun i _ => hrow i
          _ = ((D : ℝ) * B_e) ^ 2 * ‖x‖ ^ 2 := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      calc ‖tensorCubicTerm (chartProfileTensor hl hJ₀ hJ perm ξ) Q - tensorCubicTerm κ_S Q‖
          ≤ (D : ℝ) * B_e := hop_le
        _ = (D : ℝ) ^ 3 * (C_emb * hsNorm s ξ) * hM_Q ^ 3 * δ := by dsimp only [B_e]; ring
        _ ≤ (scale / 2) * δ := by
            refine mul_le_mul_of_nonneg_right ?_ hδ.le
            have hD34 : (D : ℝ) ^ 3 ≤ (D : ℝ) ^ 4 + 1 := by
              rcases le_or_gt (D : ℝ) 1 with hD1 | hD1
              · have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg D
                have : (D : ℝ) ^ 3 ≤ 1 := by nlinarith [pow_nonneg hD0 2]
                nlinarith [pow_nonneg hD0 4]
              · have : (D : ℝ) ^ 3 ≤ (D : ℝ) ^ 4 := by
                  rw [pow_succ]; exact le_mul_of_one_le_right (by positivity) hD1.le
                linarith
            have hcs : C_emb * hsNorm s ξ ≤ C_emb * hsNorm s ξ + 1 := by linarith
            have hmul := mul_le_mul hD34 hcs (by positivity) (by positivity)
            have hmul2 := mul_le_mul_of_nonneg_right hmul (pow_nonneg hM_Q_pos.le 3)
            dsimp only [scale]; linarith
        _ = ε / 2 := by dsimp only [δ]; field_simp [hscale_pos.ne']
    constructor
    · calc ‖tensorCubicTerm (chartProfileTensor hl hJ₀ hJ perm ξ) Q₁‖
          = ‖tensorCubicTerm κ_S Q₁ + (tensorCubicTerm (chartProfileTensor hl hJ₀ hJ perm ξ) Q₁ - tensorCubicTerm κ_S Q₁)‖ := by
            rw [add_sub_cancel]
        _ ≤ ‖tensorCubicTerm κ_S Q₁‖ + ‖tensorCubicTerm (chartProfileTensor hl hJ₀ hJ perm ξ) Q₁ - tensorCubicTerm κ_S Q₁‖ :=
            norm_add_le _ _
        _ ≤ cG.norm * C_emb * ‖Q₁‖ ^ 3 * hsNorm s ξ + ε / 2 := add_le_add hnorm_S (hrem Q₁ hQ1_le)
        _ ≤ (cG.norm + 1) * C_emb * ‖Q₁‖ ^ 3 * hsNorm s ξ + ε := by
            have : 0 ≤ C_emb * ‖Q₁‖ ^ 3 * hsNorm s ξ := by positivity
            linarith
    · have hdecomp : tensorCubicTerm (chartProfileTensor hl hJ₀ hJ perm ξ) Q₁ -
            tensorCubicTerm (chartProfileTensor hl hJ₀ hJ perm ξ) Q₂ =
          (tensorCubicTerm κ_S Q₁ - tensorCubicTerm κ_S Q₂) +
          (tensorCubicTerm (chartProfileTensor hl hJ₀ hJ perm ξ) Q₁ - tensorCubicTerm κ_S Q₁) -
          (tensorCubicTerm (chartProfileTensor hl hJ₀ hJ perm ξ) Q₂ - tensorCubicTerm κ_S Q₂) := by abel
      rw [hdecomp]
      calc ‖(tensorCubicTerm κ_S Q₁ - tensorCubicTerm κ_S Q₂) +
              (tensorCubicTerm (chartProfileTensor hl hJ₀ hJ perm ξ) Q₁ - tensorCubicTerm κ_S Q₁) -
              (tensorCubicTerm (chartProfileTensor hl hJ₀ hJ perm ξ) Q₂ - tensorCubicTerm κ_S Q₂)‖
          ≤ ‖tensorCubicTerm κ_S Q₁ - tensorCubicTerm κ_S Q₂‖ +
            ‖tensorCubicTerm (chartProfileTensor hl hJ₀ hJ perm ξ) Q₁ - tensorCubicTerm κ_S Q₁‖ +
            ‖tensorCubicTerm (chartProfileTensor hl hJ₀ hJ perm ξ) Q₂ - tensorCubicTerm κ_S Q₂‖ :=
              (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
        _ ≤ cG.norm * C_emb * (‖Q₁‖ ^ 2 + ‖Q₁‖ * ‖Q₂‖ + ‖Q₂‖ ^ 2) * ‖Q₁ - Q₂‖ * hsNorm s ξ + ε / 2 + ε / 2 := by
              linarith [hsub_S, hrem Q₁ hQ1_le, hrem Q₂ hQ2_le]
        _ ≤ (cG.norm + 1) * C_emb * (‖Q₁‖ ^ 2 + ‖Q₁‖ * ‖Q₂‖ + ‖Q₂‖ ^ 2) * ‖Q₁ - Q₂‖ * hsNorm s ξ + ε := by
              have : 0 ≤ C_emb * (‖Q₁‖ ^ 2 + ‖Q₁‖ * ‖Q₂‖ + ‖Q₂‖ ^ 2) * ‖Q₁ - Q₂‖ * hsNorm s ξ := by positivity
              linarith
  constructor
  · intro Q hQ
    rw [chartTangent_eq_four_mul hl hJ₀ hJ perm hξ hQ, norm_smul, show ‖(4 : ℂ)‖ = (4 : ℝ) by norm_num]
    have hle : ‖tensorCubicTerm (chartProfileTensor hl hJ₀ hJ perm ξ) Q‖ ≤
        (cG.norm + 1) * C_emb * ‖Q‖ ^ 3 * hsNorm s ξ :=
      le_of_forall_pos_le_add fun ε hε => (hT_bound Q Q ε hε).1
    dsimp only [C_Z]; linarith
  · intro Q₁ Q₂ hQ₁ hQ₂
    rw [chartTangent_eq_four_mul hl hJ₀ hJ perm hξ hQ₁,
      chartTangent_eq_four_mul hl hJ₀ hJ perm hξ hQ₂,
      ← smul_sub, norm_smul, show ‖(4 : ℂ)‖ = (4 : ℝ) by norm_num]
    have hle : ‖tensorCubicTerm (chartProfileTensor hl hJ₀ hJ perm ξ) Q₁ -
          tensorCubicTerm (chartProfileTensor hl hJ₀ hJ perm ξ) Q₂‖ ≤
        (cG.norm + 1) * C_emb * (‖Q₁‖ ^ 2 + ‖Q₁‖ * ‖Q₂‖ + ‖Q₂‖ ^ 2) * ‖Q₁ - Q₂‖ * hsNorm s ξ :=
      le_of_forall_pos_le_add fun ε hε => (hT_bound Q₁ Q₂ ε hε).2
    dsimp only [C_Z]; linarith

end ProfileTensor

/-! ### Section 3: Measured Coefficients, Schur Conjugation Isometry, Permanent Event `chartEventE`, and Direct WIDTH Return -/

section PermanentChart

/-- Measured linear off-block projection coefficient `a_{uv}(Z) = Tr(Q_{uv}^* Z_{uv}) / m_{uv}`. -/
def measA {C : Type*} [DecidableEq C] (E : C → Type*) [∀ u, Fintype (E u)] [∀ u, DecidableEq (E u)]
    (D : ℝ) (Q Z : Matrix (Σ u, E u) (Σ u, E u) ℂ) (u v : C) : ℂ :=
  projCoeff E D Q Z u v

/-- Measured bilinear off-block inner product `Γ_{uv}(Z₁, Z₂) = ReTr(Z_{1,uv}^* Z_{2,uv}) / m_{uv}`. -/
def measGamma {C : Type*} [DecidableEq C] (E : C → Type*) [∀ u, Fintype (E u)] [∀ u, DecidableEq (E u)]
    (D : ℝ) (Z₁ Z₂ : Matrix (Σ u, E u) (Σ u, E u) ℂ) (u v : C) : ℝ :=
  if u ≠ v ∧ 0 < prescribedMass E D u v then
    (hsInner (Joint.rows Z₁ u v) (Joint.rows Z₂ u v)).re / prescribedMass E D u v
  else 0

/-- **Exact Complex Projection Identity:** on any `Joint.Core Q D M`,
`projCurve E D Q Z u v = measGamma E D Z Z u v - ‖measA E D Q Z u v‖^2`. -/
theorem projCurve_eq_measGamma_sub_normSq {C : Type*} [Fintype C] [DecidableEq C]
    (E : C → Type*) [∀ u, Fintype (E u)] [∀ u, DecidableEq (E u)] {D M : ℝ}
    {Q : Matrix (Σ u, E u) (Σ u, E u) ℂ} (hQ : Joint.Core Q D M)
    (Z : Matrix (Σ u, E u) (Σ u, E u) ℂ) (u v : C) :
    projCurve E D Q Z u v = measGamma E D Z Z u v - ‖measA E D Q Z u v‖ ^ 2 := by
  unfold projCurve measGamma measA
  by_cases h : u ≠ v ∧ 0 < prescribedMass E D u v
  · rw [if_pos h, if_pos h]
    have horth := projTang_orthog E hQ Z h.1 h.2
    have hsplit : Joint.rows Z u v = Joint.rows (projTang E D Q Z) u v + projCoeff E D Q Z u v • Joint.rows Q u v := by
      ext i j; simp [projTang, Joint.rows, h.1, h.2]
    have horth2 : hsInner (Joint.rows (projTang E D Q Z) u v) (projCoeff E D Q Z u v • Joint.rows Q u v) = 0 := by
      rw [hsInner_smul_right]
      have hconj : hsInner (Joint.rows (projTang E D Q Z) u v) (Joint.rows Q u v) =
          star (hsInner (Joint.rows Q u v) (Joint.rows (projTang E D Q Z) u v)) := by
        unfold hsInner
        have : (Joint.rows (projTang E D Q Z) u v)ᴴ * Joint.rows Q u v =
            ((Joint.rows Q u v)ᴴ * Joint.rows (projTang E D Q Z) u v)ᴴ := by
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
        rw [this, Matrix.trace_conjTranspose]
      rw [hconj, horth, star_zero, mul_zero]
    have hmass_add : Joint.mass (Joint.rows Z u v) =
        Joint.mass (Joint.rows (projTang E D Q Z) u v) + Joint.mass (projCoeff E D Q Z u v • Joint.rows Q u v) := by
      rw [hsplit]
      exact mass_add_of_hsInner_zero horth2
    have hmass_smul : Joint.mass (projCoeff E D Q Z u v • Joint.rows Q u v) =
        ‖projCoeff E D Q Z u v‖ ^ 2 * Joint.mass (Joint.rows Q u v) := by
      have h1 := congrArg Complex.re (hsInner_self (projCoeff E D Q Z u v • Joint.rows Q u v))
      simp only [Complex.ofReal_re] at h1
      rw [← h1]
      unfold hsInner
      rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        Matrix.trace_smul, smul_eq_mul]
      have hself : ((Joint.rows Q u v)ᴴ * Joint.rows Q u v).trace = (Joint.mass (Joint.rows Q u v) : ℂ) := hsInner_self _
      rw [hself]
      have hcs : star (projCoeff E D Q Z u v) * projCoeff E D Q Z u v =
          ((‖projCoeff E D Q Z u v‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
      rw [hcs, ← Complex.ofReal_mul, Complex.ofReal_re]
    have hpos_card : 0 < Fintype.card (E u) := by
      by_contra hc
      have h0 : Fintype.card (E u) = 0 := Nat.eq_zero_of_not_pos hc
      have hsz : Joint.size (E u) = 0 := by simp [Joint.size, h0]
      simp [prescribedMass, hsz, h.1.symm] at h
    obtain ⟨ju⟩ := Fintype.card_pos_iff.mp hpos_card
    have hQmass : Joint.mass (Joint.rows Q u v) = prescribedMass E D u v := by
      simpa [prescribedMass] using hQ.masses u ju v
    have hZmass : (hsInner (Joint.rows Z u v) (Joint.rows Z u v)).re = Joint.mass (Joint.rows Z u v) := by
      have := congrArg Complex.re (hsInner_self (Joint.rows Z u v))
      simpa using this
    rw [hZmass, hmass_add, hmass_smul, hQmass]
    field_simp [h.2.ne']
    ring
  · rw [if_neg h, if_neg h]
    simp [projCoeff, h]

/-- Entrywise complex conjugation is an `L²`-operator-norm isometry on `Matrix I I ℂ`. -/
theorem matrix_conj_l2_opNorm {I : Type*} [Fintype I] [DecidableEq I] (A : Matrix I I ℂ) :
    ‖Matrix.of (fun i j => star (A i j))‖ = ‖A‖ := by
  have hle : ∀ B : Matrix I I ℂ, ‖Matrix.of (fun i j => star (B i j))‖ ≤ ‖B‖ := fun B => by
    refine l2_opNorm_le_of_power _ (norm_nonneg B) fun x => ?_
    let xc : I → ℂ := fun i => star (x i)
    have hxc : Joint.power xc = ‖x‖ ^ 2 := by
      simp only [Joint.power, EuclideanSpace.norm_sq_eq, xc, Complex.normSq_eq_norm_sq, norm_star]
    have hmul : Joint.power ((Matrix.of fun i j => star (B i j)) *ᵥ fun k => x k) =
        Joint.power (B *ᵥ xc) := by
      simp only [Joint.power, Matrix.mulVec, dotProduct, Matrix.of_apply, xc, Complex.normSq_eq_norm_sq]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hst : (∑ j : I, star (B i j) * x j) = star (∑ j : I, B i j * star (x j)) := by
        rw [star_sum]
        refine Finset.sum_congr rfl fun j _ => by rw [StarMul.star_mul, star_star, mul_comm]
      rw [hst, norm_star]
    rw [hmul]
    calc Joint.power (B *ᵥ xc)
        ≤ ‖B‖ ^ 2 * Joint.power xc := Joint.power_estimate B xc
      _ = ‖B‖ ^ 2 * ‖x‖ ^ 2 := by rw [hxc]
  refine le_antisymm (hle A) ?_
  have hinv : Matrix.of (fun i j => star ((Matrix.of (fun i j => star (A i j))) i j)) = A := by
    ext i j; simp
  simpa [hinv] using hle (Matrix.of (fun i j => star (A i j)))

/-- **Schur Conjugation Isometry:** `‖schurMulCLM (star c)‖ = ‖schurMulCLM c‖`. -/
theorem schurMulCLM_conj_norm {C : Type*} [Fintype C] [DecidableEq C]
    {E : C → Type*} [∀ u, Fintype (E u)] [∀ u, DecidableEq (E u)]
    (c : C → C → ℂ) :
    ‖schurMulCLM (E := E) (fun u v => star (c u v))‖ = ‖schurMulCLM (E := E) c‖ := by
  have hle : ∀ a : C → C → ℂ,
      ‖schurMulCLM (E := E) (fun u v => star (a u v))‖ ≤ ‖schurMulCLM (E := E) a‖ := fun a => by
    refine ContinuousLinearMap.opNorm_le_bound _ (ContinuousLinearMap.opNorm_nonneg _) fun A => ?_
    let Ac : Matrix (Σ u, E u) (Σ u, E u) ℂ := Matrix.of fun p q => star (A p q)
    have hAc : ‖Ac‖ = ‖A‖ := matrix_conj_l2_opNorm A
    have hrew : schurMul (fun u v => star (a u v)) A =
        Matrix.of fun p q => star ((schurMul a Ac) p q) := by
      ext p q; simp [schurMul, Ac, StarMul.star_mul, mul_comm]
    rw [schurMulCLM_apply, hrew, matrix_conj_l2_opNorm]
    exact ((schurMulCLM (E := E) a).le_opNorm Ac).trans_eq (by rw [hAc])
  refine le_antisymm (hle c) ?_
  have hinv : (fun u v => star (star (c u v))) = c := by funext u v; simp
  simpa [hinv] using hle (fun u v => star (c u v))

/-- Schur norm of entrywise `|a_{uv}|^2` is bounded by `‖schurMulCLM a‖^2`. -/
theorem schurMulCLM_normSq_le {C : Type*} [Fintype C] [DecidableEq C]
    {E : C → Type*} [∀ u, Fintype (E u)] [∀ u, DecidableEq (E u)]
    (a : C → C → ℂ) :
    ‖schurMulCLM (E := E) (fun u v => ((‖a u v‖ ^ 2 : ℝ) : ℂ))‖ ≤
      ‖schurMulCLM (E := E) a‖ ^ 2 := by
  have heq : (fun u v => ((‖a u v‖ ^ 2 : ℝ) : ℂ)) = fun u v => a u v * star (a u v) := by
    funext u v; rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
  rw [heq, ← schurMulCLM_comp, sq]
  calc ‖schurMulCLM (E := E) a * schurMulCLM (E := E) (fun u v => star (a u v))‖
      ≤ ‖schurMulCLM (E := E) a‖ * ‖schurMulCLM (E := E) (fun u v => star (a u v))‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ = ‖schurMulCLM (E := E) a‖ * ‖schurMulCLM (E := E) a‖ := by rw [schurMulCLM_conj_norm]

/-- The off-diagonal Schur mask `1_{u ≠ v}` has operator norm `≤ 2` (uniform in `C`). -/
theorem schurMulCLM_offDiag_le {C : Type*} [Fintype C] [DecidableEq C]
    {E : C → Type*} [∀ u, Fintype (E u)] [∀ u, DecidableEq (E u)] :
    ‖schurMulCLM (E := E) (fun u v : C => if u ≠ v then (1 : ℂ) else 0)‖ ≤ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun A => ?_
  have heq : schurMul (fun u v : C => if u ≠ v then (1 : ℂ) else 0) A = A - pinchBlocks A := by
    ext p q
    by_cases hpq : p.1 = q.1
    · simp [schurMul, pinchBlocks, hpq]
    · simp [schurMul, pinchBlocks, hpq]
  rw [schurMulCLM_apply, heq]
  have hp := pinchBlocks_opNorm_le A
  calc ‖A - pinchBlocks A‖ ≤ ‖A‖ + ‖pinchBlocks A‖ := norm_sub_le _ _
    _ ≤ ‖A‖ + ‖A‖ := add_le_add le_rfl hp
    _ = 2 * ‖A‖ := by ring

/-- The coarse-block diagonal Schur mask `1_{u.1 = v.1}` has operator norm `≤ 1` (uniform in `J₀, J`). -/
theorem schurMulCLM_coarseDiag_le {J₀ J : ℕ}
    {E : Fin J₀ × Fin J → Type*} [∀ u, Fintype (E u)] [∀ u, DecidableEq (E u)] :
    ‖schurMulCLM (E := E) (fun u v : Fin J₀ × Fin J => if u.1 = v.1 then (1 : ℂ) else 0)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun A => ?_
  rw [one_mul, schurMulCLM_apply]
  refine l2_opNorm_le_of_power _ (norm_nonneg A) fun x => ?_
  let B := schurMul (fun u v : Fin J₀ × Fin J => if u.1 = v.1 then (1 : ℂ) else 0) A
  let xα (α : Fin J₀) : (Σ u : Fin J₀ × Fin J, E u) → ℂ :=
    fun p => if p.1.1 = α then x p else 0
  have hx_sum : ∑ α : Fin J₀, Joint.power (xα α) = ‖x‖ ^ 2 := by
    simp only [Joint.power, EuclideanSpace.norm_sq_eq, xα, Complex.normSq_eq_norm_sq]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_eq_single p.1.1]
    · simp
    · intro β _ hβ; simp [hβ.symm]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hB_row : ∀ p : Σ u : Fin J₀ × Fin J, E u,
      (B *ᵥ fun q => x q) p = (A *ᵥ xα p.1.1) p := fun p => by
    simp only [Matrix.mulVec, dotProduct, B, schurMul, Matrix.of_apply, xα]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases h : p.1.1 = q.1.1
    · simp [h]
    · simp [h, Ne.symm h]
  have hpow_B : Joint.power (B *ᵥ fun q => x q) ≤
      ∑ α : Fin J₀, Joint.power (A *ᵥ xα α) := by
    simp only [Joint.power]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun p _ => ?_
    rw [hB_row p]
    exact Finset.single_le_sum (f := fun α : Fin J₀ => Complex.normSq ((A *ᵥ xα α) p))
      (fun _ _ => Complex.normSq_nonneg _) (Finset.mem_univ p.1.1)
  calc Joint.power (B *ᵥ fun q => x q)
      ≤ ∑ α : Fin J₀, Joint.power (A *ᵥ xα α) := hpow_B
    _ ≤ ∑ α : Fin J₀, ‖A‖ ^ 2 * Joint.power (xα α) := Finset.sum_le_sum fun α _ => Joint.power_estimate A (xα α)
    _ = ‖A‖ ^ 2 * ∑ α : Fin J₀, Joint.power (xα α) := (Finset.mul_sum _ _ _).symm
    _ = ‖A‖ ^ 2 * ‖x‖ ^ 2 := by rw [hx_sum]

/-- **Permanent `(perm, U₀)`-Admission Event `chartEventE`:**
certifies uniform head-independent bounds `A_*`, `G_*` on the measured linear and bilinear
Schur multipliers for ALL Hermitian-cyclic profiles `ξ ∈ HermCyclicHead h` with `hsNorm s ξ ≤ 1`.
Strictly independent of both the raw draw `X` and the parameter `ξ` (Kill Criterion #7). -/
def chartEventE {lam : ℝ} (hl : 0 < lam) {d J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J)
    (Mbar εH εOcc : ℝ) (nBar : Fin J₀ × Fin J → ℝ)
    (Q₀ : Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ)
    (s h : ℕ) (A_star G_star : ℝ)
    (perm : Equiv.Perm (Fin (2 ^ d)))
    (U₀ : Fin J₀ → Matrix.unitaryGroup (Fin (2 ^ d / J₀)) ℂ) : Prop :=
  let sl := jointSlot (2 ^ d) J₀ J hJ₀ hJ perm
  let Q_base := factoryBaseBlocks hJ₀ hJ Mbar εH εOcc nBar perm U₀ Q₀
  let Q_mat := unblocks sl Q_base
  ∀ ξ : HeadIdx4 h → ℂ, IsHermCyclic h ξ → hsNorm s ξ ≤ 1 →
    let Z_blk := asBlocks sl (chartTangent hl hJ₀ hJ perm ξ Q_mat)
    ‖schurMulCLM (E := FibreOf sl) (measA (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z_blk)‖ ≤ A_star ∧
    ‖schurMulCLM (E := FibreOf sl) (fun u v => (measGamma (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Z_blk Z_blk u v : ℂ))‖ ≤ G_star

/-- Fixed chart radius `r_s > 0` satisfying `(G_* + A_*^2) * r_s^2 ≤ 1/8`. -/
def chartFixedRadius (A_star G_star : ℝ) : ℝ :=
  (Real.sqrt (8 * (max G_star 0 + (max A_star 0) ^ 2 + 1)))⁻¹

theorem chartFixedRadius_pos (A_star G_star : ℝ) : 0 < chartFixedRadius A_star G_star := by
  unfold chartFixedRadius
  have h1 : 0 < 8 * (max G_star 0 + (max A_star 0) ^ 2 + 1) := by positivity
  exact inv_pos.mpr (Real.sqrt_pos.mpr h1)

theorem chartFixedRadius_sq_bound {A_star G_star : ℝ} (hA : 0 ≤ A_star) (hG : 0 ≤ G_star) :
    (G_star + A_star ^ 2) * (chartFixedRadius A_star G_star) ^ 2 ≤ 1 / 8 := by
  unfold chartFixedRadius
  rw [max_eq_left hG, max_eq_left hA, inv_pow, Real.sq_sqrt (by positivity)]
  have hden : 0 < 8 * (G_star + A_star ^ 2 + 1) := by positivity
  rw [← div_eq_mul_inv, div_le_iff₀ hden]
  nlinarith

/-- **Literal `chartAdmitted` from `chartEventE` at Fixed Radius `r_s`:**
whenever `chartEventE` holds and `ξ ∈ HermCyclicHead h` has `hsNorm s ξ ≤ r_s`,
the block tangent `Z_blk` satisfies literal M3 `chartAdmitted` with `A_b = A_* * r_s`
and `Z_b = Z_* * r_s`. -/
theorem chartAdmitted_of_chartEventE {lam : ℝ} (hl : 0 < lam) {d : ℕ} (hd : 1 ≤ d)
    {J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J)
    (Mbar εH εOcc : ℝ) (nBar : Fin J₀ × Fin J → ℝ)
    (Q₀ : Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ)
    {s h : ℕ} {A_star G_star C_Z : ℝ} (hA : 0 ≤ A_star) (hG : 0 ≤ G_star) (hCZ : 0 ≤ C_Z)
    (perm : Equiv.Perm (Fin (2 ^ d)))
    (U₀ : Fin J₀ → Matrix.unitaryGroup (Fin (2 ^ d / J₀)) ℂ)
    (hE : chartEventE hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star perm U₀)
    {ξ : HeadIdx4 h → ℂ} (hξ : IsHermCyclic h ξ)
    (hnorm_ξ : hsNorm s ξ ≤ chartFixedRadius A_star G_star)
    (hZ_bd : ∀ Q : Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ, Q.IsHermitian →
      ‖chartTangent hl hJ₀ hJ perm ξ Q‖ ≤ C_Z * ‖Q‖ ^ 3 * hsNorm s ξ) :
    let sl := jointSlot (2 ^ d) J₀ J hJ₀ hJ perm
    let Q_base := factoryBaseBlocks hJ₀ hJ Mbar εH εOcc nBar perm U₀ Q₀
    let Z_blk := asBlocks sl (chartTangent hl hJ₀ hJ perm ξ (unblocks sl Q_base))
    chartAdmitted (FibreOf sl) ((2 ^ d : ℕ) : ℝ)
      (A_star * chartFixedRadius A_star G_star)
      (C_Z * (max (Mbar + 1) 3) ^ 3 * chartFixedRadius A_star G_star)
      Q_base Z_blk := by
  intro sl Q_base Z_blk
  obtain ⟨hQcore, hQnorm⟩ := factoryBaseBlocks_core hd hJ₀ hJ Mbar εH εOcc nBar perm U₀ Q₀
  have hQmat_herm : (unblocks sl Q_base).IsHermitian :=
    isHermitian_unblocks sl hQcore.self_adjoint
  have hQmat_norm : ‖unblocks sl Q_base‖ ≤ max (Mbar + 1) 3 := by
    rw [l2_opNorm_unblocks]; exact hQnorm
  have hr_pos : 0 < chartFixedRadius A_star G_star := chartFixedRadius_pos A_star G_star
  let r := chartFixedRadius A_star G_star
  -- Rescale `ξ` to unit ball `ξ₁ = r⁻¹ • ξ`
  let ξ₁ : HeadIdx4 h → ℂ := r⁻¹ • ξ
  have hξ₁_hc : IsHermCyclic h ξ₁ := by
    refine ⟨fun m => ?_, fun m => ?_⟩
    · simp only [ξ₁, Pi.smul_apply, hξ.1 m]
    · simp only [ξ₁, Pi.smul_apply, Complex.real_smul, map_mul, Complex.conj_ofReal, hξ.2 m]
  have hξ₁_norm : hsNorm s ξ₁ ≤ 1 := by
    have hsq : hsNormSq s ξ₁ = r⁻¹ ^ 2 * hsNormSq s ξ := by
      unfold hsNormSq
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      change (stdWeight s m.val) ^ 2 * ‖r⁻¹ • ξ m‖ ^ 2 = r⁻¹ ^ 2 * ((stdWeight s m.val) ^ 2 * ‖ξ m‖ ^ 2)
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hr_pos.le), mul_pow]
      ring
    unfold hsNorm
    rw [hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.mpr hr_pos.le)]
    exact (inv_mul_le_one₀ hr_pos).mpr hnorm_ξ
  obtain ⟨hA1, hG1⟩ := hE ξ₁ hξ₁_hc hξ₁_norm
  have hZ_scale : Z_blk = r • asBlocks sl (chartTangent hl hJ₀ hJ perm ξ₁ (unblocks sl Q_base)) := by
    have hξ_eq : ξ = r • ξ₁ := by
      funext m
      change ξ m = r • (r⁻¹ • ξ m)
      rw [smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul]
    have ht : chartTangent hl hJ₀ hJ perm ξ (unblocks sl Q_base) =
        r • chartTangent hl hJ₀ hJ perm ξ₁ (unblocks sl Q_base) := by
      conv_lhs => rw [hξ_eq]
      exact chartTangent_smul_real hl hJ₀ hJ perm r ξ₁ (unblocks sl Q_base)
    dsimp only [Z_blk]
    rw [ht]; ext p q; simp [asBlocks]
  let Z₁ := asBlocks sl (chartTangent hl hJ₀ hJ perm ξ₁ (unblocks sl Q_base))
  have hA_scale : measA (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z_blk =
      fun u v => (r : ℂ) * measA (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z₁ u v := by
    funext u v
    simp only [measA, projCoeff, hZ_scale]
    split_ifs with hcond
    · have hrow : Joint.rows (r • Z₁) u v = (r : ℂ) • Joint.rows Z₁ u v := by
        ext i j; simp [Joint.rows, Complex.real_smul]
      rw [hrow, hsInner_smul_right, mul_div_assoc]
    · simp
  have hG_scale : (fun u v => (measGamma (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Z_blk Z_blk u v : ℂ)) =
      fun u v => ((r ^ 2 : ℝ) : ℂ) * (measGamma (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Z₁ Z₁ u v : ℂ) := by
    funext u v
    unfold measGamma
    rw [hZ_scale]
    split_ifs with hcond
    · have hrow : Joint.rows (r • Z₁) u v = (r : ℂ) • Joint.rows Z₁ u v := by
        ext i j; simp [Joint.rows, Complex.real_smul]
      rw [hrow]
      have hin : hsInner ((r : ℂ) • Joint.rows Z₁ u v) ((r : ℂ) • Joint.rows Z₁ u v) =
          ((r ^ 2 : ℝ) : ℂ) * hsInner (Joint.rows Z₁ u v) (Joint.rows Z₁ u v) := by
        unfold hsInner
        rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
          Matrix.trace_smul, smul_eq_mul]
        simp [sq]
      rw [hin, Complex.re_ofReal_mul]
      push_cast; ring
    · simp
  have hclm_smul_norm : ∀ (t : ℝ) (c : (Fin J₀ × Fin J) → (Fin J₀ × Fin J) → ℂ), 0 ≤ t →
      ‖schurMulCLM (E := FibreOf sl) (fun u v => (t : ℂ) * c u v)‖ ≤
        t * ‖schurMulCLM (E := FibreOf sl) c‖ := fun t c ht => by
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg ht (ContinuousLinearMap.opNorm_nonneg _)) fun A => ?_
    rw [schurMulCLM_smul_real, ContinuousLinearMap.smul_apply,
      show t • schurMulCLM (E := FibreOf sl) c A = ((t : ℂ) • schurMulCLM (E := FibreOf sl) c A) by
        ext p q; simp [Complex.real_smul],
      norm_smul, Complex.norm_real, Real.norm_of_nonneg ht, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((schurMulCLM (E := FibreOf sl) c).le_opNorm A) ht
  have hA_bd : ‖schurMulCLM (E := FibreOf sl) (projCoeff (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z_blk)‖ ≤
      A_star * r := by
    change ‖schurMulCLM (E := FibreOf sl) (measA (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z_blk)‖ ≤ A_star * r
    rw [hA_scale]
    exact (hclm_smul_norm r _ hr_pos.le).trans ((mul_le_mul_of_nonneg_left hA1 hr_pos.le).trans_eq (mul_comm _ _))
  have hG_bd : ‖schurMulCLM (E := FibreOf sl)
      (fun u v => (measGamma (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Z_blk Z_blk u v : ℂ))‖ ≤ G_star * r ^ 2 := by
    rw [hG_scale]
    exact (hclm_smul_norm (r ^ 2) _ (sq_nonneg r)).trans ((mul_le_mul_of_nonneg_left hG1 (sq_nonneg r)).trans_eq (mul_comm _ _))
  have hC_bd : ‖schurMulCLM (E := FibreOf sl)
      (fun u v => (projCurve (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z_blk u v : ℂ))‖ ≤ 1 / 8 := by
    have hsplit : (fun u v => (projCurve (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z_blk u v : ℂ)) =
        fun u v => (measGamma (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Z_blk Z_blk u v : ℂ) -
          ((‖measA (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z_blk u v‖ ^ 2 : ℝ) : ℂ) := by
      funext u v
      rw [projCurve_eq_measGamma_sub_normSq (FibreOf sl) hQcore Z_blk u v, Complex.ofReal_sub]
    have hsub_clm : schurMulCLM (E := FibreOf sl)
        (fun u v => (projCurve (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z_blk u v : ℂ)) =
        schurMulCLM (E := FibreOf sl) (fun u v => (measGamma (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Z_blk Z_blk u v : ℂ)) -
        schurMulCLM (E := FibreOf sl) (fun u v => ((‖measA (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z_blk u v‖ ^ 2 : ℝ) : ℂ)) := by
      ext1 A; ext p q
      simp only [ContinuousLinearMap.sub_apply, schurMulCLM_apply, Matrix.sub_apply, schurMul, Matrix.of_apply]
      rw [projCurve_eq_measGamma_sub_normSq (FibreOf sl) hQcore Z_blk p.1 q.1, Complex.ofReal_sub, sub_mul]
    rw [hsub_clm]
    have htri_clm : ‖schurMulCLM (E := FibreOf sl) (fun u v => (measGamma (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Z_blk Z_blk u v : ℂ)) -
            schurMulCLM (E := FibreOf sl) (fun u v => ((‖measA (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z_blk u v‖ ^ 2 : ℝ) : ℂ))‖ ≤
          ‖schurMulCLM (E := FibreOf sl) (fun u v => (measGamma (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Z_blk Z_blk u v : ℂ))‖ +
          ‖schurMulCLM (E := FibreOf sl) (fun u v => ((‖measA (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z_blk u v‖ ^ 2 : ℝ) : ℂ))‖ :=
      norm_sub_le (schurMulCLM (E := FibreOf sl) (fun u v => (measGamma (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Z_blk Z_blk u v : ℂ)))
        (schurMulCLM (E := FibreOf sl) (fun u v => ((‖measA (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z_blk u v‖ ^ 2 : ℝ) : ℂ)))
    calc ‖schurMulCLM (E := FibreOf sl) (fun u v => (measGamma (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Z_blk Z_blk u v : ℂ)) -
            schurMulCLM (E := FibreOf sl) (fun u v => ((‖measA (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z_blk u v‖ ^ 2 : ℝ) : ℂ))‖
        ≤ ‖schurMulCLM (E := FibreOf sl) (fun u v => (measGamma (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Z_blk Z_blk u v : ℂ))‖ +
          ‖schurMulCLM (E := FibreOf sl) (fun u v => ((‖measA (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z_blk u v‖ ^ 2 : ℝ) : ℂ))‖ :=
            htri_clm
      _ ≤ G_star * r ^ 2 + ‖schurMulCLM (E := FibreOf sl) (measA (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z_blk)‖ ^ 2 :=
            add_le_add hG_bd (schurMulCLM_normSq_le _)
      _ ≤ G_star * r ^ 2 + (A_star * r) ^ 2 :=
            add_le_add le_rfl (pow_le_pow_left₀ (ContinuousLinearMap.opNorm_nonneg _) hA_bd 2)
      _ = (G_star + A_star ^ 2) * r ^ 2 := by ring
      _ ≤ 1 / 8 := chartFixedRadius_sq_bound hA hG
  refine ⟨isHermitian_asBlocks sl (chartTangent_isHermitian hl hJ₀ hJ perm ξ _), ?_, hA_bd, hC_bd⟩
  rw [l2_opNorm_asBlocks]
  calc ‖chartTangent hl hJ₀ hJ perm ξ (unblocks sl Q_base)‖
      ≤ C_Z * ‖unblocks sl Q_base‖ ^ 3 * hsNorm s ξ := hZ_bd _ hQmat_herm
    _ ≤ C_Z * (max (Mbar + 1) 3) ^ 3 * r :=
        mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hQmat_norm 3) hCZ)
          hnorm_ξ (Real.sqrt_nonneg _) (by positivity)

/-- **Measurability of `chartEventE` on `FactorySpace (2^d) J₀`:**
for fixed `(perm, s, h, A_*, G_*)`, `chartEventE` is a closed condition in `U₀` (equivalent to
checking the countable dense rational subset `ℚ × ℚ` projected via `hermCyclicProj h`), hence
Borel measurable on `FactorySpace (2^d) J₀`. -/
theorem measurableSet_chartEventE {lam : ℝ} (hl : 0 < lam) {d J₀ J : ℕ}
    (hJ₀ : 0 < J₀) (hJ : 0 < J) (Mbar εH εOcc : ℝ) (nBar : Fin J₀ × Fin J → ℝ)
    (Q₀ : Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ) (s h : ℕ) (A_star G_star : ℝ) :
    MeasurableSet {w : FactorySpace (2 ^ d) J₀ |
      chartEventE hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star w.2.2 w.2.1} := by
  -- Express as finite union over `perm : Equiv.Perm (Fin (2^d))` of `{w | w.2.2 = perm ∧ chartEventE ... perm w.2.1}`
  have hdecomp : {w : FactorySpace (2 ^ d) J₀ |
        chartEventE hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star w.2.2 w.2.1} =
      ⋃ perm : Equiv.Perm (Fin (2 ^ d)),
        {w : FactorySpace (2 ^ d) J₀ | w.2.2 = perm} ∩
        {w : FactorySpace (2 ^ d) J₀ |
          chartEventE hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star perm w.2.1} := by
    ext w; simp
  rw [hdecomp]
  refine MeasurableSet.iUnion fun perm => MeasurableSet.inter ?_ ?_
  · exact (measurable_snd.comp measurable_snd) (measurableSet_singleton perm)
  · -- For fixed `perm`, replace `∀ ξ ∈ unit ball ∩ HermCyclicHead h` by countable `ℚ × ℚ` dense subset!
    let sl := jointSlot (2 ^ d) J₀ J hJ₀ hJ perm
    let Qbase (U₀ : Fin J₀ → Matrix.unitaryGroup (Fin (2 ^ d / J₀)) ℂ) :=
      factoryBaseBlocks hJ₀ hJ Mbar εH εOcc nBar perm U₀ Q₀
    let fA (U₀ : Fin J₀ → Matrix.unitaryGroup (Fin (2 ^ d / J₀)) ℂ) (ξ : HeadIdx4 h → ℂ) : ℝ :=
      ‖schurMulCLM (E := FibreOf sl)
        (measA (FibreOf sl) ((2 ^ d : ℕ) : ℝ) (Qbase U₀)
          (asBlocks sl (chartTangent hl hJ₀ hJ perm ξ (unblocks sl (Qbase U₀)))))‖
    let fG (U₀ : Fin J₀ → Matrix.unitaryGroup (Fin (2 ^ d / J₀)) ℂ) (ξ : HeadIdx4 h → ℂ) : ℝ :=
      ‖schurMulCLM (E := FibreOf sl) (fun u v =>
        (measGamma (FibreOf sl) ((2 ^ d : ℕ) : ℝ)
          (asBlocks sl (chartTangent hl hJ₀ hJ perm ξ (unblocks sl (Qbase U₀))))
          (asBlocks sl (chartTangent hl hJ₀ hJ perm ξ (unblocks sl (Qbase U₀)))) u v : ℂ))‖
    have hschur_norm_cont : Continuous (fun c : (Fin J₀ × Fin J) → (Fin J₀ × Fin J) → ℂ =>
        ‖schurMulCLM (E := FibreOf sl) c‖) := by
      have hschur_le : ∀ c : (Fin J₀ × Fin J) → (Fin J₀ × Fin J) → ℂ,
          ‖schurMulCLM (E := FibreOf sl) c‖ ≤ ∑ u : Fin J₀ × Fin J, ∑ v : Fin J₀ × Fin J, ‖c u v‖ := fun c => by
        refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) fun A => ?_
        rw [schurMulCLM_apply]
        let blk (u v : Fin J₀ × Fin J) : Matrix (Σ a, FibreOf sl a) (Σ a, FibreOf sl a) ℂ :=
          Matrix.of fun p q => if p.1 = u ∧ q.1 = v then A p q else 0
        have hsum_blk : schurMul c A = ∑ u : Fin J₀ × Fin J, ∑ v : Fin J₀ × Fin J, c u v • blk u v := by
          ext p q
          simp only [schurMul, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, blk]
          rw [Finset.sum_eq_single p.1]
          · rw [Finset.sum_eq_single q.1]
            · simp
            · intro v _ hv; simp [hv.symm]
            · intro h; exact (h (Finset.mem_univ _)).elim
          · intro u _ hu; refine Finset.sum_eq_zero fun v _ => ?_; simp [hu.symm]
          · intro h; exact (h (Finset.mem_univ _)).elim
        have hblk_le : ∀ u v, ‖blk u v‖ ≤ ‖A‖ := fun u v => by
          refine l2_opNorm_le_of_power (blk u v) (norm_nonneg A) fun x => ?_
          let xv : EuclideanSpace ℂ (Σ a, FibreOf sl a) := WithLp.toLp 2 (fun q => if q.1 = v then x q else 0)
          have hxv_le : ‖xv‖ ^ 2 ≤ ‖x‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
            refine Finset.sum_le_sum fun q _ => ?_
            dsimp only [xv]; split_ifs <;> simp [sq_nonneg]
          have hp_eq : Joint.power (blk u v *ᵥ fun q => x q) ≤ Joint.power (A *ᵥ fun q => xv q) := by
            unfold Joint.power
            refine Finset.sum_le_sum fun p _ => ?_
            by_cases hp : p.1 = u
            · have hmul : (blk u v *ᵥ fun q => x q) p = (A *ᵥ fun q => xv q) p := by
                simp only [Matrix.mulVec, dotProduct, blk, xv, Matrix.of_apply, hp, true_and]
                refine Finset.sum_congr rfl fun q _ => ?_; split_ifs <;> simp
              rw [hmul]
            · have h0 : (blk u v *ᵥ fun q => x q) p = 0 := by
                simp [Matrix.mulVec, dotProduct, blk, hp]
              rw [h0, map_zero]; exact Complex.normSq_nonneg _
          have hA_pow : Joint.power (A *ᵥ fun q => xv q) ≤ ‖A‖ ^ 2 * ‖xv‖ ^ 2 := by
            have h1 := Matrix.l2_opNorm_mulVec A xv
            have hsq := pow_le_pow_left₀ (norm_nonneg _) h1 2
            rw [mul_pow, EuclideanSpace.norm_sq_eq] at hsq
            simpa only [Joint.power, Complex.normSq_eq_norm_sq] using hsq
          exact hp_eq.trans (hA_pow.trans (mul_le_mul_of_nonneg_left hxv_le (sq_nonneg _)))
        rw [hsum_blk]
        calc ‖∑ u : Fin J₀ × Fin J, ∑ v : Fin J₀ × Fin J, c u v • blk u v‖
            ≤ ∑ u : Fin J₀ × Fin J, ‖∑ v : Fin J₀ × Fin J, c u v • blk u v‖ := norm_sum_le _ _
          _ ≤ ∑ u : Fin J₀ × Fin J, ∑ v : Fin J₀ × Fin J, ‖c u v • blk u v‖ :=
              Finset.sum_le_sum fun u _ => norm_sum_le _ _
          _ ≤ ∑ u : Fin J₀ × Fin J, ∑ v : Fin J₀ × Fin J, ‖c u v‖ * ‖A‖ := by
              refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
              rw [norm_smul]; exact mul_le_mul_of_nonneg_left (hblk_le u v) (norm_nonneg _)
          _ = (∑ u : Fin J₀ × Fin J, ∑ v : Fin J₀ × Fin J, ‖c u v‖) * ‖A‖ := by
              simp_rw [← Finset.sum_mul]
      rw [Metric.continuous_iff]
      intro c₀ ε hε
      let N : ℝ := (Fintype.card (Fin J₀ × Fin J) : ℝ) ^ 2 + 1
      have hN : 0 < N := by positivity
      refine ⟨ε / N, div_pos hε hN, fun c hc => ?_⟩
      rw [Real.dist_eq]
      have hdiff : schurMulCLM (E := FibreOf sl) c - schurMulCLM (E := FibreOf sl) c₀ =
          schurMulCLM (E := FibreOf sl) (fun u v => c u v - c₀ u v) := by
        ext1 A; ext p q; simp [ContinuousLinearMap.sub_apply, schurMulCLM_apply, schurMul, sub_mul]
      have h1 : |‖schurMulCLM (E := FibreOf sl) c‖ - ‖schurMulCLM (E := FibreOf sl) c₀‖| ≤
          ‖schurMulCLM (E := FibreOf sl) (fun u v => c u v - c₀ u v)‖ := by
        have hle1 : ‖schurMulCLM (E := FibreOf sl) c‖ ≤
            ‖schurMulCLM (E := FibreOf sl) c₀‖ + ‖schurMulCLM (E := FibreOf sl) (fun u v => c u v - c₀ u v)‖ := by
          refine ContinuousLinearMap.opNorm_le_bound _ (add_nonneg (ContinuousLinearMap.opNorm_nonneg _) (ContinuousLinearMap.opNorm_nonneg _)) fun A => ?_
          have heqA : schurMulCLM (E := FibreOf sl) c A =
              schurMulCLM (E := FibreOf sl) c₀ A + schurMulCLM (E := FibreOf sl) (fun u v => c u v - c₀ u v) A := by
            ext p q; simp [schurMulCLM_apply, schurMul]; ring
          rw [heqA, add_mul]
          exact (norm_add_le _ _).trans (add_le_add ((schurMulCLM (E := FibreOf sl) c₀).le_opNorm A)
            ((schurMulCLM (E := FibreOf sl) (fun u v => c u v - c₀ u v)).le_opNorm A))
        have hle2 : ‖schurMulCLM (E := FibreOf sl) c₀‖ ≤
            ‖schurMulCLM (E := FibreOf sl) c‖ + ‖schurMulCLM (E := FibreOf sl) (fun u v => c u v - c₀ u v)‖ := by
          refine ContinuousLinearMap.opNorm_le_bound _ (add_nonneg (ContinuousLinearMap.opNorm_nonneg _) (ContinuousLinearMap.opNorm_nonneg _)) fun A => ?_
          have heqA : schurMulCLM (E := FibreOf sl) c₀ A =
              schurMulCLM (E := FibreOf sl) c A - schurMulCLM (E := FibreOf sl) (fun u v => c u v - c₀ u v) A := by
            ext p q; simp [schurMulCLM_apply, schurMul]; ring
          rw [heqA, add_mul]
          exact (norm_sub_le _ _).trans (add_le_add ((schurMulCLM (E := FibreOf sl) c).le_opNorm A)
            ((schurMulCLM (E := FibreOf sl) (fun u v => c u v - c₀ u v)).le_opNorm A))
        exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
      have h2 := h1.trans (hschur_le (fun u v => c u v - c₀ u v))
      have h3 : (∑ u : Fin J₀ × Fin J, ∑ v : Fin J₀ × Fin J, ‖c u v - c₀ u v‖) ≤
          ((Fintype.card (Fin J₀ × Fin J) : ℝ) ^ 2) * (ε / N) := by
        have hpt : ∀ u v, ‖c u v - c₀ u v‖ ≤ ε / N := fun u v => by
          have hdu := (dist_pi_lt_iff (div_pos hε hN)).mp hc u
          have hdv := (dist_pi_lt_iff (div_pos hε hN)).mp hdu v
          rw [dist_eq_norm] at hdv; exact hdv.le
        calc (∑ u : Fin J₀ × Fin J, ∑ v : Fin J₀ × Fin J, ‖c u v - c₀ u v‖)
            ≤ ∑ _u : Fin J₀ × Fin J, ∑ _v : Fin J₀ × Fin J, (ε / N) :=
              Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => hpt u v
          _ = ((Fintype.card (Fin J₀ × Fin J) : ℝ) ^ 2) * (ε / N) := by
              simp [Finset.sum_const, nsmul_eq_mul, sq]; ring
      have h4 : ((Fintype.card (Fin J₀ × Fin J) : ℝ) ^ 2) * (ε / N) < ε := by
        rw [mul_div_assoc', div_lt_iff₀ hN]
        have hlt : (Fintype.card (Fin J₀ × Fin J) : ℝ) ^ 2 < N := by dsimp only [N]; linarith
        nlinarith
      exact lt_of_le_of_lt (h2.trans h3) h4
    -- `ξ ↦ fA U₀ ξ` and `ξ ↦ fG U₀ ξ` are continuous on `HeadIdx4 h → ℂ`
    have hfA_cont : ∀ U₀, Continuous (fA U₀) := fun U₀ => by
      have hlin : ∀ m : HeadIdx4 h, Continuous (fun ξ : HeadIdx4 h → ℂ => ξ m) := fun m => continuous_apply m
      have hZ_cont : Continuous (fun ξ : HeadIdx4 h → ℂ =>
          asBlocks sl (chartTangent hl hJ₀ hJ perm ξ (unblocks sl (Qbase U₀)))) := by
        rw [continuous_pi_iff]; intro p; rw [continuous_pi_iff]; intro q
        simp only [asBlocks, Matrix.submatrix_apply, chartTangent, physicalFourCycleGrad,
          Matrix.smul_apply, Matrix.sum_apply, Matrix.add_apply, Matrix.conjTranspose_apply,
          tensorCubicTerm, Matrix.of_apply]
        refine continuous_const.mul (continuous_finset_sum _ fun r _ => Continuous.add ?_ ?_)
        · refine continuous_finset_sum _ fun j _ => continuous_finset_sum _ fun k _ =>
            ((?_: Continuous _).mul continuous_const).mul continuous_const |>.mul continuous_const
          fin_cases r <;> simp only [cyclicShift4, chartProfileTensor, physicalEdgeTensor, profileVal] <;>
            exact continuous_const.mul (continuous_finset_sum _ fun m _ => (hlin m).mul continuous_const)
        · refine continuous_star.comp (continuous_finset_sum _ fun j _ => continuous_finset_sum _ fun k _ =>
            ((?_: Continuous _).mul continuous_const).mul continuous_const |>.mul continuous_const)
          fin_cases r <;> simp only [cyclicShift4, chartProfileTensor, physicalEdgeTensor, profileVal] <;>
            exact continuous_const.mul (continuous_finset_sum _ fun m _ => (hlin m).mul continuous_const)
      have hZ_entry : ∀ (a b : Σ x, FibreOf sl x),
          Continuous (fun ξ : HeadIdx4 h → ℂ =>
            asBlocks sl (chartTangent hl hJ₀ hJ perm ξ (unblocks sl (Qbase U₀))) a b) :=
        fun a b => (continuous_apply b).comp ((continuous_apply a).comp hZ_cont)
      refine hschur_norm_cont.comp ?_
      rw [continuous_pi_iff]; intro u; rw [continuous_pi_iff]; intro v
      simp only [measA, projCoeff]
      by_cases hcond : u ≠ v ∧ 0 < prescribedMass (FibreOf sl) ((2 ^ d : ℕ) : ℝ) u v
      · simp_rw [if_pos hcond]
        refine Continuous.div_const ?_ _
        unfold hsInner
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Joint.rows, Matrix.submatrix_apply]
        exact continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ =>
          continuous_const.mul (hZ_entry ⟨u, j⟩ ⟨v, i⟩)
      · simp_rw [if_neg hcond]; exact continuous_const
    have hfG_cont : ∀ U₀, Continuous (fG U₀) := fun U₀ => by
      have hlin : ∀ m : HeadIdx4 h, Continuous (fun ξ : HeadIdx4 h → ℂ => ξ m) := fun m => continuous_apply m
      have hZ_cont : Continuous (fun ξ : HeadIdx4 h → ℂ =>
          asBlocks sl (chartTangent hl hJ₀ hJ perm ξ (unblocks sl (Qbase U₀)))) := by
        rw [continuous_pi_iff]; intro p; rw [continuous_pi_iff]; intro q
        simp only [asBlocks, Matrix.submatrix_apply, chartTangent, physicalFourCycleGrad,
          Matrix.smul_apply, Matrix.sum_apply, Matrix.add_apply, Matrix.conjTranspose_apply,
          tensorCubicTerm, Matrix.of_apply]
        refine continuous_const.mul (continuous_finset_sum _ fun r _ => Continuous.add ?_ ?_)
        · refine continuous_finset_sum _ fun j _ => continuous_finset_sum _ fun k _ =>
            ((?_: Continuous _).mul continuous_const).mul continuous_const |>.mul continuous_const
          fin_cases r <;> simp only [cyclicShift4, chartProfileTensor, physicalEdgeTensor, profileVal] <;>
            exact continuous_const.mul (continuous_finset_sum _ fun m _ => (hlin m).mul continuous_const)
        · refine continuous_star.comp (continuous_finset_sum _ fun j _ => continuous_finset_sum _ fun k _ =>
            ((?_: Continuous _).mul continuous_const).mul continuous_const |>.mul continuous_const)
          fin_cases r <;> simp only [cyclicShift4, chartProfileTensor, physicalEdgeTensor, profileVal] <;>
            exact continuous_const.mul (continuous_finset_sum _ fun m _ => (hlin m).mul continuous_const)
      have hZ_entry : ∀ (a b : Σ x, FibreOf sl x),
          Continuous (fun ξ : HeadIdx4 h → ℂ =>
            asBlocks sl (chartTangent hl hJ₀ hJ perm ξ (unblocks sl (Qbase U₀))) a b) :=
        fun a b => (continuous_apply b).comp ((continuous_apply a).comp hZ_cont)
      refine hschur_norm_cont.comp ?_
      rw [continuous_pi_iff]; intro u; rw [continuous_pi_iff]; intro v
      simp only [measGamma]
      by_cases hcond : u ≠ v ∧ 0 < prescribedMass (FibreOf sl) ((2 ^ d : ℕ) : ℝ) u v
      · simp_rw [if_pos hcond]
        refine Complex.continuous_ofReal.comp (Continuous.div_const (Complex.continuous_re.comp ?_) _)
        unfold hsInner
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Joint.rows, Matrix.submatrix_apply]
        exact continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ =>
          (continuous_star.comp (hZ_entry ⟨u, j⟩ ⟨v, i⟩)).mul (hZ_entry ⟨u, j⟩ ⟨v, i⟩)
      · simp_rw [if_neg hcond]; exact continuous_const
    -- Countable dense subset of `{ξ | IsHermCyclic h ξ ∧ hsNorm s ξ ≤ 1}` via `ℚ × ℚ` and `hermCyclicProj`!
    let ratToVec (q : HeadIdx4 h → ℚ × ℚ) : HeadIdx4 h → ℂ :=
      hermCyclicProj h (fun m => ⟨(q m).1, (q m).2⟩)
    let D_q : Set (HeadIdx4 h → ℚ × ℚ) := {q | hsNorm s (ratToVec q) ≤ 1}
    have hdense_eq : ∀ U₀,
        chartEventE hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star perm U₀ ↔
          ∀ q : HeadIdx4 h → ℚ × ℚ, hsNorm s (ratToVec q) ≤ 1 →
            fA U₀ (ratToVec q) ≤ A_star ∧ fG U₀ (ratToVec q) ≤ G_star := fun U₀ => by
      constructor
      · intro hE q hq
        exact hE (ratToVec q) (hermCyclicProj_mem h _) hq
      · intro hrat ξ hξ hnorm
        -- Approximate `ξ` by `ratToVec q` with `hsNorm s (ratToVec q) ≤ 1`!
        -- First shrink `ξ_t = t • ξ` for `t ∈ (0, 1)` so `hsNorm s ξ_t < 1`, then take rational approximations
        have hle_of_t : ∀ t : ℝ, 0 ≤ t → t < 1 → fA U₀ (t • ξ) ≤ A_star ∧ fG U₀ (t • ξ) ≤ G_star := by
          intro t ht0 ht1
          let ξt : HeadIdx4 h → ℂ := t • ξ
          have hξt_hc : IsHermCyclic h ξt := by
            refine ⟨fun m => ?_, fun m => ?_⟩
            · simp only [ξt, Pi.smul_apply, hξ.1 m]
            · simp only [ξt, Pi.smul_apply, Complex.real_smul, map_mul, Complex.conj_ofReal, hξ.2 m]
          have hξt_norm : hsNorm s ξt < 1 := by
            have hsq : hsNormSq s ξt = t ^ 2 * hsNormSq s ξ := by
              unfold hsNormSq; rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun m _ => ?_
              simp only [ξt, Pi.smul_apply, norm_smul, Real.norm_of_nonneg ht0]; ring
            unfold hsNorm
            rw [hsq, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht0]
            calc t * hsNorm s ξ ≤ t * 1 := mul_le_mul_of_nonneg_left hnorm ht0
              _ = t := mul_one t
              _ < 1 := ht1
          -- Construct sequence `q_n : HeadIdx4 h → ℚ × ℚ` with `ratToVec (q_n) → ξt`
          have hproj_cont : Continuous (fun v : HeadIdx4 h → ℂ => hermCyclicProj h v) :=
            (hermCyclicProj h).continuous_of_finiteDimensional
          have hhs_cont : Continuous (fun v : HeadIdx4 h → ℂ => hsNorm s v) := by
            unfold hsNorm hsNormSq
            exact Real.continuous_sqrt.comp (continuous_finset_sum _ fun m _ =>
              continuous_const.mul ((continuous_norm.comp (continuous_apply m)).pow 2))
          have hseq : ∀ n : ℕ, ∃ q : HeadIdx4 h → ℚ × ℚ,
              ∀ m : HeadIdx4 h, ‖(⟨((q m).1 : ℝ), ((q m).2 : ℝ)⟩ : ℂ) - ξt m‖ < ((n : ℝ) + 1)⁻¹ := fun n => by
            have hε : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ / 2 := by positivity
            have hchoose : ∀ m : HeadIdx4 h, ∃ p : ℚ × ℚ,
                ‖(⟨(p.1 : ℝ), (p.2 : ℝ)⟩ : ℂ) - ξt m‖ < ((n : ℝ) + 1)⁻¹ := fun m => by
              obtain ⟨r₁, hr₁⟩ := exists_rat_btwn (show (ξt m).re - ((n : ℝ) + 1)⁻¹ / 2 < (ξt m).re by linarith)
              obtain ⟨r₂, hr₂⟩ := exists_rat_btwn (show (ξt m).im - ((n : ℝ) + 1)⁻¹ / 2 < (ξt m).im by linarith)
              refine ⟨(r₁, r₂), ?_⟩
              have hre : |(r₁ : ℝ) - (ξt m).re| < ((n : ℝ) + 1)⁻¹ / 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
              have him : |(r₂ : ℝ) - (ξt m).im| < ((n : ℝ) + 1)⁻¹ / 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
              calc ‖(⟨(r₁ : ℝ), (r₂ : ℝ)⟩ : ℂ) - ξt m‖
                  ≤ |(r₁ : ℝ) - (ξt m).re| + |(r₂ : ℝ) - (ξt m).im| := by
                    simpa using Complex.norm_le_abs_re_add_abs_im ((⟨(r₁ : ℝ), (r₂ : ℝ)⟩ : ℂ) - ξt m)
                _ < ((n : ℝ) + 1)⁻¹ / 2 + ((n : ℝ) + 1)⁻¹ / 2 := add_lt_add hre him
                _ = ((n : ℝ) + 1)⁻¹ := by ring
            exact Classical.axiomOfChoice hchoose
          choose qseq hqseq using hseq
          have hraw_lim : Tendsto (fun n : ℕ => (fun m : HeadIdx4 h => (⟨((qseq n m).1 : ℝ), ((qseq n m).2 : ℝ)⟩ : ℂ)))
              atTop (𝓝 ξt) := by
            rw [tendsto_pi_nhds]
            intro m
            rw [Metric.tendsto_nhds]
            intro δ hδ
            obtain ⟨N, hN⟩ := exists_nat_gt δ⁻¹
            refine Filter.eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
            rw [dist_eq_norm]
            refine (hqseq n m).trans ?_
            have h1 : δ⁻¹ < (n : ℝ) + 1 := by
              have : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
              linarith
            exact (inv_lt_comm₀ hδ (by positivity)).mp h1
          have hrat_lim : Tendsto (fun n => ratToVec (qseq n)) atTop (𝓝 ξt) := by
            have h1 := (hproj_cont.tendsto ξt).comp hraw_lim
            have hfix : hermCyclicProj h ξt = ξt := hermCyclicProj_self_of_mem hξt_hc
            simpa [ratToVec, hfix] using h1
          have hnorm_lim : Tendsto (fun n => hsNorm s (ratToVec (qseq n))) atTop (𝓝 (hsNorm s ξt)) :=
            (hhs_cont.tendsto ξt).comp hrat_lim
          have hev_le : ∀ᶠ n in atTop, hsNorm s (ratToVec (qseq n)) ≤ 1 :=
            (hnorm_lim.eventually (Iio_mem_nhds hξt_norm)).mono fun _ hn => hn.le
          have hA_lim : Tendsto (fun n => fA U₀ (ratToVec (qseq n))) atTop (𝓝 (fA U₀ ξt)) :=
            ((hfA_cont U₀).tendsto ξt).comp hrat_lim
          have hG_lim : Tendsto (fun n => fG U₀ (ratToVec (qseq n))) atTop (𝓝 (fG U₀ ξt)) :=
            ((hfG_cont U₀).tendsto ξt).comp hrat_lim
          exact ⟨le_of_tendsto hA_lim (hev_le.mono fun n hn => (hrat (qseq n) hn).1),
            le_of_tendsto hG_lim (hev_le.mono fun n hn => (hrat (qseq n) hn).2)⟩
        have ht_lim : Tendsto (fun n : ℕ => (1 - ((n : ℝ) + 2)⁻¹) • ξ) atTop (𝓝 ξ) := by
          have h1 : Tendsto (fun n : ℕ => (1 : ℝ) - ((n : ℝ) + 2)⁻¹) atTop (𝓝 (1 - 0)) :=
            tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
          simpa using h1.smul (tendsto_const_nhds (x := ξ))
        have hA_lim := ((hfA_cont U₀).tendsto ξ).comp ht_lim
        have hG_lim := ((hfG_cont U₀).tendsto ξ).comp ht_lim
        refine ⟨le_of_tendsto hA_lim (Eventually.of_forall fun n => ?_),
          le_of_tendsto hG_lim (Eventually.of_forall fun n => ?_)⟩
        · exact (hle_of_t (1 - ((n : ℝ) + 2)⁻¹) (by
            have : (1 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
            linarith [inv_le_one_of_one_le₀ this]) (by
            have : (0 : ℝ) < ((n : ℝ) + 2)⁻¹ := by positivity
            linarith)).1
        · exact (hle_of_t (1 - ((n : ℝ) + 2)⁻¹) (by
            have : (1 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
            linarith [inv_le_one_of_one_le₀ this]) (by
            have : (0 : ℝ) < ((n : ℝ) + 2)⁻¹ := by positivity
            linarith)).2
    have hset_eq : {w : FactorySpace (2 ^ d) J₀ |
          chartEventE hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star perm w.2.1} =
        ⋂ q : {q : HeadIdx4 h → ℚ × ℚ // hsNorm s (ratToVec q) ≤ 1},
          ({w : FactorySpace (2 ^ d) J₀ | fA w.2.1 (ratToVec q.val) ≤ A_star} ∩
           {w : FactorySpace (2 ^ d) J₀ | fG w.2.1 (ratToVec q.val) ≤ G_star}) := by
      ext w
      simp only [Set.mem_setOf_eq, Set.mem_iInter, Set.mem_inter_iff, Subtype.forall]
      exact hdense_eq w.2.1
    rw [hset_eq]
    refine MeasurableSet.iInter fun q => ?_
    -- For fixed `ξ = ratToVec q.val`, `U₀ ↦ Qbase U₀` is measurable (from `WallFactoryLaw`),
    -- hence `w ↦ fA w.2.1 ξ` and `w ↦ fG w.2.1 ξ` are measurable!
    have hQbase_meas : Measurable (fun w : FactorySpace (2 ^ d) J₀ => Qbase w.2.1) := by
      have hfm : Measurable (fun U₀ : Fin J₀ → Matrix.unitaryGroup (Fin (2 ^ d / J₀)) ℂ =>
          factoryBaseMat hJ₀ hJ Mbar εH εOcc nBar perm U₀ Q₀) := by
        have h1 := factoryMatrix_measurable lam (d := d) hJ₀ hJ Mbar εH εOcc 0 0 nBar
          (κ := fun _ _ _ _ _ => 0) (fun _ _ _ _ => measurable_const) Q₀
        have heq : (fun U₀ : Fin J₀ → Matrix.unitaryGroup (Fin (2 ^ d / J₀)) ℂ =>
            factoryBaseMat hJ₀ hJ Mbar εH εOcc nBar perm U₀ Q₀) =
            fun U₀ => factoryMatrix lam hJ₀ hJ Mbar εH εOcc 0 0 nBar (fun _ _ _ _ _ => 0) Q₀ (0, U₀, perm) := by
          funext U₀
          unfold factoryMatrix factoryMatrixPerm factoryBaseMat
          dsimp only
          split_ifs with hc
          · congr 1
            have hz0 : asBlocks (jointSlot (2 ^ d) J₀ J hJ₀ hJ perm)
                (factoryTangent (fun _ _ _ _ _ => 0) 0
                  (unblocks (jointSlot (2 ^ d) J₀ J hJ₀ hJ perm)
                    (factoryBaseBlocks hJ₀ hJ Mbar εH εOcc nBar perm U₀ Q₀))) = 0 := by
              ext p q
              simp only [asBlocks, Matrix.submatrix_apply, factoryTangent, physicalFourCycleGrad,
                Matrix.smul_apply, Matrix.sum_apply, Matrix.add_apply, Matrix.conjTranspose_apply,
                Matrix.zero_apply, smul_eq_mul]
              rw [Finset.sum_eq_zero (fun r _ => by fin_cases r <;> simp [cyclicShift4, tensorCubicTerm]), mul_zero]
            rw [hz0]; ext p q
            simp only [chartBlocks, schurMul, projCurve, projTang, projCoeff, hsInner, Joint.rows,
              Joint.mass, Joint.gram, Matrix.of_apply, Matrix.add_apply, Matrix.zero_apply]
            split_ifs <;> simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply]
          · rfl
        rw [heq]
        exact h1.comp (measurable_const.prodMk (measurable_id.prodMk measurable_const))
      have h1 : (fun w : FactorySpace (2 ^ d) J₀ => Qbase w.2.1) =
          fun w => asBlocks sl (factoryBaseMat hJ₀ hJ Mbar εH εOcc nBar perm w.2.1 Q₀) := by
        funext w; simp [Qbase, factoryBaseMat, asBlocks_unblocks, sl]
      rw [h1]
      have hasb_cont : Continuous (asBlocks sl : Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ → _) := by
        rw [continuous_pi_iff]; intro p; rw [continuous_pi_iff]; intro q
        exact (continuous_apply (rankEquiv sl q)).comp (continuous_apply (rankEquiv sl p))
      exact hasb_cont.measurable.comp (hfm.comp (measurable_fst.comp measurable_snd))
    have hQmat_cont : Continuous (fun Q : Matrix (Σ u, FibreOf sl u) (Σ u, FibreOf sl u) ℂ => unblocks sl Q) := by
      rw [continuous_pi_iff]; intro i; rw [continuous_pi_iff]; intro j
      exact (continuous_apply ((rankEquiv sl).symm j)).comp (continuous_apply ((rankEquiv sl).symm i))
    have hZ_cont : Continuous (fun Q : Matrix (Σ u, FibreOf sl u) (Σ u, FibreOf sl u) ℂ =>
        asBlocks sl (chartTangent hl hJ₀ hJ perm (ratToVec q.val) (unblocks sl Q))) := by
      have h1 : Continuous (fun M : Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ =>
          chartTangent hl hJ₀ hJ perm (ratToVec q.val) M) := by
        have hMe : ∀ a b : Fin (2 ^ d), Continuous (fun M : Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ => M a b) :=
          fun a b => (continuous_apply b).comp (continuous_apply a)
        rw [continuous_pi_iff]; intro i; rw [continuous_pi_iff]; intro l
        simp only [chartTangent, physicalFourCycleGrad, Matrix.smul_apply, Matrix.sum_apply,
          Matrix.add_apply, Matrix.conjTranspose_apply, tensorCubicTerm, Matrix.of_apply]
        refine continuous_const.mul (continuous_finset_sum _ fun r _ => Continuous.add ?_ ?_)
        · refine continuous_finset_sum _ fun j _ => continuous_finset_sum _ fun k _ =>
            (((continuous_const.mul (hMe i j)).mul (hMe j k)).mul (hMe k l))
        · refine continuous_star.comp (continuous_finset_sum _ fun j _ => continuous_finset_sum _ fun k _ =>
            (((continuous_const.mul (hMe l j)).mul (hMe j k)).mul (hMe k i)))
      have hasb_cont : Continuous (asBlocks sl : Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ → _) := by
        rw [continuous_pi_iff]; intro p; rw [continuous_pi_iff]; intro q'
        exact (continuous_apply (rankEquiv sl q')).comp (continuous_apply (rankEquiv sl p))
      exact hasb_cont.comp (h1.comp hQmat_cont)
    have hQe : ∀ a b : Σ x, FibreOf sl x,
        Continuous (fun Q : Matrix (Σ u, FibreOf sl u) (Σ u, FibreOf sl u) ℂ => Q a b) :=
      fun a b => (continuous_apply b).comp (continuous_apply a)
    have hZe : ∀ a b : Σ x, FibreOf sl x,
        Continuous (fun Q : Matrix (Σ u, FibreOf sl u) (Σ u, FibreOf sl u) ℂ =>
          asBlocks sl (chartTangent hl hJ₀ hJ perm (ratToVec q.val) (unblocks sl Q)) a b) :=
      fun a b => (continuous_apply b).comp ((continuous_apply a).comp hZ_cont)
    have hA_cont : Continuous (fun Q : Matrix (Σ u, FibreOf sl u) (Σ u, FibreOf sl u) ℂ =>
        ‖schurMulCLM (E := FibreOf sl)
          (measA (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q
            (asBlocks sl (chartTangent hl hJ₀ hJ perm (ratToVec q.val) (unblocks sl Q))))‖) := by
      refine hschur_norm_cont.comp ?_
      rw [continuous_pi_iff]; intro u; rw [continuous_pi_iff]; intro v
      simp only [measA, projCoeff]
      by_cases hcond : u ≠ v ∧ 0 < prescribedMass (FibreOf sl) ((2 ^ d : ℕ) : ℝ) u v
      · simp_rw [if_pos hcond]
        refine Continuous.div_const ?_ _
        unfold hsInner
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Joint.rows, Matrix.submatrix_apply]
        exact continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ =>
          (continuous_star.comp (hQe ⟨u, j⟩ ⟨v, i⟩)).mul (hZe ⟨u, j⟩ ⟨v, i⟩)
      · simp_rw [if_neg hcond]; exact continuous_const
    have hG_cont : Continuous (fun Q : Matrix (Σ u, FibreOf sl u) (Σ u, FibreOf sl u) ℂ =>
        ‖schurMulCLM (E := FibreOf sl) (fun u v =>
          (measGamma (FibreOf sl) ((2 ^ d : ℕ) : ℝ)
            (asBlocks sl (chartTangent hl hJ₀ hJ perm (ratToVec q.val) (unblocks sl Q)))
            (asBlocks sl (chartTangent hl hJ₀ hJ perm (ratToVec q.val) (unblocks sl Q))) u v : ℂ))‖) := by
      refine hschur_norm_cont.comp ?_
      rw [continuous_pi_iff]; intro u; rw [continuous_pi_iff]; intro v
      simp only [measGamma]
      by_cases hcond : u ≠ v ∧ 0 < prescribedMass (FibreOf sl) ((2 ^ d : ℕ) : ℝ) u v
      · simp_rw [if_pos hcond]
        refine Complex.continuous_ofReal.comp (Continuous.div_const (Complex.continuous_re.comp ?_) _)
        unfold hsInner
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Joint.rows, Matrix.submatrix_apply]
        exact continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ =>
          (continuous_star.comp (hZe ⟨u, j⟩ ⟨v, i⟩)).mul (hZe ⟨u, j⟩ ⟨v, i⟩)
      · simp_rw [if_neg hcond]; exact continuous_const
    exact MeasurableSet.inter
      ((hA_cont.measurable.comp hQbase_meas) measurableSet_Iic)
      ((hG_cont.measurable.comp hQbase_meas) measurableSet_Iic)

/-- **Permanent Chart Rule `permChartMatrix` (M4B.3 §4.2):**
uses the fixed `(perm, U₀)`-event `goodAdmitted ∧ chartEventE` uniformly over the entire parameter
ball `hsNorm s ξ ≤ r_s` without changing the switch with `X` or `ξ`. -/
def permChartMatrix {lam : ℝ} (hl : 0 < lam) {d J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J)
    (Mbar εH εOcc : ℝ) (nBar : Fin J₀ × Fin J → ℝ)
    (Q₀ : Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ)
    (s h : ℕ) (A_star G_star : ℝ)
    (ξ : (Fin (2 ^ d) → ℝ) → HeadIdx4 h → ℂ)
    (w : FactorySpace (2 ^ d) J₀) : Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ :=
  let sl := jointSlot (2 ^ d) J₀ J hJ₀ hJ w.2.2
  let Q_base := factoryBaseBlocks hJ₀ hJ Mbar εH εOcc nBar w.2.2 w.2.1 Q₀
  let Q_mat := unblocks sl Q_base
  let Z_blk := asBlocks sl (chartTangent hl hJ₀ hJ w.2.2 (ξ w.1) Q_mat)
  if goodAdmitted hJ₀ hJ Mbar εH εOcc nBar w.2.2 w.2.1 Q₀ ∧
      chartEventE hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star w.2.2 w.2.1 then
    unblocks sl (chartBlocks (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z_blk)
  else
    Q_mat

/-- Zero-profile identity: at `ξ ≡ 0`, `permChartMatrix` reduces identically to `factoryBaseMat`. -/
theorem permChartMatrix_zero {lam : ℝ} (hl : 0 < lam) {d J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J)
    (Mbar εH εOcc : ℝ) (nBar : Fin J₀ × Fin J → ℝ)
    (Q₀ : Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ)
    (s h : ℕ) (A_star G_star : ℝ) (w : FactorySpace (2 ^ d) J₀) :
    permChartMatrix hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star (fun _ => 0) w =
      factoryBaseMat hJ₀ hJ Mbar εH εOcc nBar w.2.2 w.2.1 Q₀ := by
  unfold permChartMatrix factoryBaseMat
  dsimp only
  split_ifs with hcond
  · have hZ0 : asBlocks (jointSlot (2 ^ d) J₀ J hJ₀ hJ w.2.2)
        (chartTangent hl hJ₀ hJ w.2.2 (0 : HeadIdx4 h → ℂ)
          (unblocks (jointSlot (2 ^ d) J₀ J hJ₀ hJ w.2.2)
            (factoryBaseBlocks hJ₀ hJ Mbar εH εOcc nBar w.2.2 w.2.1 Q₀))) = 0 := by
      rw [chartTangent_zero]; ext p q; simp [asBlocks]
    rw [hZ0]
    congr 1
    ext p q
    simp only [chartBlocks, schurMul, projCurve, projTang, projCoeff, hsInner, Joint.rows,
      Joint.mass, Joint.gram, Matrix.of_apply, Matrix.add_apply, Matrix.zero_apply]
    split_ifs <;> simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply]
  · rfl

/-- Unconditional `chartCore` of `permChartMatrix` across ALL branches (`goodAdmitted ∧ chartEventE`,
failed chart admission, failed Haar/occupancy, and deterministic prefix). -/
theorem permChartMatrix_chartCore {lam : ℝ} (hl : 0 < lam) {d : ℕ} (hd : 1 ≤ d)
    {J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J) (hJ₀D : J₀ ∣ 2 ^ d) (hJD : J ∣ 2 ^ d)
    (Mbar εH εOcc : ℝ) (nBar : Fin J₀ × Fin J → ℝ)
    (Q₀ : Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ)
    {s h : ℕ} {A_star G_star C_Z : ℝ} (hA : 0 ≤ A_star) (hG : 0 ≤ G_star) (hCZ : 0 ≤ C_Z)
    (ξ : (Fin (2 ^ d) → ℝ) → HeadIdx4 h → ℂ)
    (w : FactorySpace (2 ^ d) J₀)
    (hξ : IsHermCyclic h (ξ w.1))
    (hnorm_ξ : hsNorm s (ξ w.1) ≤ chartFixedRadius A_star G_star)
    (hZ_bd : ∀ Q : Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ, Q.IsHermitian →
      ‖chartTangent hl hJ₀ hJ w.2.2 (ξ w.1) Q‖ ≤ C_Z * ‖Q‖ ^ 3 * hsNorm s (ξ w.1)) :
    chartCore (factorySlot hJ₀ hJ w)
      (permChartMatrix hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star ξ w) J
      ((factoryNormCeil Mbar
        (A_star * chartFixedRadius A_star G_star)
        (C_Z * (max (Mbar + 1) 3) ^ 3 * chartFixedRadius A_star G_star)) ^ 2) := by
  let sl := jointSlot (2 ^ d) J₀ J hJ₀ hJ w.2.2
  let Q_base := factoryBaseBlocks hJ₀ hJ Mbar εH εOcc nBar w.2.2 w.2.1 Q₀
  let Z_blk := asBlocks sl (chartTangent hl hJ₀ hJ w.2.2 (ξ w.1) (unblocks sl Q_base))
  let A_b := A_star * chartFixedRadius A_star G_star
  let Z_b := C_Z * (max (Mbar + 1) 3) ^ 3 * chartFixedRadius A_star G_star
  have hr_pos : 0 < chartFixedRadius A_star G_star := chartFixedRadius_pos A_star G_star
  have hAb_nn : 0 ≤ A_b := mul_nonneg hA hr_pos.le
  have hZb_nn : 0 ≤ Z_b := by dsimp only [Z_b]; positivity
  obtain ⟨hQcore, hQnorm⟩ := factoryBaseBlocks_core hd hJ₀ hJ Mbar εH εOcc nBar w.2.2 w.2.1 Q₀
  have hM0_nn : (0 : ℝ) ≤ max (Mbar + 1) 3 := le_trans (by norm_num) (le_max_right _ _)
  have hAlign : Aligned (rankEquiv sl) J :=
    jointSlot_aligned (Nat.two_pow_pos d) hJ₀ hJ hJ₀D hJD w.2.2
  refine ⟨hAlign, ?_⟩
  unfold permChartMatrix
  dsimp only
  split_ifs with hcond
  · change Joint.Core (asBlocks sl (unblocks sl (chartBlocks (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z_blk)))
      ((2 ^ d : ℕ) : ℝ) ((factoryNormCeil Mbar A_b Z_b) ^ 2)
    rw [asBlocks_unblocks]
    have hch := chartAdmitted_of_chartEventE hl hd hJ₀ hJ Mbar εH εOcc nBar Q₀ hA hG hCZ
      w.2.2 w.2.1 hcond.2 hξ hnorm_ξ hZ_bd
    rcases hch with ⟨hZherm, hZnorm, hAnorm, hCnorm⟩
    have hHerm := chartBlocks_isHermitian (FibreOf sl) ((2 ^ d : ℕ) : ℝ) hQcore.self_adjoint hZherm
    have hCenter := chartBlocks_center (FibreOf sl) hQcore Z_blk
    have hMass := chartBlocks_masses (FibreOf sl) hQcore Z_blk
    have hNorm := chartBlocks_opNorm_le (FibreOf sl) hM0_nn hAb_nn hZb_nn hQcore hQnorm hZnorm hAnorm hCnorm
    have hceil_eq : factoryNormCeil Mbar A_b Z_b =
        (3 / 2 : ℝ) * ((1 + A_b) * max (Mbar + 1) 3 + 2 * Z_b) := by
      simp [factoryNormCeil, max_eq_left hAb_nn, max_eq_left hZb_nn]
    rw [← hceil_eq] at hNorm
    exact ⟨hHerm, hQcore.dimension, hQcore.positive,
      pow_le_pow_left₀ (norm_nonneg _) hNorm 2, hCenter, hMass⟩
  · change Joint.Core (asBlocks sl (unblocks sl Q_base)) ((2 ^ d : ℕ) : ℝ) ((factoryNormCeil Mbar A_b Z_b) ^ 2)
    rw [asBlocks_unblocks]
    exact ⟨hQcore.self_adjoint, hQcore.dimension, hQcore.positive,
      hQcore.norm.trans (pow_le_pow_left₀ hM0_nn (factoryNormCeil_ge_base Mbar A_b Z_b) 2),
      hQcore.center, hQcore.masses⟩

/-- Measurability of `permChartMatrix` on `FactorySpace (2^d) J₀` for any measurable raw-dependent
profile map `ξ : (Fin (2^d) → ℝ) → HeadIdx4 h → ℂ`. -/
theorem permChartMatrix_measurable {lam : ℝ} (hl : 0 < lam) {d J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J)
    (Mbar εH εOcc : ℝ) (nBar : Fin J₀ × Fin J → ℝ)
    (Q₀ : Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ)
    (s h : ℕ) (A_star G_star : ℝ)
    (ξ : (Fin (2 ^ d) → ℝ) → HeadIdx4 h → ℂ) (hξ_meas : Measurable ξ) :
    Measurable (permChartMatrix hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star ξ) := by
  have hgood_meas : MeasurableSet {w : FactorySpace (2 ^ d) J₀ |
      goodAdmitted hJ₀ hJ Mbar εH εOcc nBar w.2.2 w.2.1 Q₀} := by
    have hdecomp : {w : FactorySpace (2 ^ d) J₀ |
          goodAdmitted hJ₀ hJ Mbar εH εOcc nBar w.2.2 w.2.1 Q₀} =
        ⋃ perm : Equiv.Perm (Fin (2 ^ d)),
          {w : FactorySpace (2 ^ d) J₀ | w.2.2 = perm} ∩
          {w : FactorySpace (2 ^ d) J₀ | goodAdmitted hJ₀ hJ Mbar εH εOcc nBar perm w.2.1 Q₀} := by
      ext w; simp
    rw [hdecomp]
    refine MeasurableSet.iUnion fun perm => MeasurableSet.inter
      ((measurable_snd.comp measurable_snd) (measurableSet_singleton perm)) ?_
    have hgood_perm : MeasurableSet {U₀ : Fin J₀ → Matrix.unitaryGroup (Fin (2 ^ d / J₀)) ℂ |
        goodAdmitted hJ₀ hJ Mbar εH εOcc nBar perm U₀ Q₀} := by
      have heq : {U₀ : Fin J₀ → Matrix.unitaryGroup (Fin (2 ^ d / J₀)) ℂ |
          goodAdmitted hJ₀ hJ Mbar εH εOcc nBar perm U₀ Q₀} =
          {U₀ | goodAdmitted hJ₀ hJ Mbar εH εOcc nBar perm U₀ Q₀ ∧
            chartRefAdmitted lam hJ₀ hJ Mbar εH εOcc 0 0 nBar Q₀ (fun _ _ _ _ _ => 0) perm U₀} := by
        ext U₀; simp only [Set.mem_setOf_eq, iff_self_and]
        intro _ X _
        have hz0 : asBlocks (jointSlot (2 ^ d) J₀ J hJ₀ hJ perm)
            (factoryTangent (fun _ _ _ _ _ => 0) X
              (unblocks (jointSlot (2 ^ d) J₀ J hJ₀ hJ perm)
                (factoryBaseBlocks hJ₀ hJ Mbar εH εOcc nBar perm U₀ Q₀))) = 0 := by
          ext p q
          simp only [asBlocks, Matrix.submatrix_apply, factoryTangent, physicalFourCycleGrad,
            Matrix.smul_apply, Matrix.sum_apply, Matrix.add_apply, Matrix.conjTranspose_apply,
            Matrix.zero_apply, smul_eq_mul]
          rw [Finset.sum_eq_zero (fun r _ => by fin_cases r <;> simp [cyclicShift4, tensorCubicTerm]), mul_zero]
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [hz0]; exact Matrix.isHermitian_zero
        · rw [hz0, norm_zero]
        · rw [hz0]
          have h0 : schurMulCLM (E := FibreOf (jointSlot (2 ^ d) J₀ J hJ₀ hJ perm))
              (projCoeff (FibreOf (jointSlot (2 ^ d) J₀ J hJ₀ hJ perm)) ((2 ^ d : ℕ) : ℝ)
                (factoryBaseBlocks hJ₀ hJ Mbar εH εOcc nBar perm U₀ Q₀) 0) = 0 := by
            ext1 A; ext p q
            simp only [schurMulCLM_apply, ContinuousLinearMap.zero_apply, schurMul, projCoeff, hsInner,
              Joint.rows, Matrix.of_apply, Matrix.zero_apply, Matrix.submatrix_apply, Matrix.trace,
              Matrix.diag_apply, Matrix.mul_apply]
            split_ifs <;> simp
          rw [h0, ContinuousLinearMap.opNorm_zero]
        · rw [hz0]
          have h0 : schurMulCLM (E := FibreOf (jointSlot (2 ^ d) J₀ J hJ₀ hJ perm))
              (fun u v => (projCurve (FibreOf (jointSlot (2 ^ d) J₀ J hJ₀ hJ perm)) ((2 ^ d : ℕ) : ℝ)
                (factoryBaseBlocks hJ₀ hJ Mbar εH εOcc nBar perm U₀ Q₀) 0 u v : ℂ)) = 0 := by
            ext1 A; ext p q
            simp only [schurMulCLM_apply, ContinuousLinearMap.zero_apply, schurMul, projCurve, projTang,
              projCoeff, hsInner, Joint.rows, Joint.mass, Joint.gram, Matrix.of_apply, Matrix.zero_apply,
              Matrix.submatrix_apply, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
            split_ifs <;> simp
          rw [h0, ContinuousLinearMap.opNorm_zero]; norm_num
      rw [heq]
      exact measurableSet_good_and_chartRefAdmitted lam hJ₀ hJ Mbar εH εOcc 0 0 nBar (fun _ _ _ _ _ => 0) Q₀ perm
    exact hgood_perm.preimage (measurable_fst.comp measurable_snd)
  have hE_meas := measurableSet_chartEventE hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star
  have hcond_meas : MeasurableSet {w : FactorySpace (2 ^ d) J₀ |
      goodAdmitted hJ₀ hJ Mbar εH εOcc nBar w.2.2 w.2.1 Q₀ ∧
      chartEventE hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star w.2.2 w.2.1} :=
    hgood_meas.inter hE_meas
  -- Show both branches are measurable by splitting over the finite type `Equiv.Perm (Fin (2^d))`
  have hpiece : ∀ f : FactorySpace (2 ^ d) J₀ → Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ,
      (∀ perm : Equiv.Perm (Fin (2 ^ d)),
        Measurable (fun w : FactorySpace (2 ^ d) J₀ => f (w.1, w.2.1, perm))) →
      Measurable f := fun f hf => by
    have hcont_entry : ∀ i j : Fin (2 ^ d), Measurable (fun w => f w i j) := fun i j => by
      have heq : (fun w : FactorySpace (2 ^ d) J₀ => f w i j) =
          fun w => ∑ perm : Equiv.Perm (Fin (2 ^ d)),
            Set.indicator {w' : FactorySpace (2 ^ d) J₀ | w'.2.2 = perm}
              (fun w' => f (w'.1, w'.2.1, perm) i j) w := by
        funext w
        rw [Finset.sum_eq_single w.2.2]
        · simp [Set.indicator_of_mem]
        · intro perm _ hne; exact Set.indicator_of_notMem (by simp [hne.symm]) _
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [heq]
      refine Finset.measurable_sum _ fun perm _ => Measurable.indicator ?_
        ((measurable_snd.comp measurable_snd) (measurableSet_singleton perm))
      exact ((continuous_apply j).comp (continuous_apply i)).measurable.comp (hf perm)
    let e : Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ ≃ₜ (Fin (2 ^ d) × Fin (2 ^ d) → ℂ) :=
      { toFun := fun A p => A p.1 p.2
        invFun := fun g => Matrix.of fun i j => g (i, j)
        left_inv := fun A => by ext i j; rfl
        right_inv := fun g => by ext ⟨i, j⟩; rfl
        continuous_toFun := continuous_pi fun p => (continuous_apply p.2).comp (continuous_apply p.1)
        continuous_invFun := continuous_pi fun i => continuous_pi fun j => continuous_apply (i, j) }
    exact e.symm.continuous.measurable.comp (measurable_pi_iff.mpr fun p => hcont_entry p.1 p.2)
  have hfm_all : ∀ perm : Equiv.Perm (Fin (2 ^ d)),
      Measurable (fun U₀ : Fin J₀ → Matrix.unitaryGroup (Fin (2 ^ d / J₀)) ℂ =>
        factoryBaseMat hJ₀ hJ Mbar εH εOcc nBar perm U₀ Q₀) := fun perm => by
    have h1 := factoryMatrix_measurable lam (d := d) hJ₀ hJ Mbar εH εOcc 0 0 nBar
      (κ := fun _ _ _ _ _ => 0) (fun _ _ _ _ => measurable_const) Q₀
    have heq : (fun U₀ : Fin J₀ → Matrix.unitaryGroup (Fin (2 ^ d / J₀)) ℂ =>
        factoryBaseMat hJ₀ hJ Mbar εH εOcc nBar perm U₀ Q₀) =
        fun U₀ => factoryMatrix lam hJ₀ hJ Mbar εH εOcc 0 0 nBar (fun _ _ _ _ _ => 0) Q₀ (0, U₀, perm) := by
      funext U₀
      unfold factoryMatrix factoryMatrixPerm factoryBaseMat
      dsimp only
      split_ifs with hc
      · congr 1
        have hz0 : asBlocks (jointSlot (2 ^ d) J₀ J hJ₀ hJ perm)
            (factoryTangent (fun _ _ _ _ _ => 0) 0
              (unblocks (jointSlot (2 ^ d) J₀ J hJ₀ hJ perm)
                (factoryBaseBlocks hJ₀ hJ Mbar εH εOcc nBar perm U₀ Q₀))) = 0 := by
          ext p q
          simp only [asBlocks, Matrix.submatrix_apply, factoryTangent, physicalFourCycleGrad,
            Matrix.smul_apply, Matrix.sum_apply, Matrix.add_apply, Matrix.conjTranspose_apply,
            Matrix.zero_apply, smul_eq_mul]
          rw [Finset.sum_eq_zero (fun r _ => by fin_cases r <;> simp [cyclicShift4, tensorCubicTerm]), mul_zero]
        rw [hz0]; ext p q
        simp only [chartBlocks, schurMul, projCurve, projTang, projCoeff, hsInner, Joint.rows,
          Joint.mass, Joint.gram, Matrix.of_apply, Matrix.add_apply, Matrix.zero_apply]
        split_ifs <;> simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply]
      · rfl
    rw [heq]
    exact h1.comp (measurable_const.prodMk (measurable_id.prodMk measurable_const))
  refine Measurable.ite hcond_meas (hpiece _ fun perm => ?_) (hpiece _ fun perm => ?_)
  · dsimp only
    let sl := jointSlot (2 ^ d) J₀ J hJ₀ hJ perm
    have hasb_cont : Continuous (asBlocks sl : Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ → _) := by
      rw [continuous_pi_iff]; intro p; rw [continuous_pi_iff]; intro q
      exact (continuous_apply (rankEquiv sl q)).comp (continuous_apply (rankEquiv sl p))
    have hQmat_cont : Continuous (fun Q : Matrix (Σ u, FibreOf sl u) (Σ u, FibreOf sl u) ℂ => unblocks sl Q) := by
      rw [continuous_pi_iff]; intro i; rw [continuous_pi_iff]; intro j
      exact (continuous_apply ((rankEquiv sl).symm j)).comp (continuous_apply ((rankEquiv sl).symm i))
    have hZ_cont : Continuous (fun p : (HeadIdx4 h → ℂ) × Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ =>
        asBlocks sl (chartTangent hl hJ₀ hJ perm p.1 p.2)) := by
      refine hasb_cont.comp ?_
      rw [continuous_pi_iff]; intro i; rw [continuous_pi_iff]; intro l
      simp only [chartTangent, physicalFourCycleGrad, Matrix.smul_apply, Matrix.sum_apply,
        Matrix.add_apply, Matrix.conjTranspose_apply, tensorCubicTerm, Matrix.of_apply]
      have hM : ∀ a b : Fin (2 ^ d), Continuous (fun p : (HeadIdx4 h → ℂ) × Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ =>
          p.2 a b) := fun a b =>
        (continuous_apply b).comp ((continuous_apply a).comp continuous_snd)
      have hκ : ∀ (r : Fin 4) (a b c e : Fin (2 ^ d)),
          Continuous (fun p : (HeadIdx4 h → ℂ) × Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ =>
            cyclicShift4 (chartProfileTensor hl hJ₀ hJ perm p.1) r a b c e) := fun r a b c e => by
        fin_cases r <;> simp only [cyclicShift4, chartProfileTensor, physicalEdgeTensor, profileVal] <;>
          exact continuous_const.mul (continuous_finset_sum _ fun m _ =>
            ((continuous_apply m).comp continuous_fst).mul continuous_const)
      refine continuous_const.mul (continuous_finset_sum _ fun r _ => Continuous.add ?_ ?_)
      · refine continuous_finset_sum _ fun j _ => continuous_finset_sum _ fun k _ =>
          (((hκ r i j k l).mul (hM i j)).mul (hM j k)).mul (hM k l)
      · refine continuous_star.comp (continuous_finset_sum _ fun j _ => continuous_finset_sum _ fun k _ =>
          (((hκ r l j k i).mul (hM l j)).mul (hM j k)).mul (hM k i))
    have hchart_cont : Continuous (fun pq : Matrix (Σ u, FibreOf sl u) (Σ u, FibreOf sl u) ℂ ×
          Matrix (Σ u, FibreOf sl u) (Σ u, FibreOf sl u) ℂ =>
        unblocks sl (chartBlocks (FibreOf sl) ((2 ^ d : ℕ) : ℝ) pq.1 pq.2)) := by
      have hFst_entry : ∀ (a b : Σ u, FibreOf sl u),
          Continuous (fun pq : Matrix (Σ u, FibreOf sl u) (Σ u, FibreOf sl u) ℂ ×
            Matrix (Σ u, FibreOf sl u) (Σ u, FibreOf sl u) ℂ => pq.1 a b) :=
        fun a b => (continuous_apply b).comp ((continuous_apply a).comp continuous_fst)
      have hSnd_entry : ∀ (a b : Σ u, FibreOf sl u),
          Continuous (fun pq : Matrix (Σ u, FibreOf sl u) (Σ u, FibreOf sl u) ℂ ×
            Matrix (Σ u, FibreOf sl u) (Σ u, FibreOf sl u) ℂ => pq.2 a b) :=
        fun a b => (continuous_apply b).comp ((continuous_apply a).comp continuous_snd)
      refine hQmat_cont.comp ?_
      rw [continuous_pi_iff]; intro p; rw [continuous_pi_iff]; intro q
      simp only [chartBlocks, schurMul, Matrix.of_apply, Matrix.add_apply]
      have hpc : Continuous (fun pq : Matrix (Σ u, FibreOf sl u) (Σ u, FibreOf sl u) ℂ ×
            Matrix (Σ u, FibreOf sl u) (Σ u, FibreOf sl u) ℂ =>
          projCoeff (FibreOf sl) ((2 ^ d : ℕ) : ℝ) pq.1 pq.2 p.1 q.1) := by
        simp only [projCoeff]
        by_cases hcond : p.1 ≠ q.1 ∧ 0 < prescribedMass (FibreOf sl) ((2 ^ d : ℕ) : ℝ) p.1 q.1
        · simp_rw [if_pos hcond]
          refine Continuous.div_const ?_ _
          unfold hsInner
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
            Joint.rows, Matrix.submatrix_apply]
          exact continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ =>
            (continuous_star.comp (hFst_entry ⟨p.1, j⟩ ⟨q.1, i⟩)).mul (hSnd_entry ⟨p.1, j⟩ ⟨q.1, i⟩)
        · simp_rw [if_neg hcond]; exact continuous_const
      have hpt : ∀ p' q' : Σ u, FibreOf sl u,
          Continuous (fun pq : Matrix (Σ u, FibreOf sl u) (Σ u, FibreOf sl u) ℂ ×
            Matrix (Σ u, FibreOf sl u) (Σ u, FibreOf sl u) ℂ =>
            projTang (FibreOf sl) ((2 ^ d : ℕ) : ℝ) pq.1 pq.2 p' q') := fun p' q' => by
        simp only [projTang, Matrix.of_apply]
        by_cases hcond : p'.1 ≠ q'.1 ∧ 0 < prescribedMass (FibreOf sl) ((2 ^ d : ℕ) : ℝ) p'.1 q'.1
        · simp_rw [if_pos hcond]
          have hpc' : Continuous (fun pq : Matrix (Σ u, FibreOf sl u) (Σ u, FibreOf sl u) ℂ ×
                Matrix (Σ u, FibreOf sl u) (Σ u, FibreOf sl u) ℂ =>
              projCoeff (FibreOf sl) ((2 ^ d : ℕ) : ℝ) pq.1 pq.2 p'.1 q'.1) := by
            simp only [projCoeff]
            simp_rw [if_pos hcond]
            refine Continuous.div_const ?_ _
            unfold hsInner
            simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
              Joint.rows, Matrix.submatrix_apply]
            exact continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ =>
              (continuous_star.comp (hFst_entry ⟨p'.1, j⟩ ⟨q'.1, i⟩)).mul (hSnd_entry ⟨p'.1, j⟩ ⟨q'.1, i⟩)
          exact (hSnd_entry p' q').sub (hpc'.mul (hFst_entry p' q'))
        · simp_rw [if_neg hcond]; exact continuous_const
      have hcurve : Continuous (fun pq : Matrix (Σ u, FibreOf sl u) (Σ u, FibreOf sl u) ℂ ×
            Matrix (Σ u, FibreOf sl u) (Σ u, FibreOf sl u) ℂ =>
          projCurve (FibreOf sl) ((2 ^ d : ℕ) : ℝ) pq.1 pq.2 p.1 q.1) := by
        simp only [projCurve]
        by_cases hcond : p.1 ≠ q.1 ∧ 0 < prescribedMass (FibreOf sl) ((2 ^ d : ℕ) : ℝ) p.1 q.1
        · simp_rw [if_pos hcond]
          refine Continuous.div_const ?_ _
          simp only [Joint.mass, Joint.gram, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
            Matrix.conjTranspose_apply, Joint.rows, Matrix.submatrix_apply, Complex.re_sum]
          exact continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ =>
            Complex.continuous_re.comp ((hpt ⟨p.1, i⟩ ⟨q.1, j⟩).mul (continuous_star.comp (hpt ⟨p.1, i⟩ ⟨q.1, j⟩)))
        · simp_rw [if_neg hcond]; exact continuous_const
      refine Continuous.mul ?_ ((hFst_entry p q).add (hpt p q))
      exact Complex.continuous_ofReal.comp
        ((Real.continuous_sqrt.comp (continuous_const.add hcurve)).inv₀ fun pq =>
          (Real.sqrt_pos.mpr (show 0 < 1 + projCurve (FibreOf sl) ((2 ^ d : ℕ) : ℝ) pq.1 pq.2 p.1 q.1 by
            linarith [projCurve_nonneg (FibreOf sl) ((2 ^ d : ℕ) : ℝ) pq.1 pq.2 p.1 q.1])).ne')
    have hfull_cont := hchart_cont.comp ((hasb_cont.comp continuous_snd).prodMk hZ_cont)
    have hrew : (fun w : FactorySpace (2 ^ d) J₀ =>
          unblocks sl (chartBlocks (FibreOf sl) ((2 ^ d : ℕ) : ℝ)
            (factoryBaseBlocks hJ₀ hJ Mbar εH εOcc nBar perm w.2.1 Q₀)
            (asBlocks sl (chartTangent hl hJ₀ hJ perm (ξ w.1)
              (unblocks sl (factoryBaseBlocks hJ₀ hJ Mbar εH εOcc nBar perm w.2.1 Q₀)))))) =
        (fun pq : Matrix (Σ u, FibreOf sl u) (Σ u, FibreOf sl u) ℂ ×
            Matrix (Σ u, FibreOf sl u) (Σ u, FibreOf sl u) ℂ =>
          unblocks sl (chartBlocks (FibreOf sl) ((2 ^ d : ℕ) : ℝ) pq.1 pq.2)) ∘
        (fun p : (HeadIdx4 h → ℂ) × Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ =>
          (asBlocks sl p.2, asBlocks sl (chartTangent hl hJ₀ hJ perm p.1 p.2))) ∘
        (fun w : FactorySpace (2 ^ d) J₀ =>
          (ξ w.1, factoryBaseMat hJ₀ hJ Mbar εH εOcc nBar perm w.2.1 Q₀)) := by
      funext w
      simp only [Function.comp_apply, factoryBaseMat, asBlocks_unblocks, sl]
    rw [hrew]
    exact hfull_cont.measurable.comp
      ((hξ_meas.comp measurable_fst).prodMk ((hfm_all perm).comp (measurable_fst.comp measurable_snd)))
  · dsimp only
    exact (hfm_all perm).comp (measurable_fst.comp measurable_snd)

/-- **Direct WIDTH Return for the All-`D` Permanently Switched Chart (`permChartMatrix`):**
passes `effFactoryMeasure`, `effStages`, and `permChartMatrix` directly into
`physical_gram_width_return` and `physical_gram_width_posterior`, preserving both the all-`D`
deterministic prefix (`J₀ = J = 1`, `θ = 1`, `sylvesterRef` on `¬ prefixReady`) and the
`(perm, U₀)`-permanent chart switch without dropping either branch. -/
theorem permChart_physical_gram_width_return {lam b₀ c : ℝ} (hl : 0 < lam) (h₀ : 0 < b₀) (hc : 0 < c)
    (bey : BohrBeyRigidity.BeyTheorem24) (L : ComplexLaboratory lam)
    (p : Tags) (hΦ : 0 < p.Φ) (hΩ : 0 < p.Ω)
    (h₁ : ContDiff ℝ 2 p.χ₁) (h₂ : ContDiff ℝ 2 p.χ₂)
    (hA₀ : 0 < leadingOne hl p)
    {N : Type*} [MeasurableSpace N] (w : Kernel ℝ N) (l : N → ℕ → ℝ)
    (nc : ResCollarSpec b₀ N l)
    (hm : Measurable l)
    (hvol : ∀ len, b₀ ≤ len → w len univ = ENNReal.ofReal (wpVolume len))
    (hg : ∀ len, b₀ ≤ len → ∀ᵐ X ∂w len, (∀ j, b₀ ≤ l X j) → marked b₀ len (l X))
    (hN1 : ∀ i, 1 ≤ L.N i)
    {s : ℕ} (hs : 2 ≤ s) (hSeq : ℕ → ℕ)
    {A_star G_star : ℝ} (hA : 0 ≤ A_star) (hG : 0 ≤ G_star)
    (ξ : ∀ i, (Fin (2 ^ L.N i) → ℝ) → HeadIdx4 (hSeq i) → ℂ)
    (hξ_meas : ∀ i, Measurable (ξ i))
    (hξ_hc : ∀ i X, IsHermCyclic (hSeq i) (ξ i X))
    (hξ_rad : ∀ i X, hsNorm s (ξ i X) ≤ chartFixedRadius A_star G_star) :
    let μ : ∀ i, Measure (FactorySpace (2 ^ L.N i) (effJ0 hl c L i)) := effFactoryMeasure hl c L
    let raw : ∀ i, FactorySpace (2 ^ L.N i) (effJ0 hl c L i) → Fin (2 ^ L.N i) → ℝ := fun _ => factoryRaw
    let slotFn : ∀ i, FactorySpace (2 ^ L.N i) (effJ0 hl c L i) →
        Fin (2 ^ L.N i) → Fin (effJ0 hl c L i) × Fin (effJ hl c L i) :=
      fun i => factorySlot (effJ0_pos hl c L i) (effJ_pos hl c L i)
    let q0 : ∀ i, FactorySpace (2 ^ L.N i) (effJ0 hl c L i) →
        Matrix (Fin (2 ^ L.N i)) (Fin (2 ^ L.N i)) ℂ :=
      fun i => permChartMatrix hl (effJ0_pos hl c L i) (effJ_pos hl c L i)
        (selectedMbar lam) (factoryHaarTol L.N i) (factoryOccTol L.N i)
        (effMeanCount hl c L i) (effQ0 hl c L i) s (hSeq i) A_star G_star (ξ i)
    Tendsto (fun i => ((2 ^ L.N i : ℕ) : ℝ) *
      (avgFirst hl h₀ p (physicalSourcePoly lam b₀ hl w l nc) (μ i)
          (torusSpectrum hl b₀ (wpProfile w l b₀) (2 ^ L.N i)) (raw i) (slotFn i) (q0 i) -
        leadingOne hl p)) atTop (𝓝 0) ∧
    Tendsto (fun i => ((2 ^ L.N i : ℕ) : ℝ) *
      (avgSecond hl h₀ p (physicalSourcePoly lam b₀ hl w l nc) (μ i)
          (torusSpectrum hl b₀ (wpProfile w l b₀) (2 ^ L.N i)) (raw i) (slotFn i) (q0 i) -
        leadingTwo hl p) -
      avgTrace p (μ i) (torusSpectrum hl b₀ (wpProfile w l b₀) (2 ^ L.N i)) lam
        (raw i) (slotFn i) (q0 i)) atTop (𝓝 0) ∧
    (∀ᶠ i in atTop,
      0 < avgFirst hl h₀ p (physicalSourcePoly lam b₀ hl w l nc) (μ i)
        (torusSpectrum hl b₀ (wpProfile w l b₀) (2 ^ L.N i)) (raw i) (slotFn i) (q0 i)) ∧
    Tendsto (fun i => ((2 ^ L.N i : ℕ) : ℝ) *
      (avgSecond hl h₀ p (physicalSourcePoly lam b₀ hl w l nc) (μ i)
          (torusSpectrum hl b₀ (wpProfile w l b₀) (2 ^ L.N i)) (raw i) (slotFn i) (q0 i) /
        avgFirst hl h₀ p (physicalSourcePoly lam b₀ hl w l nc) (μ i)
          (torusSpectrum hl b₀ (wpProfile w l b₀) (2 ^ L.N i)) (raw i) (slotFn i) (q0 i) -
        leadingTwo hl p / leadingOne hl p) -
      avgTrace p (μ i) (torusSpectrum hl b₀ (wpProfile w l b₀) (2 ^ L.N i)) lam
          (raw i) (slotFn i) (q0 i) / leadingOne hl p) atTop (𝓝 0) := by
  obtain ⟨C_Z, hCZ_pos, hCZ⟩ := chartTangent_head_uniform_opNorm_bounds hl hs
  let M_ceil := (factoryNormCeil (selectedMbar lam)
    (A_star * chartFixedRadius A_star G_star)
    (C_Z * (max (selectedMbar lam + 1) 3) ^ 3 * chartFixedRadius A_star G_star)) ^ 2
  haveI : ∀ i, IsProbabilityMeasure (effFactoryMeasure hl c L i) :=
    fun i => effFactoryMeasure_isProbability hl c L (hN1 i)
  have hD_top : Tendsto (fun i => (2 ^ L.N i : ℕ)) atTop atTop := by
    simpa [Quenched.dimension] using (Quenched.increasing L.size).tendsto_atTop
  have hraw : ∀ i, MeasurePreserving (factoryRaw (D := 2 ^ L.N i) (J₀ := effJ0 hl c L i))
      (effFactoryMeasure hl c L i) (WallInverse.law lam (2 ^ L.N i)) := fun i =>
    factoryRaw_measurePreserving lam
      (physicalInterchangeRate_nonneg (effTau hl c L i) (physicalSwapRates lam (effB hl c L i) (2 ^ L.N i)))
      (physicalSwapRates lam (effB hl c L i) (2 ^ L.N i))
  have hs_meas : ∀ i, Measurable (factorySlot (D := 2 ^ L.N i) (effJ0_pos hl c L i) (effJ_pos hl c L i)) :=
    fun i => factorySlot_measurable _ _
  have hq_meas : ∀ i, Measurable (permChartMatrix hl (effJ0_pos hl c L i) (effJ_pos hl c L i)
      (selectedMbar lam) (factoryHaarTol L.N i) (factoryOccTol L.N i)
      (effMeanCount hl c L i) (effQ0 hl c L i) s (hSeq i) A_star G_star (ξ i)) := fun i =>
    permChartMatrix_measurable hl _ _ _ _ _ _ _ _ _ _ _ (ξ i) (hξ_meas i)
  have hQ : ∀ᶠ i in atTop, ∀ᵐ ω ∂effFactoryMeasure hl c L i,
      chartCore (factorySlot (effJ0_pos hl c L i) (effJ_pos hl c L i) ω)
        (permChartMatrix hl (effJ0_pos hl c L i) (effJ_pos hl c L i)
          (selectedMbar lam) (factoryHaarTol L.N i) (factoryOccTol L.N i)
          (effMeanCount hl c L i) (effQ0 hl c L i) s (hSeq i) A_star G_star (ξ i) ω)
        (effJ hl c L i) M_ceil :=
    Eventually.of_forall fun i => Eventually.of_forall fun ω =>
      permChartMatrix_chartCore hl (hN1 i) (effJ0_pos hl c L i) (effJ_pos hl c L i)
        (effJ0_dvd hl c L i) (effJ_dvd hl c L i)
        (selectedMbar lam) (factoryHaarTol L.N i) (factoryOccTol L.N i)
        (effMeanCount hl c L i) (effQ0 hl c L i) hA hG hCZ_pos.le (ξ i) ω
        (hξ_hc i ω.1) (hξ_rad i ω.1)
        (fun Q hQh => (hCZ (effJ0_pos hl c L i) (effJ_pos hl c L i) ω.2.2 (hξ_hc i ω.1)).1 hQh)
  have hret := physical_gram_width_return (M := M_ceil) hl h₀ hc bey p hΦ hΩ h₁ h₂ w l nc hm hvol hg
    hD_top (effStages hl hc L) (effFactoryMeasure hl c L) (fun _ => factoryRaw) hraw
    (fun i => factorySlot (effJ0_pos hl c L i) (effJ_pos hl c L i)) hs_meas
    (fun i => permChartMatrix hl (effJ0_pos hl c L i) (effJ_pos hl c L i)
      (selectedMbar lam) (factoryHaarTol L.N i) (factoryOccTol L.N i)
      (effMeanCount hl c L i) (effQ0 hl c L i) s (hSeq i) A_star G_star (ξ i))
    hq_meas hQ
  have hpost := physical_gram_width_posterior (M := M_ceil) hl h₀ hc bey p hΦ hΩ h₁ h₂ hA₀ w l nc hm hvol hg
    hD_top (effStages hl hc L) (effFactoryMeasure hl c L) (fun _ => factoryRaw) hraw
    (fun i => factorySlot (effJ0_pos hl c L i) (effJ_pos hl c L i)) hs_meas
    (fun i => permChartMatrix hl (effJ0_pos hl c L i) (effJ_pos hl c L i)
      (selectedMbar lam) (factoryHaarTol L.N i) (factoryOccTol L.N i)
      (effMeanCount hl c L i) (effQ0 hl c L i) s (hSeq i) A_star G_star (ξ i))
    hq_meas hQ
  exact ⟨hret.1, hret.2.1, hpost.1, hpost.2⟩

end PermanentChart

end SixBirdsBH.Replica.Gravitational.WallChart
