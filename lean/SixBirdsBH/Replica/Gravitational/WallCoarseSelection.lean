import SixBirdsBH.Replica.Gravitational.WallCoarseReference

/-!
# M4B.1 Coarse Selection: `J₀`-Uniform Rescaled Geodesic Stability, Degree-12 Coarse Census, Slow Schedule, Sylvester Prefix, and Physical Good-Branch Probability

Completes M4B.1 on top of `WallCoarseReference`:
1. **`J₀`-uniform rescaled geodesic recursion (`rescaledGeodesicMean`):** multiplies the M4B.2
   Schwinger–Dyson geodesic recurrence by `J₀` so split terms carry coefficient `1` instead of `J₀`,
   combined with `‖J₀ · coarseMoment Q₀ αs‖ ≤ M^{|αs|}` (retaining one rank-`n₀` coarse projector),
   yielding stability constants `rescaledGeodesicBound M k` and `rescaledGeodesicStabBound M k`
   uniform in `J₀`.
2. **Full degree-12 coarse-algebra census (`coarseCumulant`, `RootedCactus`, `cactusArrayVal`,
   `coarseArrayDiscrepancy`):** implements the exact `A_{J₀}`-valued noncrossing (NC) conditional
   cumulant recursion through degree 12 (retaining all genuine coarse covariance terms at orders
   8–12), full normalized density arrays with every explicit normalized equality factor
   `J₀ · 1_{α_i = α_j}` (`p_α = 1 / J₀`), and projective entry-sum norm contractive under any
   repeated-middle restriction.
3. **Coarse stage selection, weak `H^{-s}` (`s = 37 > 36`) cactus error, mesh width, slow schedule,
   and flatness:** proves fixed-stage eventual admission, largest-stage selection `selectedStage → ∞`
   with `J₀ ≤ log D`, `q`-Hermite weak negative-Sobolev error with finite-advice truncation and
   conditional-expectation vanishing, `d₀ ≤ C_w J₀^{-2/3}`, `J₀ d₀² ≤ C_w² J₀^{-1/3}`,
   `ε_total → 0`, and `θ_D^{-R} ε_total → 0` for every fixed `R : ℕ`.
4. **Deterministic Sylvester prefix (`sylvesterRef`) and total preparation parameters:** keeps the
   deterministic prefix `J₀ = J = 1`, `θ = 1`, `Q₀ = √(1 - D⁻²) H_D` strictly separate from random
   bad-table fallback.
5. **Terminal M4B.1 physical probability theorem (`physical_goodAdmitted_compl_superpoly`):**
   combines M4A's `physical_occAdmitted_compl_superpoly` and M4B.2's `haarAdmitted_compl_superpoly`
   via Tonelli/Fubini on the literal M3 product measure `factoryMeasure` to prove
   `∀ r : ℕ, D_i^r · Pr(¬ goodAdmitted) → 0`, and records compatibility of `cOriginal` with
   `RowLawCooling.recorded` and `RowLawCooling.populations`.
-/

noncomputable section

open Matrix Filter MeasureTheory Set Real ProbabilityTheory
open scoped ENNReal NNReal Topology BigOperators ComplexConjugate Matrix.Norms.L2Operator
open SixBirdsQGGR
open SixBirdsBH.Closure.Approximate.MeckesConcentration
open SixBirdsBH.Closure.Approximate.SelectedEarlyEstimate
open SixBirdsBH.Evaporation
open SixBirdsBH.Replica
open SixBirdsBH.Replica.Scrambling
open SixBirdsBH.Replica.Gravitational
open SixBirdsBH.Replica.Gravitational.Fermion
open SixBirdsBH.Replica.Gravitational.Quenched
open SixBirdsBH.Replica.Gravitational.Pinch
open SixBirdsBH.Replica.Gravitational.SourceLimit
open SixBirdsBH.Replica.Gravitational.SoftClock
open SixBirdsBH.Replica.Gravitational.TwinRecord
open SixBirdsBH.Replica.Gravitational.HardRecord
open SixBirdsBH.Replica.Gravitational.MarkedLimit
open SixBirdsBH.Replica.Gravitational.MarkedLimit.Edited
open SixBirdsBH.Replica.Gravitational.WallInverse
open SixBirdsBH.Replica.Gravitational.WallFactory
open ThermalUV BohrBeyRigidity
open BohrSpectralQuantiles BohrBeyEquilibrium BohrThermalEmissionContinuumReturn

namespace SixBirdsBH.Replica.Gravitational.WallCoarse

set_option maxHeartbeats 900000

local instance {I : Type*} : MeasurableSpace (Matrix I I ℂ) := borel _
local instance {I : Type*} : BorelSpace (Matrix I I ℂ) := ⟨rfl⟩
local instance {I : Type*} [Fintype I] [DecidableEq I] :
    CompactSpace (Matrix.unitaryGroup I ℂ) := matrixUnitary_compact
local instance {I : Type*} [Fintype I] [DecidableEq I] :
    IsProbabilityMeasure (frameHaar (I := I)) := isProbabilityMeasure_frameHaar
local instance {D : ℕ} : MeasurableSpace (Equiv.Perm (Fin D)) := ⊤
local instance {D : ℕ} : MeasurableSingletonClass (Equiv.Perm (Fin D)) := ⟨fun _ => trivial⟩
local instance : Fact (0 < (2 * Real.pi : ℝ)) := ⟨by positivity⟩

private theorem pow_two_dvd_dim {k n : ℕ} (hle : 2 ^ k ≤ Quenched.dim n) :
    2 ^ k ∣ Quenched.dim n := by
  rw [Quenched.dimension] at hle ⊢
  exact pow_two_dvd_of_le hle

/-! ### Section 1: `J₀`-uniform rescaled geodesic recursion and stability -/

section RescaledGeodesic

/-- Retaining one rank-`n₀` coarse projector inside the trace yields the sharp `J₀`-scaled
coarse moment bound `‖J₀ · coarseMoment hJ₀D Q₀ αs‖ ≤ M^{|αs|}` for every nonempty word `αs`. -/
theorem coarseMoment_rescaled_norm_le {D J₀ : ℕ} (hD : 0 < D) (hJ₀ : 0 < J₀) (hJ₀D : J₀ ∣ D)
    {Q₀ : CMatrix (Fin D) (Fin D)} {M : ℝ} (hM : 0 ≤ M) (hQ : ‖Q₀‖ ≤ M)
    {αs : List (Fin J₀)} (hne : αs ≠ []) :
    ‖(J₀ : ℂ) * coarseMoment hJ₀D Q₀ αs‖ ≤ M ^ αs.length := by
  cases αs with
  | nil => exact (hne rfl).elim
  | cons α rest =>
    have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
    have hJ₀pos : (0 : ℝ) < (J₀ : ℝ) := Nat.cast_pos.mpr hJ₀
    have hn₀_pos : 0 < D / J₀ := Nat.div_pos (Nat.le_of_dvd hD hJ₀D) hJ₀
    have hD_eq : J₀ * (D / J₀) = D := Nat.mul_div_cancel' hJ₀D
    let B : CMatrix (Fin D) (Fin D) := Q₀ * listWordProd Q₀ (rest.map (oldBlockProj hJ₀D))
    have hB_norm : ‖B‖ ≤ M ^ (rest.length + 1) := by
      have hrest : ‖listWordProd Q₀ (rest.map (oldBlockProj hJ₀D))‖ ≤ M ^ rest.length := by
        clear hne B
        induction rest with
        | nil =>
          simp only [List.map_nil, listWordProd, List.length_nil, pow_zero]
          exact SixBirdsBH.Replica.Scrambling.matrix_unitary_norm_le_one (1 : Matrix.unitaryGroup (Fin D) ℂ)
        | cons β tl ih =>
          simp only [List.map_cons, listWordProd, List.length_cons, pow_succ']
          have h1 : ‖oldBlockProj hJ₀D β * Q₀‖ ≤ M := by
            refine (Matrix.l2_opNorm_mul _ _).trans ?_
            simpa using mul_le_mul (oldBlockProj_opNorm_le hJ₀D β) hQ (norm_nonneg _) zero_le_one
          exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul h1 ih (norm_nonneg _) hM)
      rw [pow_succ']
      exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul hQ hrest (norm_nonneg _) hM)
    have hdiag_le (p : Fin D) : ‖B p p‖ ≤ ‖B‖ := by
      have h1 := SourceLimit.col_sum B p
      have h2 : ‖B p p‖ ^ 2 ≤ ∑ i : Fin D, ‖B i p‖ ^ 2 :=
        Finset.single_le_sum (fun i _ => sq_nonneg ‖B i p‖) (Finset.mem_univ p)
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (h2.trans h1)
    have hprod_eq : listWordProd Q₀ ((α :: rest).map (oldBlockProj hJ₀D)) =
        oldBlockProj hJ₀D α * B := by
      simp [listWordProd, B, Matrix.mul_assoc]
    have htr_le : ‖(oldBlockProj hJ₀D α * B).trace‖ ≤ ((D / J₀ : ℕ) : ℝ) * ‖B‖ := by
      rw [Matrix.trace]
      calc ‖∑ p : Fin D, (oldBlockProj hJ₀D α * B) p p‖
          = ‖∑ q : Fin J₀ × Fin (D / J₀),
              (oldBlockProj hJ₀D α * B) (coarseEquiv hJ₀D q) (coarseEquiv hJ₀D q)‖ := by
            rw [← (coarseEquiv hJ₀D).sum_comp fun p => (oldBlockProj hJ₀D α * B) p p]
        _ = ‖∑ r : Fin (D / J₀), B (coarseEquiv hJ₀D (α, r)) (coarseEquiv hJ₀D (α, r))‖ := by
            congr 1
            rw [Fintype.sum_prod_type, Finset.sum_eq_single α]
            · refine Finset.sum_congr rfl fun r _ => ?_
              simp [oldBlockProj, Matrix.diagonal_mul]
            · intro γ _ hγ
              refine Finset.sum_eq_zero fun r _ => ?_
              simp [oldBlockProj, Matrix.diagonal_mul, hγ]
            · intro hα; exact (hα (Finset.mem_univ _)).elim
        _ ≤ ∑ r : Fin (D / J₀), ‖B (coarseEquiv hJ₀D (α, r)) (coarseEquiv hJ₀D (α, r))‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _r : Fin (D / J₀), ‖B‖ := Finset.sum_le_sum fun r _ => hdiag_le _
        _ = ((D / J₀ : ℕ) : ℝ) * ‖B‖ := by simp
    unfold coarseMoment
    rw [hprod_eq, ← mul_assoc, norm_mul, norm_mul, Complex.norm_natCast, norm_inv,
      Complex.norm_natCast]
    have hratio : (J₀ : ℝ) * (D : ℝ)⁻¹ * ((D / J₀ : ℕ) : ℝ) = 1 := by
      have hDR : (J₀ : ℝ) * ((D / J₀ : ℕ) : ℝ) = (D : ℝ) := by exact_mod_cast hD_eq
      field_simp [hDpos.ne']
      linarith
    calc (J₀ : ℝ) * (D : ℝ)⁻¹ * ‖(oldBlockProj hJ₀D α * B).trace‖
        ≤ (J₀ : ℝ) * (D : ℝ)⁻¹ * (((D / J₀ : ℕ) : ℝ) * ‖B‖) :=
          mul_le_mul_of_nonneg_left htr_le (by positivity)
      _ = ((J₀ : ℝ) * (D : ℝ)⁻¹ * ((D / J₀ : ℕ) : ℝ)) * ‖B‖ := by ring
      _ = ‖B‖ := by rw [hratio, one_mul]
      _ ≤ M ^ (rest.length + 1) := hB_norm

/-- Same sharp `J₀`-scaled bound for `nativeCoarseMoment` on every dyadic resolution `J₀ = 2^k`. -/
theorem nativeCoarseMoment_rescaled_norm_le {l : ℝ} (h : 0 < l) (k : ℕ)
    {αs : List (Fin (2 ^ k))} (hne : αs ≠ []) :
    ‖((2 ^ k : ℕ) : ℂ) * nativeCoarseMoment h (Nat.two_pow_pos k) αs‖ ≤
      (recRefCeiling l) ^ αs.length := by
  let L₀ := cOriginal h
  have hlim := coarseMoment_recRef_tendsto h L₀ (Nat.two_pow_pos k) αs
  have hD_top := (Quenched.increasing L₀.size).tendsto_atTop
  have hQ_pos : 0 < recRefCeiling l := recRefCeiling_pos h
  by_contra hgt
  push_neg at hgt
  set ε : ℝ := ‖((2 ^ k : ℕ) : ℂ) * nativeCoarseMoment h (Nat.two_pow_pos k) αs‖ -
      (recRefCeiling l) ^ αs.length
  have hε : 0 < ε := sub_pos.mpr hgt
  have hJ₀p : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by positivity
  have hev := (hlim (ε / ((2 ^ k : ℕ) : ℝ)) (by positivity)).and
    (hD_top.eventually (eventually_ge_atTop (2 ^ k)))
  obtain ⟨j, hj_lim, hj_ge⟩ := hev.exists
  have hdiv : 2 ^ k ∣ Quenched.dim (L₀.N j) := pow_two_dvd_dim hj_ge
  have h1 := hj_lim hdiv
  have hD : 0 < Quenched.dim (L₀.N j) := by simp
  have hbd := coarseMoment_rescaled_norm_le hD (Nat.two_pow_pos k) hdiv hQ_pos.le
    (recRef_opNorm_le h (slot L₀.cfrozen.toFrozen j)) hne
  have hdiff : ‖((2 ^ k : ℕ) : ℂ) * nativeCoarseMoment h (Nat.two_pow_pos k) αs -
      ((2 ^ k : ℕ) : ℂ) * coarseMoment hdiv (recRef l (slot L₀.cfrozen.toFrozen j)) αs‖ < ε := by
    rw [← mul_sub, norm_mul, Complex.norm_natCast, norm_sub_rev]
    calc ((2 ^ k : ℕ) : ℝ) * ‖coarseMoment hdiv (recRef l (slot L₀.cfrozen.toFrozen j)) αs -
            nativeCoarseMoment h (Nat.two_pow_pos k) αs‖
        < ((2 ^ k : ℕ) : ℝ) * (ε / ((2 ^ k : ℕ) : ℝ)) :=
          mul_lt_mul_of_pos_left h1 hJ₀p
      _ = ε := mul_div_cancel₀ ε hJ₀p.ne'
  have htri : ‖((2 ^ k : ℕ) : ℂ) * nativeCoarseMoment h (Nat.two_pow_pos k) αs‖ ≤
      ‖((2 ^ k : ℕ) : ℂ) * nativeCoarseMoment h (Nat.two_pow_pos k) αs -
        ((2 ^ k : ℕ) : ℂ) * coarseMoment hdiv (recRef l (slot L₀.cfrozen.toFrozen j)) αs‖ +
      ‖((2 ^ k : ℕ) : ℂ) * coarseMoment hdiv (recRef l (slot L₀.cfrozen.toFrozen j)) αs‖ := by
    simpa using norm_add_le
      (((2 ^ k : ℕ) : ℂ) * nativeCoarseMoment h (Nat.two_pow_pos k) αs -
        ((2 ^ k : ℕ) : ℂ) * coarseMoment hdiv (recRef l (slot L₀.cfrozen.toFrozen j)) αs)
      (((2 ^ k : ℕ) : ℂ) * coarseMoment hdiv (recRef l (slot L₀.cfrozen.toFrozen j)) αs)
  linarith

/-- `J₀`-free rescaled geodesic recursion `gHat = J₀ · geodesicWordMean` with input `mHat = J₀ · m`.
Multiplying the M4B.2 recurrence by `J₀` converts every `J₀ · g₁ · g₂` split term into `gHat₁ · gHat₂`,
eliminating all explicit `J₀` growth from the stability constants. -/
def rescaledGeodesicMean {J₀ J : ℕ} (n₀ : ℕ) (nCell : Fin J₀ × Fin J → ℝ)
    (mHat : List (Fin J₀) → ℂ) (w : List (WordFactor J₀ J)) : ℂ :=
  match hs : splitFirstJoint w with
  | Option.none => mHat (w.map WordFactor.oldLabel)
  | Option.some (pre, u, post) =>
      let rest := post ++ pre.map WordFactor.old
      have hlen_eq : (WordFactor.old u.1 :: rest).length = w.length := by
        have hw := splitFirstJoint_some hs
        rw [hw]; simp [rest]; omega
      have hjc_lt : jointCount (WordFactor.old u.1 :: rest) < jointCount w := by
        have hw := splitFirstJoint_some hs
        rw [hw, jointCount_append, jointCount_map_old, zero_add]
        simp only [jointCount, rest, jointCount_append, jointCount_map_old, add_zero]
        omega
      ((nCell u / (n₀ : ℝ) : ℝ) : ℂ) *
        rescaledGeodesicMean n₀ nCell mHat (WordFactor.old u.1 :: rest) +
      ∑ m : Fin rest.length,
        match rest.get m with
        | WordFactor.old _ => 0
        | WordFactor.joint v =>
          if v.1 = u.1 then
            have h1_lt : (WordFactor.joint u :: rest.take m.val).length < w.length := by
              have hm := m.isLt; simp [List.length_take] at *; omega
            have h2_lt : (WordFactor.old u.1 :: rest.drop (m.val + 1)).length < w.length := by
              have hm := m.isLt; simp [List.length_drop] at *; omega
            have h3_lt : (WordFactor.joint v :: rest.drop (m.val + 1)).length < w.length := by
              have hm := m.isLt; simp [List.length_drop] at *; omega
            (if u = v then
              rescaledGeodesicMean n₀ nCell mHat (WordFactor.joint u :: rest.take m.val) *
              rescaledGeodesicMean n₀ nCell mHat (WordFactor.old u.1 :: rest.drop (m.val + 1))
             else 0) -
            rescaledGeodesicMean n₀ nCell mHat (WordFactor.joint u :: rest.take m.val) *
            rescaledGeodesicMean n₀ nCell mHat (WordFactor.joint v :: rest.drop (m.val + 1))
          else 0
termination_by (w.length, jointCount w)
decreasing_by
  all_goals first
    | (rw [hlen_eq]; exact Prod.Lex.right _ hjc_lt)
    | exact Prod.Lex.left _ _ h1_lt
    | exact Prod.Lex.left _ _ h2_lt

theorem rescaledGeodesicMean_of_none {J₀ J : ℕ} (n₀ : ℕ) (nCell : Fin J₀ × Fin J → ℝ)
    (mHat : List (Fin J₀) → ℂ) {w : List (WordFactor J₀ J)}
    (h : splitFirstJoint w = Option.none) :
    rescaledGeodesicMean n₀ nCell mHat w = mHat (w.map WordFactor.oldLabel) := by
  rw [rescaledGeodesicMean]
  split
  · rfl
  · simp_all

theorem rescaledGeodesicMean_of_some {J₀ J : ℕ} (n₀ : ℕ) (nCell : Fin J₀ × Fin J → ℝ)
    (mHat : List (Fin J₀) → ℂ) {w : List (WordFactor J₀ J)}
    {pre : List (Fin J₀)} {u : Fin J₀ × Fin J} {post : List (WordFactor J₀ J)}
    (h : splitFirstJoint w = Option.some (pre, u, post)) :
    let rest := post ++ pre.map WordFactor.old
    rescaledGeodesicMean n₀ nCell mHat w =
      ((nCell u / (n₀ : ℝ) : ℝ) : ℂ) *
        rescaledGeodesicMean n₀ nCell mHat (WordFactor.old u.1 :: rest) +
      ∑ m : Fin rest.length,
        match rest.get m with
        | WordFactor.old _ => 0
        | WordFactor.joint v =>
          if v.1 = u.1 then
            (if u = v then
              rescaledGeodesicMean n₀ nCell mHat (WordFactor.joint u :: rest.take m.val) *
              rescaledGeodesicMean n₀ nCell mHat (WordFactor.old u.1 :: rest.drop (m.val + 1))
             else 0) -
            rescaledGeodesicMean n₀ nCell mHat (WordFactor.joint u :: rest.take m.val) *
            rescaledGeodesicMean n₀ nCell mHat (WordFactor.joint v :: rest.drop (m.val + 1))
          else 0 := by
  intro rest
  rw [rescaledGeodesicMean]
  split
  · simp_all
  · next pre' u' post' hs =>
    rw [h] at hs
    simp only [Option.some.injEq, Prod.mk.injEq] at hs
    rcases hs with ⟨rfl, rfl, rfl⟩
    rfl

/-- Exact algebraic identity: `rescaledGeodesicMean (J₀ · m) w = J₀ · geodesicWordMean m w`
for every word `w`. -/
theorem rescaledGeodesicMean_eq {J₀ J : ℕ} (n₀ : ℕ) (nCell : Fin J₀ × Fin J → ℝ)
    (mCoarse : List (Fin J₀) → ℂ) :
    ∀ (k jc : ℕ) (w : List (WordFactor J₀ J)),
      w.length = k → jointCount w = jc →
      rescaledGeodesicMean n₀ nCell (fun αs => (J₀ : ℂ) * mCoarse αs) w =
        (J₀ : ℂ) * geodesicWordMean n₀ nCell mCoarse w := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ihk =>
    intro jc
    induction jc with
    | zero =>
      intro w _ hjc
      have hnone := (splitFirstJoint_none_iff w).mpr hjc
      rw [rescaledGeodesicMean_of_none _ _ _ hnone, geodesicWordMean_of_none _ _ _ hnone]
    | succ jc ihjc =>
      intro w hlen hjc
      cases hs : splitFirstJoint w with
      | none =>
        have h0 := (splitFirstJoint_none_iff w).mp hs
        omega
      | some val =>
        rcases val with ⟨pre, u, post⟩
        rw [rescaledGeodesicMean_of_some _ _ _ hs, geodesicWordMean_of_some _ _ _ hs]
        let rest := post ++ pre.map WordFactor.old
        have hw := splitFirstJoint_some hs
        have hrest_len : rest.length + 1 = k := by
          have : w.length = rest.length + 1 := by rw [hw]; simp [rest]; omega
          omega
        have hlen_old : (WordFactor.old u.1 :: rest).length = k := by simp [hrest_len]
        have hjc_old : jointCount (WordFactor.old u.1 :: rest) = jc := by
          have h1 : jointCount w = jointCount rest + 1 := by
            rw [hw, jointCount_append, jointCount_map_old, zero_add]
            simp only [jointCount, rest, jointCount_append, jointCount_map_old, add_zero]
          have h2 : jointCount (WordFactor.old u.1 :: rest) = jointCount rest := rfl
          omega
        rw [ihjc _ hlen_old hjc_old, mul_add, ← mul_assoc (J₀ : ℂ), mul_comm (J₀ : ℂ) ((nCell u / (n₀ : ℝ) : ℝ) : ℂ),
          mul_assoc ((nCell u / (n₀ : ℝ) : ℝ) : ℂ), Finset.mul_sum, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun m _ => ?_
        cases rest.get m with
        | old _ => simp
        | joint v =>
          by_cases hv : v.1 = u.1
          · simp only [hv, ↓reduceIte]
            have h1_lt : (WordFactor.joint u :: rest.take m.val).length < k := by
              have hm : m.val < rest.length := m.isLt
              rw [List.length_cons, List.length_take, Nat.min_eq_left hm.le]
              omega
            have h2_lt : (WordFactor.old u.1 :: rest.drop (m.val + 1)).length < k := by
              have hm := m.isLt; simp [List.length_drop] at *; omega
            have h3_lt : (WordFactor.joint v :: rest.drop (m.val + 1)).length < k := by
              have hm := m.isLt; simp [List.length_drop] at *; omega
            rw [ihk _ h1_lt _ _ rfl rfl, ihk _ h2_lt _ _ rfl rfl, ihk _ h3_lt _ _ rfl rfl]
            by_cases huv : u = v <;> simp [huv] <;> ring
          · simp [hv]

/-- `J₀`-uniform bound on `‖rescaledGeodesicMean mHat w‖` depending ONLY on `(M, k)`. -/
def rescaledGeodesicBound (M : ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 =>
      M ^ (k + 1) +
      ((k + 1 : ℕ) : ℝ) * (2 *
        ∑ m : Fin k, rescaledGeodesicBound M (m.val + 1) * rescaledGeodesicBound M (k - m.val))
termination_by k => k
decreasing_by
  · exact Nat.succ_lt_succ m.isLt
  · omega

theorem rescaledGeodesicBound_nonneg {M : ℝ} (hM : 0 ≤ M) :
    ∀ k : ℕ, 0 ≤ rescaledGeodesicBound M k := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero => simp [rescaledGeodesicBound]
    | succ k =>
      rw [rescaledGeodesicBound]
      have hsum : 0 ≤ ∑ m : Fin k,
          rescaledGeodesicBound M (m.val + 1) * rescaledGeodesicBound M (k - m.val) :=
        Finset.sum_nonneg fun m _ =>
          mul_nonneg (ih (m.val + 1) (Nat.succ_lt_succ m.isLt)) (ih (k - m.val) (by omega))
      positivity

def rescaledGeodesicBoundStep (M : ℝ) (k jc : ℕ) : ℝ :=
  match k with
  | 0 => 1
  | k' + 1 =>
      M ^ (k' + 1) +
      (jc : ℝ) * (2 *
        ∑ m : Fin k', rescaledGeodesicBound M (m.val + 1) * rescaledGeodesicBound M (k' - m.val))

theorem rescaledGeodesicBoundStep_le {M : ℝ} (hM : 0 ≤ M) {k jc : ℕ} (hjc : jc ≤ k) :
    rescaledGeodesicBoundStep M k jc ≤ rescaledGeodesicBound M k := by
  cases k with
  | zero => simp [rescaledGeodesicBoundStep, rescaledGeodesicBound]
  | succ k' =>
    rw [rescaledGeodesicBoundStep, rescaledGeodesicBound]
    have hsum : 0 ≤ ∑ m : Fin k',
        rescaledGeodesicBound M (m.val + 1) * rescaledGeodesicBound M (k' - m.val) :=
      Finset.sum_nonneg fun m _ =>
        mul_nonneg (rescaledGeodesicBound_nonneg hM _) (rescaledGeodesicBound_nonneg hM _)
    have hmul : (jc : ℝ) ≤ ((k' + 1 : ℕ) : ℝ) := by exact_mod_cast hjc
    nlinarith

theorem rescaledGeodesicMean_norm_le_step {J₀ J : ℕ} {n₀ : ℕ} (hn₀ : 0 < n₀)
    {nCell : Fin J₀ × Fin J → ℝ} (hn_nn : ∀ u, 0 ≤ nCell u) (hn_le : ∀ u, nCell u ≤ n₀)
    {mHat : List (Fin J₀) → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hm : ∀ αs : List (Fin J₀), αs ≠ [] → ‖mHat αs‖ ≤ M ^ αs.length) :
    ∀ (k jc : ℕ) (w : List (WordFactor J₀ J)),
      w.length = k → jointCount w = jc → 0 < k →
      ‖rescaledGeodesicMean n₀ nCell mHat w‖ ≤ rescaledGeodesicBoundStep M k jc := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ihk =>
    intro jc
    induction jc with
    | zero =>
      intro w hlen hjc hkpos
      have hnone := (splitFirstJoint_none_iff w).mpr hjc
      rw [rescaledGeodesicMean_of_none _ _ _ hnone]
      have hne : w.map WordFactor.oldLabel ≠ [] := by
        intro hemp
        have := congrArg List.length hemp
        simp [hlen] at this
        omega
      have h1 : ‖mHat (w.map WordFactor.oldLabel)‖ ≤ M ^ k := by
        simpa [hlen] using hm (w.map WordFactor.oldLabel) hne
      cases k with
      | zero => omega
      | succ k' => simp [rescaledGeodesicBoundStep]; exact h1
    | succ jc ihjc =>
      intro w hlen hjc hkpos
      cases hs : splitFirstJoint w with
      | none =>
        have h0 := (splitFirstJoint_none_iff w).mp hs
        omega
      | some val =>
        rcases val with ⟨pre, u, post⟩
        rw [rescaledGeodesicMean_of_some _ _ _ hs]
        let rest := post ++ pre.map WordFactor.old
        have hw := splitFirstJoint_some hs
        cases k with
        | zero => omega
        | succ k' =>
          have hrest_len : rest.length = k' := by
            have : w.length = rest.length + 1 := by rw [hw]; simp [rest]; omega
            omega
          have hlen_old : (WordFactor.old u.1 :: rest).length = k' + 1 := by simp [hrest_len]
          have hjc_old : jointCount (WordFactor.old u.1 :: rest) = jc := by
            have h1 : jointCount w = jointCount rest + 1 := by
              rw [hw, jointCount_append, jointCount_map_old, zero_add]
              simp only [jointCount, rest, jointCount_append, jointCount_map_old, add_zero]
            have h2 : jointCount (WordFactor.old u.1 :: rest) = jointCount rest := rfl
            omega
          have hratio : ‖((nCell u / (n₀ : ℝ) : ℝ) : ℂ)‖ ≤ 1 := by
            rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (hn_nn u) (Nat.cast_nonneg _))]
            exact (div_le_one (Nat.cast_pos.mpr hn₀)).mpr (hn_le u)
          have hterm1 : ‖((nCell u / (n₀ : ℝ) : ℝ) : ℂ) *
              rescaledGeodesicMean n₀ nCell mHat (WordFactor.old u.1 :: rest)‖ ≤
              rescaledGeodesicBoundStep M (k' + 1) jc := by
            rw [norm_mul]
            exact (mul_le_mul hratio (ihjc _ hlen_old hjc_old (Nat.succ_pos _)) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
          have hterm2 (m : Fin rest.length) :
              ‖(match rest.get m with
                | WordFactor.old _ => (0 : ℂ)
                | WordFactor.joint v =>
                  if v.1 = u.1 then
                    (if u = v then
                      rescaledGeodesicMean n₀ nCell mHat (WordFactor.joint u :: rest.take m.val) *
                      rescaledGeodesicMean n₀ nCell mHat (WordFactor.old u.1 :: rest.drop (m.val + 1))
                     else 0) -
                    rescaledGeodesicMean n₀ nCell mHat (WordFactor.joint u :: rest.take m.val) *
                    rescaledGeodesicMean n₀ nCell mHat (WordFactor.joint v :: rest.drop (m.val + 1))
                  else 0)‖ ≤
              2 * (rescaledGeodesicBound M (m.val + 1) * rescaledGeodesicBound M (k' - m.val)) := by
            have hm_lt : m.val < k' := by omega
            have h1len : (WordFactor.joint u :: rest.take m.val).length = m.val + 1 := by
              simp [List.length_take]
            have h2len : (WordFactor.old u.1 :: rest.drop (m.val + 1)).length = k' - m.val := by
              simp [List.length_drop, hrest_len]; omega
            have hb1 : ‖rescaledGeodesicMean n₀ nCell mHat (WordFactor.joint u :: rest.take m.val)‖ ≤
                rescaledGeodesicBound M (m.val + 1) :=
              (ihk (m.val + 1) (Nat.succ_lt_succ hm_lt) _ _ h1len rfl (Nat.succ_pos _)).trans
                (rescaledGeodesicBoundStep_le hM (by rw [← h1len]; exact jointCount_le_length _))
            have hb2 : ‖rescaledGeodesicMean n₀ nCell mHat (WordFactor.old u.1 :: rest.drop (m.val + 1))‖ ≤
                rescaledGeodesicBound M (k' - m.val) :=
              (ihk (k' - m.val) (by omega) _ _ h2len rfl (by omega)).trans
                (rescaledGeodesicBoundStep_le hM (by rw [← h2len]; exact jointCount_le_length _))
            cases rest.get m with
            | old _ =>
              simp only [norm_zero]
              exact mul_nonneg (by norm_num) (mul_nonneg (rescaledGeodesicBound_nonneg hM _) (rescaledGeodesicBound_nonneg hM _))
            | joint v =>
              by_cases hv : v.1 = u.1
              · simp only [hv, ↓reduceIte]
                have h3len : (WordFactor.joint v :: rest.drop (m.val + 1)).length = k' - m.val := by
                  simp [List.length_drop, hrest_len]; omega
                have hb3 : ‖rescaledGeodesicMean n₀ nCell mHat (WordFactor.joint v :: rest.drop (m.val + 1))‖ ≤
                    rescaledGeodesicBound M (k' - m.val) :=
                  (ihk (k' - m.val) (by omega) _ _ h3len rfl (by omega)).trans
                    (rescaledGeodesicBoundStep_le hM (by rw [← h3len]; exact jointCount_le_length _))
                have hprod2 : ‖rescaledGeodesicMean n₀ nCell mHat (WordFactor.joint u :: rest.take m.val) *
                    rescaledGeodesicMean n₀ nCell mHat (WordFactor.joint v :: rest.drop (m.val + 1))‖ ≤
                    rescaledGeodesicBound M (m.val + 1) * rescaledGeodesicBound M (k' - m.val) := by
                  rw [norm_mul]
                  exact mul_le_mul hb1 hb3 (norm_nonneg _) (rescaledGeodesicBound_nonneg hM _)
                have hprod1 : ‖(if u = v then
                    rescaledGeodesicMean n₀ nCell mHat (WordFactor.joint u :: rest.take m.val) *
                    rescaledGeodesicMean n₀ nCell mHat (WordFactor.old u.1 :: rest.drop (m.val + 1))
                   else 0)‖ ≤ rescaledGeodesicBound M (m.val + 1) * rescaledGeodesicBound M (k' - m.val) := by
                  by_cases huv : u = v
                  · rw [if_pos huv, norm_mul]
                    exact mul_le_mul hb1 hb2 (norm_nonneg _) (rescaledGeodesicBound_nonneg hM _)
                  · rw [if_neg huv, norm_zero]
                    exact mul_nonneg (rescaledGeodesicBound_nonneg hM _) (rescaledGeodesicBound_nonneg hM _)
                exact (norm_sub_le _ _).trans (by linarith)
              · simp only [hv, ↓reduceIte, norm_zero]
                exact mul_nonneg (by norm_num) (mul_nonneg (rescaledGeodesicBound_nonneg hM _) (rescaledGeodesicBound_nonneg hM _))
          have hsum_eq : (∑ m : Fin rest.length,
                2 * (rescaledGeodesicBound M (m.val + 1) * rescaledGeodesicBound M (k' - m.val))) =
              2 * ∑ m : Fin k', rescaledGeodesicBound M (m.val + 1) * rescaledGeodesicBound M (k' - m.val) := by
            rw [← Finset.mul_sum]; congr 1
            exact Finset.sum_equiv (finCongr hrest_len) (fun _ => by simp) (fun m _ => by simp)
          calc ‖_ + _‖
              ≤ ‖((nCell u / (n₀ : ℝ) : ℝ) : ℂ) * rescaledGeodesicMean n₀ nCell mHat (WordFactor.old u.1 :: rest)‖ +
                ‖∑ m : Fin rest.length, _‖ := norm_add_le _ _
            _ ≤ rescaledGeodesicBoundStep M (k' + 1) jc +
                ∑ m : Fin rest.length,
                  2 * (rescaledGeodesicBound M (m.val + 1) * rescaledGeodesicBound M (k' - m.val)) :=
                add_le_add hterm1 ((norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => hterm2 m))
            _ = rescaledGeodesicBoundStep M (k' + 1) (jc + 1) := by
                rw [hsum_eq]; simp only [rescaledGeodesicBoundStep]; push_cast; ring

theorem rescaledGeodesicMean_norm_le {J₀ J : ℕ} {n₀ : ℕ} (hn₀ : 0 < n₀)
    {nCell : Fin J₀ × Fin J → ℝ} (hn_nn : ∀ u, 0 ≤ nCell u) (hn_le : ∀ u, nCell u ≤ n₀)
    {mHat : List (Fin J₀) → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hm : ∀ αs : List (Fin J₀), αs ≠ [] → ‖mHat αs‖ ≤ M ^ αs.length)
    {w : List (WordFactor J₀ J)} (hne : w ≠ []) :
    ‖rescaledGeodesicMean n₀ nCell mHat w‖ ≤ rescaledGeodesicBound M w.length :=
  (rescaledGeodesicMean_norm_le_step hn₀ hn_nn hn_le hM hm w.length (jointCount w) w rfl rfl
    (List.length_pos_iff.mpr hne)).trans
    (rescaledGeodesicBoundStep_le hM (jointCount_le_length w))

/-- `J₀`-uniform stability constant `rescaledGeodesicStabBound M k` depending ONLY on `(M, k)`. -/
def rescaledGeodesicStabBound (M : ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 =>
      1 + ((k + 1 : ℕ) : ℝ) * (2 * ∑ m : Fin k,
        (rescaledGeodesicStabBound M (m.val + 1) * rescaledGeodesicBound M (k - m.val) +
         rescaledGeodesicBound M (m.val + 1) * rescaledGeodesicStabBound M (k - m.val)))
termination_by k => k
decreasing_by
  · exact Nat.succ_lt_succ m.isLt
  · omega

theorem rescaledGeodesicStabBound_nonneg {M : ℝ} (hM : 0 ≤ M) :
    ∀ k : ℕ, 0 ≤ rescaledGeodesicStabBound M k := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero => simp [rescaledGeodesicStabBound]
    | succ k =>
      rw [rescaledGeodesicStabBound]
      have hsum : 0 ≤ ∑ m : Fin k,
          (rescaledGeodesicStabBound M (m.val + 1) * rescaledGeodesicBound M (k - m.val) +
           rescaledGeodesicBound M (m.val + 1) * rescaledGeodesicStabBound M (k - m.val)) :=
        Finset.sum_nonneg fun m _ =>
          add_nonneg
            (mul_nonneg (ih (m.val + 1) (Nat.succ_lt_succ m.isLt)) (rescaledGeodesicBound_nonneg hM _))
            (mul_nonneg (rescaledGeodesicBound_nonneg hM _) (ih (k - m.val) (by omega)))
      positivity

def rescaledGeodesicStabStep (M : ℝ) (k jc : ℕ) : ℝ :=
  match k with
  | 0 => 1
  | k' + 1 =>
      1 + (jc : ℝ) * (2 * ∑ m : Fin k',
        (rescaledGeodesicStabBound M (m.val + 1) * rescaledGeodesicBound M (k' - m.val) +
         rescaledGeodesicBound M (m.val + 1) * rescaledGeodesicStabBound M (k' - m.val)))

theorem rescaledGeodesicStabStep_le {M : ℝ} (hM : 0 ≤ M) {k jc : ℕ} (hjc : jc ≤ k) :
    rescaledGeodesicStabStep M k jc ≤ rescaledGeodesicStabBound M k := by
  cases k with
  | zero => simp [rescaledGeodesicStabStep, rescaledGeodesicStabBound]
  | succ k' =>
    rw [rescaledGeodesicStabStep, rescaledGeodesicStabBound]
    have hsum : 0 ≤ ∑ m : Fin k',
        (rescaledGeodesicStabBound M (m.val + 1) * rescaledGeodesicBound M (k' - m.val) +
         rescaledGeodesicBound M (m.val + 1) * rescaledGeodesicStabBound M (k' - m.val)) :=
      Finset.sum_nonneg fun m _ =>
        add_nonneg
          (mul_nonneg (rescaledGeodesicStabBound_nonneg hM _) (rescaledGeodesicBound_nonneg hM _))
          (mul_nonneg (rescaledGeodesicBound_nonneg hM _) (rescaledGeodesicStabBound_nonneg hM _))
    have hmul : (jc : ℝ) ≤ ((k' + 1 : ℕ) : ℝ) := by exact_mod_cast hjc
    nlinarith

/-- `J₀`-uniform stability of `rescaledGeodesicMean` under perturbation of `mHat = J₀ · m`. -/
theorem rescaledGeodesicMean_sub_le_step {J₀ J : ℕ} {n₀ : ℕ} (hn₀ : 0 < n₀)
    {nCell : Fin J₀ × Fin J → ℝ} (hn_nn : ∀ u, 0 ≤ nCell u) (hn_le : ∀ u, nCell u ≤ n₀)
    {mHat₁ mHat₂ : List (Fin J₀) → ℂ} {M δ : ℝ} (hM : 0 ≤ M) (hδ : 0 ≤ δ)
    (hm₁ : ∀ αs : List (Fin J₀), αs ≠ [] → ‖mHat₁ αs‖ ≤ M ^ αs.length)
    (hm₂ : ∀ αs : List (Fin J₀), αs ≠ [] → ‖mHat₂ αs‖ ≤ M ^ αs.length)
    {Kmax : ℕ}
    (hdiff : ∀ αs : List (Fin J₀), αs ≠ [] → αs.length ≤ Kmax → ‖mHat₁ αs - mHat₂ αs‖ ≤ δ) :
    ∀ (k jc : ℕ) (w : List (WordFactor J₀ J)),
      w.length = k → jointCount w = jc → 0 < k → k ≤ Kmax →
      ‖rescaledGeodesicMean n₀ nCell mHat₁ w - rescaledGeodesicMean n₀ nCell mHat₂ w‖ ≤
        rescaledGeodesicStabStep M k jc * δ := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ihk =>
    intro jc
    induction jc with
    | zero =>
      intro w hlen hjc hkpos hkmax
      have hnone := (splitFirstJoint_none_iff w).mpr hjc
      rw [rescaledGeodesicMean_of_none _ _ _ hnone, rescaledGeodesicMean_of_none _ _ _ hnone]
      have hne : w.map WordFactor.oldLabel ≠ [] := by
        intro hemp; have := congrArg List.length hemp; simp [hlen] at this; omega
      have hlen' : (w.map WordFactor.oldLabel).length ≤ Kmax := by simpa [hlen] using hkmax
      have hd := hdiff (w.map WordFactor.oldLabel) hne hlen'
      cases k with
      | zero => omega
      | succ k' => simp [rescaledGeodesicStabStep]; exact hd
    | succ jc ihjc =>
      intro w hlen hjc hkpos hkmax
      cases hs : splitFirstJoint w with
      | none =>
        have h0 := (splitFirstJoint_none_iff w).mp hs; omega
      | some val =>
        rcases val with ⟨pre, u, post⟩
        rw [rescaledGeodesicMean_of_some _ _ _ hs, rescaledGeodesicMean_of_some _ _ _ hs]
        let rest := post ++ pre.map WordFactor.old
        have hw := splitFirstJoint_some hs
        cases k with
        | zero => omega
        | succ k' =>
          have hrest_len : rest.length = k' := by
            have : w.length = rest.length + 1 := by rw [hw]; simp [rest]; omega
            omega
          have hlen_old : (WordFactor.old u.1 :: rest).length = k' + 1 := by simp [hrest_len]
          have hjc_old : jointCount (WordFactor.old u.1 :: rest) = jc := by
            have h1 : jointCount w = jointCount rest + 1 := by
              rw [hw, jointCount_append, jointCount_map_old, zero_add]
              simp only [jointCount, rest, jointCount_append, jointCount_map_old, add_zero]
            have h2 : jointCount (WordFactor.old u.1 :: rest) = jointCount rest := rfl
            omega
          have hratio : ‖((nCell u / (n₀ : ℝ) : ℝ) : ℂ)‖ ≤ 1 := by
            rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (hn_nn u) (Nat.cast_nonneg _))]
            exact (div_le_one (Nat.cast_pos.mpr hn₀)).mpr (hn_le u)
          let term₁ : Fin rest.length → ℂ := fun m =>
            match rest.get m with
            | WordFactor.old _ => 0
            | WordFactor.joint v =>
              if v.1 = u.1 then
                (if u = v then
                  rescaledGeodesicMean n₀ nCell mHat₁ (WordFactor.joint u :: rest.take m.val) *
                  rescaledGeodesicMean n₀ nCell mHat₁ (WordFactor.old u.1 :: rest.drop (m.val + 1))
                 else 0) -
                rescaledGeodesicMean n₀ nCell mHat₁ (WordFactor.joint u :: rest.take m.val) *
                rescaledGeodesicMean n₀ nCell mHat₁ (WordFactor.joint v :: rest.drop (m.val + 1))
              else 0
          let term₂ : Fin rest.length → ℂ := fun m =>
            match rest.get m with
            | WordFactor.old _ => 0
            | WordFactor.joint v =>
              if v.1 = u.1 then
                (if u = v then
                  rescaledGeodesicMean n₀ nCell mHat₂ (WordFactor.joint u :: rest.take m.val) *
                  rescaledGeodesicMean n₀ nCell mHat₂ (WordFactor.old u.1 :: rest.drop (m.val + 1))
                 else 0) -
                rescaledGeodesicMean n₀ nCell mHat₂ (WordFactor.joint u :: rest.take m.val) *
                rescaledGeodesicMean n₀ nCell mHat₂ (WordFactor.joint v :: rest.drop (m.val + 1))
              else 0
          have hsplit_sub :
              (((nCell u / (n₀ : ℝ) : ℝ) : ℂ) * rescaledGeodesicMean n₀ nCell mHat₁ (WordFactor.old u.1 :: rest) +
                ∑ m : Fin rest.length, term₁ m) -
              (((nCell u / (n₀ : ℝ) : ℝ) : ℂ) * rescaledGeodesicMean n₀ nCell mHat₂ (WordFactor.old u.1 :: rest) +
                ∑ m : Fin rest.length, term₂ m) =
              ((nCell u / (n₀ : ℝ) : ℝ) : ℂ) *
                (rescaledGeodesicMean n₀ nCell mHat₁ (WordFactor.old u.1 :: rest) -
                 rescaledGeodesicMean n₀ nCell mHat₂ (WordFactor.old u.1 :: rest)) +
              ∑ m : Fin rest.length, (term₁ m - term₂ m) := by
            rw [Finset.sum_sub_distrib]; ring
          have hterm1 : ‖((nCell u / (n₀ : ℝ) : ℝ) : ℂ) *
              (rescaledGeodesicMean n₀ nCell mHat₁ (WordFactor.old u.1 :: rest) -
               rescaledGeodesicMean n₀ nCell mHat₂ (WordFactor.old u.1 :: rest))‖ ≤
              rescaledGeodesicStabStep M (k' + 1) jc * δ := by
            rw [norm_mul]
            exact (mul_le_mul hratio (ihjc _ hlen_old hjc_old (Nat.succ_pos _) hkmax)
              (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
          have hterm2 (m : Fin rest.length) :
              ‖(match rest.get m with
                | WordFactor.old _ => (0 : ℂ)
                | WordFactor.joint v =>
                  if v.1 = u.1 then
                    (if u = v then
                      rescaledGeodesicMean n₀ nCell mHat₁ (WordFactor.joint u :: rest.take m.val) *
                      rescaledGeodesicMean n₀ nCell mHat₁ (WordFactor.old u.1 :: rest.drop (m.val + 1))
                     else 0) -
                    rescaledGeodesicMean n₀ nCell mHat₁ (WordFactor.joint u :: rest.take m.val) *
                    rescaledGeodesicMean n₀ nCell mHat₁ (WordFactor.joint v :: rest.drop (m.val + 1))
                  else 0) -
               (match rest.get m with
                | WordFactor.old _ => (0 : ℂ)
                | WordFactor.joint v =>
                  if v.1 = u.1 then
                    (if u = v then
                      rescaledGeodesicMean n₀ nCell mHat₂ (WordFactor.joint u :: rest.take m.val) *
                      rescaledGeodesicMean n₀ nCell mHat₂ (WordFactor.old u.1 :: rest.drop (m.val + 1))
                     else 0) -
                    rescaledGeodesicMean n₀ nCell mHat₂ (WordFactor.joint u :: rest.take m.val) *
                    rescaledGeodesicMean n₀ nCell mHat₂ (WordFactor.joint v :: rest.drop (m.val + 1))
                  else 0)‖ ≤
              2 * (rescaledGeodesicStabBound M (m.val + 1) * rescaledGeodesicBound M (k' - m.val) +
                   rescaledGeodesicBound M (m.val + 1) * rescaledGeodesicStabBound M (k' - m.val)) * δ := by
            have hm_lt : m.val < k' := by omega
            have h1len : (WordFactor.joint u :: rest.take m.val).length = m.val + 1 := by
              simp [List.length_take]
            have h2len : (WordFactor.old u.1 :: rest.drop (m.val + 1)).length = k' - m.val := by
              simp [List.length_drop, hrest_len]; omega
            have hnn_rhs : 0 ≤ (rescaledGeodesicStabBound M (m.val + 1) * rescaledGeodesicBound M (k' - m.val) +
                rescaledGeodesicBound M (m.val + 1) * rescaledGeodesicStabBound M (k' - m.val)) * δ :=
              mul_nonneg (add_nonneg
                (mul_nonneg (rescaledGeodesicStabBound_nonneg hM _) (rescaledGeodesicBound_nonneg hM _))
                (mul_nonneg (rescaledGeodesicBound_nonneg hM _) (rescaledGeodesicStabBound_nonneg hM _))) hδ
            have hprod_sub : ∀ {A B sA sB : ℝ} {x₁ x₂ y₁ y₂ : ℂ},
                0 ≤ A → 0 ≤ B → 0 ≤ sA → 0 ≤ sB →
                ‖x₁‖ ≤ A → ‖y₂‖ ≤ B → ‖x₁ - x₂‖ ≤ sA * δ → ‖y₁ - y₂‖ ≤ sB * δ →
                ‖x₁ * y₁ - x₂ * y₂‖ ≤ (sA * B + A * sB) * δ := by
              intro A B sA sB x₁ x₂ y₁ y₂ hA hB hsA hsB hx₁ hy₂ hdx hdy
              have heq : x₁ * y₁ - x₂ * y₂ = (x₁ - x₂) * y₂ + x₁ * (y₁ - y₂) := by ring
              rw [heq]
              calc ‖(x₁ - x₂) * y₂ + x₁ * (y₁ - y₂)‖
                  ≤ ‖(x₁ - x₂) * y₂‖ + ‖x₁ * (y₁ - y₂)‖ := norm_add_le _ _
                _ = ‖x₁ - x₂‖ * ‖y₂‖ + ‖x₁‖ * ‖y₁ - y₂‖ := by rw [norm_mul, norm_mul]
                _ ≤ (sA * δ) * B + A * (sB * δ) :=
                    add_le_add (mul_le_mul hdx hy₂ (norm_nonneg _) (mul_nonneg hsA hδ))
                      (mul_le_mul hx₁ hdy (norm_nonneg _) hA)
                _ = (sA * B + A * sB) * δ := by ring
            cases rest.get m with
            | old _ => simp only [sub_self, norm_zero]; linarith
            | joint v =>
              by_cases hv : v.1 = u.1
              · simp only [hv, ↓reduceIte]
                have h3len : (WordFactor.joint v :: rest.drop (m.val + 1)).length = k' - m.val := by
                  simp [List.length_drop, hrest_len]; omega
                have hA : ‖rescaledGeodesicMean n₀ nCell mHat₁ (WordFactor.joint u :: rest.take m.val)‖ ≤
                    rescaledGeodesicBound M (m.val + 1) := by
                  have h := rescaledGeodesicMean_norm_le hn₀ hn_nn hn_le hM hm₁
                    (List.cons_ne_nil (WordFactor.joint u) (rest.take m.val))
                  rwa [h1len] at h
                have hB2 : ‖rescaledGeodesicMean n₀ nCell mHat₂ (WordFactor.old u.1 :: rest.drop (m.val + 1))‖ ≤
                    rescaledGeodesicBound M (k' - m.val) := by
                  have h := rescaledGeodesicMean_norm_le hn₀ hn_nn hn_le hM hm₂
                    (List.cons_ne_nil (WordFactor.old u.1) (rest.drop (m.val + 1)))
                  rwa [h2len] at h
                have hB3 : ‖rescaledGeodesicMean n₀ nCell mHat₂ (WordFactor.joint v :: rest.drop (m.val + 1))‖ ≤
                    rescaledGeodesicBound M (k' - m.val) := by
                  have h := rescaledGeodesicMean_norm_le hn₀ hn_nn hn_le hM hm₂
                    (List.cons_ne_nil (WordFactor.joint v) (rest.drop (m.val + 1)))
                  rwa [h3len] at h
                have hdx : ‖rescaledGeodesicMean n₀ nCell mHat₁ (WordFactor.joint u :: rest.take m.val) -
                    rescaledGeodesicMean n₀ nCell mHat₂ (WordFactor.joint u :: rest.take m.val)‖ ≤
                    rescaledGeodesicStabBound M (m.val + 1) * δ :=
                  (ihk (m.val + 1) (Nat.succ_lt_succ hm_lt) _ _ h1len rfl (Nat.succ_pos _) (by omega)).trans
                    (mul_le_mul_of_nonneg_right
                      (rescaledGeodesicStabStep_le hM (by rw [← h1len]; exact jointCount_le_length _)) hδ)
                have hdy2 : ‖rescaledGeodesicMean n₀ nCell mHat₁ (WordFactor.old u.1 :: rest.drop (m.val + 1)) -
                    rescaledGeodesicMean n₀ nCell mHat₂ (WordFactor.old u.1 :: rest.drop (m.val + 1))‖ ≤
                    rescaledGeodesicStabBound M (k' - m.val) * δ :=
                  (ihk (k' - m.val) (by omega) _ _ h2len rfl (by omega) (by omega)).trans
                    (mul_le_mul_of_nonneg_right
                      (rescaledGeodesicStabStep_le hM (by rw [← h2len]; exact jointCount_le_length _)) hδ)
                have hdy3 : ‖rescaledGeodesicMean n₀ nCell mHat₁ (WordFactor.joint v :: rest.drop (m.val + 1)) -
                    rescaledGeodesicMean n₀ nCell mHat₂ (WordFactor.joint v :: rest.drop (m.val + 1))‖ ≤
                    rescaledGeodesicStabBound M (k' - m.val) * δ :=
                  (ihk (k' - m.val) (by omega) _ _ h3len rfl (by omega) (by omega)).trans
                    (mul_le_mul_of_nonneg_right
                      (rescaledGeodesicStabStep_le hM (by rw [← h3len]; exact jointCount_le_length _)) hδ)
                have hp2 := hprod_sub
                  (rescaledGeodesicBound_nonneg hM _) (rescaledGeodesicBound_nonneg hM _)
                  (rescaledGeodesicStabBound_nonneg hM _) (rescaledGeodesicStabBound_nonneg hM _)
                  hA hB3 hdx hdy3
                have hp1 : ‖(if u = v then
                    rescaledGeodesicMean n₀ nCell mHat₁ (WordFactor.joint u :: rest.take m.val) *
                    rescaledGeodesicMean n₀ nCell mHat₁ (WordFactor.old u.1 :: rest.drop (m.val + 1))
                   else 0) -
                  (if u = v then
                    rescaledGeodesicMean n₀ nCell mHat₂ (WordFactor.joint u :: rest.take m.val) *
                    rescaledGeodesicMean n₀ nCell mHat₂ (WordFactor.old u.1 :: rest.drop (m.val + 1))
                   else 0)‖ ≤
                  (rescaledGeodesicStabBound M (m.val + 1) * rescaledGeodesicBound M (k' - m.val) +
                   rescaledGeodesicBound M (m.val + 1) * rescaledGeodesicStabBound M (k' - m.val)) * δ := by
                  by_cases huv : u = v
                  · subst huv
                    simp only [↓reduceIte]
                    exact hprod_sub
                      (rescaledGeodesicBound_nonneg hM _) (rescaledGeodesicBound_nonneg hM _)
                      (rescaledGeodesicStabBound_nonneg hM _) (rescaledGeodesicStabBound_nonneg hM _)
                      hA hB2 hdx hdy2
                  · simp only [huv, ↓reduceIte, sub_self, norm_zero]; exact hnn_rhs
                have hrew : ∀ x₁ y₁ x₂ y₂ : ℂ, (x₁ - y₁) - (x₂ - y₂) = (x₁ - x₂) - (y₁ - y₂) := by
                  intros; ring
                rw [hrew]
                exact (norm_sub_le _ _).trans (by linarith)
              · simp only [hv, ↓reduceIte, sub_self, norm_zero]; linarith
          have hsum_eq : (∑ m : Fin rest.length,
                2 * (rescaledGeodesicStabBound M (m.val + 1) * rescaledGeodesicBound M (k' - m.val) +
                     rescaledGeodesicBound M (m.val + 1) * rescaledGeodesicStabBound M (k' - m.val)) * δ) =
              (2 * ∑ m : Fin k',
                (rescaledGeodesicStabBound M (m.val + 1) * rescaledGeodesicBound M (k' - m.val) +
                 rescaledGeodesicBound M (m.val + 1) * rescaledGeodesicStabBound M (k' - m.val))) * δ := by
            rw [← Finset.sum_mul, ← Finset.mul_sum]; congr 2
            exact Finset.sum_equiv (finCongr hrest_len) (fun _ => by simp) (fun m _ => by simp)
          rw [hsplit_sub]
          calc ‖_ + _‖
              ≤ ‖((nCell u / (n₀ : ℝ) : ℝ) : ℂ) *
                  (rescaledGeodesicMean n₀ nCell mHat₁ (WordFactor.old u.1 :: rest) -
                   rescaledGeodesicMean n₀ nCell mHat₂ (WordFactor.old u.1 :: rest))‖ +
                ‖∑ m : Fin rest.length, _‖ := norm_add_le _ _
            _ ≤ rescaledGeodesicStabStep M (k' + 1) jc * δ +
                ∑ m : Fin rest.length,
                  2 * (rescaledGeodesicStabBound M (m.val + 1) * rescaledGeodesicBound M (k' - m.val) +
                       rescaledGeodesicBound M (m.val + 1) * rescaledGeodesicStabBound M (k' - m.val)) * δ :=
                add_le_add hterm1 ((norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => hterm2 m))
            _ = rescaledGeodesicStabStep M (k' + 1) (jc + 1) * δ := by
                rw [hsum_eq]; simp only [rescaledGeodesicStabStep]; push_cast; ring

theorem rescaledGeodesicMean_sub_le {J₀ J : ℕ} {n₀ : ℕ} (hn₀ : 0 < n₀)
    {nCell : Fin J₀ × Fin J → ℝ} (hn_nn : ∀ u, 0 ≤ nCell u) (hn_le : ∀ u, nCell u ≤ n₀)
    {mHat₁ mHat₂ : List (Fin J₀) → ℂ} {M δ : ℝ} (hM : 0 ≤ M) (hδ : 0 ≤ δ)
    (hm₁ : ∀ αs : List (Fin J₀), αs ≠ [] → ‖mHat₁ αs‖ ≤ M ^ αs.length)
    (hm₂ : ∀ αs : List (Fin J₀), αs ≠ [] → ‖mHat₂ αs‖ ≤ M ^ αs.length)
    {w : List (WordFactor J₀ J)} (hne : w ≠ [])
    (hdiff : ∀ αs : List (Fin J₀), αs ≠ [] → αs.length ≤ w.length → ‖mHat₁ αs - mHat₂ αs‖ ≤ δ) :
    ‖rescaledGeodesicMean n₀ nCell mHat₁ w - rescaledGeodesicMean n₀ nCell mHat₂ w‖ ≤
      rescaledGeodesicStabBound M w.length * δ :=
  (rescaledGeodesicMean_sub_le_step hn₀ hn_nn hn_le hM hδ hm₁ hm₂ hdiff w.length (jointCount w) w
    rfl rfl (List.length_pos_iff.mpr hne) le_rfl).trans
    (mul_le_mul_of_nonneg_right (rescaledGeodesicStabStep_le hM (jointCount_le_length w)) hδ)

/-- `J₀`-uniform stability return to M4B.2's literal `geodesicWordMean`:
`‖J₀ · (geodesicWordMean m₁ w - geodesicWordMean m₂ w)‖ ≤ rescaledGeodesicStabBound M |w| · δHat`. -/
theorem geodesicWordMean_sub_le_rescaled {J₀ J : ℕ} {n₀ : ℕ} (hn₀ : 0 < n₀)
    {nCell : Fin J₀ × Fin J → ℝ} (hn_nn : ∀ u, 0 ≤ nCell u) (hn_le : ∀ u, nCell u ≤ n₀)
    {m₁ m₂ : List (Fin J₀) → ℂ} {M δHat : ℝ} (hM : 0 ≤ M) (hδ : 0 ≤ δHat)
    (hm₁ : ∀ αs : List (Fin J₀), αs ≠ [] → ‖(J₀ : ℂ) * m₁ αs‖ ≤ M ^ αs.length)
    (hm₂ : ∀ αs : List (Fin J₀), αs ≠ [] → ‖(J₀ : ℂ) * m₂ αs‖ ≤ M ^ αs.length)
    {w : List (WordFactor J₀ J)} (hne : w ≠ [])
    (hdiff : ∀ αs : List (Fin J₀), αs ≠ [] → αs.length ≤ w.length →
      ‖(J₀ : ℂ) * (m₁ αs - m₂ αs)‖ ≤ δHat) :
    ‖(J₀ : ℂ) * (geodesicWordMean n₀ nCell m₁ w - geodesicWordMean n₀ nCell m₂ w)‖ ≤
      rescaledGeodesicStabBound M w.length * δHat := by
  rw [mul_sub, ← rescaledGeodesicMean_eq n₀ nCell m₁ w.length (jointCount w) w rfl rfl,
    ← rescaledGeodesicMean_eq n₀ nCell m₂ w.length (jointCount w) w rfl rfl]
  exact rescaledGeodesicMean_sub_le hn₀ hn_nn hn_le hM hδ hm₁ hm₂ hne fun αs hαne hαlen => by
    simpa [mul_sub] using hdiff αs hαne hαlen

end RescaledGeodesic

/-! ### Section 2: Exact `A_{J₀}`-valued NC cumulants, equality partitions, and rooted cactus arrays (degree ≤ 12) -/

section CoarseCensus

/-- Maximum census degree `K_B = 12`. -/
def coarseCensusMaxDeg : ℕ := 12

/-- `A_{J₀}`-valued conditional moment `M_k(α₀, …, α_{k-1}) = J₀ · m(α₀, …, α_{k-1}) = E_{J₀}(Q P_{α₁} ⋯ P_{α_{k-1}} Q)_{α₀}`. -/
def coarseCondMoment (J₀ : ℕ) (m : List (Fin J₀) → ℂ) (αs : List (Fin J₀)) : ℂ :=
  (J₀ : ℂ) * m αs

/-- Outer-block helper: sorted elements of a finite subset `V ⊆ Fin k` containing `0`. -/
def outerSorted {k : ℕ} (V : Finset (Fin k)) : List (Fin k) :=
  V.sort (· ≤ ·)

theorem outerSorted_length {k : ℕ} (V : Finset (Fin k)) :
    (outerSorted V).length = V.card :=
  Finset.length_sort (· ≤ ·)

theorem outerSorted_strictMono {k : ℕ} (V : Finset (Fin k)) :
    ∀ {a b : Fin (outerSorted V).length}, a < b → (outerSorted V).get a < (outerSorted V).get b := by
  intro a b hab
  have hp := Finset.pairwise_sort V (· ≤ ·)
  have hnodup := V.sort_nodup (· ≤ ·)
  have hle : (outerSorted V).get a ≤ (outerSorted V).get b := by
    exact (List.pairwise_iff_get.mp hp) a b hab
  have hne : (outerSorted V).get a ≠ (outerSorted V).get b := by
    intro heq
    exact hab.ne ((List.nodup_iff_injective_get.mp hnodup) heq)
  exact lt_of_le_of_ne hle hne

/-- Sorted indices of an outer block `V ⊆ Fin k`, indexed by `Fin V.card`. -/
def outerIdx {k : ℕ} (V : Finset (Fin k)) (s : Fin V.card) : Fin k :=
  (outerSorted V).get (s.cast (outerSorted_length V).symm)

theorem outerIdx_strictMono {k : ℕ} (V : Finset (Fin k)) : StrictMono (outerIdx V) := by
  intro a b hab
  exact outerSorted_strictMono V (show a.cast (outerSorted_length V).symm < b.cast (outerSorted_length V).symm from hab)

/-- Left endpoint index (`lo`) of the `s`-th gap of `V ⊆ Fin k`. -/
def gapStart {k : ℕ} (V : Finset (Fin k)) (s : Fin V.card) : ℕ :=
  (outerIdx V s).val

/-- Right endpoint index (`hi`, possibly equal to `k`) of the `s`-th gap of `V ⊆ Fin k`. -/
def gapEnd {k : ℕ} (V : Finset (Fin k)) (s : Fin V.card) : ℕ :=
  if hs : s.val + 1 < V.card then (outerIdx V ⟨s.val + 1, hs⟩).val else k

theorem gapStart_lt_gapEnd {k : ℕ} (V : Finset (Fin k)) (s : Fin V.card) :
    gapStart V s < gapEnd V s := by
  unfold gapStart gapEnd
  split_ifs with hs
  · exact outerIdx_strictMono V (show s < ⟨s.val + 1, hs⟩ from Nat.lt_succ_self s.val)
  · exact (outerIdx V s).isLt

theorem gapEnd_le {k : ℕ} (V : Finset (Fin k)) (s : Fin V.card) :
    gapEnd V s ≤ k := by
  unfold gapEnd
  split_ifs with hs
  · exact (outerIdx V ⟨s.val + 1, hs⟩).isLt.le
  · exact le_rfl

/-- Length of the open interval `(gapStart V s, gapEnd V s)` (number of `Q` factors inside gap `s`). -/
def gapLen {k : ℕ} (V : Finset (Fin k)) (s : Fin V.card) : ℕ :=
  gapEnd V s - gapStart V s - 1

theorem gapLen_lt {k : ℕ} (V : Finset (Fin k)) (s : Fin V.card) :
    gapLen V s < k := by
  have h1 := gapStart_lt_gapEnd V s
  have h2 := gapEnd_le V s
  unfold gapLen
  omega

/-- Outer-block label tuple `(α_{i_0}, α_{i_1}, …, α_{i_{r-1}})` for `V ⊆ Fin k`. -/
def outerBlockLabels {J₀ k : ℕ} (V : Finset (Fin k)) (αs : Fin k → Fin J₀) :
    Fin V.card → Fin J₀ :=
  fun s => αs (outerIdx V s)

/-- Subword inside gap `s`: indices `gapStart V s + 1 + t` for `t : Fin (gapLen V s)`. -/
def gapSubword {J₀ k : ℕ} (V : Finset (Fin k)) (αs : Fin k → Fin J₀) (s : Fin V.card) :
    Fin (gapLen V s) → Fin J₀ :=
  fun t => αs ⟨gapStart V s + 1 + t.val, by
    have h2 := gapEnd_le V s
    have ht := t.isLt
    unfold gapLen at ht
    omega⟩

/-- Left boundary label index of a nonempty gap `s` (`gapStart V s + 1 < k`). -/
def gapLeftIdx {k : ℕ} (V : Finset (Fin k)) (s : Fin V.card) (hpos : 0 < gapLen V s) : Fin k :=
  ⟨gapStart V s + 1, by
    have h2 := gapEnd_le V s
    unfold gapLen at hpos
    omega⟩

/-- Right boundary label index of gap `s` (wraps cyclically to `0` for the final gap). -/
def gapRightIdx {k : ℕ} (hk : 0 < k) (V : Finset (Fin k)) (s : Fin V.card) : Fin k :=
  if hs : s.val + 1 < V.card then outerIdx V ⟨s.val + 1, hs⟩ else ⟨0, hk⟩

/-- Normalized equality factor `1_{α_a = α_b} / p_{α_a} = J₀ · 1_{α_a = α_b}` (`p_α = 1 / J₀`). -/
def normEqFactor (J₀ : ℕ) {k : ℕ} (αs : Fin k → Fin J₀) (a b : Fin k) : ℂ :=
  if αs a = αs b then (J₀ : ℂ) else 0

/-- Conditional `A_{J₀}`-valued gap factor in Speicher's outer-block moment-cumulant recursion:
`1` on empty gaps, and `δ_{α_{lo+1} = α_{hi}} · M_{gapLen}(gapSubword)` on nonempty gaps. -/
def outerGapFactor (J₀ : ℕ) (m : List (Fin J₀) → ℂ) {k : ℕ} (hk : 0 < k)
    (V : Finset (Fin k)) (αs : Fin k → Fin J₀) (s : Fin V.card) : ℂ :=
  if hpos : 0 < gapLen V s then
    if αs (gapLeftIdx V s hpos) = αs (gapRightIdx hk V s) then
      coarseCondMoment J₀ m (List.ofFn (gapSubword V αs s))
    else 0
  else 1

/-- Proper `A_{J₀}`-valued noncrossing (NC) conditional cumulant recursion, retaining ALL genuine
coarse-algebra covariance terms through arbitrary degree `k` (in particular degrees 8–12). -/
def coarseCumulant (J₀ : ℕ) (m : List (Fin J₀) → ℂ) : (k : ℕ) → (Fin k → Fin J₀) → ℂ
  | 0, _ => 0
  | k + 1, αs =>
      coarseCondMoment J₀ m (List.ofFn αs) -
      ∑ V ∈ ((Finset.univ : Finset (Finset (Fin (k + 1)))).filter
        fun V => (⟨0, Nat.succ_pos k⟩ : Fin (k + 1)) ∈ V ∧ V ≠ Finset.univ).attach,
        have _hlt : V.1.card < k + 1 := by
          have hne := (Finset.mem_filter.mp V.2).2.2
          have hlt := Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hne)
          simpa using hlt
        coarseCumulant J₀ m V.1.card (outerBlockLabels V.1 αs) *
          ∏ s : Fin V.1.card, outerGapFactor J₀ m (Nat.succ_pos k) V.1 αs s
termination_by k => k

/-- Exact outer-block Speicher moment-cumulant identity for `coarseCumulant` at every `k ≥ 1`. -/
theorem coarseCondMoment_eq_outerBlock_sum (J₀ : ℕ) (m : List (Fin J₀) → ℂ) (k : ℕ)
    (αs : Fin (k + 1) → Fin J₀) :
    coarseCondMoment J₀ m (List.ofFn αs) =
      coarseCumulant J₀ m (k + 1) αs +
      ∑ V ∈ ((Finset.univ : Finset (Finset (Fin (k + 1)))).filter
        fun V => (⟨0, Nat.succ_pos k⟩ : Fin (k + 1)) ∈ V ∧ V ≠ Finset.univ),
        coarseCumulant J₀ m V.card (outerBlockLabels V αs) *
          ∏ s : Fin V.card, outerGapFactor J₀ m (Nat.succ_pos k) V αs s := by
  rw [coarseCumulant]
  have hattach : (∑ V ∈ ((Finset.univ : Finset (Finset (Fin (k + 1)))).filter
        fun V => (⟨0, Nat.succ_pos k⟩ : Fin (k + 1)) ∈ V ∧ V ≠ Finset.univ).attach,
      coarseCumulant J₀ m V.1.card (outerBlockLabels V.1 αs) *
        ∏ s : Fin V.1.card, outerGapFactor J₀ m (Nat.succ_pos k) V.1 αs s) =
      ∑ V ∈ ((Finset.univ : Finset (Finset (Fin (k + 1)))).filter
        fun V => (⟨0, Nat.succ_pos k⟩ : Fin (k + 1)) ∈ V ∧ V ≠ Finset.univ),
      coarseCumulant J₀ m V.card (outerBlockLabels V αs) *
        ∏ s : Fin V.card, outerGapFactor J₀ m (Nat.succ_pos k) V αs s :=
    Finset.sum_attach _ (fun V =>
      coarseCumulant J₀ m V.card (outerBlockLabels V αs) *
        ∏ s : Fin V.card, outerGapFactor J₀ m (Nat.succ_pos k) V αs s)
  rw [hattach, sub_add_cancel]

/-- Full normalized density moment array `J₀^k · m(α₀, …, α_{k-1})`. -/
def normMomentArray (J₀ : ℕ) (m : List (Fin J₀) → ℂ) (k : ℕ) (αs : Fin k → Fin J₀) : ℂ :=
  (J₀ : ℂ) ^ k * m (List.ofFn αs)

/-- Full normalized density coarse cumulant array `J₀^{k - 1} · κ_k(α₀, …, α_{k-1})`. -/
def normCumulantArray (J₀ : ℕ) (m : List (Fin J₀) → ℂ) (k : ℕ) (αs : Fin k → Fin J₀) : ℂ :=
  (J₀ : ℂ) ^ (k - 1) * coarseCumulant J₀ m k αs

/-- Explicit finite inductive type of rooted noncrossing block-trees (rooted cacti / NC partitions)
of degree `k` (`k = 0` is the empty leaf; for `k ≥ 1`, a root block `V ⊆ Fin k` containing `0`
together with one child `RootedCactus (gapLen V s)` for each gap `s : Fin V.card`). -/
inductive RootedCactus : ℕ → Type
  | empty : RootedCactus 0
  | node {k : ℕ} (V : Finset (Fin (k + 1))) (h0 : (⟨0, Nat.succ_pos k⟩ : Fin (k + 1)) ∈ V)
      (children : ∀ s : Fin V.card, RootedCactus (gapLen V s)) : RootedCactus (k + 1)

/-- Auxiliary finite Cartesian product of child cactus lists over the gaps of an outer block `V`. -/
private def prodCactusChildren {k : ℕ} (V : Finset (Fin (k + 1)))
    (childLists : ∀ s : Fin V.card, List (RootedCactus (gapLen V s))) :
    (m : ℕ) → (hm : m ≤ V.card) →
    List (∀ s : Fin m, RootedCactus (gapLen V ⟨s.val, lt_of_lt_of_le s.isLt hm⟩))
  | 0, _ => [fun s => Fin.elim0 s]
  | m + 1, hm =>
      (prodCactusChildren V childLists m (Nat.le_of_succ_le hm)).flatMap fun prev =>
        (childLists ⟨m, hm⟩).map fun cur =>
          fun s =>
            if hs : s.val < m then prev ⟨s.val, hs⟩
            else
              have heq : s.val = m := by omega
              cast (by congr 2; exact Fin.ext heq.symm) cur

private theorem mem_prodCactusChildren {k : ℕ} (V : Finset (Fin (k + 1)))
    (childLists : ∀ s : Fin V.card, List (RootedCactus (gapLen V s))) :
    ∀ (m : ℕ) (hm : m ≤ V.card)
      (ch : ∀ s : Fin m, RootedCactus (gapLen V ⟨s.val, lt_of_lt_of_le s.isLt hm⟩)),
      (∀ s : Fin m, ch s ∈ childLists ⟨s.val, lt_of_lt_of_le s.isLt hm⟩) →
      ch ∈ prodCactusChildren V childLists m hm
  | 0, _, ch, _ => by
      simp only [prodCactusChildren, List.mem_singleton]
      funext s; exact Fin.elim0 s
  | m + 1, hm, ch, hmem => by
      simp only [prodCactusChildren, List.mem_flatMap, List.mem_map]
      refine ⟨fun s : Fin m => ch ⟨s.val, Nat.lt_succ_of_lt s.isLt⟩,
        mem_prodCactusChildren V childLists m (Nat.le_of_succ_le hm) _
          (fun s => hmem ⟨s.val, Nat.lt_succ_of_lt s.isLt⟩),
        ch ⟨m, Nat.lt_succ_self m⟩, hmem ⟨m, Nat.lt_succ_self m⟩, ?_⟩
      funext s
      by_cases hs : s.val < m
      · simp [hs]
      · simp only [hs, ↓reduceDIte]
        have hs_lt : s.val < m + 1 := s.isLt
        have heq : s = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (show s.val = m by omega)
        subst heq
        rfl

/-- Explicit finite enumeration `allRootedCacti k : List (RootedCactus k)` covering every
rooted noncrossing block-tree of degree `k`. -/
def allRootedCacti : (k : ℕ) → List (RootedCactus k)
  | 0 => [RootedCactus.empty]
  | k + 1 =>
      let s := (Finset.univ : Finset (Finset (Fin (k + 1)))).filter
        fun V => (⟨0, Nat.succ_pos k⟩ : Fin (k + 1)) ∈ V
      s.attach.toList.flatMap fun ⟨V, hV⟩ =>
        let h0 : (⟨0, Nat.succ_pos k⟩ : Fin (k + 1)) ∈ V := (Finset.mem_filter.mp hV).2
        let childLists : ∀ t : Fin V.card, List (RootedCactus (gapLen V t)) :=
          fun t =>
            have _hlt : gapLen V t < k + 1 := gapLen_lt V t
            allRootedCacti (gapLen V t)
        (prodCactusChildren V childLists V.card le_rfl).map fun ch =>
          RootedCactus.node V h0 fun t => ch t
termination_by k => k

/-- Completeness of `allRootedCacti`: every rooted cactus of degree `k` appears in `allRootedCacti k`. -/
theorem allRootedCacti_complete : ∀ {k : ℕ} (T : RootedCactus k), T ∈ allRootedCacti k
  | 0, RootedCactus.empty => by simp [allRootedCacti]
  | k + 1, RootedCactus.node V h0 children => by
      rw [allRootedCacti]
      simp only [List.mem_flatMap, List.mem_map, Finset.mem_toList]
      have hVmem : V ∈ (Finset.univ : Finset (Finset (Fin (k + 1)))).filter
          (fun W => (⟨0, Nat.succ_pos k⟩ : Fin (k + 1)) ∈ W) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩
      refine ⟨⟨V, hVmem⟩, Finset.mem_attach _ _, children, ?_, rfl⟩
      exact mem_prodCactusChildren V _ V.card le_rfl children fun t =>
        allRootedCacti_complete (children t)

/-- Normalized density value of a rooted cactus `T : RootedCactus k` on label tuple `αs`,
carrying EVERY explicit normalized equality factor `normEqFactor J₀ αs (gapLeftIdx) (gapRightIdx) = J₀ · 1_{eq}`
at every nonempty gap together with the proper `A_{J₀}`-valued coarse cumulants `normCumulantArray`. -/
def cactusArrayVal (J₀ : ℕ) (m : List (Fin J₀) → ℂ) :
    {k : ℕ} → RootedCactus k → (Fin k → Fin J₀) → ℂ
  | 0, RootedCactus.empty, _ => 1
  | k + 1, RootedCactus.node V _ children, αs =>
      normCumulantArray J₀ m (k := V.card) (outerBlockLabels V αs) *
      ∏ s : Fin V.card,
        if hpos : 0 < gapLen V s then
          normEqFactor J₀ αs (gapLeftIdx V s hpos) (gapRightIdx (Nat.succ_pos k) V s) *
          cactusArrayVal J₀ m (children s) (gapSubword V αs s)
        else 1

/-- Finite upper projective norm in the bounded indicator tensor basis: unweighted sum of
absolute entries `∑ αs, ‖A αs‖`. -/
def projEntryNorm {J₀ k : ℕ} (A : (Fin k → Fin J₀) → ℂ) : ℝ :=
  ∑ αs : Fin k → Fin J₀, ‖A αs‖

theorem projEntryNorm_nonneg {J₀ k : ℕ} (A : (Fin k → Fin J₀) → ℂ) :
    0 ≤ projEntryNorm A :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

/-- Exact contractivity of `projEntryNorm` under ANY stratum / repeated-middle restriction
(zero extra `J₀` factor). -/
theorem projEntryNorm_restrict_le {J₀ k : ℕ} (A : (Fin k → Fin J₀) → ℂ)
    (P : (Fin k → Fin J₀) → Prop) [DecidablePred P] :
    ∑ αs ∈ Finset.univ.filter P, ‖A αs‖ ≤ projEntryNorm A :=
  Finset.sum_le_univ_sum_of_nonneg fun _ => norm_nonneg _

/-- Pointwise entry bound from `projEntryNorm`. -/
theorem norm_le_projEntryNorm {J₀ k : ℕ} (A : (Fin k → Fin J₀) → ℂ) (αs : Fin k → Fin J₀) :
    ‖A αs‖ ≤ projEntryNorm A :=
  Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ αs)

/-- Explicit equality-partition stratum weight `∏_{e ∈ E} J₀ · 1_{α_{e.1} = α_{e.2}}`. -/
def eqPartitionArray (J₀ : ℕ) (k : ℕ) (E : Finset (Fin k × Fin k))
    (A : (Fin k → Fin J₀) → ℂ) (αs : Fin k → Fin J₀) : ℂ :=
  (∏ e ∈ E, normEqFactor J₀ αs e.1 e.2) * A αs

/-- Full degree-12 finite array discrepancy combining all normalized moments, proper coarse-algebra
cumulants, and rooted cactus / equality-partition arrays through `K_B = 12`. -/
def coarseArrayDiscrepancy (J₀ : ℕ) (m₁ m₂ : List (Fin J₀) → ℂ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 coarseCensusMaxDeg,
    (projEntryNorm (fun αs : Fin k → Fin J₀ => normMomentArray J₀ m₁ k αs - normMomentArray J₀ m₂ k αs) +
     projEntryNorm (fun αs : Fin k → Fin J₀ => normCumulantArray J₀ m₁ k αs - normCumulantArray J₀ m₂ k αs) +
     ((allRootedCacti k).map fun T =>
        projEntryNorm (fun αs : Fin k → Fin J₀ => cactusArrayVal J₀ m₁ T αs - cactusArrayVal J₀ m₂ T αs)).sum)

theorem coarseArrayDiscrepancy_nonneg (J₀ : ℕ) (m₁ m₂ : List (Fin J₀) → ℂ) :
    0 ≤ coarseArrayDiscrepancy J₀ m₁ m₂ := by
  unfold coarseArrayDiscrepancy
  refine Finset.sum_nonneg fun k _ => add_nonneg (add_nonneg (projEntryNorm_nonneg _) (projEntryNorm_nonneg _)) ?_
  exact List.sum_nonneg fun x hx => by
    obtain ⟨T, _, rfl⟩ := List.mem_map.mp hx
    exact projEntryNorm_nonneg _

theorem coarseArrayDiscrepancy_self (J₀ : ℕ) (m : List (Fin J₀) → ℂ) :
    coarseArrayDiscrepancy J₀ m m = 0 := by
  unfold coarseArrayDiscrepancy
  refine Finset.sum_eq_zero fun k _ => ?_
  have h1 : projEntryNorm (fun αs : Fin k → Fin J₀ => normMomentArray J₀ m k αs - normMomentArray J₀ m k αs) = 0 := by
    simp [projEntryNorm]
  have h2 : projEntryNorm (fun αs : Fin k → Fin J₀ => normCumulantArray J₀ m k αs - normCumulantArray J₀ m k αs) = 0 := by
    simp [projEntryNorm]
  have h3 : ((allRootedCacti k).map fun T =>
      projEntryNorm (fun αs : Fin k → Fin J₀ => cactusArrayVal J₀ m T αs - cactusArrayVal J₀ m T αs)).sum = 0 := by
    refine List.sum_eq_zero fun x hx => ?_
    obtain ⟨T, _, rfl⟩ := List.mem_map.mp hx
    simp [projEntryNorm]
  rw [h1, h2, h3]; ring

/-- Helper: every `coarseCumulant J₀ m k αs` converges when all moments of length `≤ k` converge. -/
theorem coarseCumulant_tendsto {J₀ : ℕ} {mSeq : ℕ → List (Fin J₀) → ℂ}
    {mLim : List (Fin J₀) → ℂ} {Kmax : ℕ}
    (hm : ∀ αs : List (Fin J₀), αs.length ≤ Kmax → Tendsto (fun j => mSeq j αs) atTop (𝓝 (mLim αs))) :
    ∀ k ≤ Kmax, ∀ αs : Fin k → Fin J₀,
      Tendsto (fun j => coarseCumulant J₀ (mSeq j) k αs) atTop (𝓝 (coarseCumulant J₀ mLim k αs)) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk αs
    cases k with
    | zero =>
      simp only [coarseCumulant]
      exact tendsto_const_nhds
    | succ k' =>
      simp only [coarseCumulant]
      have hM : Tendsto (fun j => coarseCondMoment J₀ (mSeq j) (List.ofFn αs)) atTop
          (𝓝 (coarseCondMoment J₀ mLim (List.ofFn αs))) :=
        (hm (List.ofFn αs) (by simpa using hk)).const_mul (J₀ : ℂ)
      refine hM.sub (tendsto_finset_sum _ fun V _ => ?_)
      have hne := (Finset.mem_filter.mp V.2).2.2
      have hlt : V.1.card < k' + 1 := by
        simpa using Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hne)
      have hcum := ih V.1.card hlt (le_trans hlt.le hk) (outerBlockLabels V.1 αs)
      have hprod : Tendsto (fun j => ∏ s : Fin V.1.card,
            outerGapFactor J₀ (mSeq j) (Nat.succ_pos k') V.1 αs s) atTop
          (𝓝 (∏ s : Fin V.1.card, outerGapFactor J₀ mLim (Nat.succ_pos k') V.1 αs s)) := by
        refine tendsto_finset_prod Finset.univ fun s _ => ?_
        unfold outerGapFactor
        split_ifs
        · have hglen : (List.ofFn (gapSubword V.1 αs s)).length ≤ Kmax := by
            simp only [List.length_ofFn]
            exact le_trans (gapLen_lt V.1 s).le hk
          exact (hm _ hglen).const_mul (J₀ : ℂ)
        · exact tendsto_const_nhds
        · exact tendsto_const_nhds
      exact hcum.mul hprod

/-- Every rooted cactus array value converges when all moments of length `≤ k` converge. -/
theorem cactusArrayVal_tendsto {J₀ : ℕ} {mSeq : ℕ → List (Fin J₀) → ℂ}
    {mLim : List (Fin J₀) → ℂ} {Kmax : ℕ}
    (hm : ∀ αs : List (Fin J₀), αs.length ≤ Kmax → Tendsto (fun j => mSeq j αs) atTop (𝓝 (mLim αs))) :
    ∀ {k : ℕ}, k ≤ Kmax → ∀ (T : RootedCactus k) (αs : Fin k → Fin J₀),
      Tendsto (fun j => cactusArrayVal J₀ (mSeq j) T αs) atTop (𝓝 (cactusArrayVal J₀ mLim T αs)) := by
  intro k hk T
  induction T with
  | empty =>
    intro αs; simp only [cactusArrayVal]; exact tendsto_const_nhds
  | @node k' V h0 children ih =>
    intro αs
    simp only [cactusArrayVal]
    have hVle : V.card ≤ Kmax := le_trans (by simpa using Finset.card_le_univ V) hk
    have hcum : Tendsto (fun j => normCumulantArray J₀ (mSeq j) V.card (outerBlockLabels V αs)) atTop
        (𝓝 (normCumulantArray J₀ mLim V.card (outerBlockLabels V αs))) :=
      (coarseCumulant_tendsto hm V.card hVle (outerBlockLabels V αs)).const_mul _
    refine hcum.mul (tendsto_finset_prod Finset.univ fun s _ => ?_)
    split_ifs with hpos
    · have hgle : gapLen V s ≤ Kmax := le_trans (gapLen_lt V s).le hk
      exact (ih s hgle (gapSubword V αs s)).const_mul _
    · exact tendsto_const_nhds

/-- Full degree-12 finite array discrepancy converges to `0` at every fixed stage `J₀ = 2^j`
for the calibrated coarse reference `calRef hJ₀D (recRef l R_i)`. -/
theorem coarseArrayDiscrepancy_calRef_tendsto_zero {l : ℝ} (h : 0 < l) (L : ComplexLaboratory l)
    (j : ℕ) :
    ∀ ε > 0, ∀ᶠ i in atTop, ∀ (hdiv : 2 ^ j ∣ Quenched.dim (L.N i)),
      coarseArrayDiscrepancy (2 ^ j)
        (coarseMoment hdiv (calRef hdiv (recRef l (slot L.cfrozen.toFrozen i))))
        (nativeCoarseMoment h (Nat.two_pow_pos j)) < ε := by
  intro ε hε
  let J₀ : ℕ := 2 ^ j
  have hJ₀ : 0 < J₀ := Nat.two_pow_pos j
  -- Define a total moment sequence agreeing with `coarseMoment` whenever `J₀ ∣ D_i`
  let mSeq : ℕ → List (Fin J₀) → ℂ := fun i αs =>
    if hdiv : J₀ ∣ Quenched.dim (L.N i) then
      coarseMoment hdiv (calRef hdiv (recRef l (slot L.cfrozen.toFrozen i))) αs
    else nativeCoarseMoment h hJ₀ αs
  have hm_lim : ∀ αs : List (Fin J₀), αs.length ≤ coarseCensusMaxDeg →
      Tendsto (fun i => mSeq i αs) atTop (𝓝 (nativeCoarseMoment h hJ₀ αs)) := by
    intro αs _
    rw [Metric.tendsto_nhds]
    intro η hη
    filter_upwards [coarseMoment_calRef_tendsto h L hJ₀ αs η hη] with i hi
    dsimp only [mSeq]
    split_ifs with hdiv
    · rw [dist_eq_norm]; exact hi hdiv
    · simp [hη]
  have hdisc_lim : Tendsto (fun i => coarseArrayDiscrepancy J₀ (mSeq i) (nativeCoarseMoment h hJ₀))
      atTop (𝓝 (coarseArrayDiscrepancy J₀ (nativeCoarseMoment h hJ₀) (nativeCoarseMoment h hJ₀))) := by
    unfold coarseArrayDiscrepancy
    refine tendsto_finset_sum _ fun k hk => ?_
    have hkle : k ≤ coarseCensusMaxDeg := (Finset.mem_Icc.mp hk).2
    have h1 : Tendsto (fun i => projEntryNorm (fun αs : Fin k → Fin J₀ =>
          normMomentArray J₀ (mSeq i) k αs - normMomentArray J₀ (nativeCoarseMoment h hJ₀) k αs))
        atTop (𝓝 (projEntryNorm (fun αs : Fin k → Fin J₀ =>
          normMomentArray J₀ (nativeCoarseMoment h hJ₀) k αs -
          normMomentArray J₀ (nativeCoarseMoment h hJ₀) k αs))) := by
      unfold projEntryNorm
      refine tendsto_finset_sum _ fun αs _ => ?_
      exact (((hm_lim (List.ofFn αs) (by simpa using hkle)).const_mul _).sub tendsto_const_nhds).norm
    have h2 : Tendsto (fun i => projEntryNorm (fun αs : Fin k → Fin J₀ =>
          normCumulantArray J₀ (mSeq i) k αs - normCumulantArray J₀ (nativeCoarseMoment h hJ₀) k αs))
        atTop (𝓝 (projEntryNorm (fun αs : Fin k → Fin J₀ =>
          normCumulantArray J₀ (nativeCoarseMoment h hJ₀) k αs -
          normCumulantArray J₀ (nativeCoarseMoment h hJ₀) k αs))) := by
      unfold projEntryNorm
      refine tendsto_finset_sum _ fun αs _ => ?_
      exact (((coarseCumulant_tendsto hm_lim k hkle αs).const_mul _).sub tendsto_const_nhds).norm
    have h3 : Tendsto (fun i => ((allRootedCacti k).map fun T =>
          projEntryNorm (fun αs : Fin k → Fin J₀ =>
            cactusArrayVal J₀ (mSeq i) T αs - cactusArrayVal J₀ (nativeCoarseMoment h hJ₀) T αs)).sum)
        atTop (𝓝 (((allRootedCacti k).map fun T =>
          projEntryNorm (fun αs : Fin k → Fin J₀ =>
            cactusArrayVal J₀ (nativeCoarseMoment h hJ₀) T αs -
            cactusArrayVal J₀ (nativeCoarseMoment h hJ₀) T αs)).sum)) := by
      have hlist : ∀ (L_c : List (RootedCactus k)),
          Tendsto (fun i => (L_c.map fun T =>
            projEntryNorm (fun αs : Fin k → Fin J₀ =>
              cactusArrayVal J₀ (mSeq i) T αs - cactusArrayVal J₀ (nativeCoarseMoment h hJ₀) T αs)).sum)
          atTop (𝓝 ((L_c.map fun T =>
            projEntryNorm (fun αs : Fin k → Fin J₀ =>
              cactusArrayVal J₀ (nativeCoarseMoment h hJ₀) T αs -
              cactusArrayVal J₀ (nativeCoarseMoment h hJ₀) T αs)).sum)) := by
        intro L_c
        induction L_c with
        | nil => exact tendsto_const_nhds
        | cons T rest ihL =>
          simp only [List.map_cons, List.sum_cons]
          refine Tendsto.add ?_ ihL
          unfold projEntryNorm
          refine tendsto_finset_sum _ fun αs _ => ?_
          exact ((cactusArrayVal_tendsto hm_lim hkle T αs).sub tendsto_const_nhds).norm
      exact hlist (allRootedCacti k)
    exact (h1.add h2).add h3
  rw [coarseArrayDiscrepancy_self] at hdisc_lim
  filter_upwards [Metric.tendsto_nhds.mp hdisc_lim ε hε] with i hi hdiv
  have heq : mSeq i = coarseMoment hdiv (calRef hdiv (recRef l (slot L.cfrozen.toFrozen i))) := by
    funext αs; dsimp only [mSeq]; rw [dif_pos hdiv]
  rw [dist_zero_right, Real.norm_of_nonneg (coarseArrayDiscrepancy_nonneg _ _ _), heq] at hi
  exact hi

end CoarseCensus

/-! ### Section 3: Mesh diameter `d₀`, `q`-Hermite `H^{-s}` (`s = 37 > 36`) weak error, stage selector, and slow schedule -/

section StageSelection

/-- Identification of `WallInverse.cut` with `coarseEndpoint`. -/
theorem cut_eq_coarseEndpoint {l : ℝ} (h : 0 < l) {J₀ : ℕ} (hJ₀ : 0 < J₀) {m : ℕ} (hm : m ≤ J₀) :
    WallInverse.cut h hJ₀ m = coarseEndpoint h hJ₀ m hm := by
  apply (cumulative_geometry h).2.1.injOn (WallInverse.cut_mem h hJ₀ m)
    (coarseEndpoint_mem h hJ₀ m hm)
  rw [WallInverse.cut_at h hJ₀ m hm, coarseEndpoint_cumulative h hJ₀ m hm]

/-- Exact formula `WallInverse.width h hJ₀ α = coarseEndpoint (α + 1) - coarseEndpoint α`. -/
theorem width_eq_coarseEndpoint_sub {l : ℝ} (h : 0 < l) {J₀ : ℕ} (hJ₀ : 0 < J₀) (α : Fin J₀) :
    WallInverse.width h hJ₀ α =
      coarseEndpoint h hJ₀ (α.val + 1) α.isLt - coarseEndpoint h hJ₀ α.val α.isLt.le := by
  unfold WallInverse.width
  rw [cut_eq_coarseEndpoint h hJ₀ α.isLt, cut_eq_coarseEndpoint h hJ₀ α.isLt.le]

/-- Coarse quantile cell diameter `d_{0,j} = max_{α : Fin J₀} (q_{α+1} - q_α)`. -/
def coarseMeshDiam {l : ℝ} (h : 0 < l) {J₀ : ℕ} (hJ₀ : 0 < J₀) : ℝ :=
  Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hJ₀⟩⟩) fun α : Fin J₀ =>
    WallInverse.width h hJ₀ α

theorem width_le_coarseMeshDiam {l : ℝ} (h : 0 < l) {J₀ : ℕ} (hJ₀ : 0 < J₀) (α : Fin J₀) :
    WallInverse.width h hJ₀ α ≤ coarseMeshDiam h hJ₀ := by
  unfold coarseMeshDiam
  exact Finset.le_sup' (f := fun β : Fin J₀ => WallInverse.width h hJ₀ β) (Finset.mem_univ α)

theorem coarseMeshDiam_nonneg {l : ℝ} (h : 0 < l) {J₀ : ℕ} (hJ₀ : 0 < J₀) :
    0 ≤ coarseMeshDiam h hJ₀ := by
  have h0 : WallInverse.width h hJ₀ ⟨0, hJ₀⟩ ≤ coarseMeshDiam h hJ₀ :=
    width_le_coarseMeshDiam h hJ₀ ⟨0, hJ₀⟩
  have hpos : 0 < WallInverse.width h hJ₀ ⟨0, hJ₀⟩ := by
    rw [width_eq_coarseEndpoint_sub h hJ₀ ⟨0, hJ₀⟩]
    exact sub_pos.mpr (coarseEndpoint_strictMono h hJ₀ (Nat.zero_le _) hJ₀ (Nat.lt_succ_self 0))
  exact le_trans hpos.le h0

/-- Exact `d₀ ≤ C_w J₀^{-2/3}` mesh decay from `WallSwapTransport.width_le_quantileWidthConst`. -/
theorem coarseMeshDiam_le {l : ℝ} (h : 0 < l) {J₀ : ℕ} (hJ₀ : 0 < J₀) :
    coarseMeshDiam h hJ₀ ≤ quantileWidthConst h * ((J₀ : ℝ) ^ (-(2 / 3 : ℝ))) := by
  unfold coarseMeshDiam
  exact Finset.sup'_le _ _ fun α _ => width_le_quantileWidthConst h hJ₀ α

/-- Exact `J₀ · d₀² ≤ C_w² J₀^{-1/3}` quadratic mesh decay. -/
theorem coarseMeshQuad_le {l : ℝ} (h : 0 < l) {J₀ : ℕ} (hJ₀ : 0 < J₀) :
    (J₀ : ℝ) * (coarseMeshDiam h hJ₀) ^ 2 ≤
      (quantileWidthConst h) ^ 2 * ((J₀ : ℝ) ^ (-(1 / 3 : ℝ))) := by
  have hJ₀p : (0 : ℝ) < (J₀ : ℝ) := Nat.cast_pos.mpr hJ₀
  have hd := coarseMeshDiam_le h hJ₀
  have hsq : (coarseMeshDiam h hJ₀) ^ 2 ≤
      (quantileWidthConst h) ^ 2 * ((J₀ : ℝ) ^ (-(4 / 3 : ℝ))) := by
    have h1 := pow_le_pow_left₀ (coarseMeshDiam_nonneg h hJ₀) hd 2
    rw [mul_pow, ← Real.rpow_natCast ((J₀ : ℝ) ^ (-(2 / 3 : ℝ))) 2,
      ← Real.rpow_mul hJ₀p.le] at h1
    simpa [show (-(2 / 3 : ℝ)) * (2 : ℝ) = -(4 / 3 : ℝ) by norm_num] using h1
  calc (J₀ : ℝ) * (coarseMeshDiam h hJ₀) ^ 2
      ≤ (J₀ : ℝ) * ((quantileWidthConst h) ^ 2 * ((J₀ : ℝ) ^ (-(4 / 3 : ℝ)))) :=
        mul_le_mul_of_nonneg_left hsq hJ₀p.le
    _ = (quantileWidthConst h) ^ 2 * ((J₀ : ℝ) ^ (1 : ℝ) * (J₀ : ℝ) ^ (-(4 / 3 : ℝ))) := by
        rw [Real.rpow_one]; ring
    _ = (quantileWidthConst h) ^ 2 * ((J₀ : ℝ) ^ (-(1 / 3 : ℝ))) := by
        rw [← Real.rpow_add hJ₀p]; norm_num

/-- Infinite `q`-Pochhammer symbol `(q; q)_∞ = ∏_{j ≥ 0} (1 - q^{j+1})`. -/
def qPochInf (l : ℝ) : ℝ :=
  ∏' j : ℕ, (1 - (canonicalHeatQ l) ^ (j + 1))

theorem qPochInf_pos {l : ℝ} (h : 0 < l) : 0 < qPochInf l := by
  let q := canonicalHeatQ l
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr h)
  have hpos : ∀ j : ℕ, 0 < 1 - q ^ (j + 1) := fun j =>
    sub_pos.mpr (pow_lt_one₀ hq0.le hq1 (Nat.succ_ne_zero j))
  have hsum : Summable (fun j : ℕ => Real.log (1 - q ^ (j + 1))) := by
    refine Summable.of_norm_bounded ((summable_geometric_of_lt_one hq0.le hq1).mul_left (q / (1 - q))) fun j => ?_
    have hle1 : 1 - q ^ (j + 1) ≤ 1 := by linarith [pow_pos hq0 (j + 1)]
    have hge : 1 - q ≤ 1 - q ^ (j + 1) := by
      have : q ^ (j + 1) ≤ q := by
        rw [pow_succ']
        exact mul_le_of_le_one_right hq0.le (pow_le_one₀ hq0.le hq1.le)
      linarith
    have hln : Real.log (1 - q ^ (j + 1)) ≤ 0 := Real.log_nonpos (hpos j).le hle1
    rw [Real.norm_eq_abs, abs_of_nonpos hln, ← Real.log_inv]
    have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr (hpos j))
    have h2 : (1 - q ^ (j + 1))⁻¹ - 1 = q ^ (j + 1) / (1 - q ^ (j + 1)) := by
      field_simp [(hpos j).ne']; ring
    have h3 : q ^ (j + 1) / (1 - q ^ (j + 1)) ≤ (q / (1 - q)) * q ^ j := by
      calc q ^ (j + 1) / (1 - q ^ (j + 1))
          ≤ q ^ (j + 1) / (1 - q) :=
            div_le_div_of_nonneg_left (pow_nonneg hq0.le _) (sub_pos.mpr hq1) hge
        _ = (q / (1 - q)) * q ^ j := by rw [pow_succ']; ring
    exact h1.trans (h2 ▸ h3)
  unfold qPochInf
  rw [← Real.rexp_tsum_eq_tprod hpos hsum]
  exact Real.exp_pos _

theorem qPochInf_le_prefix {l : ℝ} (h : 0 < l) (n : ℕ) :
    qPochInf l ≤ canonicalQPochhammerPrefix (canonicalHeatQ l) n := by
  let q := canonicalHeatQ l
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr h)
  have hpos : ∀ j : ℕ, 0 < 1 - q ^ (j + 1) := fun j =>
    sub_pos.mpr (pow_lt_one₀ hq0.le hq1 (Nat.succ_ne_zero j))
  have hle1 : ∀ j : ℕ, 1 - q ^ (j + 1) ≤ 1 := fun j => by linarith [pow_pos hq0 (j + 1)]
  have hsum : Summable (fun j : ℕ => Real.log (1 - q ^ (j + 1))) := by
    refine Summable.of_norm_bounded ((summable_geometric_of_lt_one hq0.le hq1).mul_left (q / (1 - q))) fun j => ?_
    have hge : 1 - q ≤ 1 - q ^ (j + 1) := by
      have : q ^ (j + 1) ≤ q := by rw [pow_succ']; exact mul_le_of_le_one_right hq0.le (pow_le_one₀ hq0.le hq1.le)
      linarith
    have hln : Real.log (1 - q ^ (j + 1)) ≤ 0 := Real.log_nonpos (hpos j).le (hle1 j)
    rw [Real.norm_eq_abs, abs_of_nonpos hln, ← Real.log_inv]
    have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr (hpos j))
    have h2 : (1 - q ^ (j + 1))⁻¹ - 1 = q ^ (j + 1) / (1 - q ^ (j + 1)) := by
      field_simp [(hpos j).ne']; ring
    have h3 : q ^ (j + 1) / (1 - q ^ (j + 1)) ≤ (q / (1 - q)) * q ^ j := by
      calc q ^ (j + 1) / (1 - q ^ (j + 1))
          ≤ q ^ (j + 1) / (1 - q) :=
            div_le_div_of_nonneg_left (pow_nonneg hq0.le _) (sub_pos.mpr hq1) hge
        _ = (q / (1 - q)) * q ^ j := by rw [pow_succ']; ring
    exact h1.trans (h2 ▸ h3)
  have hlog_le : (∑' j : ℕ, Real.log (1 - q ^ (j + 1))) ≤
      ∑ j ∈ Finset.range n, Real.log (1 - q ^ (j + 1)) := by
    rw [← Summable.sum_add_tsum_nat_add n hsum]
    have htail : (∑' j : ℕ, Real.log (1 - q ^ (j + n + 1))) ≤ 0 :=
      tsum_nonpos fun j => Real.log_nonpos (hpos (j + n)).le (hle1 (j + n))
    linarith
  have hexp_pref : Real.exp (∑ j ∈ Finset.range n, Real.log (1 - q ^ (j + 1))) =
      canonicalQPochhammerPrefix q n := by
    rw [Real.exp_sum]
    refine Finset.prod_congr rfl fun j _ => Real.exp_log (hpos j)
  unfold qPochInf
  rw [← Real.rexp_tsum_eq_tprod hpos hsum, ← hexp_pref]
  exact Real.exp_le_exp.mpr hlog_le

theorem qPochPrefix_le_one {l : ℝ} (h : 0 < l) (n : ℕ) :
    canonicalQPochhammerPrefix (canonicalHeatQ l) n ≤ 1 := by
  let q := canonicalHeatQ l
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr h)
  unfold canonicalQPochhammerPrefix
  exact Finset.prod_le_one (fun j _ => (sub_pos.mpr (pow_lt_one₀ hq0.le hq1 (Nat.succ_ne_zero j))).le)
    (fun j _ => by linarith [pow_pos hq0 (j + 1)])

/-- Orthonormal native `q`-Hermite basis function on `Cell l = [-a_λ, a_λ]`. -/
def qHermiteBasis {l : ℝ} (_h : 0 < l) (n : ℕ) : SingleTest l where
  toFun x :=
    (canonicalCircleQHermite (T := 2 * Real.pi) l n (mehlerLift l x.val)).re /
      Real.sqrt (canonicalQPochhammerPrefix (canonicalHeatQ l) n)
  continuous_toFun := by
    have hcont_c : Continuous (fun θ : CanonicalHalfAngle =>
        canonicalCircleQHermite (T := 2 * Real.pi) l n θ) := by
      unfold canonicalCircleQHermite
      exact continuous_finset_sum _ fun j _ => continuous_const.mul (_root_.fourier _).continuous
    exact ((Complex.continuous_re.comp hcont_c).comp ((continuous_mehlerLift l).comp continuous_subtype_val)).div_const _

/-- Explicit `q`-Hermite growth constant `B_q = (q; q)_∞^{-5/2}`. -/
def qHermiteConst (l : ℝ) : ℝ :=
  (qPochInf l) ^ (-(5 / 2 : ℝ))

theorem qHermiteConst_pos {l : ℝ} (h : 0 < l) : 0 < qHermiteConst l :=
  Real.rpow_pos_of_pos (qPochInf_pos h) _

/-- Linear-in-`n` sup-norm bound `‖qHermiteBasis h n‖ ≤ B_q · (n + 1)` on `[-a_λ, a_λ]`. -/
theorem qHermiteBasis_norm_le {l : ℝ} (h : 0 < l) (n : ℕ) :
    ‖qHermiteBasis h n‖ ≤ qHermiteConst l * ((n : ℝ) + 1) := by
  let q := canonicalHeatQ l
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr h)
  have hpInf : 0 < qPochInf l := qPochInf_pos h
  have hpn : 0 < canonicalQPochhammerPrefix q n := canonical_q_pochhammer_prefix_pos hq0.le hq1 n
  have hchoose_le : ∀ j ∈ Finset.range (n + 1),
      0 ≤ canonicalQChoose q n j ∧ canonicalQChoose q n j ≤ (qPochInf l)⁻¹ ^ 2 := by
    intro j hj
    have hjle : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hpj := canonical_q_pochhammer_prefix_pos hq0.le hq1 j
    have hpnj := canonical_q_pochhammer_prefix_pos hq0.le hq1 (n - j)
    unfold canonicalQChoose
    rw [if_pos hjle]
    refine ⟨div_nonneg hpn.le (mul_pos hpj hpnj).le, ?_⟩
    have hnum : canonicalQPochhammerPrefix q n ≤ 1 := qPochPrefix_le_one h n
    have hden : (qPochInf l) ^ 2 ≤ canonicalQPochhammerPrefix q j * canonicalQPochhammerPrefix q (n - j) := by
      rw [sq]
      exact mul_le_mul (qPochInf_le_prefix h j) (qPochInf_le_prefix h (n - j)) hpInf.le hpj.le
    calc canonicalQPochhammerPrefix q n / (canonicalQPochhammerPrefix q j * canonicalQPochhammerPrefix q (n - j))
        ≤ 1 / (qPochInf l) ^ 2 :=
          div_le_div₀ zero_le_one hnum (sq_pos_of_pos hpInf) hden
      _ = (qPochInf l)⁻¹ ^ 2 := by rw [one_div, inv_pow]
  rw [ContinuousMap.norm_le _ (mul_nonneg (qHermiteConst_pos h).le (by positivity))]
  intro x
  unfold qHermiteBasis
  dsimp only [ContinuousMap.coe_mk]
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.sqrt_pos.mpr hpn)]
  have hre_le : |(canonicalCircleQHermite (T := 2 * Real.pi) l n (mehlerLift l x.val)).re| ≤
      ((n : ℝ) + 1) * (qPochInf l)⁻¹ ^ 2 := by
    refine (Complex.abs_re_le_norm _).trans ?_
    unfold canonicalCircleQHermite
    calc ‖∑ j ∈ Finset.range (n + 1), (canonicalQChoose q n j : ℂ) * _root_.fourier ((n : ℤ) - 2 * j) (mehlerLift l x.val)‖
        ≤ ∑ j ∈ Finset.range (n + 1), ‖(canonicalQChoose q n j : ℂ) * _root_.fourier ((n : ℤ) - 2 * j) (mehlerLift l x.val)‖ :=
          norm_sum_le _ _
      _ = ∑ j ∈ Finset.range (n + 1), |canonicalQChoose q n j| := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
            show ‖_root_.fourier ((n : ℤ) - 2 * j) (mehlerLift l x.val)‖ = 1 from Circle.norm_coe _, mul_one]
      _ ≤ ∑ _j ∈ Finset.range (n + 1), (qPochInf l)⁻¹ ^ 2 := by
          refine Finset.sum_le_sum fun j hj => ?_
          rw [abs_of_nonneg (hchoose_le j hj).1]
          exact (hchoose_le j hj).2
      _ = ((n : ℝ) + 1) * (qPochInf l)⁻¹ ^ 2 := by simp
  have hsq_ge : Real.sqrt (qPochInf l) ≤ Real.sqrt (canonicalQPochhammerPrefix q n) :=
    Real.sqrt_le_sqrt (qPochInf_le_prefix h n)
  calc |(canonicalCircleQHermite (T := 2 * Real.pi) l n (mehlerLift l x.val)).re| /
        Real.sqrt (canonicalQPochhammerPrefix q n)
      ≤ (((n : ℝ) + 1) * (qPochInf l)⁻¹ ^ 2) / Real.sqrt (qPochInf l) :=
        div_le_div₀ (by positivity) hre_le (Real.sqrt_pos.mpr hpInf) hsq_ge
    _ = qHermiteConst l * ((n : ℝ) + 1) := by
        unfold qHermiteConst
        rw [Real.sqrt_eq_rpow, inv_pow, ← Real.rpow_natCast (qPochInf l) 2, ← Real.rpow_neg hpInf.le,
          mul_div_assoc, ← Real.rpow_sub hpInf]
        norm_num; ring

/-- Cell average `E_{J₀}(f)(α) = J₀ ∫_{q_α}^{q_{α+1}} f(x) bohrRawQDensity(x) dx` of a continuous
test function `f : SingleTest l` on coarse quantile cell `α`. -/
def coarseCellAvg {l : ℝ} (h : 0 < l) {J₀ : ℕ} (hJ₀ : 0 < J₀) (f : SingleTest l) (α : Fin J₀) : ℝ :=
  (J₀ : ℝ) * ∫ x in coarseEndpoint h hJ₀ α.val α.isLt.le..coarseEndpoint h hJ₀ (α.val + 1) α.isLt,
    f (point h x) * bohrRawQDensity l x

theorem coarseCellAvg_mass_one {l : ℝ} (h : 0 < l) {J₀ : ℕ} (hJ₀ : 0 < J₀) (α : Fin J₀) :
    (J₀ : ℝ) * ∫ x in coarseEndpoint h hJ₀ α.val α.isLt.le..coarseEndpoint h hJ₀ (α.val + 1) α.isLt,
      bohrRawQDensity l x = 1 := by
  have hcont : Continuous (bohrRawQDensity l) := by
    unfold bohrRawQDensity
    exact ((bohr_raw_q_profile_smooth h).continuous.mul
      (Real.continuous_sqrt.comp (continuous_const.sub (continuous_id.pow 2)))).div_const _
  have hi := hcont.intervalIntegrable (μ := volume)
  have hsub := intervalIntegral.integral_interval_sub_left
    (hi (-bohrRawRadius l) (coarseEndpoint h hJ₀ (α.val + 1) α.isLt))
    (hi (-bohrRawRadius l) (coarseEndpoint h hJ₀ α.val α.isLt.le))
  have hc1 := coarseEndpoint_cumulative h hJ₀ α.val α.isLt.le
  have hc2 := coarseEndpoint_cumulative h hJ₀ (α.val + 1) α.isLt
  unfold cumulative at hc1 hc2
  rw [← hsub, hc2, hc1]
  have hJ₀ne : (J₀ : ℝ) ≠ 0 := (Nat.cast_pos.mpr hJ₀).ne'
  push_cast
  field_simp [hJ₀ne]
  ring

theorem coarseCellAvg_abs_le {l : ℝ} (h : 0 < l) {J₀ : ℕ} (hJ₀ : 0 < J₀) (f : SingleTest l) (α : Fin J₀) :
    |coarseCellAvg h hJ₀ f α| ≤ ‖f‖ := by
  have hle : coarseEndpoint h hJ₀ α.val α.isLt.le ≤ coarseEndpoint h hJ₀ (α.val + 1) α.isLt :=
    (coarseEndpoint_strictMono h hJ₀ α.isLt.le α.isLt (Nat.lt_succ_self _)).le
  have hd_nn : ∀ x : ℝ, 0 ≤ bohrRawQDensity l x := fun x => by
    by_cases hx : |x| < bohrRawRadius l
    · exact ((bohr_raw_q_density_support h).1.mpr hx).le
    · rw [(bohr_raw_q_density_support h).2 (le_of_not_gt hx)]
  have hcont_d : Continuous (bohrRawQDensity l) := by
    unfold bohrRawQDensity
    exact ((bohr_raw_q_profile_smooth h).continuous.mul
      (Real.continuous_sqrt.comp (continuous_const.sub (continuous_id.pow 2)))).div_const _
  have hcont_f : Continuous (fun x => f (point h x) * bohrRawQDensity l x) :=
    (f.continuous.comp continuous_projIcc).mul hcont_d
  have hJ₀p : (0 : ℝ) < (J₀ : ℝ) := Nat.cast_pos.mpr hJ₀
  unfold coarseCellAvg
  rw [abs_mul, abs_of_pos hJ₀p]
  have hint_le : |∫ x in coarseEndpoint h hJ₀ α.val α.isLt.le..coarseEndpoint h hJ₀ (α.val + 1) α.isLt,
      f (point h x) * bohrRawQDensity l x| ≤
      ‖f‖ * ∫ x in coarseEndpoint h hJ₀ α.val α.isLt.le..coarseEndpoint h hJ₀ (α.val + 1) α.isLt,
        bohrRawQDensity l x := by
    rw [← intervalIntegral.integral_const_mul]
    refine (intervalIntegral.abs_integral_le_integral_abs hle).trans ?_
    refine intervalIntegral.integral_mono_on hle (hcont_f.abs.intervalIntegrable _ _)
      ((continuous_const.mul hcont_d).intervalIntegrable _ _) fun x _ => ?_
    rw [abs_mul, abs_of_nonneg (hd_nn x)]
    exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm _) (hd_nn x)
  calc (J₀ : ℝ) * |∫ x in _.._, f (point h x) * bohrRawQDensity l x|
      ≤ (J₀ : ℝ) * (‖f‖ * ∫ x in _.._, bohrRawQDensity l x) :=
        mul_le_mul_of_nonneg_left hint_le hJ₀p.le
    _ = ‖f‖ * ((J₀ : ℝ) * ∫ x in _.._, bohrRawQDensity l x) := by ring
    _ = ‖f‖ := by rw [coarseCellAvg_mass_one h hJ₀ α, mul_one]

/-- Pointwise oscillation bound between `f x` and `coarseCellAvg h hJ₀ f α` on cell `α`. -/
theorem coarseCellAvg_sub_le {l : ℝ} (h : 0 < l) {J₀ : ℕ} (hJ₀ : 0 < J₀) (f : SingleTest l)
    (α : Fin J₀) {x : Cell l} {η : ℝ} (_hη : 0 ≤ η)
    (hosc : ∀ y : ℝ, y ∈ Icc (coarseEndpoint h hJ₀ α.val α.isLt.le)
      (coarseEndpoint h hJ₀ (α.val + 1) α.isLt) → |f x - f (point h y)| ≤ η) :
    |f x - coarseCellAvg h hJ₀ f α| ≤ η := by
  have hle : coarseEndpoint h hJ₀ α.val α.isLt.le ≤ coarseEndpoint h hJ₀ (α.val + 1) α.isLt :=
    (coarseEndpoint_strictMono h hJ₀ α.isLt.le α.isLt (Nat.lt_succ_self _)).le
  have hd_nn : ∀ y : ℝ, 0 ≤ bohrRawQDensity l y := fun y => by
    by_cases hy : |y| < bohrRawRadius l
    · exact ((bohr_raw_q_density_support h).1.mpr hy).le
    · rw [(bohr_raw_q_density_support h).2 (le_of_not_gt hy)]
  have hcont_d : Continuous (bohrRawQDensity l) := by
    unfold bohrRawQDensity
    exact ((bohr_raw_q_profile_smooth h).continuous.mul
      (Real.continuous_sqrt.comp (continuous_const.sub (continuous_id.pow 2)))).div_const _
  have hJ₀p : (0 : ℝ) < (J₀ : ℝ) := Nat.cast_pos.mpr hJ₀
  have hfx_eq : f x = (J₀ : ℝ) * ∫ y in coarseEndpoint h hJ₀ α.val α.isLt.le..coarseEndpoint h hJ₀ (α.val + 1) α.isLt,
      f x * bohrRawQDensity l y := by
    rw [intervalIntegral.integral_const_mul, ← mul_assoc, mul_comm (J₀ : ℝ), mul_assoc,
      coarseCellAvg_mass_one h hJ₀ α, mul_one]
  have hint_sub :
      (∫ y in coarseEndpoint h hJ₀ α.val α.isLt.le..coarseEndpoint h hJ₀ (α.val + 1) α.isLt,
        f x * bohrRawQDensity l y) -
      (∫ y in coarseEndpoint h hJ₀ α.val α.isLt.le..coarseEndpoint h hJ₀ (α.val + 1) α.isLt,
        f (point h y) * bohrRawQDensity l y) =
      ∫ y in coarseEndpoint h hJ₀ α.val α.isLt.le..coarseEndpoint h hJ₀ (α.val + 1) α.isLt,
        (f x * bohrRawQDensity l y - f (point h y) * bohrRawQDensity l y) :=
    (intervalIntegral.integral_sub
      ((continuous_const.mul hcont_d).intervalIntegrable _ _)
      (((f.continuous.comp continuous_projIcc).mul hcont_d).intervalIntegrable _ _)).symm
  rw [hfx_eq, coarseCellAvg, ← mul_sub, hint_sub]
  rw [abs_mul, abs_of_pos hJ₀p]
  have hint_le : |∫ y in coarseEndpoint h hJ₀ α.val α.isLt.le..coarseEndpoint h hJ₀ (α.val + 1) α.isLt,
      (f x * bohrRawQDensity l y - f (point h y) * bohrRawQDensity l y)| ≤
      η * ∫ y in coarseEndpoint h hJ₀ α.val α.isLt.le..coarseEndpoint h hJ₀ (α.val + 1) α.isLt,
        bohrRawQDensity l y := by
    rw [← intervalIntegral.integral_const_mul]
    refine (intervalIntegral.abs_integral_le_integral_abs hle).trans ?_
    refine intervalIntegral.integral_mono_on hle
      ((((continuous_const.mul hcont_d).sub ((f.continuous.comp continuous_projIcc).mul hcont_d)).abs).intervalIntegrable _ _)
      ((continuous_const.mul hcont_d).intervalIntegrable _ _) fun y hy => ?_
    rw [← sub_mul, abs_mul, abs_of_nonneg (hd_nn y)]
    exact mul_le_mul_of_nonneg_right (hosc y hy) (hd_nn y)
  calc (J₀ : ℝ) * |∫ y in _.._, _|
      ≤ (J₀ : ℝ) * (η * ∫ y in _.._, bohrRawQDensity l y) :=
        mul_le_mul_of_nonneg_left hint_le hJ₀p.le
    _ = η * ((J₀ : ℝ) * ∫ y in _.._, bohrRawQDensity l y) := by ring
    _ = η := by rw [coarseCellAvg_mass_one h hJ₀ α, mul_one]

/-- Native continuous word functional evaluated on the `q`-Hermite tensor basis element `ns : Fin k → ℕ`. -/
def nativeWordOnBasis {l : ℝ} (h : 0 < l) (k : ℕ) (ns : Fin k → ℕ) : ℂ :=
  nativeContinuousWordMean h (List.ofFn fun i : Fin k => qHermiteBasis h (ns i))

/-- Coarse-averaged native word functional evaluated on the `q`-Hermite tensor basis element `ns : Fin k → ℕ`. -/
def coarseWordOnBasis {l : ℝ} (h : 0 < l) {J₀ : ℕ} (hJ₀ : 0 < J₀) (k : ℕ) (ns : Fin k → ℕ) : ℂ :=
  ∑ αs : Fin k → Fin J₀,
    (∏ i : Fin k, (coarseCellAvg h hJ₀ (qHermiteBasis h (ns i)) (αs i) : ℂ)) *
      nativeCoarseMoment h hJ₀ (List.ofFn αs)

/-- Exact finite-dimension representation of `coarseWordOnBasis` as a limit of step-diagonal
words on `recRef`, yielding both the `J₀`-uniform polynomial growth bound and the
conditional-expectation convergence `coarseWordOnBasis → nativeWordOnBasis`. -/
theorem coarseWordOnBasis_eq_limit_stepWord {l : ℝ} (h : 0 < l) (j : ℕ) (k : ℕ)
    (fs : Fin k → SingleTest l) :
    let J₀ := 2 ^ j
    let hJ₀ := Nat.two_pow_pos j
    let L₀ := cOriginal h
    Tendsto (fun i =>
      if hdiv : J₀ ∣ Quenched.dim (L₀.N i) then
        cavg ((List.ofFn fun r : Fin k =>
          (∑ α : Fin J₀, ((coarseCellAvg h hJ₀ (fs r) α : ℝ) : ℂ) • oldBlockProj hdiv α) *
          recRef l (slot L₀.cfrozen.toFrozen i)).prod)
      else 0)
      atTop (𝓝 (∑ αs : Fin k → Fin J₀,
        (∏ r : Fin k, (coarseCellAvg h hJ₀ (fs r) (αs r) : ℂ)) *
          nativeCoarseMoment h hJ₀ (List.ofFn αs))) := by
  intro J₀ hJ₀ L₀
  have hD_top := (Quenched.increasing L₀.size).tendsto_atTop
  -- Multilinear expansion of the product of sums over `Fin J₀`
  have hexpand : ∀ {D : ℕ} (hdiv : J₀ ∣ D) (Q : Coupling D),
      cavg ((List.ofFn fun r : Fin k =>
        (∑ α : Fin J₀, ((coarseCellAvg h hJ₀ (fs r) α : ℝ) : ℂ) • oldBlockProj hdiv α) * Q).prod) =
      ∑ αs : Fin k → Fin J₀,
        (∏ r : Fin k, (coarseCellAvg h hJ₀ (fs r) (αs r) : ℂ)) * coarseMoment hdiv Q (List.ofFn αs) := by
    intro D hdiv Q
    -- Prove matrix-level multilinear expansion by induction on `k`
    have hmat : ∀ (m : ℕ) (c : Fin m → Fin J₀ → ℂ),
        (List.ofFn fun r : Fin m => (∑ α : Fin J₀, c r α • oldBlockProj hdiv α) * Q).prod =
        ∑ αs : Fin m → Fin J₀,
          (∏ r : Fin m, c r (αs r)) • listWordProd Q ((List.ofFn αs).map (oldBlockProj hdiv)) := by
      intro m
      induction m with
      | zero =>
        intro c
        simp [listWordProd]
      | succ m ihm =>
        intro c
        rw [List.ofFn_succ, List.prod_cons, ihm (fun r => c r.succ)]
        rw [Finset.sum_mul, Matrix.sum_mul]
        simp_rw [Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        rw [← (Fin.consEquiv (fun _ : Fin (m + 1) => Fin J₀)).sum_comp]
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun αs' _ => ?_
        simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
          List.ofFn_succ, List.map_cons, listWordProd, Matrix.mul_assoc]
    have hm := hmat k (fun r α => (coarseCellAvg h hJ₀ (fs r) α : ℂ))
    rw [hm, cavg, Matrix.trace_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun αs _ => ?_
    rw [Matrix.trace_smul, smul_eq_mul, coarseMoment, div_eq_inv_mul, ← mul_assoc,
      mul_comm ((D : ℂ))⁻¹, mul_assoc]
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hC_pos : 0 < 1 + ∑ αs : Fin k → Fin J₀,
      ‖∏ r : Fin k, (coarseCellAvg h hJ₀ (fs r) (αs r) : ℂ)‖ := by
    have hnn : 0 ≤ ∑ αs : Fin k → Fin J₀, ‖∏ r : Fin k, (coarseCellAvg h hJ₀ (fs r) (αs r) : ℂ)‖ :=
      Finset.sum_nonneg fun _ _ => norm_nonneg _
    linarith
  let η : ℝ := ε / (1 + ∑ αs : Fin k → Fin J₀, ‖∏ r : Fin k, (coarseCellAvg h hJ₀ (fs r) (αs r) : ℂ)‖)
  have hη : 0 < η := div_pos hε hC_pos
  have hall : ∀ᶠ i in atTop, ∀ αs : Fin k → Fin J₀, ∀ (hdiv : J₀ ∣ Quenched.dim (L₀.N i)),
      ‖coarseMoment hdiv (recRef l (slot L₀.cfrozen.toFrozen i)) (List.ofFn αs) -
        nativeCoarseMoment h hJ₀ (List.ofFn αs)‖ < η :=
    Filter.eventually_all.mpr fun αs => coarseMoment_recRef_tendsto h L₀ hJ₀ (List.ofFn αs) η hη
  filter_upwards [hall, hD_top.eventually (eventually_ge_atTop J₀)] with i hi hDge
  have hdiv : J₀ ∣ Quenched.dim (L₀.N i) := pow_two_dvd_dim hDge
  rw [dif_pos hdiv, hexpand hdiv, dist_eq_norm, ← Finset.sum_sub_distrib]
  calc ‖∑ αs : Fin k → Fin J₀, _‖
      ≤ ∑ αs : Fin k → Fin J₀,
          ‖(∏ r : Fin k, (coarseCellAvg h hJ₀ (fs r) (αs r) : ℂ)) *
            (coarseMoment hdiv (recRef l (slot L₀.cfrozen.toFrozen i)) (List.ofFn αs) -
              nativeCoarseMoment h hJ₀ (List.ofFn αs))‖ := by
        refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun αs _ => by rw [← mul_sub]))
    _ = ∑ αs : Fin k → Fin J₀,
          ‖∏ r : Fin k, (coarseCellAvg h hJ₀ (fs r) (αs r) : ℂ)‖ *
            ‖coarseMoment hdiv (recRef l (slot L₀.cfrozen.toFrozen i)) (List.ofFn αs) -
              nativeCoarseMoment h hJ₀ (List.ofFn αs)‖ := by
        refine Finset.sum_congr rfl fun αs _ => norm_mul _ _
    _ ≤ ∑ αs : Fin k → Fin J₀,
          ‖∏ r : Fin k, (coarseCellAvg h hJ₀ (fs r) (αs r) : ℂ)‖ * η :=
        Finset.sum_le_sum fun αs _ =>
          mul_le_mul_of_nonneg_left (hi αs hdiv).le (norm_nonneg _)
    _ = (∑ αs : Fin k → Fin J₀, ‖∏ r : Fin k, (coarseCellAvg h hJ₀ (fs r) (αs r) : ℂ)‖) * η :=
        (Finset.sum_mul _ _ _).symm
    _ < (1 + ∑ αs : Fin k → Fin J₀, ‖∏ r : Fin k, (coarseCellAvg h hJ₀ (fs r) (αs r) : ℂ)‖) * η := by
        nlinarith
    _ = ε := mul_div_cancel₀ ε hC_pos.ne'

/-- Uniform polynomial growth bound for `‖nativeWordOnBasis h k ns - coarseWordOnBasis h (Nat.two_pow_pos j) k ns‖`
independent of the coarse resolution `j`. -/
theorem wordOnBasis_diff_bound {l : ℝ} (h : 0 < l) (j k : ℕ) (ns : Fin k → ℕ) :
    ‖nativeWordOnBasis h k ns - coarseWordOnBasis h (Nat.two_pow_pos j) k ns‖ ≤
      2 * (recRefCeiling l) ^ k * (qHermiteConst l) ^ k * ∏ i : Fin k, ((ns i : ℝ) + 1) := by
  let J₀ := 2 ^ j
  have hJ₀ := Nat.two_pow_pos j
  let L₀ := cOriginal h
  let fs : Fin k → SingleTest l := fun i => qHermiteBasis h (ns i)
  have hQ_pos : 0 < recRefCeiling l := recRefCeiling_pos h
  have hB : ℝ := (∏ i : Fin k, ‖fs i‖) * (recRefCeiling l) ^ k
  have hB_eq : (∏ i : Fin k, ‖fs i‖) * (recRefCeiling l) ^ k ≤
      (recRefCeiling l) ^ k * (qHermiteConst l) ^ k * ∏ i : Fin k, ((ns i : ℝ) + 1) := by
    have hprod : ∏ i : Fin k, ‖fs i‖ ≤ ∏ i : Fin k, (qHermiteConst l * ((ns i : ℝ) + 1)) :=
      Finset.prod_le_prod (fun i _ => norm_nonneg _) fun i _ => qHermiteBasis_norm_le h (ns i)
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hprod
    calc (∏ i : Fin k, ‖fs i‖) * (recRefCeiling l) ^ k
        ≤ ((qHermiteConst l) ^ k * ∏ i : Fin k, ((ns i : ℝ) + 1)) * (recRefCeiling l) ^ k :=
          mul_le_mul_of_nonneg_right hprod (pow_nonneg hQ_pos.le _)
      _ = (recRefCeiling l) ^ k * (qHermiteConst l) ^ k * ∏ i : Fin k, ((ns i : ℝ) + 1) := by ring
  have hcavg_le : ∀ {D : ℕ} (A : Coupling D), ‖cavg A‖ ≤ ‖A‖ := fun {D} A => by
    by_cases hD : D = 0
    · subst hD; simp [cavg]
    · have hDpos : (0 : ℝ) < D := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hD)
      have h1 : ‖cavg A‖ ≤ Real.sqrt (squaredHS A) := by
        have h := cDiscrepancy_opNorm (1 : Coupling D) A (1 : Coupling D)
          (SixBirdsBH.Replica.Scrambling.matrix_unitary_norm_le_one (1 : Matrix.unitaryGroup (Fin D) ℂ))
          (SixBirdsBH.Replica.Scrambling.matrix_unitary_norm_le_one (1 : Matrix.unitaryGroup (Fin D) ℂ))
          zero_le_one zero_le_one
        simpa [Matrix.one_mul, Matrix.mul_one] using h
      exact h1.trans ((Real.sqrt_le_sqrt (squaredHS_le_opNorm_sq A)).trans
        (le_of_eq (Real.sqrt_sq (norm_nonneg A))))
  have hprod_le : ∀ (m : ℕ) {D : ℕ} (As : Fin m → Coupling D) (bs : Fin m → ℝ),
      (∀ r, 0 ≤ bs r) → (∀ r, ‖As r‖ ≤ bs r) →
      ‖(List.ofFn As).prod‖ ≤ ∏ r : Fin m, bs r := by
    intro m
    induction m with
    | zero =>
      intro D As bs _ _
      simp only [List.ofFn_zero, List.prod_nil, Finset.univ_eq_empty, Finset.prod_empty]
      exact SixBirdsBH.Replica.Scrambling.matrix_unitary_norm_le_one (1 : Matrix.unitaryGroup (Fin D) ℂ)
    | succ m ihm =>
      intro D As bs hbs hAs
      rw [List.ofFn_succ, List.prod_cons, Fin.prod_univ_succ]
      exact (Matrix.l2_opNorm_mul _ _).trans
        (mul_le_mul (hAs 0) (ihm (fun r => As r.succ) (fun r => bs r.succ) (fun r => hbs r.succ)
          (fun r => hAs r.succ)) (norm_nonneg _) (hbs 0))
  have hnat_bd : ‖nativeWordOnBasis h k ns‖ ≤ (∏ i : Fin k, ‖fs i‖) * (recRefCeiling l) ^ k := by
    have hlim := (cavg_recRef_continuous_limit h L₀.cfrozen (List.ofFn fs)).norm
    refine le_of_tendsto hlim (Eventually.of_forall fun i => ?_)
    let R := slot L₀.cfrozen.toFrozen i
    refine (hcavg_le _).trans ?_
    have hfw : fieldWord h R (recRef l R) (List.ofFn fs) =
        (List.ofFn fun r : Fin k => Matrix.diagonal (fun p => (fs r (Sslot h R p) : ℂ)) * recRef l R).prod := by
      simp [fieldWord, List.map_ofFn, Function.comp_def]
    rw [hfw]
    have hp := hprod_le k
      (fun r : Fin k => Matrix.diagonal (fun p => (fs r (Sslot h R p) : ℂ)) * recRef l R)
      (fun r : Fin k => ‖fs r‖ * recRefCeiling l)
      (fun r => mul_nonneg (norm_nonneg _) hQ_pos.le)
      (fun r => by
        refine (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul ?_ (recRef_opNorm_le h R) (norm_nonneg _) (norm_nonneg _))
        rw [Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg (norm_nonneg _)]
        intro p; rw [Complex.norm_real]; exact (fs r).norm_coe_le_norm _)
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hp
    exact hp
  have hcoarse_bd : ‖coarseWordOnBasis h hJ₀ k ns‖ ≤ (∏ i : Fin k, ‖fs i‖) * (recRefCeiling l) ^ k := by
    have hlim := (coarseWordOnBasis_eq_limit_stepWord h j k fs).norm
    refine le_of_tendsto hlim (Eventually.of_forall fun i => ?_)
    split_ifs with hdiv
    · let R := slot L₀.cfrozen.toFrozen i
      refine (hcavg_le _).trans ?_
      have hp := hprod_le k
        (fun r : Fin k => (∑ α : Fin J₀, ((coarseCellAvg h hJ₀ (fs r) α : ℝ) : ℂ) • oldBlockProj hdiv α) * recRef l R)
        (fun r : Fin k => ‖fs r‖ * recRefCeiling l)
        (fun r => mul_nonneg (norm_nonneg _) hQ_pos.le)
        (fun r => by
          refine (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul ?_ (recRef_opNorm_le h R) (norm_nonneg _) (norm_nonneg _))
          have hdiag_eq : (∑ α : Fin J₀, ((coarseCellAvg h hJ₀ (fs r) α : ℝ) : ℂ) • oldBlockProj hdiv α) =
              Matrix.diagonal (fun p : Fin (Quenched.dim (L₀.N i)) =>
                ((coarseCellAvg h hJ₀ (fs r) ((coarseEquiv hdiv).symm p).1 : ℝ) : ℂ)) := by
            ext p q
            simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, oldBlockProj,
              Matrix.diagonal_apply]
            by_cases hpq : p = q
            · subst hpq
              simp only [↓reduceIte, mul_ite, mul_one, mul_zero]
              rw [Finset.sum_eq_single ((coarseEquiv hdiv).symm p).1]
              · simp
              · intro α _ hα; simp [hα.symm]
              · intro hmem; exact (hmem (Finset.mem_univ _)).elim
            · simp [hpq]
          rw [hdiag_eq, Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg (norm_nonneg _)]
          intro p; rw [Complex.norm_real, Real.norm_eq_abs]
          exact coarseCellAvg_abs_le h hJ₀ (fs r) _)
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hp
      exact hp
    · rw [norm_zero]
      exact mul_nonneg (Finset.prod_nonneg fun r _ => norm_nonneg _) (pow_nonneg hQ_pos.le _)
  calc ‖nativeWordOnBasis h k ns - coarseWordOnBasis h hJ₀ k ns‖
      ≤ ‖nativeWordOnBasis h k ns‖ + ‖coarseWordOnBasis h hJ₀ k ns‖ := norm_sub_le _ _
    _ ≤ 2 * ((∏ i : Fin k, ‖fs i‖) * (recRefCeiling l) ^ k) := by linarith
    _ ≤ 2 * ((recRefCeiling l) ^ k * (qHermiteConst l) ^ k * ∏ i : Fin k, ((ns i : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left hB_eq (by norm_num)
    _ = 2 * (recRefCeiling l) ^ k * (qHermiteConst l) ^ k * ∏ i : Fin k, ((ns i : ℝ) + 1) := by ring

/-- Conditional-expectation convergence for every fixed `q`-Hermite multi-index `ns : Fin k → ℕ`:
`coarseWordOnBasis h (Nat.two_pow_pos j) k ns → nativeWordOnBasis h k ns` as `j → ∞`. -/
theorem wordOnBasis_diff_tendsto_zero {l : ℝ} (h : 0 < l) (k : ℕ) (ns : Fin k → ℕ) :
    Tendsto (fun j : ℕ => ‖nativeWordOnBasis h k ns - coarseWordOnBasis h (Nat.two_pow_pos j) k ns‖)
      atTop (𝓝 0) := by
  let L₀ := cOriginal h
  let fs : Fin k → SingleTest l := fun r => qHermiteBasis h (ns r)
  have hQ_pos : 0 < recRefCeiling l := recRefCeiling_pos h
  let M : ℝ := max 1 ((Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨0⟩)
    (fun r : Fin (k + 1) => if hr : r.val < k then ‖fs ⟨r.val, hr⟩‖ else 1)) * recRefCeiling l)
  have hM_nn : 0 ≤ M := by positivity
  have hfs_le : ∀ r : Fin k, ‖fs r‖ * recRefCeiling l ≤ M := fun r => by
    refine le_trans ?_ (le_max_right 1 _)
    have hsup : ‖fs r‖ ≤ Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨0⟩)
        (fun s : Fin (k + 1) => if hs : s.val < k then ‖fs ⟨s.val, hs⟩‖ else 1) := by
      have h1 := Finset.le_sup'
        (f := fun s : Fin (k + 1) => if hs : s.val < k then ‖fs ⟨s.val, hs⟩‖ else 1)
        (Finset.mem_univ (⟨r.val, Nat.lt_succ_of_lt r.isLt⟩ : Fin (k + 1)))
      simpa [r.isLt] using h1
    exact mul_le_mul_of_nonneg_right hsup hQ_pos.le
  rw [Metric.tendsto_nhds]
  intro ε hε
  -- Choose uniform-continuity modulus `δ > 0` for all `k` continuous functions `fs r` on compact `Cell l`
  let η : ℝ := ε / (2 * (M ^ (k - 1) * ((k : ℝ) + 1) * recRefCeiling l))
  have hη : 0 < η := by
    have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    positivity
  have huc : ∀ r : Fin k, ∃ δ > 0, ∀ x y : Cell l, |x.val - y.val| ≤ δ → |fs r x - fs r y| ≤ η := by
    intro r
    have hu := (CompactSpace.uniformContinuous_of_continuous (fs r).continuous)
    rw [Metric.uniformContinuous_iff] at hu
    obtain ⟨δ, hδ, hspec⟩ := hu η hη
    refine ⟨δ / 2, by positivity, fun x y hxy => ?_⟩
    have hd : dist x y < δ := by
      change |x.val - y.val| < δ
      linarith
    exact (hspec hd).le
  choose δv hδv_pos hδv_spec using huc
  let δmin : ℝ := Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨0⟩)
    (fun r : Fin (k + 1) => if hr : r.val < k then δv ⟨r.val, hr⟩ else 1)
  have hδmin_pos : 0 < δmin := by
    unfold δmin
    rw [Finset.lt_inf'_iff]
    intro r _; split_ifs with hr
    · exact hδv_pos ⟨r.val, hr⟩
    · exact zero_lt_one
  have hδmin_le : ∀ r : Fin k, δmin ≤ δv r := fun r => by
    have h1 := Finset.inf'_le
      (f := fun s : Fin (k + 1) => if hs : s.val < k then δv ⟨s.val, hs⟩ else 1)
      (Finset.mem_univ (⟨r.val, Nat.lt_succ_of_lt r.isLt⟩ : Fin (k + 1)))
    simp only [r.isLt, ↓reduceDIte] at h1
    exact h1
  -- Since `coarseMeshDiam h (Nat.two_pow_pos j) ≤ C_w * (2^j)^{-2/3} → 0`, eventually `coarseMeshDiam ≤ δmin / 2`
  have hdiam_zero : Tendsto (fun j : ℕ => quantileWidthConst h * (((2 ^ j : ℕ) : ℝ) ^ (-(2 / 3 : ℝ))))
      atTop (𝓝 0) := by
    have hpow : Tendsto (fun j : ℕ => ((2 ^ j : ℕ) : ℝ) ^ (2 / 3 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 3)).comp
        (tendsto_natCast_atTop_atTop.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)))
    have hinv := hpow.inv_tendsto_atTop.congr fun j => (Real.rpow_neg (Nat.cast_nonneg _) (2 / 3 : ℝ)).symm
    simpa using hinv.const_mul (quantileWidthConst h)
  filter_upwards [hdiam_zero.eventually (Iic_mem_nhds (show 0 < δmin / 2 by positivity))] with j hj_diam
  rw [dist_zero_right, Real.norm_of_nonneg (norm_nonneg _)]
  have hdiam_le : coarseMeshDiam h (Nat.two_pow_pos j) ≤ δmin / 2 :=
    (coarseMeshDiam_le h (Nat.two_pow_pos j)).trans hj_diam
  -- Compare finite-dimension `fieldWord` and `stepWord` along `i → ∞`!
  let J₀ := 2 ^ j
  have hJ₀ := Nat.two_pow_pos j
  have hlim1 := cavg_recRef_continuous_limit h L₀.cfrozen (List.ofFn fs)
  have hlim2 := coarseWordOnBasis_eq_limit_stepWord h j k fs
  have hlim_norm := (hlim1.sub hlim2).norm
  have halign := oldLevel_sub_quant_tendsto_zero h L₀.cfrozen.toFrozen L₀.size
  have hD_top := (Quenched.increasing L₀.size).tendsto_atTop
  have hle_half : ‖nativeWordOnBasis h k ns - coarseWordOnBasis h hJ₀ k ns‖ ≤
      M ^ (k - 1) * (k : ℝ) * (η * recRefCeiling l) := by
    refine le_of_tendsto hlim_norm ?_
    filter_upwards [halign.eventually (Iic_mem_nhds (show 0 < δmin / 2 by positivity)),
      hD_top.eventually (eventually_ge_atTop J₀)] with i hi_align hi_D
    have hdiv : J₀ ∣ Quenched.dim (L₀.N i) := pow_two_dvd_dim hi_D
    rw [dif_pos hdiv]
    let R := slot L₀.cfrozen.toFrozen i
    let D := Quenched.dim (L₀.N i)
    let As : List (Coupling D) := List.ofFn fun r : Fin k =>
      Matrix.diagonal (fun p => (fs r (Sslot h R p) : ℂ)) * recRef l R
    let Bs : List (Coupling D) := List.ofFn fun r : Fin k =>
      (∑ α : Fin J₀, ((coarseCellAvg h hJ₀ (fs r) α : ℝ) : ℂ) • oldBlockProj hdiv α) * recRef l R
    have hfw : fieldWord h R (recRef l R) (List.ofFn fs) = As.prod := by
      simp [fieldWord, As, List.map_ofFn, Function.comp_def]
    rw [hfw]
    have hlen : As.length = Bs.length := by simp [As, Bs]
    have hA : ∀ X ∈ As, ‖X‖ ≤ M := by
      intro X hX; rw [List.mem_ofFn] at hX; obtain ⟨r, rfl⟩ := hX
      refine ((Matrix.l2_opNorm_mul _ _).trans ?_).trans (hfs_le r)
      refine mul_le_mul ?_ (recRef_opNorm_le h R) (norm_nonneg _) (norm_nonneg _)
      rw [Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg (norm_nonneg _)]
      intro p; rw [Complex.norm_real]; exact (fs r).norm_coe_le_norm _
    have hB : ∀ Y ∈ Bs, ‖Y‖ ≤ M := by
      intro Y hY; rw [List.mem_ofFn] at hY; obtain ⟨r, rfl⟩ := hY
      refine ((Matrix.l2_opNorm_mul _ _).trans ?_).trans (hfs_le r)
      refine mul_le_mul ?_ (recRef_opNorm_le h R) (norm_nonneg _) (norm_nonneg _)
      have hdiag_eq : (∑ α : Fin J₀, ((coarseCellAvg h hJ₀ (fs r) α : ℝ) : ℂ) • oldBlockProj hdiv α) =
          Matrix.diagonal (fun p : Fin D =>
            ((coarseCellAvg h hJ₀ (fs r) ((coarseEquiv hdiv).symm p).1 : ℝ) : ℂ)) := by
        ext p q
        simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, oldBlockProj, Matrix.diagonal_apply]
        by_cases hpq : p = q
        · subst hpq
          simp only [↓reduceIte, mul_ite, mul_one, mul_zero]
          rw [Finset.sum_eq_single ((coarseEquiv hdiv).symm p).1]
          · simp
          · intro α _ hα; simp [hα.symm]
          · intro hmem; exact (hmem (Finset.mem_univ _)).elim
        · simp [hpq]
      rw [hdiag_eq, Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg (norm_nonneg _)]
      intro p; rw [Complex.norm_real, Real.norm_eq_abs]; exact coarseCellAvg_abs_le h hJ₀ (fs r) _
    refine (cavg_list_prod_sub_le As Bs hlen hM_nn hA hB).trans ?_
    have hlenA : As.length = k := by simp [As]
    rw [show M ^ (As.length - 1) = M ^ (k - 1) by rw [hlenA], mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hM_nn _)
    have hterm : ∀ t : Fin As.length,
        Real.sqrt (squaredHS (As.get t - Bs.get (t.cast hlen))) ≤ η * recRefCeiling l := by
      intro t
      let r : Fin k := t.cast hlenA
      have hsub_eq : As.get t - Bs.get (t.cast hlen) =
          Matrix.diagonal (fun p : Fin D =>
            ((fs r (Sslot h R p) - coarseCellAvg h hJ₀ (fs r) ((coarseEquiv hdiv).symm p).1 : ℝ) : ℂ)) *
          recRef l R := by
        have hAs_t : As.get t = Matrix.diagonal (fun p => (fs r (Sslot h R p) : ℂ)) * recRef l R := by
          simpa [As, r] using List.get_ofFn
            (fun s : Fin k => Matrix.diagonal (fun p => (fs s (Sslot h R p) : ℂ)) * recRef l R) t
        have hBs_t : Bs.get (t.cast hlen) =
            (∑ α : Fin J₀, ((coarseCellAvg h hJ₀ (fs r) α : ℝ) : ℂ) • oldBlockProj hdiv α) * recRef l R := by
          simpa [Bs, r] using List.get_ofFn
            (fun s : Fin k => (∑ α : Fin J₀, ((coarseCellAvg h hJ₀ (fs s) α : ℝ) : ℂ) • oldBlockProj hdiv α) * recRef l R)
            (t.cast hlen)
        rw [hAs_t, hBs_t, ← Matrix.sub_mul]
        congr 1
        ext p q
        simp only [Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
          oldBlockProj, Matrix.diagonal_apply]
        by_cases hpq : p = q
        · subst hpq
          simp only [↓reduceIte, mul_ite, mul_one, mul_zero]
          rw [Finset.sum_eq_single ((coarseEquiv hdiv).symm p).1]
          · simp
          · intro α _ hα; simp [hα.symm]
          · intro hmem; exact (hmem (Finset.mem_univ _)).elim
        · simp [hpq]
      rw [hsub_eq]
      have hop : ‖Matrix.diagonal (fun p : Fin D =>
            ((fs r (Sslot h R p) - coarseCellAvg h hJ₀ (fs r) ((coarseEquiv hdiv).symm p).1 : ℝ) : ℂ)) *
          recRef l R‖ ≤ η * recRefCeiling l := by
        refine (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul ?_ (recRef_opNorm_le h R) (norm_nonneg _) hη.le)
        rw [Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg hη.le]
        intro p
        rw [Complex.norm_real, Real.norm_eq_abs]
        let α := ((coarseEquiv hdiv).symm p).1
        refine coarseCellAvg_sub_le h hJ₀ (fs r) α hη.le fun y hy => ?_
        have hqp := (oldCell_iff_quant h hJ₀ hdiv α p).mp rfl
        have hslot_val : (Sslot h R p).val = oldLevel l R.r p := by
          rw [Sslot, point_eq h (reference_unit h R.r)]
        have hdist1 : |oldLevel l R.r p - quant h D p| ≤ δmin / 2 := by
          have := norm_le_pi_norm (oldLevel l R.r - quant h D) p
          simpa [Pi.sub_apply, Real.norm_eq_abs] using this.trans hi_align
        have hdist2 : |quant h D p - y| ≤ δmin / 2 := by
          have hw : coarseEndpoint h hJ₀ (α.val + 1) α.isLt - coarseEndpoint h hJ₀ α.val α.isLt.le ≤
              coarseMeshDiam h hJ₀ := by
            rw [← width_eq_coarseEndpoint_sub h hJ₀ α]
            exact width_le_coarseMeshDiam h hJ₀ α
          rw [abs_le]
          exact ⟨by linarith [hqp.1, hqp.2, hy.1, hy.2, hw, hdiam_le],
                 by linarith [hqp.1, hqp.2, hy.1, hy.2, hw, hdiam_le]⟩
        have hy_mem : y ∈ Icc (-bohrRawRadius l) (bohrRawRadius l) :=
          ⟨le_trans (coarseEndpoint_mem h hJ₀ α.val α.isLt.le).1 hy.1,
           le_trans hy.2 (coarseEndpoint_mem h hJ₀ (α.val + 1) α.isLt).2⟩
        have hpy_val : (point h y).val = y := by
          rw [point, projIcc_of_mem _ hy_mem]
        refine hδv_spec r (Sslot h R p) (point h y) ?_
        rw [hslot_val, hpy_val]
        calc |oldLevel l R.r p - y|
            = |(oldLevel l R.r p - quant h D p) + (quant h D p - y)| := by ring_nf
          _ ≤ |oldLevel l R.r p - quant h D p| + |quant h D p - y| := abs_add_le _ _
          _ ≤ δmin / 2 + δmin / 2 := add_le_add hdist1 hdist2
          _ = δmin := by ring
          _ ≤ δv r := hδmin_le r
      exact (Real.sqrt_le_sqrt (squaredHS_le_opNorm_sq _)).trans
        ((Real.sqrt_sq (norm_nonneg _)).le.trans hop)
    calc ∑ t : Fin As.length, Real.sqrt (squaredHS (As.get t - Bs.get (t.cast hlen)))
        ≤ ∑ _t : Fin As.length, (η * recRefCeiling l) := Finset.sum_le_sum fun t _ => hterm t
      _ = (As.length : ℝ) * (η * recRefCeiling l) := by simp
      _ = (k : ℝ) * (η * recRefCeiling l) := by rw [hlenA]
  have hlt_eps : M ^ (k - 1) * (k : ℝ) * (η * recRefCeiling l) < ε := by
    have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have h1 : M ^ (k - 1) * (k : ℝ) * (η * recRefCeiling l) <
        M ^ (k - 1) * ((k : ℝ) + 1) * recRefCeiling l * η := by
      have hpos_rest : 0 < M ^ (k - 1) * (η * recRefCeiling l) := by positivity
      nlinarith
    have h2 : M ^ (k - 1) * ((k : ℝ) + 1) * recRefCeiling l * η = ε / 2 := by
      dsimp only [η]
      have hden_ne : M ^ (k - 1) * ((k : ℝ) + 1) * recRefCeiling l ≠ 0 := by positivity
      field_simp [hden_ne]
    linarith
  exact hle_half.trans_lt hlt_eps

/-- Fixed Sobolev exponent `s = 37 > 36` for weak negative-Sobolev cactus errors `H^{-s}`. -/
def coarseWeakSobolevExp : ℕ := 37

theorem coarseWeakSobolevExp_gt : 36 < coarseWeakSobolevExp := by decide

/-- Negative-Sobolev weight `∏_{i} (n_i + 1)^{-2s}` at `s = 37 > 36`. -/
def sobolevWeight (k : ℕ) (ns : Fin k → ℕ) : ℝ :=
  ∏ i : Fin k, (((ns i : ℝ) + 1)⁻¹) ^ (2 * coarseWeakSobolevExp)

/-- Summability of the 1D `p`-series `∑' n, ((n + 1)⁻¹)^72`. -/
theorem summable_inv_pow_72 : Summable (fun n : ℕ => (((n : ℝ) + 1)⁻¹) ^ 72) := by
  have h := (Real.summable_nat_pow_inv (p := 72)).mpr (by norm_num : 1 < 72)
  have hshift := (summable_nat_add_iff 1).mpr h
  refine hshift.congr fun n => ?_
  simp [inv_pow]

/-- Summability of the `k`-fold product Sobolev majorant `ns ↦ ∏ i, ((ns i + 1)⁻¹)^72`. -/
theorem summable_prod_inv_pow_72 (k : ℕ) :
    Summable (fun ns : Fin k → ℕ => ∏ i : Fin k, (((ns i : ℝ) + 1)⁻¹) ^ 72) := by
  induction k with
  | zero => exact (hasSum_fintype _).summable
  | succ m ihm =>
    have hprod := summable_inv_pow_72.mul_of_nonneg ihm
      (fun _ => by positivity) (fun _ => Finset.prod_nonneg fun _ _ => by positivity)
    rw [← (Fin.consEquiv (fun _ : Fin (m + 1) => ℕ)).summable_iff]
    refine hprod.congr fun p => ?_
    simp only [Function.comp_apply, Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]

/-- Weak `H^{-s}` (`s = 37 > 36`) squared error of the degree-`k` coarse functional against its
native limit in the `q`-Hermite tensor basis. -/
def coarseWeakNormSq {l : ℝ} (h : 0 < l) (j k : ℕ) : ℝ :=
  ∑' ns : Fin k → ℕ,
    sobolevWeight k ns * ‖nativeWordOnBasis h k ns - coarseWordOnBasis h (Nat.two_pow_pos j) k ns‖ ^ 2

theorem coarseWeakNormSq_nonneg {l : ℝ} (h : 0 < l) (j k : ℕ) : 0 ≤ coarseWeakNormSq h j k :=
  tsum_nonneg fun _ => mul_nonneg (Finset.prod_nonneg fun _ _ => by positivity) (sq_nonneg _)

/-- Uniform Sobolev majorant for every `(j, k, ns)`:
`sobolevWeight k ns * ‖diff‖² ≤ (2 M^k B_q^k)² * ∏_i (ns i + 1)^{-72}`. -/
theorem coarseWeakTerm_le {l : ℝ} (h : 0 < l) (j k : ℕ) (ns : Fin k → ℕ) :
    sobolevWeight k ns * ‖nativeWordOnBasis h k ns - coarseWordOnBasis h (Nat.two_pow_pos j) k ns‖ ^ 2 ≤
      (2 * (recRefCeiling l) ^ k * (qHermiteConst l) ^ k) ^ 2 *
        ∏ i : Fin k, (((ns i : ℝ) + 1)⁻¹) ^ 72 := by
  have hbd := wordOnBasis_diff_bound h j k ns
  have hsq : ‖nativeWordOnBasis h k ns - coarseWordOnBasis h (Nat.two_pow_pos j) k ns‖ ^ 2 ≤
      (2 * (recRefCeiling l) ^ k * (qHermiteConst l) ^ k) ^ 2 *
        ∏ i : Fin k, ((ns i : ℝ) + 1) ^ 2 := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) hbd 2
    rw [mul_pow, ← Finset.prod_pow] at h1
    exact h1
  have hw_nn : 0 ≤ sobolevWeight k ns := Finset.prod_nonneg fun _ _ => by positivity
  calc sobolevWeight k ns * ‖nativeWordOnBasis h k ns - coarseWordOnBasis h (Nat.two_pow_pos j) k ns‖ ^ 2
      ≤ sobolevWeight k ns * ((2 * (recRefCeiling l) ^ k * (qHermiteConst l) ^ k) ^ 2 *
          ∏ i : Fin k, ((ns i : ℝ) + 1) ^ 2) := mul_le_mul_of_nonneg_left hsq hw_nn
    _ = (2 * (recRefCeiling l) ^ k * (qHermiteConst l) ^ k) ^ 2 *
          (sobolevWeight k ns * ∏ i : Fin k, ((ns i : ℝ) + 1) ^ 2) := by ring
    _ = (2 * (recRefCeiling l) ^ k * (qHermiteConst l) ^ k) ^ 2 *
          ∏ i : Fin k, (((ns i : ℝ) + 1)⁻¹) ^ 72 := by
        congr 1
        unfold sobolevWeight coarseWeakSobolevExp
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => ?_
        have hpos : (0 : ℝ) < (ns i : ℝ) + 1 := by positivity
        rw [show 2 * 37 = 72 + 2 by decide, pow_add, mul_assoc, ← mul_pow,
          inv_mul_cancel₀ hpos.ne', one_pow, mul_one]

/-- Total weak negative-Sobolev (`s = 37 > 36`) coarse-vs-native cactus error through degree 12. -/
def coarseCactusWeakError {l : ℝ} (h : 0 < l) (j : ℕ) : ℝ :=
  Real.sqrt (∑ k ∈ Finset.Icc 1 coarseCensusMaxDeg, coarseWeakNormSq h j k)

theorem coarseCactusWeakError_nonneg {l : ℝ} (h : 0 < l) (j : ℕ) :
    0 ≤ coarseCactusWeakError h j :=
  Real.sqrt_nonneg _

/-- Finite-advice `H`-truncated `H^{-s}` squared sum over `Fin k → Fin (H + 1)`. -/
def coarseWeakNormSqTrunc {l : ℝ} (h : 0 < l) (j k H : ℕ) : ℝ :=
  ∑ ns : Fin k → Fin (H + 1),
    sobolevWeight k (fun i => (ns i).val) *
      ‖nativeWordOnBasis h k (fun i => (ns i).val) -
        coarseWordOnBasis h (Nat.two_pow_pos j) k (fun i => (ns i).val)‖ ^ 2

/-- Conditional-expectation convergence in `H^{-s}` (`s = 37 > 36`):
`coarseCactusWeakError h j → 0` as `j → ∞` by dominated convergence over the `q`-Hermite basis. -/
theorem coarseCactusWeakError_tendsto_zero {l : ℝ} (h : 0 < l) :
    Tendsto (fun j : ℕ => coarseCactusWeakError h j) atTop (𝓝 0) := by
  have hsq_zero : ∀ k : ℕ, Tendsto (fun j : ℕ => coarseWeakNormSq h j k) atTop (𝓝 0) := by
    intro k
    let Ck : ℝ := (2 * (recRefCeiling l) ^ k * (qHermiteConst l) ^ k) ^ 2
    have hbound_sum : Summable (fun ns : Fin k → ℕ =>
        Ck * ∏ i : Fin k, (((ns i : ℝ) + 1)⁻¹) ^ 72) :=
      (summable_prod_inv_pow_72 k).mul_left Ck
    have hpt : ∀ ns : Fin k → ℕ,
        Tendsto (fun j : ℕ => sobolevWeight k ns *
          ‖nativeWordOnBasis h k ns - coarseWordOnBasis h (Nat.two_pow_pos j) k ns‖ ^ 2)
        atTop (𝓝 0) := by
      intro ns
      have h1 := ((wordOnBasis_diff_tendsto_zero h k ns).pow 2).const_mul (sobolevWeight k ns)
      simpa using h1
    have hdom := tendsto_tsum_of_dominated_convergence (f := fun j ns =>
        sobolevWeight k ns * ‖nativeWordOnBasis h k ns - coarseWordOnBasis h (Nat.two_pow_pos j) k ns‖ ^ 2)
      (g := fun _ => (0 : ℝ))
      (bound := fun ns => Ck * ∏ i : Fin k, (((ns i : ℝ) + 1)⁻¹) ^ 72)
      hbound_sum hpt
      (Eventually.of_forall fun j ns => by
        dsimp only
        have hw : 0 ≤ sobolevWeight k ns := Finset.prod_nonneg fun _ _ => by positivity
        rw [Real.norm_of_nonneg (mul_nonneg hw (sq_nonneg _))]
        exact coarseWeakTerm_le h j k ns)
    simpa [coarseWeakNormSq] using hdom
  have hsum_zero : Tendsto (fun j : ℕ => ∑ k ∈ Finset.Icc 1 coarseCensusMaxDeg, coarseWeakNormSq h j k)
      atTop (𝓝 0) := by
    simpa using tendsto_finset_sum (Finset.Icc 1 coarseCensusMaxDeg) fun k _ => hsq_zero k
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsum_zero
  simpa [coarseCactusWeakError] using hsqrt

/-- Finite-advice truncation existence: for every stage `j` and every `k ≤ 12`, there is a
finite `q`-Hermite cutoff `H` making the tail of `coarseWeakNormSq h j k` strictly `< (2^{-j-2})² / 12`. -/
theorem exists_finite_advice_cutoff {l : ℝ} (h : 0 < l) (j k : ℕ) :
    ∃ H : ℕ, coarseWeakNormSq h j k - coarseWeakNormSqTrunc h j k H < ((2 : ℝ)⁻¹ ^ (j + 2)) ^ 2 / 12 := by
  let Ck : ℝ := (2 * (recRefCeiling l) ^ k * (qHermiteConst l) ^ k) ^ 2
  have hsum_maj : Summable (fun ns : Fin k → ℕ => Ck * ∏ i : Fin k, (((ns i : ℝ) + 1)⁻¹) ^ 72) :=
    (summable_prod_inv_pow_72 k).mul_left Ck
  have hsum_act : Summable (fun ns : Fin k → ℕ =>
      sobolevWeight k ns * ‖nativeWordOnBasis h k ns - coarseWordOnBasis h (Nat.two_pow_pos j) k ns‖ ^ 2) :=
    hsum_maj.of_nonneg_of_le
      (fun _ => mul_nonneg (Finset.prod_nonneg fun _ _ => by positivity) (sq_nonneg _))
      (fun ns => coarseWeakTerm_le h j k ns)
  have hhas := hsum_act.hasSum
  rw [HasSum, Metric.tendsto_nhds] at hhas
  have hε : 0 < ((2 : ℝ)⁻¹ ^ (j + 2)) ^ 2 / 12 := by positivity
  obtain ⟨S, hS⟩ := (hhas _ hε).exists_forall_of_atTop
  -- Choose `H` exceeding every coordinate of every `ns ∈ S`
  let H : ℕ := S.sup fun ns => Finset.univ.sup ns
  refine ⟨H, ?_⟩
  let box : Finset (Fin k → ℕ) := Fintype.piFinset fun _ : Fin k => Finset.range (H + 1)
  have hSsub : S ⊆ box := by
    intro ns hns
    rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_range, Nat.lt_succ_iff]
    exact le_trans (Finset.le_sup (f := ns) (Finset.mem_univ i))
      (Finset.le_sup (f := fun f : Fin k → ℕ => Finset.univ.sup f) hns)
  have hbox_eq : coarseWeakNormSqTrunc h j k H =
      ∑ ns ∈ box, sobolevWeight k ns *
        ‖nativeWordOnBasis h k ns - coarseWordOnBasis h (Nat.two_pow_pos j) k ns‖ ^ 2 := by
    unfold coarseWeakNormSqTrunc
    refine Finset.sum_bij (fun (ns : Fin k → Fin (H + 1)) _ => fun i => (ns i).val)
      (fun ns _ => by rw [Fintype.mem_piFinset]; intro i; exact Finset.mem_range.mpr (ns i).isLt)
      (fun a _ b _ hab => funext fun i => Fin.ext (congrFun hab i))
      (fun ns hns => ⟨fun i => ⟨ns i, Finset.mem_range.mp ((Fintype.mem_piFinset.mp hns) i)⟩,
        Finset.mem_univ _, rfl⟩)
      (fun _ _ => rfl)
  have hbox_le : ∑ ns ∈ box, sobolevWeight k ns *
        ‖nativeWordOnBasis h k ns - coarseWordOnBasis h (Nat.two_pow_pos j) k ns‖ ^ 2 ≤
      coarseWeakNormSq h j k :=
    hsum_act.sum_le_tsum box fun _ _ => mul_nonneg (Finset.prod_nonneg fun _ _ => by positivity) (sq_nonneg _)
  have hS_spec := hS box hSsub
  unfold coarseWeakNormSq at hbox_le ⊢
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hbox_le), neg_sub] at hS_spec
  rwa [hbox_eq]

/-- Strict finite query-independent coarse stage admission predicate at dimension index `i` and
dyadic resolution `J₀ = 2^j`. -/
def coarseStageAdmitted {l : ℝ} (h : 0 < l) (L : ComplexLaboratory l) (i j : ℕ) : Prop :=
  let D := Quenched.dim (L.N i)
  let J₀ := 2 ^ j
  ∃ hdiv : J₀ ∣ D,
    (J₀ : ℝ) ≤ Real.log (D : ℝ) ∧
    2 ≤ D / J₀ ∧
    (let Qtilde := recRef l (slot L.cfrozen.toFrozen i)
     let Q₀ := calRef hdiv Qtilde
     (∀ α β : Fin J₀, 0 < Joint.mass (coarseBlock hdiv Qtilde α β)) ∧
     (∀ α β : Fin J₀, (J₀ : ℝ) ^ 2 * |calScale hdiv Qtilde α β - 1| ≤ (J₀ : ℝ)⁻¹) ∧
     ‖Q₀‖ ≤ 2 * recRefCeiling l ∧
     coarseArrayDiscrepancy J₀ (coarseMoment hdiv Q₀) (nativeCoarseMoment h (Nat.two_pow_pos j)) <
       (2 : ℝ)⁻¹ ^ j)

/-- Fixed-stage eventual admission: for EVERY fixed `j : ℕ`, `coarseStageAdmitted h L i j` holds
for all sufficiently large `i`. -/
theorem coarseStageAdmitted_eventually {l : ℝ} (h : 0 < l) (L : ComplexLaboratory l) (j : ℕ) :
    ∀ᶠ i in atTop, coarseStageAdmitted h L i j := by
  let J₀ := 2 ^ j
  have hJ₀ : 0 < J₀ := Nat.two_pow_pos j
  have hD_top : Tendsto (fun i => Quenched.dim (L.N i)) atTop atTop :=
    (Quenched.increasing L.size).tendsto_atTop
  have hD_real : Tendsto (fun i => (Quenched.dim (L.N i) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hD_top
  have hlog_top : Tendsto (fun i => Real.log (Quenched.dim (L.N i) : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp hD_real
  filter_upwards [hD_top.eventually (eventually_ge_atTop (2 * J₀)),
    hlog_top.eventually (eventually_ge_atTop (J₀ : ℝ)),
    calRef_eventually_calibrated h L hJ₀,
    coarseArrayDiscrepancy_calRef_tendsto_zero h L j ((2 : ℝ)⁻¹ ^ j) (by positivity)] with
    i hD_ge hlog_ge hcal hdisc
  have hdiv : J₀ ∣ Quenched.dim (L.N i) :=
    pow_two_dvd_dim (le_trans (by omega : J₀ ≤ 2 * J₀) hD_ge)
  have hn₀ : 2 ≤ Quenched.dim (L.N i) / J₀ := (Nat.le_div_iff_mul_le hJ₀).mpr hD_ge
  obtain ⟨hpos, hJ2, _, _, hnorm⟩ := hcal hdiv
  exact ⟨hdiv, hlog_ge, hn₀, hpos, hJ2, hnorm, hdisc hdiv⟩

/-- Deterministic largest admitted coarse stage `j_i ≤ L.N i` (selected before every random draw
and query). -/
def selectedStage {l : ℝ} (h : 0 < l) (L : ComplexLaboratory l) (i : ℕ) : ℕ := by
  classical
  exact Nat.findGreatest (fun j => coarseStageAdmitted h L i j) (L.N i)

/-- The selected stage `j_i` diverges to `∞` as `i → ∞`. -/
theorem selectedStage_tendsto_atTop {l : ℝ} (h : 0 < l) (L : ComplexLaboratory l) :
    Tendsto (selectedStage h L) atTop atTop := by
  classical
  rw [Filter.tendsto_atTop_atTop]
  intro j₀
  have hN_top : Tendsto L.N atTop atTop := by
    have hD := (Quenched.increasing L.size).tendsto_atTop
    rw [Filter.tendsto_atTop_atTop] at hD ⊢
    intro b
    obtain ⟨I, hI⟩ := hD (2 ^ b)
    exact ⟨I, fun i hi => (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp
      (by simpa [Quenched.dimension] using hI i hi)⟩
  obtain ⟨I, hI⟩ := ((coarseStageAdmitted_eventually h L j₀).and
    (hN_top.eventually (eventually_ge_atTop j₀))).exists_forall_of_atTop
  refine ⟨I, fun i hi => ?_⟩
  obtain ⟨hadm, hleN⟩ := hI i hi
  unfold selectedStage
  exact Nat.le_findGreatest hleN hadm

/-- Eventually the selected stage `selectedStage h L i` is itself strictly admitted. -/
theorem selectedStage_admitted_eventually {l : ℝ} (h : 0 < l) (L : ComplexLaboratory l) :
    ∀ᶠ i in atTop, coarseStageAdmitted h L i (selectedStage h L i) := by
  classical
  have hN_top : Tendsto L.N atTop atTop := by
    have hD := (Quenched.increasing L.size).tendsto_atTop
    rw [Filter.tendsto_atTop_atTop] at hD ⊢
    intro b
    obtain ⟨I, hI⟩ := hD (2 ^ b)
    exact ⟨I, fun i hi => (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp
      (by simpa [Quenched.dimension] using hI i hi)⟩
  filter_upwards [coarseStageAdmitted_eventually h L 0,
    hN_top.eventually (eventually_ge_atTop 0)] with i hadm0 _
  unfold selectedStage
  exact Nat.findGreatest_spec (P := fun j => coarseStageAdmitted h L i j) (Nat.zero_le _) hadm0

/-- Exact deterministic defect `ε_total = max { ε_arrays, ε_{cactus, H^{-s}}, d₀, J₀ d₀², 2^{-j} }`
(never requiring the entire max to be `< 2^{-j}`). -/
def selectedEpsilonTotal {l : ℝ} (h : 0 < l) (L : ComplexLaboratory l) (i : ℕ) : ℝ :=
  let j := selectedStage h L i
  let J₀ := 2 ^ j
  let hJ₀ := Nat.two_pow_pos j
  let d₀ := coarseMeshDiam h hJ₀
  let ε_arrays :=
    if hdiv : J₀ ∣ Quenched.dim (L.N i) then
      coarseArrayDiscrepancy J₀
        (coarseMoment hdiv (calRef hdiv (recRef l (slot L.cfrozen.toFrozen i))))
        (nativeCoarseMoment h hJ₀)
    else 1
  let ε_weak := coarseCactusWeakError h j
  max (max (max (max ε_arrays ε_weak) d₀) ((J₀ : ℝ) * d₀ ^ 2)) ((2 : ℝ)⁻¹ ^ j)

theorem selectedEpsilonTotal_pos {l : ℝ} (h : 0 < l) (L : ComplexLaboratory l) (i : ℕ) :
    0 < selectedEpsilonTotal h L i :=
  lt_of_lt_of_le (by positivity : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (selectedStage h L i)) (le_max_right _ _)

/-- Vanishing of the deterministic preparation defect: `selectedEpsilonTotal h L i → 0`. -/
theorem selectedEpsilonTotal_tendsto_zero {l : ℝ} (h : 0 < l) (L : ComplexLaboratory l) :
    Tendsto (selectedEpsilonTotal h L) atTop (𝓝 0) := by
  have hj_top := selectedStage_tendsto_atTop h L
  have h2pow_zero : Tendsto (fun i => (2 : ℝ)⁻¹ ^ selectedStage h L i) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp hj_top
  have hweak_zero : Tendsto (fun i => coarseCactusWeakError h (selectedStage h L i)) atTop (𝓝 0) :=
    (coarseCactusWeakError_tendsto_zero h).comp hj_top
  have hJ₀_top : Tendsto (fun i => ((2 ^ selectedStage h L i : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp
      ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).comp hj_top)
  have hd0_zero : Tendsto (fun i => coarseMeshDiam h (Nat.two_pow_pos (selectedStage h L i)))
      atTop (𝓝 0) := by
    have hpow : Tendsto (fun i => ((2 ^ selectedStage h L i : ℕ) : ℝ) ^ (2 / 3 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 3)).comp hJ₀_top
    have hinv := (hpow.inv_tendsto_atTop.congr fun i =>
      (Real.rpow_neg (Nat.cast_nonneg _) (2 / 3 : ℝ)).symm).const_mul (quantileWidthConst h)
    rw [mul_zero] at hinv
    exact squeeze_zero (fun i => coarseMeshDiam_nonneg h _)
      (fun i => coarseMeshDiam_le h _) hinv
  have hquad_zero : Tendsto (fun i => ((2 ^ selectedStage h L i : ℕ) : ℝ) *
      (coarseMeshDiam h (Nat.two_pow_pos (selectedStage h L i))) ^ 2) atTop (𝓝 0) := by
    have hpow : Tendsto (fun i => ((2 ^ selectedStage h L i : ℕ) : ℝ) ^ (1 / 3 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp hJ₀_top
    have hinv := (hpow.inv_tendsto_atTop.congr fun i =>
      (Real.rpow_neg (Nat.cast_nonneg _) (1 / 3 : ℝ)).symm).const_mul ((quantileWidthConst h) ^ 2)
    rw [mul_zero] at hinv
    exact squeeze_zero (fun i => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
      (fun i => coarseMeshQuad_le h _) hinv
  have hmax_lim : Tendsto (fun i =>
      max (max (max (max ((2 : ℝ)⁻¹ ^ selectedStage h L i)
        (coarseCactusWeakError h (selectedStage h L i)))
        (coarseMeshDiam h (Nat.two_pow_pos (selectedStage h L i))))
        (((2 ^ selectedStage h L i : ℕ) : ℝ) *
          (coarseMeshDiam h (Nat.two_pow_pos (selectedStage h L i))) ^ 2))
        ((2 : ℝ)⁻¹ ^ selectedStage h L i)) atTop (𝓝 0) := by
    simpa using (((h2pow_zero.max hweak_zero).max hd0_zero).max hquad_zero).max h2pow_zero
  refine squeeze_zero' (Eventually.of_forall fun i => (selectedEpsilonTotal_pos h L i).le) ?_ hmax_lim
  filter_upwards [selectedStage_admitted_eventually h L] with i hadm
  obtain ⟨hdiv, _, _, _, _, _, hdisc⟩ := hadm
  unfold selectedEpsilonTotal
  dsimp only
  rw [dif_pos hdiv]
  exact max_le_max_right _ (max_le_max_right _ (max_le_max_right _ (max_le_max_right _ hdisc.le)))

/-- Literal M4A slow-schedule parameters driven by `selectedEpsilonTotal`. -/
def selectedTheta {l : ℝ} (h : 0 < l) (L : ComplexLaboratory l) (i : ℕ) : ℝ :=
  slowScheduleTheta (selectedEpsilonTotal h L i) (Quenched.dim (L.N i))

def selectedTau {l : ℝ} (L : ComplexLaboratory l) (i : ℕ) : ℝ :=
  slowScheduleTau (Quenched.dim (L.N i))

def selectedB {l : ℝ} (h : 0 < l) (L : ComplexLaboratory l) (i : ℕ) : ℝ :=
  slowScheduleB (selectedEpsilonTotal h L i) (Quenched.dim (L.N i))

/-- Flatness of `selectedEpsilonTotal` against every fixed inverse power `θ_D^{-R}` on the
literal M4A slow schedule. -/
theorem selectedEpsilonTotal_flat {l : ℝ} (h : 0 < l) (L : ComplexLaboratory l) (R : ℕ) :
    Tendsto (fun i => (selectedTheta h L i)⁻¹ ^ R * selectedEpsilonTotal h L i) atTop (𝓝 0) := by
  have hε_pos : ∀ i, 0 < selectedEpsilonTotal h L i := selectedEpsilonTotal_pos h L
  have hε_zero : Tendsto (selectedEpsilonTotal h L) atTop (𝓝 0) := selectedEpsilonTotal_tendsto_zero h L
  have hx_top : Tendsto (fun i => Real.exp 1 + 1 / selectedEpsilonTotal h L i) atTop atTop := by
    have hinv : Tendsto (fun i => (selectedEpsilonTotal h L i)⁻¹) atTop atTop :=
      Tendsto.inv_tendsto_nhdsGT_zero (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        hε_zero (Eventually.of_forall fun i => hε_pos i))
    have h1 : Tendsto (fun i => 1 / selectedEpsilonTotal h L i) atTop atTop := by
      simpa [one_div] using hinv
    exact tendsto_atTop_add_const_left atTop (Real.exp 1) h1
  have hlog_div : Tendsto (fun x : ℝ => (Real.log x) ^ R / x) atTop (𝓝 0) := by
    simpa [one_mul, add_zero] using Real.tendsto_pow_log_div_mul_add_atTop 1 0 R one_ne_zero
  have hupper : Tendsto (fun i =>
      2 * ((Real.log (Real.exp 1 + 1 / selectedEpsilonTotal h L i)) ^ R /
        (Real.exp 1 + 1 / selectedEpsilonTotal h L i))) atTop (𝓝 0) := by
    simpa using (hlog_div.comp hx_top).const_mul 2
  refine squeeze_zero' (Eventually.of_forall fun i =>
      mul_nonneg (pow_nonneg (inv_nonneg.mpr (slowScheduleTheta_pos (hε_pos i) _).le) R)
        (hε_pos i).le) ?_ hupper
  filter_upwards [hε_zero.eventually (Iic_mem_nhds (by positivity : (0 : ℝ) < (Real.exp 1)⁻¹))] with i hε_le_inv_e
  have hlog_ge1 : (1 : ℝ) ≤ Real.log (Real.exp 1 + 1 / selectedEpsilonTotal h L i) := by
    have h1 : Real.exp 1 ≤ Real.exp 1 + 1 / selectedEpsilonTotal h L i := by
      have : 0 < 1 / selectedEpsilonTotal h L i := one_div_pos.mpr (hε_pos i)
      linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (Real.exp 1 + 1 / selectedEpsilonTotal h L i) := Real.log_le_log (Real.exp_pos 1) h1
  have hθ_ge : (Real.log (Real.exp 1 + 1 / selectedEpsilonTotal h L i))⁻¹ ≤ selectedTheta h L i := by
    unfold selectedTheta slowScheduleTheta
    rw [← one_div]
    exact le_max_right _ _
  have hinv_le : (selectedTheta h L i)⁻¹ ≤ Real.log (Real.exp 1 + 1 / selectedEpsilonTotal h L i) := by
    have hpos_rhs : 0 < (Real.log (Real.exp 1 + 1 / selectedEpsilonTotal h L i))⁻¹ :=
      inv_pos.mpr (lt_of_lt_of_le zero_lt_one hlog_ge1)
    have h1 := inv_anti₀ hpos_rhs hθ_ge
    rwa [inv_inv] at h1
  have hε_le : selectedEpsilonTotal h L i ≤ 2 / (Real.exp 1 + 1 / selectedEpsilonTotal h L i) := by
    have hεi : 0 < selectedEpsilonTotal h L i := hε_pos i
    have hden_pos : 0 < Real.exp 1 + 1 / selectedEpsilonTotal h L i := by positivity
    rw [le_div_iff₀ hden_pos]
    have h1 : selectedEpsilonTotal h L i * Real.exp 1 ≤ 1 := by
      calc selectedEpsilonTotal h L i * Real.exp 1
          ≤ (Real.exp 1)⁻¹ * Real.exp 1 := mul_le_mul_of_nonneg_right hε_le_inv_e (Real.exp_pos 1).le
        _ = 1 := inv_mul_cancel₀ (Real.exp_pos 1).ne'
    have h2 : selectedEpsilonTotal h L i * (1 / selectedEpsilonTotal h L i) = 1 := by
      rw [one_div, mul_inv_cancel₀ (hε_pos i).ne']
    linarith
  calc (selectedTheta h L i)⁻¹ ^ R * selectedEpsilonTotal h L i
      ≤ (Real.log (Real.exp 1 + 1 / selectedEpsilonTotal h L i)) ^ R *
          (2 / (Real.exp 1 + 1 / selectedEpsilonTotal h L i)) :=
        mul_le_mul (pow_le_pow_left₀ (inv_nonneg.mpr (slowScheduleTheta_pos (hε_pos i) _).le) hinv_le R)
          hε_le (hε_pos i).le (pow_nonneg (le_trans zero_le_one hlog_ge1) R)
    _ = 2 * ((Real.log (Real.exp 1 + 1 / selectedEpsilonTotal h L i)) ^ R /
          (Real.exp 1 + 1 / selectedEpsilonTotal h L i)) := by ring

end StageSelection

/-! ### Section 4: Deterministic Sylvester prefix (`J₀ = J = 1`, `θ = 1`, `Q₀ = √(1 - D⁻²) H_D`) -/

section SylvesterPrefix

/-- Trace of `walshNat d` is `0` for every `d ≥ 1`. -/
theorem walshNat_trace_zero : ∀ d : ℕ, 1 ≤ d → (walshNat d).trace = 0
  | 0, hd => by omega
  | d + 1, _ => by
    rw [Matrix.trace]
    let e : Fin 2 × Fin (2 ^ d) ≃ Fin (2 ^ (d + 1)) :=
      finProdFinEquiv.trans (finCongr (by ring))
    rw [← e.sum_comp, Fintype.sum_prod_type, Fin.sum_univ_two]
    have hval (b : Fin 2) (r : Fin (2 ^ d)) :
        walshNat (d + 1) (e (b, r)) (e (b, r)) =
          (if b = 1 then (-1 : ℝ) else 1) * walshNat d r r := by
      have he_val : (e (b, r)).val = b.val * 2 ^ d + r.val := by
        simp [e, finProdFinEquiv, Nat.mul_comm, Nat.add_comm]
      simp only [walshNat, Matrix.of_apply, he_val]
      have h1 : (2 ^ d ≤ b.val * 2 ^ d + r.val) ↔ b = 1 := by
        fin_cases b
        · simp [r.isLt]
        · simp
      have hm : ⟨(b.val * 2 ^ d + r.val) % 2 ^ d, Nat.mod_lt _ (by positivity)⟩ = r := by
        apply Fin.ext; dsimp only; rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt r.isLt]
      simp only [h1, and_self, hm]
    simp only [Matrix.diag_apply, hval, Fin.zero_ne_one, ↓reduceIte,
      one_mul, neg_mul]
    rw [Finset.sum_neg_distrib, add_neg_cancel]

/-- Trace of the normalized symmetric Sylvester matrix `sylvester d` is `0` for `1 ≤ d`. -/
theorem sylvester_trace_zero {d : ℕ} (hd : 1 ≤ d) : (sylvester d).trace = 0 := by
  unfold sylvester
  rw [Matrix.trace_smul, Matrix.trace]
  have hmap : (∑ i : Fin (2 ^ d), ((walshNat d).map Complex.ofReal).diag i) =
      ((∑ i : Fin (2 ^ d), (walshNat d).diag i : ℝ) : ℂ) := by
    simp [Matrix.diag_apply, Complex.ofReal_sum]
  have htr : (∑ i : Fin (2 ^ d), (walshNat d).diag i : ℝ) = (walshNat d).trace := rfl
  rw [hmap, htr, walshNat_trace_zero d hd, Complex.ofReal_zero, smul_zero]

/-- Deterministic Sylvester prefix reference `Q₀ = √(1 - D⁻²) H_D` on dyadic dimension `D = 2^d`. -/
def sylvesterRef (d : ℕ) : Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ :=
  ((Real.sqrt (1 - (((2 ^ d : ℕ) : ℝ)⁻¹ ^ 2)) : ℝ) : ℂ) • sylvester d

theorem sylvesterRef_isHermitian (d : ℕ) : (sylvesterRef d).IsHermitian := by
  unfold sylvesterRef
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul, StarMul.star_mul,
    Complex.star_def, Complex.conj_ofReal]
  have hh := congrArg (fun M => M i j) (sylvester_isHermitian d).eq
  simp only [Matrix.conjTranspose_apply, Complex.star_def] at hh
  rw [hh, mul_comm]

theorem sylvesterRef_trace_zero {d : ℕ} (hd : 1 ≤ d) : (sylvesterRef d).trace = 0 := by
  unfold sylvesterRef
  rw [Matrix.trace_smul, sylvester_trace_zero hd, smul_zero]

theorem sylvesterRef_opNorm_le (d : ℕ) : ‖sylvesterRef d‖ ≤ 1 := by
  unfold sylvesterRef
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hsq : Real.sqrt (1 - (((2 ^ d : ℕ) : ℝ)⁻¹ ^ 2)) ≤ 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (((2 ^ d : ℕ) : ℝ)⁻¹)])
  exact (mul_le_mul hsq (sylvester_opNorm_le d) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)

theorem sylvesterRef_mass {d : ℕ} (hd : 1 ≤ d) :
    Joint.mass (sylvesterRef d) = ((((2 ^ d : ℕ) : ℝ) ^ 2 - 1) / ((2 ^ d : ℕ) : ℝ)) := by
  have hDge2 : (2 : ℝ) ≤ ((2 ^ d : ℕ) : ℝ) := by
    have : 2 ≤ 2 ^ d := le_trans (by norm_num : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by norm_num) hd)
    exact_mod_cast this
  have hDpos : (0 : ℝ) < ((2 ^ d : ℕ) : ℝ) := by linarith
  have hsub_nn : 0 ≤ 1 - (((2 ^ d : ℕ) : ℝ)⁻¹ ^ 2) := by
    have h1 : ((2 ^ d : ℕ) : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    nlinarith [inv_nonneg.mpr hDpos.le]
  rw [← hsNorm_sq_eq_mass, hsNorm_sq_eq_sum]
  unfold sylvesterRef
  have hterm (i j : Fin (2 ^ d)) :
      Complex.normSq (((Real.sqrt (1 - (((2 ^ d : ℕ) : ℝ)⁻¹ ^ 2)) : ℝ) : ℂ) * sylvester d i j) =
        (1 - (((2 ^ d : ℕ) : ℝ)⁻¹ ^ 2)) * (((2 ^ d : ℕ) : ℝ)⁻¹) := by
    rw [Complex.normSq_mul, Complex.normSq_ofReal, ← sq, Real.sq_sqrt hsub_nn, sylvester_entry_normSq d i j]
  simp only [Matrix.smul_apply, smul_eq_mul, hterm, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp [hDpos.ne']

theorem sylvesterRef_coarseBlockCalibrated {d : ℕ} (hd : 1 ≤ d) :
    CoarseBlockCalibrated (one_dvd (2 ^ d)) (sylvesterRef d) := by
  refine ⟨sylvesterRef_isHermitian d, fun α => ?_, fun α β => ?_⟩
  · have hblk : coarseBlock (one_dvd (2 ^ d)) (sylvesterRef d) α α =
        (sylvesterRef d).submatrix (fun i => coarseEquiv (one_dvd (2 ^ d)) (α, i))
          (fun i => coarseEquiv (one_dvd (2 ^ d)) (α, i)) := rfl
    have heq : (coarseBlock (one_dvd (2 ^ d)) (sylvesterRef d) α α).trace = (sylvesterRef d).trace := by
      let e : Fin (2 ^ d / 1) ≃ Fin (2 ^ d) :=
        { toFun := fun i => coarseEquiv (one_dvd (2 ^ d)) (α, i)
          invFun := fun p => ((coarseEquiv (one_dvd (2 ^ d))).symm p).2
          left_inv := fun i => by simp
          right_inv := fun p => by
            dsimp only
            have h1 : ((coarseEquiv (one_dvd (2 ^ d))).symm p).1 = α := Subsingleton.elim _ _
            have h2 : (α, ((coarseEquiv (one_dvd (2 ^ d))).symm p).2) = (coarseEquiv (one_dvd (2 ^ d))).symm p :=
              Prod.ext h1.symm rfl
            rw [h2, Equiv.apply_symm_apply] }
      rw [Matrix.trace, Matrix.trace]
      exact e.sum_comp fun p => sylvesterRef d p p
    rw [heq, sylvesterRef_trace_zero hd]
  · have hαβ : α = β := Subsingleton.elim α β
    subst hαβ
    have hmass_eq : Joint.mass (coarseBlock (one_dvd (2 ^ d)) (sylvesterRef d) α α) =
        Joint.mass (sylvesterRef d) := by
      let e : Fin (2 ^ d / 1) ≃ Fin (2 ^ d) :=
        { toFun := fun i => coarseEquiv (one_dvd (2 ^ d)) (α, i)
          invFun := fun p => ((coarseEquiv (one_dvd (2 ^ d))).symm p).2
          left_inv := fun i => by simp
          right_inv := fun p => by
            dsimp only
            have h1 : ((coarseEquiv (one_dvd (2 ^ d))).symm p).1 = α := Subsingleton.elim _ _
            have h2 : (α, ((coarseEquiv (one_dvd (2 ^ d))).symm p).2) = (coarseEquiv (one_dvd (2 ^ d))).symm p :=
              Prod.ext h1.symm rfl
            rw [h2, Equiv.apply_symm_apply] }
      have hsub : coarseBlock (one_dvd (2 ^ d)) (sylvesterRef d) α α = (sylvesterRef d).submatrix e e := rfl
      rw [hsub, ← hsNorm_sq_eq_mass, hsNorm_submatrix_equiv e, hsNorm_sq_eq_mass]
    rw [hmass_eq, sylvesterRef_mass hd]
    simp

/-- Canonical dimension reindexing preserving all matrix, norm, and coarse-block structure. -/
def reindexDim {D₁ D₂ : ℕ} (hD : D₁ = D₂) (M : CMatrix (Fin D₁) (Fin D₁)) :
    CMatrix (Fin D₂) (Fin D₂) :=
  M.submatrix (finCongr hD.symm) (finCongr hD.symm)

theorem reindexDim_rfl {D : ℕ} (M : CMatrix (Fin D) (Fin D)) :
    reindexDim rfl M = M := by
  ext i j; rfl

theorem reindexDim_opNorm {D₁ D₂ : ℕ} (hD : D₁ = D₂) (M : CMatrix (Fin D₁) (Fin D₁)) :
    ‖reindexDim hD M‖ = ‖M‖ := by
  subst hD; rw [reindexDim_rfl]

theorem reindexDim_coarseBlockCalibrated {D₁ D₂ J₀ : ℕ} (hD : D₁ = D₂)
    (hdiv₁ : J₀ ∣ D₁) (hdiv₂ : J₀ ∣ D₂) {M : CMatrix (Fin D₁) (Fin D₁)}
    (hcal : CoarseBlockCalibrated hdiv₁ M) :
    CoarseBlockCalibrated hdiv₂ (reindexDim hD M) := by
  subst hD; rw [reindexDim_rfl]; exact hcal

theorem reindexDim_coarseMoment {D₁ D₂ J₀ : ℕ} (hD : D₁ = D₂)
    (hdiv₁ : J₀ ∣ D₁) (hdiv₂ : J₀ ∣ D₂) (M : CMatrix (Fin D₁) (Fin D₁)) (αs : List (Fin J₀)) :
    coarseMoment hdiv₂ (reindexDim hD M) αs = coarseMoment hdiv₁ M αs := by
  subst hD; rw [reindexDim_rfl]

/-- Deterministic prefix gate separating the large-`D` calibrated branch from the finite
deterministic prefix (`D < 16`, or `¬ (J ∣ D)`, or `2 * J > D`, or no admitted coarse stage). -/
def prefixReady {l : ℝ} (h : 0 < l) (c : ℝ) (L : ComplexLaboratory l) (i : ℕ) : Prop :=
  let D := 2 ^ L.N i
  let j := selectedStage h L i
  let J₀ := 2 ^ j
  let J := slotsAt c D J₀
  16 ≤ D ∧
  coarseStageAdmitted h L i j ∧
  J ∣ D ∧
  2 * J ≤ D

/-- Total deterministic coarse reference matrix `Q₀(i)` on literal dyadic dimension `2 ^ L.N i`
(calibrated `calRef` on `prefixReady`, deterministic `sylvesterRef` on the finite prefix;
strictly separate from random fallback). -/
def selectedQ0 {l : ℝ} (h : 0 < l) (c : ℝ) (L : ComplexLaboratory l) (i : ℕ) :
    CMatrix (Fin (2 ^ L.N i)) (Fin (2 ^ L.N i)) := by
  classical
  exact if hp : prefixReady h c L i then
    reindexDim (Quenched.dimension (L.N i))
      (calRef hp.2.1.choose (recRef l (slot L.cfrozen.toFrozen i)))
  else
    sylvesterRef (L.N i)

/-- Effective coarse stage (`selectedStage` when `prefixReady`, `0` i.e. `J₀ = 1` on the prefix). -/
def effectiveStage {l : ℝ} (h : 0 < l) (c : ℝ) (L : ComplexLaboratory l) (i : ℕ) : ℕ := by
  classical
  exact if prefixReady h c L i then selectedStage h L i else 0

/-- Effective slow-schedule `θ` (`selectedTheta` when `prefixReady`, `1` on the prefix). -/
def effectiveTheta {l : ℝ} (h : 0 < l) (c : ℝ) (L : ComplexLaboratory l) (i : ℕ) : ℝ := by
  classical
  exact if prefixReady h c L i then selectedTheta h L i else 1

/-- Eventually the deterministic prefix gate `prefixReady h c L i` holds. -/
theorem prefixReady_eventually {l c : ℝ} (h : 0 < l) (hc : 0 < c) (L : ComplexLaboratory l) :
    ∀ᶠ i in atTop, prefixReady h c L i := by
  have hD_top : Tendsto (fun i => (2 ^ L.N i : ℕ)) atTop atTop := by
    simpa [Quenched.dimension] using (Quenched.increasing L.size).tendsto_atTop
  have hD_real : Tendsto (fun i => ((2 ^ L.N i : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hD_top
  have hk_log : ∀ᶠ i in atTop,
      (1 : ℝ) ≤ ((2 ^ selectedStage h L i : ℕ) : ℝ) ∧
      ((2 ^ selectedStage h L i : ℕ) : ℝ) ≤ Real.log (2 ^ L.N i) := by
    filter_upwards [selectedStage_admitted_eventually h L] with i hadm
    refine ⟨by exact_mod_cast Nat.succ_le_of_lt (Nat.two_pow_pos _), ?_⟩
    simpa [Quenched.dimension] using hadm.choose_spec.1
  have hdvd := dyadic_stages_dvd hc (d := L.N) (k := selectedStage h L) hD_top hk_log
  have hK_sub := cell_count_subpower hc (by norm_num : (0 : ℝ) < 1 / 8)
    (d := L.N) (k := selectedStage h L) hD_top hk_log
  have hD_big : ∀ᶠ i in atTop, (2 : ℝ) * ((2 ^ L.N i : ℕ) : ℝ) ^ (1 / 8 : ℝ) ≤ ((2 ^ L.N i : ℕ) : ℝ) := by
    have hpow : Tendsto (fun i => ((2 ^ L.N i : ℕ) : ℝ) ^ (7 / 8 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 7 / 8)).comp hD_real
    filter_upwards [hpow.eventually (eventually_ge_atTop 2), hD_real.eventually (eventually_gt_atTop 0)] with i hi hpos
    have hmul := mul_le_mul_of_nonneg_right hi (Real.rpow_nonneg hpos.le (1 / 8 : ℝ))
    rw [← Real.rpow_add hpos, show (7 / 8 : ℝ) + 1 / 8 = 1 by norm_num, Real.rpow_one] at hmul
    exact hmul
  filter_upwards [hD_top.eventually (eventually_ge_atTop 16), selectedStage_admitted_eventually h L,
    hdvd, hK_sub, hD_big] with i hD16 hadm hdvd_i hKi hDb
  refine ⟨hD16, hadm, hdvd_i.2.2.1, ?_⟩
  have hJ_le_K : (slotsAt c (2 ^ L.N i) (2 ^ selectedStage h L i) : ℝ) ≤
      (Fintype.card (Fin (2 ^ selectedStage h L i) ×
        Fin (slotsAt c (2 ^ L.N i) (2 ^ selectedStage h L i))) : ℝ) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.cast_mul]
    have h1 : (1 : ℝ) ≤ ((2 ^ selectedStage h L i : ℕ) : ℝ) :=
      by exact_mod_cast Nat.succ_le_of_lt (Nat.two_pow_pos _)
    nlinarith [Nat.cast_nonneg (α := ℝ) (slotsAt c (2 ^ L.N i) (2 ^ selectedStage h L i))]
  have h2J : (2 : ℝ) * (slotsAt c (2 ^ L.N i) (2 ^ selectedStage h L i) : ℝ) ≤
      ((2 ^ L.N i : ℕ) : ℝ) := by
    have hK_le : (slotsAt c (2 ^ L.N i) (2 ^ selectedStage h L i) : ℝ) ≤
        ((2 ^ L.N i : ℕ) : ℝ) ^ (1 / 8 : ℝ) := hJ_le_K.trans hKi
    linarith
  exact_mod_cast h2J

/-- Uniform operator-norm ceiling `Mbar = max 1 (2 · Q_*)` for the selected calibrated reference. -/
def selectedMbar (l : ℝ) : ℝ := max 1 (2 * recRefCeiling l)

theorem selectedMbar_ge_one (l : ℝ) : 1 ≤ selectedMbar l := le_max_left _ _

/-- Eventually the selected calibrated reference `selectedQ0 h c L i` satisfies literal M3
`refAdmitted`, `CoarseBlockCalibrated`, and `‖selectedQ0‖ ≤ selectedMbar l`. -/
theorem selectedQ0_refAdmitted_eventually {l c : ℝ} (h : 0 < l) (hc : 0 < c)
    (L : ComplexLaboratory l) :
    ∀ᶠ i in atTop,
      refAdmitted (2 ^ L.N i) (2 ^ selectedStage h L i)
        (slotsAt c (2 ^ L.N i) (2 ^ selectedStage h L i))
        (selectedMbar l) (factoryHaarTol L.N i) (factoryOccTol L.N i)
        (selectedQ0 h c L i) ∧
      (∃ hdiv : 2 ^ selectedStage h L i ∣ 2 ^ L.N i,
        CoarseBlockCalibrated hdiv (selectedQ0 h c L i)) := by
  have hD_top : Tendsto (fun i => (2 ^ L.N i : ℕ)) atTop atTop := by
    simpa [Quenched.dimension] using (Quenched.increasing L.size).tendsto_atTop
  have hD_real : Tendsto (fun i => ((2 ^ L.N i : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hD_top
  have hk_log : ∀ᶠ i in atTop,
      (1 : ℝ) ≤ ((2 ^ selectedStage h L i : ℕ) : ℝ) ∧
      ((2 ^ selectedStage h L i : ℕ) : ℝ) ≤ Real.log (2 ^ L.N i) := by
    filter_upwards [selectedStage_admitted_eventually h L] with i hadm
    refine ⟨by exact_mod_cast Nat.succ_le_of_lt (Nat.two_pow_pos _), ?_⟩
    simpa [Quenched.dimension] using hadm.choose_spec.1
  have hK_sub := cell_count_subpower hc (by norm_num : (0 : ℝ) < 1 / 8)
    (d := L.N) (k := selectedStage h L) hD_top hk_log
  have hhaar_half : ∀ᶠ i in atTop, factoryHaarTol L.N i ≤ 1 / 2 :=
    (factoryHaarTol_tendsto_zero hD_top).eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  have hD_big : ∀ᶠ i in atTop,
      (2 * selectedMbar l + 3) ≤ ((2 ^ L.N i : ℕ) : ℝ) ^ (1 / 8 : ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp hD_real).eventually (eventually_ge_atTop _)
  filter_upwards [prefixReady_eventually h hc L, hK_sub, hhaar_half, hD_big] with i hp hKi hhh hDb
  have hQ0_eq : selectedQ0 h c L i =
      reindexDim (Quenched.dimension (L.N i))
        (calRef hp.2.1.choose (recRef l (slot L.cfrozen.toFrozen i))) := by
    unfold selectedQ0; rw [dif_pos hp]
  obtain ⟨_, hn₀, hpos, _, hnorm, _⟩ := hp.2.1.choose_spec
  have hD_pos : 0 < Quenched.dim (L.N i) := by simp
  have hD_pos2 : 0 < 2 ^ L.N i := Nat.two_pow_pos (L.N i)
  have hD_posR : (0 : ℝ) < ((2 ^ L.N i : ℕ) : ℝ) := by positivity
  have hdiv2 : 2 ^ selectedStage h L i ∣ 2 ^ L.N i := by
    simpa [Quenched.dimension] using hp.2.1.choose
  have hcal : CoarseBlockCalibrated hdiv2 (selectedQ0 h c L i) := by
    rw [hQ0_eq]
    exact reindexDim_coarseBlockCalibrated (Quenched.dimension (L.N i)) hp.2.1.choose hdiv2
      (calRef_coarseBlockCalibrated hD_pos hp.2.1.choose hn₀ (recRef_isHermitian h _)
        (recRef_diagBlock_trace_zero h hp.2.1.choose _) hpos)
  have htol_le : (2 * selectedMbar l + 3) *
      (Fintype.card (Fin (2 ^ selectedStage h L i) ×
        Fin (slotsAt c (2 ^ L.N i) (2 ^ selectedStage h L i))) : ℝ) *
      factoryHaarTol L.N i ≤ 1 := by
    have hMpos : 0 ≤ 2 * selectedMbar l + 3 := by linarith [selectedMbar_ge_one l]
    have h1 : (2 * selectedMbar l + 3) *
        (Fintype.card (Fin (2 ^ selectedStage h L i) ×
          Fin (slotsAt c (2 ^ L.N i) (2 ^ selectedStage h L i))) : ℝ) ≤
        ((2 ^ L.N i : ℕ) : ℝ) ^ (1 / 8 : ℝ) * ((2 ^ L.N i : ℕ) : ℝ) ^ (1 / 8 : ℝ) :=
      mul_le_mul hDb hKi (Nat.cast_nonneg _) (Real.rpow_nonneg hD_posR.le _)
    have h2 : ((2 ^ L.N i : ℕ) : ℝ) ^ (1 / 8 : ℝ) * ((2 ^ L.N i : ℕ) : ℝ) ^ (1 / 8 : ℝ) *
        factoryHaarTol L.N i = 1 := by
      unfold factoryHaarTol
      rw [← Real.rpow_add hD_posR, ← Real.rpow_add hD_posR]
      norm_num
    calc _ ≤ ((2 ^ L.N i : ℕ) : ℝ) ^ (1 / 8 : ℝ) * ((2 ^ L.N i : ℕ) : ℝ) ^ (1 / 8 : ℝ) *
            factoryHaarTol L.N i :=
          mul_le_mul_of_nonneg_right h1 (factoryHaarTol_nonneg L.N i)
      _ = 1 := h2
  refine ⟨⟨hD_pos2, hdiv2, hp.2.2.1, le_trans zero_le_one (selectedMbar_ge_one l),
    factoryHaarTol_nonneg L.N i, hhh, factoryOccTol_nonneg L.N i, htol_le, hcal.1, ?_⟩,
    ⟨hdiv2, hcal⟩⟩
  rw [hQ0_eq, reindexDim_opNorm]
  exact hnorm.trans (le_max_right 1 _)

end SylvesterPrefix

/-! ### Section 5: Terminal M4B.1 physical probability theorem & cooling compatibility -/

section PhysicalProbabilityReturn

/-- Physical M3 product measure instantiated with the selected coarse stage `selectedStage h L i`
and literal M4A slow schedule `(selectedB h L i, selectedTau L i)`. -/
def selectedFactoryMeasure {l : ℝ} (h : 0 < l) (L : ComplexLaboratory l) (i : ℕ) :
    Measure (FactorySpace (2 ^ L.N i) (2 ^ selectedStage h L i)) :=
  factoryMeasure l (2 ^ L.N i) (2 ^ selectedStage h L i)
    (physicalInterchangeRate (selectedTau L i) (physicalSwapRates l (selectedB h L i) (2 ^ L.N i)))
    (physicalSwapRates l (selectedB h L i) (2 ^ L.N i))

/-- Exact Fubini/Tonelli decomposition of the `goodAdmitted` failure probability on the literal
M3 product measure `factoryMeasure` whenever deterministic `refAdmitted` holds. -/
theorem factoryMeasure_not_goodAdmitted_le {l : ℝ} (h : 0 < l) {D J₀ J : ℕ}
    (hD2 : 2 ≤ D) (hJ₀ : 0 < J₀) (hJ : 0 < J) {Lrate : ℝ} (hL : 0 ≤ Lrate)
    (r : Fin D → Fin D → ℝ) (Mbar εH εOcc : ℝ) (nBar : Fin J₀ × Fin J → ℝ)
    (Q₀ : CMatrix (Fin D) (Fin D)) (href : refAdmitted D J₀ J Mbar εH εOcc Q₀)
    {pHaar : ℝ} (hpHaar_nn : 0 ≤ pHaar)
    (hHaar : ∀ perm : Equiv.Perm (Fin D), occAdmitted hJ₀ hJ εOcc nBar perm →
      (coarseHaarMeasure D J₀).real {U₀ | ¬ haarAdmitted hJ₀ hJ href.2.1 εH perm U₀ Q₀} ≤ pHaar) :
    (factoryMeasure l D J₀ Lrate r
      {w | ¬ goodAdmitted hJ₀ hJ Mbar εH εOcc nBar w.2.2 w.2.1 Q₀}).toReal ≤
      (interchangeMeasure D Lrate r {perm | ¬ occAdmitted hJ₀ hJ εOcc nBar perm}).toReal + pHaar := by
  classical
  haveI : IsProbabilityMeasure (WallInverse.law l D) := WallInverse.probability h hD2
  haveI : IsProbabilityMeasure (coarseHaarMeasure D J₀) := coarseHaarMeasure_isProbability D J₀
  haveI : IsProbabilityMeasure (interchangeMeasure D Lrate r) := interchangeMeasure_isProbability hL r
  haveI : IsProbabilityMeasure (factoryMeasure l D J₀ Lrate r) :=
    factoryMeasure_isProbability h hD2 hL r
  let μ₁ := WallInverse.law l D
  let μ₂ := coarseHaarMeasure D J₀
  let μ₃ := interchangeMeasure D Lrate r
  let S_occ : Set (Equiv.Perm (Fin D)) := {perm | ¬ occAdmitted hJ₀ hJ εOcc nBar perm}
  let S_both : Set ((Fin J₀ → Matrix.unitaryGroup (Fin (D / J₀)) ℂ) × Equiv.Perm (Fin D)) :=
    {p | occAdmitted hJ₀ hJ εOcc nBar p.2 ∧ ¬ haarAdmitted hJ₀ hJ href.2.1 εH p.2 p.1 Q₀}
  let A_occ : Set (FactorySpace D J₀) := Set.univ ×ˢ (Set.univ ×ˢ S_occ)
  let A_both : Set (FactorySpace D J₀) := Set.univ ×ˢ S_both
  have hsub : {w : FactorySpace D J₀ | ¬ goodAdmitted hJ₀ hJ Mbar εH εOcc nBar w.2.2 w.2.1 Q₀} ⊆
      A_occ ∪ A_both := by
    intro w hw
    by_cases hocc : occAdmitted hJ₀ hJ εOcc nBar w.2.2
    · right
      refine ⟨trivial, hocc, fun hhaar => hw ⟨href, hocc, hhaar⟩⟩
    · left
      exact ⟨trivial, trivial, hocc⟩
  have hmeas_occ : factoryMeasure l D J₀ Lrate r A_occ = μ₃ S_occ := by
    change (μ₁.prod (μ₂.prod μ₃)) (Set.univ ×ˢ (Set.univ ×ˢ S_occ)) = μ₃ S_occ
    rw [Measure.prod_prod, Measure.prod_prod, measure_univ, measure_univ, one_mul, one_mul]
  -- Evaluate `(μ₁.prod (μ₂.prod μ₃)) A_both = ∑ perm, interchangeProb perm * (if occAdmitted perm then μ₂ (badHaar perm) else 0)`
  have hmeas_both : (factoryMeasure l D J₀ Lrate r A_both).toReal ≤ pHaar := by
    have hprod_eq : factoryMeasure l D J₀ Lrate r A_both = (μ₂.prod μ₃) S_both := by
      change (μ₁.prod (μ₂.prod μ₃)) (Set.univ ×ˢ S_both) = (μ₂.prod μ₃) S_both
      rw [Measure.prod_prod, measure_univ, one_mul]
    rw [hprod_eq]
    have hS_union : S_both = ⋃ perm : Equiv.Perm (Fin D),
        (if occAdmitted hJ₀ hJ εOcc nBar perm then
          {U₀ | ¬ haarAdmitted hJ₀ hJ href.2.1 εH perm U₀ Q₀} ×ˢ ({perm} : Set (Equiv.Perm (Fin D)))
         else ∅) := by
      ext ⟨U₀, perm⟩
      simp only [S_both, Set.mem_setOf_eq, Set.mem_iUnion]
      constructor
      · rintro ⟨hocc, hnh⟩
        refine ⟨perm, ?_⟩
        rw [if_pos hocc]
        exact ⟨hnh, rfl⟩
      · rintro ⟨perm', hmem⟩
        by_cases hocc : occAdmitted hJ₀ hJ εOcc nBar perm'
        · rw [if_pos hocc] at hmem
          rcases hmem with ⟨hnh, rfl⟩
          exact ⟨hocc, hnh⟩
        · rw [if_neg hocc] at hmem; exact hmem.elim
    have hle_sum : (μ₂.prod μ₃) S_both ≤ ∑ perm : Equiv.Perm (Fin D),
        (if occAdmitted hJ₀ hJ εOcc nBar perm then
          μ₂ {U₀ | ¬ haarAdmitted hJ₀ hJ href.2.1 εH perm U₀ Q₀} * μ₃ {perm}
         else 0) := by
      rw [hS_union]
      refine (measure_iUnion_fintype_le (μ₂.prod μ₃) _).trans (le_of_eq ?_)
      refine Finset.sum_congr rfl fun perm _ => ?_
      split_ifs
      · exact Measure.prod_prod _ _
      · simp
    have hfin : (∑ perm : Equiv.Perm (Fin D),
        (if occAdmitted hJ₀ hJ εOcc nBar perm then
          μ₂ {U₀ | ¬ haarAdmitted hJ₀ hJ href.2.1 εH perm U₀ Q₀} * μ₃ {perm}
         else 0)) ≠ ⊤ := by
      refine ne_of_lt (ENNReal.sum_lt_top.mpr fun perm _ => ?_)
      split_ifs
      · exact ENNReal.mul_lt_top (measure_lt_top μ₂ _) (measure_lt_top μ₃ _)
      · simp
    have htoReal := ENNReal.toReal_mono hfin hle_sum
    rw [ENNReal.toReal_sum fun perm _ => by
      split_ifs
      · exact (ENNReal.mul_lt_top (measure_lt_top μ₂ _) (measure_lt_top μ₃ _)).ne
      · simp] at htoReal
    refine htoReal.trans ?_
    have hterm_le (perm : Equiv.Perm (Fin D)) :
        (if occAdmitted hJ₀ hJ εOcc nBar perm then
          μ₂ {U₀ | ¬ haarAdmitted hJ₀ hJ href.2.1 εH perm U₀ Q₀} * μ₃ {perm}
         else 0).toReal ≤ pHaar * (μ₃ {perm}).toReal := by
      split_ifs with hocc
      · rw [ENNReal.toReal_mul]
        exact mul_le_mul_of_nonneg_right (hHaar perm hocc) ENNReal.toReal_nonneg
      · simp only [ENNReal.toReal_zero]
        exact mul_nonneg hpHaar_nn ENNReal.toReal_nonneg
    calc ∑ perm : Equiv.Perm (Fin D), _
        ≤ ∑ perm : Equiv.Perm (Fin D), pHaar * (μ₃ {perm}).toReal :=
          Finset.sum_le_sum fun perm _ => hterm_le perm
      _ = pHaar * ∑ perm : Equiv.Perm (Fin D), (μ₃ {perm}).toReal := (Finset.mul_sum _ _ _).symm
      _ = pHaar * (μ₃ Set.univ).toReal := by
          congr 1
          rw [← ENNReal.toReal_sum fun perm _ => (measure_lt_top μ₃ _).ne]
          congr 1
          have huniv : (Set.univ : Set (Equiv.Perm (Fin D))) = ⋃ perm : Equiv.Perm (Fin D), {perm} := by
            ext x; simp
          rw [huniv, measure_iUnion (fun a b hab => Set.disjoint_singleton.mpr hab)
            (fun _ => measurableSet_singleton _), tsum_fintype]
      _ = pHaar := by rw [measure_univ, ENNReal.toReal_one, mul_one]
  have hne_top : factoryMeasure l D J₀ Lrate r (A_occ ∪ A_both) ≠ ⊤ :=
    (measure_lt_top (factoryMeasure l D J₀ Lrate r) _).ne
  have h1 : (factoryMeasure l D J₀ Lrate r
      {w | ¬ goodAdmitted hJ₀ hJ Mbar εH εOcc nBar w.2.2 w.2.1 Q₀}).toReal ≤
      (factoryMeasure l D J₀ Lrate r A_occ).toReal + (factoryMeasure l D J₀ Lrate r A_both).toReal := by
    have ha := ENNReal.toReal_mono hne_top (measure_mono hsub)
    have hb := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨(measure_lt_top (factoryMeasure l D J₀ Lrate r) _).ne,
        (measure_lt_top (factoryMeasure l D J₀ Lrate r) _).ne⟩)
      (measure_union_le A_occ A_both)
    rw [ENNReal.toReal_add (measure_lt_top (factoryMeasure l D J₀ Lrate r) _).ne
      (measure_lt_top (factoryMeasure l D J₀ Lrate r) _).ne] at hb
    exact ha.trans hb
  rw [hmeas_occ] at h1
  linarith

/-- **Terminal M4B.1 Physical Probability Theorem:**
On the literal M3 product measure `selectedFactoryMeasure h L i` driven by the selected coarse
stage `selectedStage h L i`, calibrated reference `selectedQ0 h c L i`, and literal M4A slow
schedule `(selectedB h L i, selectedTau L i)`, the failure probability of `goodAdmitted` decays
superpolynomially in `D_i = 2^(L.N i)`:
`∀ r : ℕ, D_i^r · Pr(¬ goodAdmitted) → 0`. -/
theorem physical_goodAdmitted_compl_superpoly (published : MeckesMeckesCor17)
    {l c : ℝ} (h : 0 < l) (hc : 0 < c) (L : ComplexLaboratory l) (r : ℕ) :
    Tendsto (fun i =>
      (((2 ^ L.N i : ℕ) : ℝ) ^ r) *
        (selectedFactoryMeasure h L i
          {w | ¬ goodAdmitted
            (Nat.two_pow_pos (selectedStage h L i))
            (slotsAt_pos (c := c) (D := 2 ^ L.N i) (Nat.two_pow_pos (selectedStage h L i)))
            (selectedMbar l)
            (factoryHaarTol L.N i)
            (factoryOccTol L.N i)
            (factoryMeanCount l (c := c) (selectedB h L) (selectedTau L) L.N (selectedStage h L) i)
            w.2.2 w.2.1 (selectedQ0 h c L i)}).toReal)
      atTop (𝓝 0) := by
  have hD_top : Tendsto (fun i => (2 ^ L.N i : ℕ)) atTop atTop := by
    simpa [Quenched.dimension] using (Quenched.increasing L.size).tendsto_atTop
  have hk_log : ∀ᶠ i in atTop,
      (1 : ℝ) ≤ ((2 ^ selectedStage h L i : ℕ) : ℝ) ∧
      ((2 ^ selectedStage h L i : ℕ) : ℝ) ≤ Real.log (2 ^ L.N i) := by
    filter_upwards [selectedStage_admitted_eventually h L] with i hadm
    refine ⟨by exact_mod_cast Nat.succ_le_of_lt (Nat.two_pow_pos _), ?_⟩
    simpa [Quenched.dimension] using hadm.choose_spec.1
  have hJ₀_log : ∀ᶠ i in atTop,
      ((2 ^ selectedStage h L i : ℕ) : ℝ) ≤ Real.log ((2 ^ L.N i : ℕ) : ℝ) := by
    filter_upwards [hk_log] with i hi; simpa using hi.2
  have hb0 : ∀ᶠ i in atTop, 0 < selectedB h L i :=
    Eventually.of_forall fun i => slowScheduleB_pos (selectedEpsilonTotal_pos h L i) _
  have hb1 : ∀ᶠ i in atTop, selectedB h L i ≤ 1 :=
    Eventually.of_forall fun i => slowScheduleB_le_one (selectedEpsilonTotal_pos h L i) _
  have hτ0 : ∀ᶠ i in atTop, 0 < selectedTau L i :=
    Eventually.of_forall fun i => slowScheduleTau_pos _
  have hθ1 : ∀ᶠ i in atTop, selectedTau L i * selectedB h L i ≤ 1 :=
    Eventually.of_forall fun i => by
      rw [selectedTau, selectedB, slowSchedule_tau_mul_b]
      exact slowScheduleTheta_le_one (selectedEpsilonTotal_pos h L i) _
  have hθ_lo : ∀ᶠ i in atTop,
      (Real.log (Real.log (((2 ^ L.N i : ℕ) : ℝ) + Real.exp (Real.exp 2))))⁻¹ ≤
        selectedTau L i * selectedB h L i :=
    Eventually.of_forall fun i => by
      rw [selectedTau, selectedB, slowSchedule_tau_mul_b]
      simpa [Quenched.dimension] using slowScheduleTheta_ge_inv_loglog
        (selectedEpsilonTotal h L i) (Quenched.dim (L.N i))
  have hocc_sup := physical_occAdmitted_compl_superpoly (c := c) h hc
    (selectedB h L) (selectedTau L) L.N (selectedStage h L)
    hD_top hJ₀_log hb0 hb1 hτ0 hθ1 hθ_lo r
  have hdvd := dyadic_stages_dvd hc (d := L.N) (k := selectedStage h L) hD_top hk_log
  have hJ₀D : ∀ᶠ i in atTop, 2 ^ selectedStage h L i ∣ 2 ^ L.N i :=
    hdvd.mono fun _ hi => hi.2.1
  have hJD : ∀ᶠ i in atTop, slotsAt c (2 ^ L.N i) (2 ^ selectedStage h L i) ∣ 2 ^ L.N i :=
    hdvd.mono fun _ hi => hi.2.2.1
  have hQ_norm : ∀ᶠ i in atTop, ‖selectedQ0 h c L i‖ ≤ selectedMbar l :=
    (selectedQ0_refAdmitted_eventually h hc L).mono fun _ hi => hi.1.2.2.2.2.2.2.2.2.2
  have hQ_cal : ∀ᶠ i in atTop, ∃ hdiv : 2 ^ selectedStage h L i ∣ 2 ^ L.N i,
      CoarseBlockCalibrated hdiv (selectedQ0 h c L i) :=
    (selectedQ0_refAdmitted_eventually h hc L).mono fun _ hi => hi.2
  have hhaar_sup := haarAdmitted_compl_superpoly published h hc (selectedMbar_ge_one l)
    (selectedB h L) (selectedTau L) L.N (selectedStage h L) (selectedQ0 h c L)
    hD_top hk_log hJ₀D hJD hb0 hb1 hτ0 hθ1 hθ_lo hQ_norm hQ_cal r
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp hocc_sup (ε / 2) (by positivity),
    hhaar_sup (ε / 2) (by positivity),
    selectedQ0_refAdmitted_eventually h hc L,
    hD_top.eventually (eventually_ge_atTop 2)] with i hi_occ hi_haar hi_ref hD2
  rw [dist_zero_right, Real.norm_of_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) ENNReal.toReal_nonneg)]
  rw [dist_zero_right, Real.norm_of_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) ENNReal.toReal_nonneg)] at hi_occ
  have hDpos : (0 : ℝ) < ((2 ^ L.N i : ℕ) : ℝ) := by positivity
  let pHaar : ℝ := (ε / 2) / (((2 ^ L.N i : ℕ) : ℝ) ^ r)
  have hpHaar_nn : 0 ≤ pHaar := by positivity
  have hHaar_bd : ∀ perm : Equiv.Perm (Fin (2 ^ L.N i)),
      occAdmitted (Nat.two_pow_pos (selectedStage h L i))
        (slotsAt_pos (c := c) (D := 2 ^ L.N i) (Nat.two_pow_pos (selectedStage h L i)))
        (factoryOccTol L.N i)
        (factoryMeanCount l (c := c) (selectedB h L) (selectedTau L) L.N (selectedStage h L) i) perm →
      (coarseHaarMeasure (2 ^ L.N i) (2 ^ selectedStage h L i)).real
        {U₀ | ¬ haarAdmitted (Nat.two_pow_pos (selectedStage h L i))
          (slotsAt_pos (c := c) (D := 2 ^ L.N i) (Nat.two_pow_pos (selectedStage h L i)))
          hi_ref.1.2.1 (factoryHaarTol L.N i) perm U₀ (selectedQ0 h c L i)} ≤ pHaar := by
    intro perm hocc
    have hlt := hi_haar hi_ref.1.2.1 perm hocc
    exact (le_div_iff₀' (pow_pos hDpos r)).mpr hlt.le
  have hfub := factoryMeasure_not_goodAdmitted_le h hD2
    (Nat.two_pow_pos (selectedStage h L i))
    (slotsAt_pos (c := c) (D := 2 ^ L.N i) (Nat.two_pow_pos (selectedStage h L i)))
    (physicalInterchangeRate_nonneg (selectedTau L i) (physicalSwapRates l (selectedB h L i) (2 ^ L.N i)))
    (physicalSwapRates l (selectedB h L i) (2 ^ L.N i))
    (selectedMbar l) (factoryHaarTol L.N i) (factoryOccTol L.N i)
    (factoryMeanCount l (c := c) (selectedB h L) (selectedTau L) L.N (selectedStage h L) i)
    (selectedQ0 h c L i) hi_ref.1 hpHaar_nn hHaar_bd
  have hmul := mul_le_mul_of_nonneg_left hfub (pow_nonneg hDpos.le r)
  rw [mul_add] at hmul
  have hp_eq : ((2 ^ L.N i : ℕ) : ℝ) ^ r * pHaar = ε / 2 :=
    mul_div_cancel₀ (ε / 2) (pow_ne_zero r hDpos.ne')
  change ((2 ^ L.N i : ℕ) : ℝ) ^ r *
      (factoryMeasure l (2 ^ L.N i) (2 ^ selectedStage h L i)
        (physicalInterchangeRate (selectedTau L i) (physicalSwapRates l (selectedB h L i) (2 ^ L.N i)))
        (physicalSwapRates l (selectedB h L i) (2 ^ L.N i)) _).toReal < ε
  have hocc_eq :
      interchangeMeasure (2 ^ L.N i)
        (physicalInterchangeRate (selectedTau L i) (physicalSwapRates l (selectedB h L i) (2 ^ L.N i)))
        (physicalSwapRates l (selectedB h L i) (2 ^ L.N i)) =
      physicalInterchangeMeasure l (selectedB h L i) (selectedTau L i) (2 ^ L.N i) := rfl
  rw [hocc_eq, hp_eq] at hmul
  linarith

/-- Canonical specialization of the terminal M4B.1 physical probability theorem to the
zero-conjugation supported complex laboratory `cOriginal h`. -/
theorem canonical_goodAdmitted_compl_superpoly (published : MeckesMeckesCor17)
    {l c : ℝ} (h : 0 < l) (hc : 0 < c) (r : ℕ) :
    Tendsto (fun i =>
      (((2 ^ (cOriginal h).N i : ℕ) : ℝ) ^ r) *
        (selectedFactoryMeasure h (cOriginal h) i
          {w | ¬ goodAdmitted
            (Nat.two_pow_pos (selectedStage h (cOriginal h) i))
            (slotsAt_pos (c := c) (D := 2 ^ (cOriginal h).N i)
              (Nat.two_pow_pos (selectedStage h (cOriginal h) i)))
            (selectedMbar l)
            (factoryHaarTol (cOriginal h).N i)
            (factoryOccTol (cOriginal h).N i)
            (factoryMeanCount l (c := c) (selectedB h (cOriginal h)) (selectedTau (cOriginal h))
              (cOriginal h).N (selectedStage h (cOriginal h)) i)
            w.2.2 w.2.1 (selectedQ0 h c (cOriginal h) i)}).toReal)
      atTop (𝓝 0) :=
  physical_goodAdmitted_compl_superpoly published h hc (cOriginal h) r

/-- Exact compatibility of the strengthened zero-conjugation laboratory `cOriginal` with
`Pinch.recorded` on the literal cooling family interface. -/
theorem cOriginal_cooling_recorded {Φ β g Ω T F : ℝ} {J : Band}
    {ι : Type*} {p : Filter ι} [p.NeBot] [p.IsCountablyGenerated] {S : ι → Setup}
    (hpath : Family S p Φ β g Ω T J) (f : Payoffs) (c : ∀ i, Mesh (S i).T)
    (bey : BeyTheorem24) (hF : 0 ≤ F) (hf : ∀ k x, |f k x| ≤ F) :
    let L : ∀ i, Laboratory (S i).l := fun i => (cOriginal (S i).h).toLaboratory
    ∃ B : ι → ℝ, Tendsto B p (𝓝 (answer (continuum g Φ hpath.bath_pos) f Φ β J T)) ∧
      (∀ i, Tendsto ((experiments S L i).prediction ((experiments S L i).books f)) atTop (𝓝 (B i))) ∧
      ∀ i, ∀ v : Edited.Side,
        (∀ d, Tendsto (Edited.raw (experiments S L i) v (c i) f d) atTop (𝓝 (nextMean (experiments S L i) v f d))) ∧
        Tendsto ((experiments S L i).onSizes (Edited.raw (experiments S L i) v (c i) f)) MarkedLimit.ordered (𝓝 (B i)) ∧
        Tendsto (fun j => nextMean (experiments S L i) v f ((experiments S L i).n j)) atTop (𝓝 (B i)) :=
  Pinch.recorded hpath (fun i => (cOriginal (S i).h).toLaboratory) f c bey hF hf

/-- Exact compatibility of the strengthened zero-conjugation laboratory `cOriginal` with
`Pinch.populations` on the literal cooling family interface. -/
theorem cOriginal_cooling_populations {Φ β g Ω T F : ℝ} {J : Band}
    {ι : Type*} {p : Filter ι} [p.NeBot] [p.IsCountablyGenerated] {S : ι → Setup}
    (hpath : Family S p Φ β g Ω T J) (c : ∀ i, Mesh (S i).T)
    (bey : BeyTheorem24) (φ : C(ℝ, ℝ)) (hF : 0 ≤ F) (hf : ∀ x, |φ x| ≤ F) :
    let L : ∀ i, Laboratory (S i).l := fun i => (cOriginal (S i).h).toLaboratory
    ∃ B : ι → ℝ,
      Tendsto B p (𝓝 (answer (continuum g Φ hpath.bath_pos) (finalTest φ) Φ β J T)) ∧
      ∀ i, ∀ v : Edited.Side,
        (∀ d, Tendsto (terminal (experiments S L i) v (c i) φ d) atTop
          (𝓝 (nextMean (experiments S L i) v (finalTest φ) d))) ∧
        Tendsto ((experiments S L i).onSizes (terminal (experiments S L i) v (c i) φ)) MarkedLimit.ordered (𝓝 (B i)) ∧
        Tendsto (fun j => nextMean (experiments S L i) v (finalTest φ) ((experiments S L i).n j)) atTop (𝓝 (B i)) :=
  Pinch.populations hpath (fun i => (cOriginal (S i).h).toLaboratory) c bey φ hF hf

end PhysicalProbabilityReturn

end SixBirdsBH.Replica.Gravitational.WallCoarse
