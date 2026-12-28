import SixBirdsBH.Replica.Gravitational.WallFactoryNorm
import SixBirdsBH.Replica.Gravitational.WallFactoryGradient

/-! Discrete Poisson-mixture interchange distribution on `Equiv.Perm (Fin D)` (specialized
to nonnegative `physicalSwapRates`), product preparation law `factoryMeasure`, `Prod.fst`
raw marginal preservation, measurable `factorySlot`, and all-branch measurable `factoryMatrix`
with separated reference / occupancy / Haar / reference-chart admission and `physicalFourCycleGrad`. -/
noncomputable section
namespace SixBirdsBH.Replica.Gravitational.WallFactory
open Filter MeasureTheory MeasureTheory.Measure Set Real
open scoped ENNReal Topology BigOperators ComplexConjugate Matrix.Norms.L2Operator
open SixBirdsBH.Replica.Gravitational
open SixBirdsBH.Replica.Gravitational.WallInverse
open SixBirdsBH.Replica.Gravitational.Joint
open SixBirdsBH.Replica.Scrambling
open BohrSpectralQuantiles BohrBeyEquilibrium
set_option maxHeartbeats 650000

local instance {I : Type*} : MeasurableSpace (Matrix I I ℂ) := borel _
local instance {I : Type*} : BorelSpace (Matrix I I ℂ) := ⟨rfl⟩
local instance {I : Type*} [Fintype I] [DecidableEq I] :
    CompactSpace (Matrix.unitaryGroup I ℂ) := matrixUnitary_compact
local instance {I : Type*} [Fintype I] [DecidableEq I] :
    IsProbabilityMeasure (frameHaar (I := I)) := isProbabilityMeasure_frameHaar
local instance {D : ℕ} : MeasurableSpace (Equiv.Perm (Fin D)) := ⊤
local instance {D : ℕ} : MeasurableSingletonClass (Equiv.Perm (Fin D)) := ⟨fun _ => trivial⟩

section Interchange

/-- Unordered nonnegative swap rate on `a < b`. -/
def rateOff {D : ℕ} (r : Fin D → Fin D → ℝ) (a b : Fin D) : ℝ :=
  if a < b then max (r a b) 0 else 0

theorem rateOff_nonneg {D : ℕ} (r : Fin D → Fin D → ℝ) (a b : Fin D) :
    0 ≤ rateOff r a b := by
  unfold rateOff
  split_ifs
  · exact le_max_right _ _
  · exact le_rfl

/-- Total unordered transposition intensity `L_D = ∑_{a < b} max(r a b, 0)`. -/
def totalSwapRate {D : ℕ} (r : Fin D → Fin D → ℝ) : ℝ :=
  ∑ a : Fin D, ∑ b : Fin D, rateOff r a b

theorem totalSwapRate_nonneg {D : ℕ} (r : Fin D → Fin D → ℝ) :
    0 ≤ totalSwapRate r :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => rateOff_nonneg r _ _

/-- Single-step unordered transposition transition kernel on `Equiv.Perm (Fin D)`. -/
def swapKernel {D : ℕ} (r : Fin D → Fin D → ℝ) (σ τ : Equiv.Perm (Fin D)) : ℝ :=
  if 0 < totalSwapRate r then
    ∑ a : Fin D, ∑ b : Fin D,
      (if τ = σ * Equiv.swap a b then rateOff r a b / totalSwapRate r else 0)
  else
    if τ = σ then 1 else 0

theorem swapKernel_nonneg {D : ℕ} (r : Fin D → Fin D → ℝ) (σ τ : Equiv.Perm (Fin D)) :
    0 ≤ swapKernel r σ τ := by
  unfold swapKernel
  split_ifs
  · refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => ?_
    split_ifs
    · exact div_nonneg (rateOff_nonneg r a b) (totalSwapRate_nonneg r)
    · exact le_rfl
  · exact zero_le_one
  · exact le_rfl

theorem swapKernel_sum {D : ℕ} (r : Fin D → Fin D → ℝ) (σ : Equiv.Perm (Fin D)) :
    ∑ τ : Equiv.Perm (Fin D), swapKernel r σ τ = 1 := by
  unfold swapKernel
  by_cases hpos : 0 < totalSwapRate r
  · simp only [hpos, ↓reduceIte]
    rw [Finset.sum_comm]
    have hinner (a : Fin D) :
        (∑ τ : Equiv.Perm (Fin D), ∑ b : Fin D,
          if τ = σ * Equiv.swap a b then rateOff r a b / totalSwapRate r else 0) =
          ∑ b : Fin D, rateOff r a b / totalSwapRate r := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp
    simp_rw [hinner, ← Finset.sum_div]
    change totalSwapRate r / totalSwapRate r = 1
    exact div_self hpos.ne'
  · simp [hpos]

/-- Iterated `m`-step distribution `(T^m) 1 σ` starting from the identity permutation `1`. -/
def iterSwapDist {D : ℕ} (r : Fin D → Fin D → ℝ) : ℕ → Equiv.Perm (Fin D) → ℝ
  | 0, σ => if σ = 1 then 1 else 0
  | m + 1, σ => ∑ τ : Equiv.Perm (Fin D), iterSwapDist r m τ * swapKernel r τ σ

theorem iterSwapDist_nonneg {D : ℕ} (r : Fin D → Fin D → ℝ) :
    ∀ (m : ℕ) (σ : Equiv.Perm (Fin D)), 0 ≤ iterSwapDist r m σ
  | 0, σ => by unfold iterSwapDist; split_ifs <;> norm_num
  | m + 1, σ => Finset.sum_nonneg fun τ _ =>
      mul_nonneg (iterSwapDist_nonneg r m τ) (swapKernel_nonneg r τ σ)

theorem iterSwapDist_sum {D : ℕ} (r : Fin D → Fin D → ℝ) :
    ∀ m : ℕ, ∑ σ : Equiv.Perm (Fin D), iterSwapDist r m σ = 1
  | 0 => by simp [iterSwapDist]
  | m + 1 => by
      simp_rw [iterSwapDist]
      rw [Finset.sum_comm]
      have hterm (τ : Equiv.Perm (Fin D)) :
          (∑ σ : Equiv.Perm (Fin D), iterSwapDist r m τ * swapKernel r τ σ) =
            iterSwapDist r m τ := by
        rw [← Finset.mul_sum, swapKernel_sum, mul_one]
      simp_rw [hterm]
      exact iterSwapDist_sum r m

theorem iterSwapDist_le_one {D : ℕ} (r : Fin D → Fin D → ℝ) (m : ℕ)
    (σ : Equiv.Perm (Fin D)) : iterSwapDist r m σ ≤ 1 := by
  have h1 := Finset.single_le_sum (f := fun τ => iterSwapDist r m τ)
    (fun τ _ => iterSwapDist_nonneg r m τ) (Finset.mem_univ σ)
  linarith [iterSwapDist_sum r m]

/-- Scalar Poisson probability weight `exp(-L) L^m / m!` (for `0 ≤ L`). -/
def poissonWeight (L : ℝ) (m : ℕ) : ℝ :=
  Real.exp (-L) * (L ^ m / (m.factorial : ℝ))

theorem poissonWeight_nonneg {L : ℝ} (hL : 0 ≤ L) (m : ℕ) :
    0 ≤ poissonWeight L m :=
  mul_nonneg (Real.exp_pos _).le (div_nonneg (pow_nonneg hL m) (Nat.cast_nonneg _))

theorem poissonWeight_summable (L : ℝ) : Summable (poissonWeight L) :=
  (Real.summable_pow_div_factorial L).mul_left (Real.exp (-L))

theorem poissonWeight_tsum (L : ℝ) : (∑' m : ℕ, poissonWeight L m) = 1 := by
  unfold poissonWeight
  rw [tsum_mul_left, ← congrFun (NormedSpace.exp_eq_tsum_div (𝔸 := ℝ)) L,
    ← Real.exp_eq_exp_ℝ, ← Real.exp_add, neg_add_cancel, Real.exp_zero]

/-- Exact Poisson mixture `(∑_m exp(-L) L^m / m! (T^m)) 1 σ` on `Equiv.Perm (Fin D)`. -/
def interchangeProb {D : ℕ} (L : ℝ) (r : Fin D → Fin D → ℝ) (σ : Equiv.Perm (Fin D)) : ℝ :=
  ∑' m : ℕ, poissonWeight L m * iterSwapDist r m σ

theorem interchangeProb_summable {D : ℕ} {L : ℝ} (hL : 0 ≤ L) (r : Fin D → Fin D → ℝ)
    (σ : Equiv.Perm (Fin D)) :
    Summable (fun m => poissonWeight L m * iterSwapDist r m σ) := by
  refine (poissonWeight_summable L).of_nonneg_of_le
    (fun m => mul_nonneg (poissonWeight_nonneg hL m) (iterSwapDist_nonneg r m σ))
    (fun m => ?_)
  exact mul_le_of_le_one_right (poissonWeight_nonneg hL m) (iterSwapDist_le_one r m σ)

theorem interchangeProb_nonneg {D : ℕ} {L : ℝ} (hL : 0 ≤ L) (r : Fin D → Fin D → ℝ)
    (σ : Equiv.Perm (Fin D)) : 0 ≤ interchangeProb L r σ :=
  tsum_nonneg fun m => mul_nonneg (poissonWeight_nonneg hL m) (iterSwapDist_nonneg r m σ)

theorem interchangeProb_sum {D : ℕ} {L : ℝ} (hL : 0 ≤ L) (r : Fin D → Fin D → ℝ) :
    ∑ σ : Equiv.Perm (Fin D), interchangeProb L r σ = 1 := by
  have hsw := Summable.tsum_finsetSum (s := (Finset.univ : Finset (Equiv.Perm (Fin D))))
    (fun σ _ => interchangeProb_summable hL r σ)
  unfold interchangeProb
  rw [← hsw]
  have hterm (m : ℕ) :
      (∑ σ : Equiv.Perm (Fin D), poissonWeight L m * iterSwapDist r m σ) = poissonWeight L m := by
    rw [← Finset.mul_sum, iterSwapDist_sum, mul_one]
  simp_rw [hterm]
  exact poissonWeight_tsum L

/-- Exact discrete probability measure of the unordered Poisson-transposition interchange
permutation on `Equiv.Perm (Fin D)`. -/
def interchangeMeasure (D : ℕ) (L : ℝ) (r : Fin D → Fin D → ℝ) :
    Measure (Equiv.Perm (Fin D)) :=
  Measure.sum fun σ : Equiv.Perm (Fin D) =>
    ENNReal.ofReal (interchangeProb L r σ) • Measure.dirac σ

theorem interchangeMeasure_isProbability {D : ℕ} {L : ℝ} (hL : 0 ≤ L)
    (r : Fin D → Fin D → ℝ) :
    IsProbabilityMeasure (interchangeMeasure D L r) := by
  refine ⟨?_⟩
  rw [interchangeMeasure, Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ,
    Pi.one_apply, smul_eq_mul, mul_one, tsum_fintype]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun σ _ => interchangeProb_nonneg hL r σ),
    interchangeProb_sum hL r, ENNReal.ofReal_one]

/-- General-parameter `q`-Mehler kernel `k_r(x/a, y/a)` at `q = exp(-lam)`,
matching `bohrMehlerKernel lam x y` at `r = (canonicalHeatQ lam) ^ 2`. -/
def mehlerKernel (lam r x y : ℝ) : ℝ :=
  let q := canonicalHeatQ lam
  let a := bohrRawRadius lam
  (∏' j : ℕ, (1 - r ^ 2 * q ^ j)) /
    (∏' j : ℕ, bohrMehlerDenomFactor (r * q ^ j) (x / a) (y / a))

theorem mehlerKernel_sq_eq_bohrMehlerKernel (lam x y : ℝ) :
    mehlerKernel lam (canonicalHeatQ lam ^ 2) x y = bohrMehlerKernel lam x y := rfl

private theorem mehlerDenom_bounds {u s t : ℝ} (hu₀ : 0 ≤ u) (_hu₁ : u ≤ 1)
    (hs : |s| ≤ 1) (ht : |t| ≤ 1) :
    (1 - u) ^ 4 ≤ bohrMehlerDenomFactor u s t ∧ bohrMehlerDenomFactor u s t ≤ (1 + u) ^ 4 := by
  let θ := Real.arccos s
  let φ := Real.arccos t
  have hθ : Real.cos θ = s := Real.cos_arccos (abs_le.mp hs).1 (abs_le.mp hs).2
  have hφ : Real.cos φ = t := Real.cos_arccos (abs_le.mp ht).1 (abs_le.mp ht).2
  have htrig : bohrMehlerDenomFactor u (Real.cos θ) (Real.cos φ) =
      (1 - 2 * u * Real.cos (θ + φ) + u ^ 2) * (1 - 2 * u * Real.cos (θ - φ) + u ^ 2) := by
    have hsum : Real.cos (θ + φ) + Real.cos (θ - φ) = 2 * Real.cos θ * Real.cos φ := by
      rw [Real.cos_add, Real.cos_sub]; ring
    have hprod : Real.cos (θ + φ) * Real.cos (θ - φ) = Real.cos θ ^ 2 + Real.cos φ ^ 2 - 1 := by
      rw [Real.cos_add, Real.cos_sub]
      nlinarith [Real.cos_sq_add_sin_sq θ, Real.cos_sq_add_sin_sq φ]
    unfold bohrMehlerDenomFactor
    calc
      (1 - u ^ 2) ^ 2 - 4 * u * (1 + u ^ 2) * Real.cos θ * Real.cos φ +
          4 * u ^ 2 * (Real.cos θ ^ 2 + Real.cos φ ^ 2)
        = (1 + u ^ 2) ^ 2 - 2 * u * (1 + u ^ 2) * (2 * Real.cos θ * Real.cos φ) +
            4 * u ^ 2 * (Real.cos θ ^ 2 + Real.cos φ ^ 2 - 1) := by ring
      _ = (1 + u ^ 2) ^ 2 - 2 * u * (1 + u ^ 2) * (Real.cos (θ + φ) + Real.cos (θ - φ)) +
            4 * u ^ 2 * (Real.cos (θ + φ) * Real.cos (θ - φ)) := by rw [hsum, hprod]
      _ = (1 - 2 * u * Real.cos (θ + φ) + u ^ 2) * (1 - 2 * u * Real.cos (θ - φ) + u ^ 2) := by
          ring
  rw [← hθ, ← hφ, htrig]
  have h₁ : (1 - u) ^ 2 ≤ 1 - 2 * u * Real.cos (θ + φ) + u ^ 2 := by
    nlinarith [Real.cos_le_one (θ + φ)]
  have h₂ : (1 - u) ^ 2 ≤ 1 - 2 * u * Real.cos (θ - φ) + u ^ 2 := by
    nlinarith [Real.cos_le_one (θ - φ)]
  have hu₁' : 1 - 2 * u * Real.cos (θ + φ) + u ^ 2 ≤ (1 + u) ^ 2 := by
    nlinarith [Real.neg_one_le_cos (θ + φ)]
  have hu₂' : 1 - 2 * u * Real.cos (θ - φ) + u ^ 2 ≤ (1 + u) ^ 2 := by
    nlinarith [Real.neg_one_le_cos (θ - φ)]
  have hp : 0 ≤ (1 - u) ^ 2 := sq_nonneg _
  have hq : 0 ≤ 1 - 2 * u * Real.cos (θ + φ) + u ^ 2 := hp.trans h₁
  have hr : 0 ≤ 1 - 2 * u * Real.cos (θ - φ) + u ^ 2 := hp.trans h₂
  constructor
  · calc (1 - u) ^ 4 = (1 - u) ^ 2 * (1 - u) ^ 2 := by ring
      _ ≤ _ := mul_le_mul h₁ h₂ hp (hp.trans h₁)
  · calc _ ≤ (1 + u) ^ 2 * (1 + u) ^ 2 := mul_le_mul hu₁' hu₂' hr (sq_nonneg _)
      _ = (1 + u) ^ 4 := by ring

theorem mehlerKernel_pos {lam r x y : ℝ} (hl : 0 < lam) (hr₀ : 0 ≤ r) (hr₁ : r < 1)
    (hx : |x / bohrRawRadius lam| ≤ 1) (hy : |y / bohrRawRadius lam| ≤ 1) :
    0 < mehlerKernel lam r x y := by
  let q := canonicalHeatQ lam
  let a := bohrRawRadius lam
  have hq₀ : 0 < q := Real.exp_pos _
  have hq₁ : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hl)
  have hnum_pos : ∀ j : ℕ, 0 < 1 - r ^ 2 * q ^ j := fun j => by
    have hpow : r ^ 2 * q ^ j ≤ r ^ 2 :=
      mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ hq₀.le hq₁.le)
    have hr2 : r ^ 2 < 1 := pow_lt_one₀ hr₀ hr₁ (by decide)
    linarith
  have hnum_sum : Summable (fun j : ℕ => Real.log (1 - r ^ 2 * q ^ j)) := by
    have hr2 : 1 - r ^ 2 > 0 := sub_pos.mpr (pow_lt_one₀ hr₀ hr₁ (by decide))
    refine Summable.of_norm_bounded ((summable_geometric_of_lt_one hq₀.le hq₁).mul_left
      (r ^ 2 / (1 - r ^ 2))) fun j => ?_
    have hfac : 1 - r ^ 2 ≤ 1 - r ^ 2 * q ^ j := by
      have : r ^ 2 * q ^ j ≤ r ^ 2 :=
        mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ hq₀.le hq₁.le)
      linarith
    have hle1 : 1 - r ^ 2 * q ^ j ≤ 1 := by
      have : 0 ≤ r ^ 2 * q ^ j := mul_nonneg (sq_nonneg _) (pow_nonneg hq₀.le _)
      linarith
    have hlog_neg : Real.log (1 - r ^ 2 * q ^ j) ≤ 0 := Real.log_nonpos (hnum_pos j).le hle1
    rw [Real.norm_eq_abs, abs_of_nonpos hlog_neg, ← Real.log_inv]
    have hinv : Real.log (1 - r ^ 2 * q ^ j)⁻¹ ≤ (1 - r ^ 2 * q ^ j)⁻¹ - 1 :=
      Real.log_le_sub_one_of_pos (inv_pos.mpr (hnum_pos j))
    have hdiff : (1 - r ^ 2 * q ^ j)⁻¹ - 1 = r ^ 2 * q ^ j / (1 - r ^ 2 * q ^ j) := by
      have hne := (hnum_pos j).ne'
      field_simp [hne]; ring
    have hdiv : r ^ 2 * q ^ j / (1 - r ^ 2 * q ^ j) ≤ (r ^ 2 / (1 - r ^ 2)) * q ^ j := by
      calc r ^ 2 * q ^ j / (1 - r ^ 2 * q ^ j)
          ≤ r ^ 2 * q ^ j / (1 - r ^ 2) :=
            div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg _) (pow_nonneg hq₀.le _)) hr2 hfac
        _ = (r ^ 2 / (1 - r ^ 2)) * q ^ j := by ring
    exact hinv.trans (hdiff ▸ hdiv)
  have hnum_tprod : 0 < ∏' j : ℕ, (1 - r ^ 2 * q ^ j) := by
    rw [← Real.rexp_tsum_eq_tprod hnum_pos hnum_sum]
    exact Real.exp_pos _
  have hu₀ (j : ℕ) : 0 ≤ r * q ^ j := mul_nonneg hr₀ (pow_nonneg hq₀.le _)
  have hu_le (j : ℕ) : r * q ^ j ≤ r :=
    mul_le_of_le_one_right hr₀ (pow_le_one₀ hq₀.le hq₁.le)
  have hden_pos (j : ℕ) : 0 < bohrMehlerDenomFactor (r * q ^ j) (x / a) (y / a) := by
    have h1 := (mehlerDenom_bounds (hu₀ j) ((hu_le j).trans hr₁.le) hx hy).1
    have hsub : 0 < (1 - r * q ^ j) ^ 4 := pow_pos (by linarith [hu_le j]) 4
    exact hsub.trans_le h1
  have hden_sum : Summable (fun j : ℕ => Real.log (bohrMehlerDenomFactor (r * q ^ j) (x / a) (y / a))) := by
    let C := max (15 : ℝ) (4 / (1 - r) ^ 4)
    refine Summable.of_norm_bounded ((summable_geometric_of_lt_one hq₀.le hq₁).mul_left (C * r)) fun j => ?_
    let u := r * q ^ j
    let d := bohrMehlerDenomFactor u (x / a) (y / a)
    have hdb := mehlerDenom_bounds (hu₀ j) ((hu_le j).trans hr₁.le) hx hy
    have hd_pos : 0 < d := hden_pos j
    have hd_lower : (1 - r) ^ 4 ≤ d := by
      have : 1 - r ≤ 1 - u := by dsimp [u]; linarith [hu_le j]
      exact (pow_le_pow_left₀ (by linarith) this 4).trans hdb.1
    have hlog_up : Real.log d ≤ C * (r * q ^ j) := by
      have h1 : Real.log d ≤ d - 1 := Real.log_le_sub_one_of_pos hd_pos
      have h2 : d - 1 ≤ (1 + u) ^ 4 - 1 := sub_le_sub_right hdb.2 1
      have hu1 : u ≤ 1 := (hu_le j).trans hr₁.le
      have hu2 : u ^ 2 ≤ u := by nlinarith [hu₀ j]
      have hu3 : u ^ 3 ≤ u := by nlinarith [hu₀ j]
      have hu4 : u ^ 4 ≤ u := by nlinarith [hu₀ j]
      have h3 : (1 + u) ^ 4 - 1 ≤ 15 * u := by
        linarith [show (1 + u) ^ 4 - 1 = 4 * u + 6 * u ^ 2 + 4 * u ^ 3 + u ^ 4 by ring]
      have h4 : (15 : ℝ) * u ≤ C * u :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (hu₀ j)
      simpa [u, mul_assoc] using h1.trans (h2.trans (h3.trans h4))
    have hlog_dn : -Real.log d ≤ C * (r * q ^ j) := by
      rw [← Real.log_inv]
      have h1 : Real.log d⁻¹ ≤ d⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hd_pos)
      have h2 : d⁻¹ - 1 = (1 - d) / d := by field_simp [hd_pos.ne']
      have hu1 : u ≤ 1 := (hu_le j).trans hr₁.le
      have hpoly : 1 - (1 - u) ^ 4 ≤ 4 * u := by
        have hu2 : 0 ≤ u ^ 2 := sq_nonneg u
        have hrem : 0 ≤ 6 - 4 * u + u ^ 2 := by nlinarith [hu₀ j]
        nlinarith [show 4 * u - (1 - (1 - u) ^ 4) = u ^ 2 * (6 - 4 * u + u ^ 2) by ring]
      have h1d : 1 - d ≤ 4 * u := (sub_le_sub_left hdb.1 1).trans hpoly
      have hr4 : 0 < (1 - r) ^ 4 := pow_pos (by linarith) 4
      have h3 : (1 - d) / d ≤ (4 / (1 - r) ^ 4) * u := by
        rcases le_total d 1 with hd1 | hd1
        · calc (1 - d) / d ≤ (4 * u) / (1 - r) ^ 4 :=
              div_le_div₀ (by linarith [hu₀ j]) h1d hr4 hd_lower
            _ = (4 / (1 - r) ^ 4) * u := by ring
        · have hnp : (1 - d) / d ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hd_pos.le
          exact hnp.trans (mul_nonneg (div_nonneg (by norm_num) hr4.le) (hu₀ j))
      have h4 : (4 / (1 - r) ^ 4) * u ≤ C * u :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (hu₀ j)
      simpa [u, mul_assoc] using (h1.trans (h2 ▸ h3.trans h4))
    rw [Real.norm_eq_abs, abs_le]
    refine ⟨?_, ?_⟩
    · nlinarith [hlog_dn]
    · simpa only [mul_assoc] using hlog_up
  have hden_tprod : 0 < ∏' j : ℕ, bohrMehlerDenomFactor (r * q ^ j) (x / a) (y / a) := by
    rw [← Real.rexp_tsum_eq_tprod hden_pos hden_sum]
    exact Real.exp_pos _
  exact div_pos hnum_tprod hden_tprod

/-- Physical cell-integrated spectral interchange rates
`p_{b,ij} = D ∫_{I_i} ∫_{I_j} k_{exp(-b)}(x, y) dμ(x) dμ(y)`. -/
def physicalSwapRates (lam b : ℝ) (D : ℕ) (i j : Fin D) : ℝ :=
  if hl : 0 < lam then
    if hb : 0 < b then
      if hD : 0 < D then
        let qlo (k : Fin D) := quantile hl (show (k.val : ℝ) / D ∈ Set.Icc 0 1 by
          constructor <;> [positivity; exact div_le_one_of_le₀
            (by exact_mod_cast k.isLt.le) (Nat.cast_nonneg _)])
        let qhi (k : Fin D) := quantile hl (show ((k.val : ℝ) + 1) / D ∈ Set.Icc 0 1 by
          constructor <;> [positivity; exact div_le_one_of_le₀
            (by exact_mod_cast k.isLt) (Nat.cast_nonneg _)])
        max ((D : ℝ) *
          ∫ x in Set.Icc (qlo i) (qhi i),
            ∫ y in Set.Icc (qlo j) (qhi j),
              mehlerKernel lam (Real.exp (-b)) x y ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ)) 0
      else 0
    else 0
  else 0

theorem physicalSwapRates_nonneg (lam b : ℝ) (D : ℕ) (i j : Fin D) :
    0 ≤ physicalSwapRates lam b D i j := by
  unfold physicalSwapRates
  split_ifs <;> first | exact le_max_right _ _ | exact le_rfl

/-- Total Poisson interchange rate `L_D = max τ 0 * ∑_{i < j} p_{b,ij}`. -/
def physicalInterchangeRate (τ : ℝ) {D : ℕ} (r : Fin D → Fin D → ℝ) : ℝ :=
  max τ 0 * totalSwapRate r

theorem physicalInterchangeRate_nonneg (τ : ℝ) {D : ℕ} (r : Fin D → Fin D → ℝ) :
    0 ≤ physicalInterchangeRate τ r :=
  mul_nonneg (le_max_right _ _) (totalSwapRate_nonneg r)

/-- Physical specialization of `interchangeMeasure` to the cell-integrated kernel rates. -/
def physicalInterchangeMeasure (lam b τ : ℝ) (D : ℕ) : Measure (Equiv.Perm (Fin D)) :=
  interchangeMeasure D (physicalInterchangeRate τ (physicalSwapRates lam b D))
    (physicalSwapRates lam b D)

theorem physicalInterchangeMeasure_isProbability (lam b τ : ℝ) (D : ℕ) :
    IsProbabilityMeasure (physicalInterchangeMeasure lam b τ D) :=
  interchangeMeasure_isProbability (physicalInterchangeRate_nonneg τ _) _

end Interchange

section ProductSpace

/-- Physical M3 sample space: raw spectrum × independent coarse Haar frame × actual interchange. -/
abbrev FactorySpace (D J₀ : ℕ) :=
  (Fin D → ℝ) × (Fin J₀ → Matrix.unitaryGroup (Fin (D / J₀)) ℂ) × Equiv.Perm (Fin D)

/-- Product preparation law `(law lam D) × (∏ frameHaar) × interchangeMeasure`. -/
def factoryMeasure (lam : ℝ) (D J₀ : ℕ) (L : ℝ) (r : Fin D → Fin D → ℝ) :
    Measure (FactorySpace D J₀) :=
  (law lam D).prod ((Measure.pi fun _ : Fin J₀ => frameHaar).prod (interchangeMeasure D L r))

theorem factoryMeasure_isProbability {lam : ℝ} (hl : 0 < lam) {D J₀ : ℕ} (hD : 2 ≤ D)
    {L : ℝ} (hL : 0 ≤ L) (r : Fin D → Fin D → ℝ) :
    IsProbabilityMeasure (factoryMeasure lam D J₀ L r) := by
  haveI : IsProbabilityMeasure (law lam D) := WallInverse.probability hl hD
  haveI : IsProbabilityMeasure (Measure.pi fun _ : Fin J₀ => frameHaar (I := Fin (D / J₀))) :=
    Measure.pi.instIsProbabilityMeasure _
  haveI : IsProbabilityMeasure (interchangeMeasure D L r) :=
    interchangeMeasure_isProbability hL r
  unfold factoryMeasure
  infer_instance

/-- Raw coordinate projection preserving `law lam D`. -/
def factoryRaw {D J₀ : ℕ} (w : FactorySpace D J₀) : Fin D → ℝ := w.1

theorem factoryRaw_measurePreserving (lam : ℝ) {D J₀ : ℕ}
    {L : ℝ} (hL : 0 ≤ L) (r : Fin D → Fin D → ℝ) :
    MeasurePreserving (factoryRaw (D := D) (J₀ := J₀))
      (factoryMeasure lam D J₀ L r) (law lam D) := by
  haveI : IsProbabilityMeasure (Measure.pi fun _ : Fin J₀ => frameHaar (I := Fin (D / J₀))) :=
    Measure.pi.instIsProbabilityMeasure _
  haveI : IsProbabilityMeasure (interchangeMeasure D L r) :=
    interchangeMeasure_isProbability hL r
  exact MeasureTheory.measurePreserving_fst

/-- Joint old/new partition cell coordinate from the sampled interchange permutation `w.2.2`. -/
def factorySlot {D J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J)
    (w : FactorySpace D J₀) : Fin D → Fin J₀ × Fin J :=
  jointSlot D J₀ J hJ₀ hJ w.2.2

theorem factorySlot_measurable {D J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J) :
    Measurable (factorySlot (D := D) hJ₀ hJ) := by
  let g : Equiv.Perm (Fin D) → (Fin D → Fin J₀ × Fin J) := jointSlot D J₀ J hJ₀ hJ
  have hg : Measurable g := fun s _ => trivial
  exact hg.comp (measurable_snd.comp measurable_snd)

/-- Expected cell occupancy count `n̄_u = ∫ #{p : jointSlot perm p = u} dν` under a permutation law `ν`. -/
def interchangeMeanCount {D J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J)
    (ν : Measure (Equiv.Perm (Fin D))) (u : Fin J₀ × Fin J) : ℝ :=
  ∫ perm, (Fintype.card (FibreOf (jointSlot D J₀ J hJ₀ hJ perm) u) : ℝ) ∂ν

end ProductSpace

section FactoryMatrix

/-- Decision 1 (deterministic reference admission): dimension divisibility, tolerances, and
reference matrix bounds independent of `(perm, X, U₀)`. -/
def refAdmitted (D J₀ J : ℕ) (Mbar εH εOcc : ℝ) (Q₀ : Matrix (Fin D) (Fin D) ℂ) : Prop :=
  0 < D ∧ J₀ ∣ D ∧ J ∣ D ∧
  0 ≤ Mbar ∧
  0 ≤ εH ∧ εH ≤ 1 / 2 ∧
  0 ≤ εOcc ∧
  (2 * Mbar + 3) * (Fintype.card (Fin J₀ × Fin J) : ℝ) * εH ≤ 1 ∧
  Q₀.IsHermitian ∧ ‖Q₀‖ ≤ Mbar

/-- Decision 2a (occupancy admission `O_D`): realized cell counts stay within relative tolerance `εOcc`
of the positive mean occupancy `nBar u`. -/
def occAdmitted {D J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J) (εOcc : ℝ)
    (nBar : Fin J₀ × Fin J → ℝ) (perm : Equiv.Perm (Fin D)) : Prop :=
  let s := jointSlot D J₀ J hJ₀ hJ perm
  (∀ u : Fin J₀ × Fin J, 0 < nBar u) ∧
  (∀ u : Fin J₀ × Fin J,
    |((Fintype.card (FibreOf s u) : ℝ) - nBar u)| ≤ εOcc * nBar u)

theorem occAdmitted_iff_div {D J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J) (εOcc : ℝ)
    (nBar : Fin J₀ × Fin J → ℝ) (perm : Equiv.Perm (Fin D)) :
    occAdmitted hJ₀ hJ εOcc nBar perm ↔
      (∀ u : Fin J₀ × Fin J, 0 < nBar u) ∧
      (∀ u : Fin J₀ × Fin J,
        |((Fintype.card (FibreOf (jointSlot D J₀ J hJ₀ hJ perm) u) : ℝ) / nBar u - 1)| ≤ εOcc) := by
  unfold occAdmitted
  constructor
  · rintro ⟨hpos, hbound⟩
    refine ⟨hpos, fun u => ?_⟩
    have hn : 0 < nBar u := hpos u
    have hdiv : ((Fintype.card (FibreOf (jointSlot D J₀ J hJ₀ hJ perm) u) : ℝ) / nBar u - 1) =
        ((Fintype.card (FibreOf (jointSlot D J₀ J hJ₀ hJ perm) u) : ℝ) - nBar u) / nBar u := by
      field_simp [hn.ne']
    rw [hdiv, abs_div, abs_of_pos hn, div_le_iff₀ hn]
    exact hbound u
  · rintro ⟨hpos, hbound⟩
    refine ⟨hpos, fun u => ?_⟩
    have hn : 0 < nBar u := hpos u
    have hdiv : ((Fintype.card (FibreOf (jointSlot D J₀ J hJ₀ hJ perm) u) : ℝ) - nBar u) =
        ((Fintype.card (FibreOf (jointSlot D J₀ J hJ₀ hJ perm) u) : ℝ) / nBar u - 1) * nBar u := by
      field_simp [hn.ne']
    rw [hdiv, abs_mul, abs_of_pos hn]
    exact mul_le_mul_of_nonneg_right (hbound u) hn.le

/-- Decision 2b (Haar centering and mass-calibration admission on the sampled coarse frame `U₀`). -/
def haarAdmitted {D J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J) (hJ₀D : J₀ ∣ D) (εH : ℝ)
    (perm : Equiv.Perm (Fin D)) (U₀ : Fin J₀ → Matrix.unitaryGroup (Fin (D / J₀)) ℂ)
    (Q₀ : Matrix (Fin D) (Fin D) ℂ) : Prop :=
  let s := jointSlot D J₀ J hJ₀ hJ perm
  let Y := asBlocks s (conjugateSample hJ₀D perm U₀ Q₀)
  (∀ u : Fin J₀ × Fin J, |blockMean Y u| ≤ εH) ∧
  (∀ u v : Fin J₀ × Fin J,
    0 < prescribedMass (FibreOf s) (D : ℝ) u v →
    |calibFactor (FibreOf s) (D : ℝ) (centerBlocks Y) u v - 1| ≤ εH)

/-- Combined base-branch admission: deterministic reference admission, `O_D` occupancy admission,
and Haar centering/calibration admission. -/
def goodAdmitted {D J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J) (Mbar εH εOcc : ℝ)
    (nBar : Fin J₀ × Fin J → ℝ) (perm : Equiv.Perm (Fin D))
    (U₀ : Fin J₀ → Matrix.unitaryGroup (Fin (D / J₀)) ℂ)
    (Q₀ : Matrix (Fin D) (Fin D) ℂ) : Prop :=
  ∃ href : refAdmitted D J₀ J Mbar εH εOcc Q₀,
    occAdmitted hJ₀ hJ εOcc nBar perm ∧
    haarAdmitted hJ₀ hJ href.2.1 εH perm U₀ Q₀

/-- Fixed-permutation base blocks (`calibrateBlocks (centerBlocks Y)` vs `fallbackBlocks d s`). -/
def factoryBaseBlocks {d : ℕ} {J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J) (Mbar εH εOcc : ℝ)
    (nBar : Fin J₀ × Fin J → ℝ) (perm : Equiv.Perm (Fin (2 ^ d)))
    (U₀ : Fin J₀ → Matrix.unitaryGroup (Fin (2 ^ d / J₀)) ℂ)
    (Q₀ : Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ) :
    Matrix (Σ u : Fin J₀ × Fin J, FibreOf (jointSlot (2 ^ d) J₀ J hJ₀ hJ perm) u)
      (Σ u : Fin J₀ × Fin J, FibreOf (jointSlot (2 ^ d) J₀ J hJ₀ hJ perm) u) ℂ := by
  classical
  exact if h : goodAdmitted hJ₀ hJ Mbar εH εOcc nBar perm U₀ Q₀ then
    calibrateBlocks (FibreOf (jointSlot (2 ^ d) J₀ J hJ₀ hJ perm)) ((2 ^ d : ℕ) : ℝ)
      (centerBlocks (asBlocks (jointSlot (2 ^ d) J₀ J hJ₀ hJ perm)
        (conjugateSample h.choose.2.1 perm U₀ Q₀)))
  else
    fallbackBlocks d (jointSlot (2 ^ d) J₀ J hJ₀ hJ perm)

theorem factoryBaseBlocks_fallback_of_not_occ {d J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J)
    (Mbar εH εOcc : ℝ) (nBar : Fin J₀ × Fin J → ℝ) (perm : Equiv.Perm (Fin (2 ^ d)))
    (U₀ : Fin J₀ → Matrix.unitaryGroup (Fin (2 ^ d / J₀)) ℂ)
    (Q₀ : Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ)
    (hn : ¬ occAdmitted hJ₀ hJ εOcc nBar perm) :
    factoryBaseBlocks hJ₀ hJ Mbar εH εOcc nBar perm U₀ Q₀ =
      fallbackBlocks d (jointSlot (2 ^ d) J₀ J hJ₀ hJ perm) := by
  classical
  have hng : ¬ goodAdmitted hJ₀ hJ Mbar εH εOcc nBar perm U₀ Q₀ := fun h => hn h.choose_spec.1
  simp [factoryBaseBlocks, hng]

theorem factoryBaseBlocks_fallback_of_not_ref {d J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J)
    (Mbar εH εOcc : ℝ) (nBar : Fin J₀ × Fin J → ℝ) (perm : Equiv.Perm (Fin (2 ^ d)))
    (U₀ : Fin J₀ → Matrix.unitaryGroup (Fin (2 ^ d / J₀)) ℂ)
    (Q₀ : Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ)
    (hn : ¬ refAdmitted (2 ^ d) J₀ J Mbar εH εOcc Q₀) :
    factoryBaseBlocks hJ₀ hJ Mbar εH εOcc nBar perm U₀ Q₀ =
      fallbackBlocks d (jointSlot (2 ^ d) J₀ J hJ₀ hJ perm) := by
  classical
  have hng : ¬ goodAdmitted hJ₀ hJ Mbar εH εOcc nBar perm U₀ Q₀ := fun h => hn h.choose
  simp [factoryBaseBlocks, hng]

theorem factoryBaseBlocks_core {d : ℕ} (hd : 1 ≤ d) {J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J)
    (Mbar εH εOcc : ℝ) (nBar : Fin J₀ × Fin J → ℝ) (perm : Equiv.Perm (Fin (2 ^ d)))
    (U₀ : Fin J₀ → Matrix.unitaryGroup (Fin (2 ^ d / J₀)) ℂ)
    (Q₀ : Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ) :
    Core (factoryBaseBlocks hJ₀ hJ Mbar εH εOcc nBar perm U₀ Q₀)
      ((2 ^ d : ℕ) : ℝ) ((max (Mbar + 1) 3) ^ 2) ∧
    ‖factoryBaseBlocks hJ₀ hJ Mbar εH εOcc nBar perm U₀ Q₀‖ ≤ max (Mbar + 1) 3 := by
  classical
  by_cases h : goodAdmitted hJ₀ hJ Mbar εH εOcc nBar perm U₀ Q₀
  · simp only [factoryBaseBlocks, h, ↓reduceDIte]
    have href := h.choose
    rcases href with ⟨_, hJ₀D, _, hMbar, hε0, hε12, _, heD, hQ0herm, hQ0norm⟩
    have hhaar := h.choose_spec.2
    rcases hhaar with ⟨hmean, hf⟩
    let s := jointSlot (2 ^ d) J₀ J hJ₀ hJ perm
    let Y := asBlocks s (conjugateSample h.choose.2.1 perm U₀ Q₀)
    have hY_herm : Y.IsHermitian :=
      isHermitian_asBlocks s (conjugateSample_isHermitian _ perm U₀ hQ0herm)
    have hY_norm : ‖Y‖ ≤ Mbar := by
      rw [l2_opNorm_asBlocks]
      exact (conjugateSample_opNorm_le _ perm U₀ Q₀).trans hQ0norm
    have hdim : ∑ u : Fin J₀ × Fin J, size (FibreOf s u) = ((2 ^ d : ℕ) : ℝ) := by
      unfold size
      exact_mod_cast card_fibreOf_sum s
    have hDpos : (0 : ℝ) < ((2 ^ d : ℕ) : ℝ) := by positivity
    obtain ⟨hc, hdiff⟩ := goodBranch_core hDpos hdim hY_herm hY_norm hMbar hε0 hε12 hmean hf heD
    have hnorm1 : ‖calibrateBlocks (FibreOf s) ((2 ^ d : ℕ) : ℝ) (centerBlocks Y)‖ ≤ Mbar + 1 := by
      calc ‖calibrateBlocks (FibreOf s) ((2 ^ d : ℕ) : ℝ) (centerBlocks Y)‖
          = ‖Y + (calibrateBlocks (FibreOf s) ((2 ^ d : ℕ) : ℝ) (centerBlocks Y) - Y)‖ := by
            rw [add_sub_cancel]
        _ ≤ ‖Y‖ + ‖calibrateBlocks (FibreOf s) ((2 ^ d : ℕ) : ℝ) (centerBlocks Y) - Y‖ :=
            norm_add_le _ _
        _ ≤ Mbar + 1 := add_le_add hY_norm (hdiff.trans heD)
    have hle : Mbar + 1 ≤ max (Mbar + 1) 3 := le_max_left _ _
    have hcore : Core (calibrateBlocks (FibreOf s) ((2 ^ d : ℕ) : ℝ) (centerBlocks Y))
        ((2 ^ d : ℕ) : ℝ) ((max (Mbar + 1) 3) ^ 2) :=
      ⟨hc.self_adjoint, hc.dimension, hc.positive,
        hc.norm.trans (pow_le_pow_left₀ (by linarith) hle 2), hc.center, hc.masses⟩
    exact ⟨hcore, hnorm1.trans hle⟩
  · simp only [factoryBaseBlocks, h, ↓reduceDIte]
    let s := jointSlot (2 ^ d) J₀ J hJ₀ hJ perm
    have hcore_raw := fallbackMat_core hd s (M := (max (Mbar + 1) 3) ^ 2) (by
      have h3 : (3 : ℝ) ≤ max (Mbar + 1) 3 := le_max_right _ _
      nlinarith)
    rw [fallbackMat, asBlocks_unblocks] at hcore_raw
    have hnorm3 : ‖fallbackBlocks d s‖ ≤ 3 := by
      simpa [fallbackMat, l2_opNorm_unblocks] using fallbackMat_opNorm_le hd s
    exact ⟨hcore_raw, hnorm3.trans (le_max_right _ _)⟩

/-- Base matrix on `Fin (2^d)`. -/
def factoryBaseMat {d J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J) (Mbar εH εOcc : ℝ)
    (nBar : Fin J₀ × Fin J → ℝ) (perm : Equiv.Perm (Fin (2 ^ d)))
    (U₀ : Fin J₀ → Matrix.unitaryGroup (Fin (2 ^ d / J₀)) ℂ)
    (Q₀ : Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ) :
    Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ :=
  unblocks (jointSlot (2 ^ d) J₀ J hJ₀ hJ perm)
    (factoryBaseBlocks hJ₀ hJ Mbar εH εOcc nBar perm U₀ Q₀)

/-- Projective chart bound condition on a block-compressed tangent `Z_blk`. -/
def chartAdmitted {C : Type*} [Fintype C] [DecidableEq C] (E : C → Type*)
    [∀ u, Fintype (E u)] [∀ u, DecidableEq (E u)] (D A_b Z_b : ℝ)
    (Q Z : Matrix (Σ u, E u) (Σ u, E u) ℂ) : Prop :=
  Z.IsHermitian ∧
  ‖Z‖ ≤ Z_b ∧
  ‖schurMulCLM (E := E) (projCoeff E D Q Z)‖ ≤ A_b ∧
  ‖schurMulCLM (E := E) (fun u v => (projCurve E D Q Z u v : ℂ))‖ ≤ 1 / 8

/-- General cyclic four-index cubic gradient tangent `physicalFourCycleGrad (κ X) Q`
constructed from a raw-dependent four-index coefficient tensor family `κ`. -/
def factoryTangent {D : ℕ}
    (κ : (Fin D → ℝ) → Fin D → Fin D → Fin D → Fin D → ℂ)
    (X : Fin D → ℝ) (Q : Matrix (Fin D) (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ :=
  physicalFourCycleGrad (κ X) Q

/-- Decision 3 (reference-level chart admission): `(perm, U₀)`-dependent condition on the sampled
reference before raw draws, independent of any raw spectrum `X`, holding uniformly over all raw
draws in the spectral box `order lam X`. -/
def chartRefAdmitted (lam : ℝ) {d J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J)
    (Mbar εH εOcc A_b Z_b : ℝ) (nBar : Fin J₀ × Fin J → ℝ)
    (Q₀ : Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ)
    (κ : (Fin (2 ^ d) → ℝ) → Fin (2 ^ d) → Fin (2 ^ d) → Fin (2 ^ d) → Fin (2 ^ d) → ℂ)
    (perm : Equiv.Perm (Fin (2 ^ d)))
    (U₀ : Fin J₀ → Matrix.unitaryGroup (Fin (2 ^ d / J₀)) ℂ) : Prop :=
  ∀ (X : Fin (2 ^ d) → ℝ),
    order lam X →
    let s := jointSlot (2 ^ d) J₀ J hJ₀ hJ perm
    let Q_base := factoryBaseBlocks hJ₀ hJ Mbar εH εOcc nBar perm U₀ Q₀
    let Q_mat := unblocks s Q_base
    let Z_blk := asBlocks s (factoryTangent κ X Q_mat)
    chartAdmitted (FibreOf s) ((2 ^ d : ℕ) : ℝ) A_b Z_b Q_base Z_blk

/-- Full all-branch M3 physical matrix `q0 w` for a fixed permutation `perm`.
On failed reference, occupancy, or Haar admission, uses actual-partition Sylvester fallback and
identity chart. On admitted base branch with failed reference-level chart admission, retains the
calibrated matrix with identity chart. -/
def factoryMatrixPerm (lam : ℝ) {d J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J)
    (Mbar εH εOcc A_b Z_b : ℝ) (nBar : Fin J₀ × Fin J → ℝ)
    (κ : (Fin (2 ^ d) → ℝ) → Fin (2 ^ d) → Fin (2 ^ d) → Fin (2 ^ d) → Fin (2 ^ d) → ℂ)
    (Q₀ : Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ)
    (perm : Equiv.Perm (Fin (2 ^ d))) (X : Fin (2 ^ d) → ℝ)
    (U₀ : Fin J₀ → Matrix.unitaryGroup (Fin (2 ^ d / J₀)) ℂ) :
    Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ := by
  classical
  let s := jointSlot (2 ^ d) J₀ J hJ₀ hJ perm
  let Q_base := factoryBaseBlocks hJ₀ hJ Mbar εH εOcc nBar perm U₀ Q₀
  let Q_mat := unblocks s Q_base
  let Z_blk := asBlocks s (factoryTangent κ X Q_mat)
  exact if goodAdmitted hJ₀ hJ Mbar εH εOcc nBar perm U₀ Q₀ ∧
      chartRefAdmitted lam hJ₀ hJ Mbar εH εOcc A_b Z_b nBar Q₀ κ perm U₀ then
    unblocks s (chartBlocks (FibreOf s) ((2 ^ d : ℕ) : ℝ) Q_base Z_blk)
  else
    Q_mat

/-- Occupancy failure forces actual-partition Sylvester fallback with identity chart. -/
theorem factoryMatrixPerm_of_not_occ (lam : ℝ) {d J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J)
    (Mbar εH εOcc A_b Z_b : ℝ) (nBar : Fin J₀ × Fin J → ℝ)
    (κ : (Fin (2 ^ d) → ℝ) → Fin (2 ^ d) → Fin (2 ^ d) → Fin (2 ^ d) → Fin (2 ^ d) → ℂ)
    (Q₀ : Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ)
    (perm : Equiv.Perm (Fin (2 ^ d))) (X : Fin (2 ^ d) → ℝ)
    (U₀ : Fin J₀ → Matrix.unitaryGroup (Fin (2 ^ d / J₀)) ℂ)
    (hn : ¬ occAdmitted hJ₀ hJ εOcc nBar perm) :
    factoryMatrixPerm lam hJ₀ hJ Mbar εH εOcc A_b Z_b nBar κ Q₀ perm X U₀ =
      fallbackMat d (jointSlot (2 ^ d) J₀ J hJ₀ hJ perm) := by
  classical
  have hng : ¬ goodAdmitted hJ₀ hJ Mbar εH εOcc nBar perm U₀ Q₀ := fun h => hn h.choose_spec.1
  simp [factoryMatrixPerm, hng, factoryBaseBlocks_fallback_of_not_occ hJ₀ hJ Mbar εH εOcc nBar perm U₀ Q₀ hn,
    fallbackMat]

/-- No raw draw or Haar/permutation sample can activate calibration or chart on a rejected
deterministic reference. -/
theorem factoryMatrixPerm_of_not_ref (lam : ℝ) {d J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J)
    (Mbar εH εOcc A_b Z_b : ℝ) (nBar : Fin J₀ × Fin J → ℝ)
    (κ : (Fin (2 ^ d) → ℝ) → Fin (2 ^ d) → Fin (2 ^ d) → Fin (2 ^ d) → Fin (2 ^ d) → ℂ)
    (Q₀ : Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ)
    (perm : Equiv.Perm (Fin (2 ^ d))) (X : Fin (2 ^ d) → ℝ)
    (U₀ : Fin J₀ → Matrix.unitaryGroup (Fin (2 ^ d / J₀)) ℂ)
    (hn : ¬ refAdmitted (2 ^ d) J₀ J Mbar εH εOcc Q₀) :
    factoryMatrixPerm lam hJ₀ hJ Mbar εH εOcc A_b Z_b nBar κ Q₀ perm X U₀ =
      fallbackMat d (jointSlot (2 ^ d) J₀ J hJ₀ hJ perm) := by
  classical
  have hng : ¬ goodAdmitted hJ₀ hJ Mbar εH εOcc nBar perm U₀ Q₀ := fun h => hn h.choose
  simp [factoryMatrixPerm, hng, factoryBaseBlocks_fallback_of_not_ref hJ₀ hJ Mbar εH εOcc nBar perm U₀ Q₀ hn,
    fallbackMat]

/-- Failed Haar centering/calibration forces actual-partition Sylvester fallback with identity chart. -/
theorem factoryMatrixPerm_of_not_haar (lam : ℝ) {d J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J)
    (hJ₀D : J₀ ∣ 2 ^ d) (Mbar εH εOcc A_b Z_b : ℝ) (nBar : Fin J₀ × Fin J → ℝ)
    (κ : (Fin (2 ^ d) → ℝ) → Fin (2 ^ d) → Fin (2 ^ d) → Fin (2 ^ d) → Fin (2 ^ d) → ℂ)
    (Q₀ : Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ)
    (perm : Equiv.Perm (Fin (2 ^ d))) (X : Fin (2 ^ d) → ℝ)
    (U₀ : Fin J₀ → Matrix.unitaryGroup (Fin (2 ^ d / J₀)) ℂ)
    (hn : ¬ haarAdmitted hJ₀ hJ hJ₀D εH perm U₀ Q₀) :
    factoryMatrixPerm lam hJ₀ hJ Mbar εH εOcc A_b Z_b nBar κ Q₀ perm X U₀ =
      fallbackMat d (jointSlot (2 ^ d) J₀ J hJ₀ hJ perm) := by
  classical
  have hng : ¬ goodAdmitted hJ₀ hJ Mbar εH εOcc nBar perm U₀ Q₀ := fun h => hn h.choose_spec.2
  simp [factoryMatrixPerm, factoryBaseBlocks, hng, fallbackMat]

/-- No raw draw can activate a chart when reference-level chart admission fails for `(perm, U₀)`;
the base matrix (calibrated or fallback) is retained with identity chart. -/
theorem factoryMatrixPerm_of_not_chartRef (lam : ℝ) {d J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J)
    (Mbar εH εOcc A_b Z_b : ℝ) (nBar : Fin J₀ × Fin J → ℝ)
    (κ : (Fin (2 ^ d) → ℝ) → Fin (2 ^ d) → Fin (2 ^ d) → Fin (2 ^ d) → Fin (2 ^ d) → ℂ)
    (Q₀ : Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ)
    (perm : Equiv.Perm (Fin (2 ^ d))) (X : Fin (2 ^ d) → ℝ)
    (U₀ : Fin J₀ → Matrix.unitaryGroup (Fin (2 ^ d / J₀)) ℂ)
    (hn : ¬ chartRefAdmitted lam hJ₀ hJ Mbar εH εOcc A_b Z_b nBar Q₀ κ perm U₀) :
    factoryMatrixPerm lam hJ₀ hJ Mbar εH εOcc A_b Z_b nBar κ Q₀ perm X U₀ =
      factoryBaseMat hJ₀ hJ Mbar εH εOcc nBar perm U₀ Q₀ := by
  classical
  simp [factoryMatrixPerm, hn, factoryBaseMat]

/-- Global M3 operator ceiling `M_ceil = (3/2) * ((1 + A_b) * max(Mbar + 1, 3) + 2 * Z_b)`. -/
def factoryNormCeil (Mbar A_b Z_b : ℝ) : ℝ :=
  (3 / 2 : ℝ) * ((1 + max A_b 0) * max (Mbar + 1) 3 + 2 * max Z_b 0)

theorem factoryNormCeil_ge_base (Mbar A_b Z_b : ℝ) :
    max (Mbar + 1) 3 ≤ factoryNormCeil Mbar A_b Z_b := by
  unfold factoryNormCeil
  have hM : (3 : ℝ) ≤ max (Mbar + 1) 3 := le_max_right _ _
  have hA : (0 : ℝ) ≤ max A_b 0 := le_max_right _ _
  have hZ : (0 : ℝ) ≤ max Z_b 0 := le_max_right _ _
  nlinarith

theorem factoryMatrixPerm_chartCore (lam : ℝ) {d : ℕ} (hd : 1 ≤ d) {J₀ J : ℕ}
    (hJ₀ : 0 < J₀) (hJ : 0 < J) (hJ₀D : J₀ ∣ 2 ^ d) (hJD : J ∣ 2 ^ d)
    (Mbar εH εOcc A_b Z_b : ℝ) (hA : 0 ≤ A_b) (hZ : 0 ≤ Z_b)
    (nBar : Fin J₀ × Fin J → ℝ)
    (κ : (Fin (2 ^ d) → ℝ) → Fin (2 ^ d) → Fin (2 ^ d) → Fin (2 ^ d) → Fin (2 ^ d) → ℂ)
    (Q₀ : Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ)
    (perm : Equiv.Perm (Fin (2 ^ d))) {X : Fin (2 ^ d) → ℝ} (hX : order lam X)
    (U₀ : Fin J₀ → Matrix.unitaryGroup (Fin (2 ^ d / J₀)) ℂ) :
    chartCore (jointSlot (2 ^ d) J₀ J hJ₀ hJ perm)
      (factoryMatrixPerm lam hJ₀ hJ Mbar εH εOcc A_b Z_b nBar κ Q₀ perm X U₀) J
      ((factoryNormCeil Mbar A_b Z_b) ^ 2) := by
  classical
  have hDpos : 0 < 2 ^ d := by positivity
  let s := jointSlot (2 ^ d) J₀ J hJ₀ hJ perm
  let Q_base := factoryBaseBlocks hJ₀ hJ Mbar εH εOcc nBar perm U₀ Q₀
  let Q_mat := unblocks s Q_base
  let Z_blk := asBlocks s (factoryTangent κ X Q_mat)
  obtain ⟨hQ_base, hQ_norm⟩ := factoryBaseBlocks_core hd hJ₀ hJ Mbar εH εOcc nBar perm U₀ Q₀
  have hM₀_nn : (0 : ℝ) ≤ max (Mbar + 1) 3 := le_trans (by norm_num) (le_max_right _ _)
  have hceil_base := factoryNormCeil_ge_base Mbar A_b Z_b
  have hceil_eq : factoryNormCeil Mbar A_b Z_b =
      (3 / 2 : ℝ) * ((1 + A_b) * max (Mbar + 1) 3 + 2 * Z_b) := by
    simp [factoryNormCeil, max_eq_left hA, max_eq_left hZ]
  have hAlign : Aligned (rankEquiv s) J :=
    jointSlot_aligned hDpos hJ₀ hJ hJ₀D hJD perm
  refine ⟨hAlign, ?_⟩
  by_cases hcond : goodAdmitted hJ₀ hJ Mbar εH εOcc nBar perm U₀ Q₀ ∧
      chartRefAdmitted lam hJ₀ hJ Mbar εH εOcc A_b Z_b nBar Q₀ κ perm U₀
  · have hm : factoryMatrixPerm lam hJ₀ hJ Mbar εH εOcc A_b Z_b nBar κ Q₀ perm X U₀ =
        unblocks s (chartBlocks (FibreOf s) ((2 ^ d : ℕ) : ℝ) Q_base Z_blk) := by
      dsimp only [factoryMatrixPerm]
      exact if_pos hcond
    rw [hm, asBlocks_unblocks]
    have hch : chartAdmitted (FibreOf s) ((2 ^ d : ℕ) : ℝ) A_b Z_b Q_base Z_blk :=
      hcond.2 X hX
    rcases hch with ⟨hZherm, hZnorm, hAnorm, hCnorm⟩
    have hHerm := chartBlocks_isHermitian (FibreOf s) ((2 ^ d : ℕ) : ℝ) hQ_base.self_adjoint hZherm
    have hCenter := chartBlocks_center (FibreOf s) hQ_base Z_blk
    have hMass := chartBlocks_masses (FibreOf s) hQ_base Z_blk
    have hNorm := chartBlocks_opNorm_le (FibreOf s) hM₀_nn hA hZ hQ_base hQ_norm hZnorm hAnorm hCnorm
    rw [← hceil_eq] at hNorm
    exact ⟨hHerm, hQ_base.dimension, hQ_base.positive,
      pow_le_pow_left₀ (norm_nonneg _) hNorm 2, hCenter, hMass⟩
  · have hm : factoryMatrixPerm lam hJ₀ hJ Mbar εH εOcc A_b Z_b nBar κ Q₀ perm X U₀ = Q_mat := by
      dsimp only [factoryMatrixPerm]
      exact if_neg hcond
    rw [hm]
    change Core (asBlocks s (unblocks s Q_base)) ((2 ^ d : ℕ) : ℝ) ((factoryNormCeil Mbar A_b Z_b) ^ 2)
    rw [asBlocks_unblocks]
    exact ⟨hQ_base.self_adjoint, hQ_base.dimension, hQ_base.positive,
      hQ_base.norm.trans (pow_le_pow_left₀ hM₀_nn hceil_base 2),
      hQ_base.center, hQ_base.masses⟩

/-- Full M3 matrix random variable `q0 w` on `FactorySpace (2^d) J₀`. -/
def factoryMatrix (lam : ℝ) {d J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J)
    (Mbar εH εOcc A_b Z_b : ℝ) (nBar : Fin J₀ × Fin J → ℝ)
    (κ : (Fin (2 ^ d) → ℝ) → Fin (2 ^ d) → Fin (2 ^ d) → Fin (2 ^ d) → Fin (2 ^ d) → ℂ)
    (Q₀ : Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ)
    (w : FactorySpace (2 ^ d) J₀) : Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ :=
  factoryMatrixPerm lam hJ₀ hJ Mbar εH εOcc A_b Z_b nBar κ Q₀ w.2.2 w.1 w.2.1

end FactoryMatrix

section Measurability

private theorem continuous_matrix_entry {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] (i : I) (j : J) :
    Continuous fun A : Matrix I J ℂ => A i j := by
  rw [Metric.continuous_iff]
  intro A ε hε
  refine ⟨ε, hε, fun B hB => ?_⟩
  have hsub : ‖(B - A) i j‖ ≤ ‖B - A‖ := by
    let ej : EuclideanSpace ℂ J := WithLp.toLp 2 (fun k => if k = j then (1 : ℂ) else 0)
    have hej : ‖ej‖ ≤ 1 := by
      have hpt : ∀ k : J, ‖ej k‖ ^ 2 = if k = j then (1 : ℝ) else 0 := fun k => by
        by_cases hk : k = j <;> simp [ej, hk]
      rw [← sq_le_one_iff₀ (norm_nonneg _), EuclideanSpace.norm_sq_eq]
      simp [hpt]
    have heq : (B - A) i j =
        (((Matrix.toEuclideanLin (𝕜 := ℂ) (m := I) (n := J)).trans
          LinearMap.toContinuousLinearMap (B - A)) ej) i := by
      change (B - A) i j = ∑ k : J, (B - A) i k * ej k
      simp [ej]
    have hcoord : ‖(B - A) i j‖ ≤
        ‖((Matrix.toEuclideanLin (𝕜 := ℂ) (m := I) (n := J)).trans
          LinearMap.toContinuousLinearMap (B - A)) ej‖ := by
      rw [heq]
      exact PiLp.norm_apply_le _ i
    have hop := ((Matrix.toEuclideanLin (𝕜 := ℂ) (m := I) (n := J)).trans
      LinearMap.toContinuousLinearMap (B - A)).le_opNorm ej
    rw [← Matrix.l2_opNorm_def] at hop
    calc ‖(B - A) i j‖ ≤ _ := hcoord
      _ ≤ ‖B - A‖ * ‖ej‖ := hop
      _ ≤ ‖B - A‖ * 1 := mul_le_mul_of_nonneg_left hej (norm_nonneg _)
      _ = ‖B - A‖ := mul_one _
  rw [Complex.dist_eq, show B i j - A i j = (B - A) i j from rfl]
  rw [dist_eq_norm] at hB
  exact hsub.trans_lt hB

private theorem continuous_matrix_from_entries {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] :
    Continuous fun g : I × J → ℂ => Matrix.of fun i j => g (i, j) := by
  have heq : (fun g : I × J → ℂ => Matrix.of fun i j => g (i, j)) =
      fun g => ∑ p : I × J, g p • Matrix.single p.1 p.2 (1 : ℂ) := by
    funext g
    ext i j
    simp only [Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single (i, j)]
    · simp [Matrix.single]
    · intro ⟨a, b⟩ _ hab
      by_cases h1 : a = i <;> by_cases h2 : b = j
      · subst h1; subst h2; exact (hab rfl).elim
      · simp [Matrix.single, h1, h2]
      · simp [Matrix.single, h1, h2]
      · simp [Matrix.single, h1, h2]
    · intro hi; exact (hi (Finset.mem_univ _)).elim
  rw [heq]
  exact continuous_finset_sum _ fun p _ => (continuous_apply p).smul continuous_const

private theorem measurable_matrix_iff {Ω I J : Type*} [MeasurableSpace Ω]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [MeasurableSpace (Matrix I J ℂ)] [BorelSpace (Matrix I J ℂ)]
    (f : Ω → Matrix I J ℂ) :
    Measurable f ↔ ∀ i j, Measurable fun ω => f ω i j := by
  constructor
  · intro hf i j
    exact (continuous_matrix_entry i j).measurable.comp hf
  · intro h
    let e : Matrix I J ℂ ≃ₜ (I × J → ℂ) :=
      { toFun := fun A p => A p.1 p.2
        invFun := fun g => Matrix.of fun i j => g (i, j)
        left_inv := fun A => by ext i j; rfl
        right_inv := fun g => by ext ⟨i, j⟩; rfl
        continuous_toFun := continuous_pi fun p => continuous_matrix_entry p.1 p.2
        continuous_invFun := continuous_matrix_from_entries }
    have hm : Measurable fun ω => fun p : I × J => f ω p.1 p.2 :=
      measurable_pi_iff.mpr fun p => h p.1 p.2
    exact e.symm.continuous.measurable.comp hm

private theorem measurable_matrix_add {Ω I J : Type*} [MeasurableSpace Ω]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [MeasurableSpace (Matrix I J ℂ)] [BorelSpace (Matrix I J ℂ)]
    {f g : Ω → Matrix I J ℂ} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun ω => f ω + g ω :=
  (measurable_matrix_iff _).mpr fun i j =>
    ((measurable_matrix_iff _).mp hf i j).add ((measurable_matrix_iff _).mp hg i j)

private theorem measurable_matrix_mul {Ω I J K : Type*} [MeasurableSpace Ω]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype K] [DecidableEq K]
    [MeasurableSpace (Matrix I K ℂ)] [BorelSpace (Matrix I K ℂ)]
    [MeasurableSpace (Matrix I J ℂ)] [BorelSpace (Matrix I J ℂ)]
    [MeasurableSpace (Matrix J K ℂ)] [BorelSpace (Matrix J K ℂ)]
    {f : Ω → Matrix I J ℂ} {g : Ω → Matrix J K ℂ} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun ω => f ω * g ω :=
  (measurable_matrix_iff _).mpr fun i k => by
    simp only [Matrix.mul_apply]
    exact Finset.measurable_sum _ fun j _ =>
      ((measurable_matrix_iff _).mp hf i j).mul ((measurable_matrix_iff _).mp hg j k)

private theorem measurable_matrix_conjTranspose {Ω I J : Type*} [MeasurableSpace Ω]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [MeasurableSpace (Matrix I J ℂ)] [BorelSpace (Matrix I J ℂ)]
    [MeasurableSpace (Matrix J I ℂ)] [BorelSpace (Matrix J I ℂ)]
    {f : Ω → Matrix I J ℂ} (hf : Measurable f) :
    Measurable (fun ω => Matrix.conjTranspose (f ω)) :=
  (measurable_matrix_iff _).mpr fun j i =>
    Complex.continuous_conj.measurable.comp ((measurable_matrix_iff _).mp hf i j)

private theorem measurable_matrix_submatrix {Ω I J I' J' : Type*} [MeasurableSpace Ω]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype I'] [DecidableEq I'] [Fintype J'] [DecidableEq J']
    [MeasurableSpace (Matrix I J ℂ)] [BorelSpace (Matrix I J ℂ)]
    [MeasurableSpace (Matrix I' J' ℂ)] [BorelSpace (Matrix I' J' ℂ)]
    (r : I' → I) (c : J' → J) {f : Ω → Matrix I J ℂ} (hf : Measurable f) :
    Measurable fun ω => (f ω).submatrix r c :=
  (measurable_matrix_iff _).mpr fun i j => (measurable_matrix_iff _).mp hf (r i) (c j)

private theorem measurable_blockMean {Ω C : Type*} [MeasurableSpace Ω]
    [Fintype C] [DecidableEq C]
    {E : C → Type*} [∀ u, Fintype (E u)] [∀ u, DecidableEq (E u)]
    [MeasurableSpace (Matrix (Σ u, E u) (Σ u, E u) ℂ)]
    [BorelSpace (Matrix (Σ u, E u) (Σ u, E u) ℂ)]
    {Y : Ω → Matrix (Σ u, E u) (Σ u, E u) ℂ} (hY : Measurable Y) (u : C) :
    Measurable fun ω => blockMean (Y ω) u := by
  simp only [blockMean, rows, Matrix.trace, Matrix.diag, Matrix.submatrix_apply, Complex.re_sum]
  exact (Finset.measurable_sum _ fun i _ =>
    Complex.continuous_re.measurable.comp ((measurable_matrix_iff _).mp hY ⟨u, i⟩ ⟨u, i⟩)).div_const _

private theorem measurable_centerBlocks {Ω C : Type*} [MeasurableSpace Ω]
    [Fintype C] [DecidableEq C] {E : C → Type*} [∀ u, Fintype (E u)] [∀ u, DecidableEq (E u)]
    [MeasurableSpace (Matrix (Σ u, E u) (Σ u, E u) ℂ)]
    [BorelSpace (Matrix (Σ u, E u) (Σ u, E u) ℂ)]
    {Y : Ω → Matrix (Σ u, E u) (Σ u, E u) ℂ} (hY : Measurable Y) :
    Measurable fun ω => centerBlocks (Y ω) := by
  refine (measurable_matrix_iff _).mpr fun p q => ?_
  simp only [centerBlocks, diagBlocks, Matrix.sub_apply, Matrix.of_apply]
  refine ((measurable_matrix_iff _).mp hY p q).sub ?_
  by_cases hpq : p.1 = q.1
  · simp only [hpq, ↓reduceDIte, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
    exact (Complex.continuous_ofReal.measurable.comp (measurable_blockMean hY q.1)).mul measurable_const
  · simp [hpq]

private theorem measurable_mass_rows {Ω C : Type*} [MeasurableSpace Ω]
    [Fintype C] [DecidableEq C]
    {E : C → Type*} [∀ u, Fintype (E u)] [∀ u, DecidableEq (E u)]
    [MeasurableSpace (Matrix (Σ u, E u) (Σ u, E u) ℂ)]
    [BorelSpace (Matrix (Σ u, E u) (Σ u, E u) ℂ)]
    {Y : Ω → Matrix (Σ u, E u) (Σ u, E u) ℂ} (hY : Measurable Y) (u v : C) :
    Measurable fun ω => mass (rows (Y ω) u v) := by
  simp only [mass, Joint.gram, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, rows, Matrix.submatrix_apply, Complex.re_sum]
  refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => ?_
  exact Complex.continuous_re.measurable.comp
    (((measurable_matrix_iff _).mp hY ⟨u, i⟩ ⟨v, j⟩).mul
      (Complex.continuous_conj.measurable.comp ((measurable_matrix_iff _).mp hY ⟨u, i⟩ ⟨v, j⟩)))

private theorem measurable_calibFactor {Ω C : Type*} [MeasurableSpace Ω]
    [Fintype C] [DecidableEq C]
    (E : C → Type*) [∀ u, Fintype (E u)] [∀ u, DecidableEq (E u)] (D : ℝ)
    [MeasurableSpace (Matrix (Σ u, E u) (Σ u, E u) ℂ)]
    [BorelSpace (Matrix (Σ u, E u) (Σ u, E u) ℂ)]
    {Y : Ω → Matrix (Σ u, E u) (Σ u, E u) ℂ} (hY : Measurable Y) (u v : C) :
    Measurable fun ω => calibFactor E D (Y ω) u v := by
  unfold calibFactor
  by_cases hm : 0 < prescribedMass E D u v
  · simp only [hm, ↓reduceIte]
    exact Real.continuous_sqrt.measurable.comp ((measurable_mass_rows hY u v).div_const _)
  · simp [hm]

private theorem measurable_calibrateBlocks {Ω C : Type*} [MeasurableSpace Ω]
    [Fintype C] [DecidableEq C] (E : C → Type*) [∀ u, Fintype (E u)] [∀ u, DecidableEq (E u)]
    (D : ℝ) [MeasurableSpace (Matrix (Σ u, E u) (Σ u, E u) ℂ)]
    [BorelSpace (Matrix (Σ u, E u) (Σ u, E u) ℂ)]
    {Y : Ω → Matrix (Σ u, E u) (Σ u, E u) ℂ} (hY : Measurable Y) :
    Measurable fun ω => calibrateBlocks E D (Y ω) := by
  refine (measurable_matrix_iff _).mpr fun p q => ?_
  simp only [calibrateBlocks, schurMul, Matrix.of_apply]
  exact (Complex.continuous_ofReal.measurable.comp
    ((measurable_calibFactor E D hY p.1 q.1).inv)).mul
    ((measurable_matrix_iff _).mp hY p q)

private theorem measurable_projCoeff {Ω C : Type*} [MeasurableSpace Ω]
    [Fintype C] [DecidableEq C] (E : C → Type*) [∀ u, Fintype (E u)] [∀ u, DecidableEq (E u)]
    (D : ℝ) [MeasurableSpace (Matrix (Σ u, E u) (Σ u, E u) ℂ)]
    [BorelSpace (Matrix (Σ u, E u) (Σ u, E u) ℂ)]
    {Q Z : Ω → Matrix (Σ u, E u) (Σ u, E u) ℂ} (hQ : Measurable Q) (hZ : Measurable Z)
    (u v : C) :
    Measurable fun ω => projCoeff E D (Q ω) (Z ω) u v := by
  unfold projCoeff
  by_cases h : u ≠ v ∧ 0 < prescribedMass E D u v
  · simp_rw [if_pos h]
    simp only [hsInner, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, rows, Matrix.submatrix_apply]
    refine (Finset.measurable_sum _ fun j _ => Finset.measurable_sum _ fun i _ => ?_).div_const _
    exact (Complex.continuous_conj.measurable.comp ((measurable_matrix_iff _).mp hQ ⟨u, i⟩ ⟨v, j⟩)).mul
      ((measurable_matrix_iff _).mp hZ ⟨u, i⟩ ⟨v, j⟩)
  · simp [h]

private theorem measurable_projTang {Ω C : Type*} [MeasurableSpace Ω]
    [Fintype C] [DecidableEq C] (E : C → Type*) [∀ u, Fintype (E u)] [∀ u, DecidableEq (E u)]
    (D : ℝ) [MeasurableSpace (Matrix (Σ u, E u) (Σ u, E u) ℂ)]
    [BorelSpace (Matrix (Σ u, E u) (Σ u, E u) ℂ)]
    {Q Z : Ω → Matrix (Σ u, E u) (Σ u, E u) ℂ} (hQ : Measurable Q) (hZ : Measurable Z) :
    Measurable fun ω => projTang E D (Q ω) (Z ω) := by
  refine (measurable_matrix_iff _).mpr fun p q => ?_
  simp only [projTang, Matrix.of_apply]
  by_cases h : p.1 ≠ q.1 ∧ 0 < prescribedMass E D p.1 q.1
  · simp_rw [if_pos h]
    exact ((measurable_matrix_iff _).mp hZ p q).sub
      ((measurable_projCoeff E D hQ hZ p.1 q.1).mul ((measurable_matrix_iff _).mp hQ p q))
  · simp [h]

private theorem measurable_projCurve {Ω C : Type*} [MeasurableSpace Ω]
    [Fintype C] [DecidableEq C] (E : C → Type*) [∀ u, Fintype (E u)] [∀ u, DecidableEq (E u)]
    (D : ℝ) [MeasurableSpace (Matrix (Σ u, E u) (Σ u, E u) ℂ)]
    [BorelSpace (Matrix (Σ u, E u) (Σ u, E u) ℂ)]
    {Q Z : Ω → Matrix (Σ u, E u) (Σ u, E u) ℂ} (hQ : Measurable Q) (hZ : Measurable Z)
    (u v : C) :
    Measurable fun ω => projCurve E D (Q ω) (Z ω) u v := by
  unfold projCurve
  by_cases h : u ≠ v ∧ 0 < prescribedMass E D u v
  · simp_rw [if_pos h]
    exact (measurable_mass_rows (measurable_projTang E D hQ hZ) u v).div_const _
  · simp [h]

private theorem measurable_chartBlocks {Ω C : Type*} [MeasurableSpace Ω]
    [Fintype C] [DecidableEq C] (E : C → Type*) [∀ u, Fintype (E u)] [∀ u, DecidableEq (E u)]
    (D : ℝ) [MeasurableSpace (Matrix (Σ u, E u) (Σ u, E u) ℂ)]
    [BorelSpace (Matrix (Σ u, E u) (Σ u, E u) ℂ)]
    {Q Z : Ω → Matrix (Σ u, E u) (Σ u, E u) ℂ} (hQ : Measurable Q) (hZ : Measurable Z) :
    Measurable fun ω => chartBlocks E D (Q ω) (Z ω) := by
  refine (measurable_matrix_iff _).mpr fun p q => ?_
  simp only [chartBlocks, schurMul, Matrix.of_apply, Matrix.add_apply]
  have hden : Measurable fun ω =>
      (((Real.sqrt (1 + projCurve E D (Q ω) (Z ω) p.1 q.1))⁻¹ : ℝ) : ℂ) :=
    Complex.continuous_ofReal.measurable.comp
      ((Real.continuous_sqrt.measurable.comp
        (measurable_const.add (measurable_projCurve E D hQ hZ p.1 q.1))).inv)
  exact hden.mul (((measurable_matrix_iff _).mp hQ p q).add
    ((measurable_matrix_iff _).mp (measurable_projTang E D hQ hZ) p q))

private theorem continuous_schurOpNorm {C : Type*} [Fintype C] [DecidableEq C]
    (E : C → Type*) [∀ u, Fintype (E u)] [∀ u, DecidableEq (E u)] :
    Continuous fun c : C → C → ℂ => ‖schurMulCLM (E := E) c‖ := by
  rw [Metric.continuous_iff]
  intro c ε hε
  let N : ℝ := (Fintype.card C : ℝ) + 1
  refine ⟨ε / N, by positivity, fun c' hc' => ?_⟩
  have hdiff : ∀ u v, ‖c' u v - c u v‖ < ε / N := fun u v => by
    have h1 := dist_pi_lt_iff (by positivity : 0 < ε / N) |>.mp hc' u
    have h2 := dist_pi_lt_iff (by positivity : 0 < ε / N) |>.mp h1 v
    simpa [Complex.dist_eq] using h2
  have hbound : ‖schurMulCLM (E := E) (fun u v => c' u v - c u v)‖ ≤
      (Fintype.card C : ℝ) * (ε / N) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun A => ?_
    exact schurMul_opNorm_le _ (by positivity) (fun u v => (hdiff u v).le) A
  have htri : |‖schurMulCLM (E := E) c'‖ - ‖schurMulCLM (E := E) c‖| ≤
      ‖schurMulCLM (E := E) (fun u v => c' u v - c u v)‖ := by
    have h1 : ‖schurMulCLM (E := E) c'‖ ≤ ‖schurMulCLM (E := E) c‖ +
        ‖schurMulCLM (E := E) (fun u v => c' u v - c u v)‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun A => ?_
      have hs : schurMul c' A = schurMul c A + schurMul (fun u v => c' u v - c u v) A := by
        ext p q; simp [schurMul]; ring
      rw [schurMulCLM_apply, hs, add_mul]
      exact (norm_add_le _ _).trans (add_le_add
        ((schurMulCLM (E := E) c).le_opNorm A)
        ((schurMulCLM (E := E) (fun u v => c' u v - c u v)).le_opNorm A))
    have h2 : ‖schurMulCLM (E := E) c‖ ≤ ‖schurMulCLM (E := E) c'‖ +
        ‖schurMulCLM (E := E) (fun u v => c' u v - c u v)‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun A => ?_
      have hs : schurMul c A = schurMul c' A - schurMul (fun u v => c' u v - c u v) A := by
        ext p q; simp [schurMul]; ring
      rw [schurMulCLM_apply, hs, add_mul]
      exact (norm_sub_le _ _).trans (add_le_add
        ((schurMulCLM (E := E) c').le_opNorm A)
        ((schurMulCLM (E := E) (fun u v => c' u v - c u v)).le_opNorm A))
    exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  rw [Real.dist_eq]
  have hlt : (Fintype.card C : ℝ) * (ε / N) < ε := by
    rw [mul_div_assoc', div_lt_iff₀ (by positivity : 0 < N)]
    dsimp only [N]
    nlinarith [show (0 : ℝ) ≤ Fintype.card C from Nat.cast_nonneg _]
  exact (htri.trans hbound).trans_lt hlt

private theorem measurable_coarseBlockMatrix {D J₀ : ℕ} (hJ₀D : J₀ ∣ D) :
    Measurable fun U₀ : Fin J₀ → Matrix.unitaryGroup (Fin (D / J₀)) ℂ =>
      coarseBlockMatrix hJ₀D U₀ := by
  refine (measurable_matrix_iff _).mpr fun i j => ?_
  let e := coarseEquiv hJ₀D
  simp only [coarseBlockMatrix, Matrix.submatrix_apply, Matrix.of_apply]
  by_cases h1 : ((coarseEquiv hJ₀D).symm i).1 = ((coarseEquiv hJ₀D).symm j).1
  · simp only [h1, ↓reduceIte]
    exact (continuous_matrix_entry ((coarseEquiv hJ₀D).symm i).2 ((coarseEquiv hJ₀D).symm j).2).measurable.comp
      (measurable_subtype_coe.comp (measurable_pi_apply ((coarseEquiv hJ₀D).symm j).1))
  · simp [h1]

private theorem measurable_conjugateSample {D J₀ : ℕ} (hJ₀D : J₀ ∣ D)
    (perm : Equiv.Perm (Fin D)) (Q₀ : Matrix (Fin D) (Fin D) ℂ) :
    Measurable fun U₀ : Fin J₀ → Matrix.unitaryGroup (Fin (D / J₀)) ℂ =>
      conjugateSample hJ₀D perm U₀ Q₀ := by
  have hU := measurable_coarseBlockMatrix hJ₀D
  unfold conjugateSample
  refine measurable_matrix_submatrix perm.symm perm.symm ?_
  exact measurable_matrix_mul (measurable_matrix_mul hU measurable_const)
    (measurable_matrix_conjTranspose hU)

private theorem measurableSet_goodAdmitted {d J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J)
    (Mbar εH εOcc : ℝ) (nBar : Fin J₀ × Fin J → ℝ)
    (perm : Equiv.Perm (Fin (2 ^ d))) (Q₀ : Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ) :
    MeasurableSet {U₀ : Fin J₀ → Matrix.unitaryGroup (Fin (2 ^ d / J₀)) ℂ |
      goodAdmitted hJ₀ hJ Mbar εH εOcc nBar perm U₀ Q₀} := by
  by_cases href : refAdmitted (2 ^ d) J₀ J Mbar εH εOcc Q₀
  · by_cases hocc : occAdmitted hJ₀ hJ εOcc nBar perm
    · let s := jointSlot (2 ^ d) J₀ J hJ₀ hJ perm
      let Y (U₀ : Fin J₀ → Matrix.unitaryGroup (Fin (2 ^ d / J₀)) ℂ) :=
        asBlocks s (conjugateSample href.2.1 perm U₀ Q₀)
      have hY_meas : Measurable Y :=
        measurable_matrix_submatrix _ _ (measurable_conjugateSample href.2.1 perm Q₀)
      have hset : {U₀ | goodAdmitted hJ₀ hJ Mbar εH εOcc nBar perm U₀ Q₀} =
          (⋂ u : Fin J₀ × Fin J, {U₀ | |blockMean (Y U₀) u| ≤ εH}) ∩
          (⋂ u : Fin J₀ × Fin J, ⋂ v : Fin J₀ × Fin J,
            if 0 < prescribedMass (FibreOf s) ((2 ^ d : ℕ) : ℝ) u v then
              {U₀ | |calibFactor (FibreOf s) ((2 ^ d : ℕ) : ℝ) (centerBlocks (Y U₀)) u v - 1| ≤ εH}
            else Set.univ) := by
        ext U₀
        simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter]
        constructor
        · rintro ⟨_, _, hhaar⟩
          rcases hhaar with ⟨hm1, hm2⟩
          refine ⟨fun u => ?_, fun u v => ?_⟩
          · simpa [Y, s] using hm1 u
          · split_ifs with hmv
            · simpa [Y, s] using hm2 u v hmv
            · exact Set.mem_univ _
        · rintro ⟨hm1, hm2⟩
          refine ⟨href, hocc, fun u => hm1 u, fun u v hmv => ?_⟩
          have this := hm2 u v
          rw [if_pos hmv] at this
          exact this
      rw [hset]
      refine MeasurableSet.inter (MeasurableSet.iInter fun u => ?_)
        (MeasurableSet.iInter fun u => MeasurableSet.iInter fun v => ?_)
      · exact measurableSet_le ((continuous_abs.measurable.comp (measurable_blockMean hY_meas u)))
          measurable_const
      · split_ifs
        · have hf := measurable_calibFactor (FibreOf s) ((2 ^ d : ℕ) : ℝ)
            (measurable_centerBlocks hY_meas) u v
          exact measurableSet_le (continuous_abs.measurable.comp (hf.sub measurable_const))
            measurable_const
        · exact MeasurableSet.univ
    · have hemp : {U₀ | goodAdmitted hJ₀ hJ Mbar εH εOcc nBar perm U₀ Q₀} = ∅ := by
        ext U₀; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨_, ho, _⟩
        exact hocc ho
      rw [hemp]; exact MeasurableSet.empty
  · have hemp : {U₀ | goodAdmitted hJ₀ hJ Mbar εH εOcc nBar perm U₀ Q₀} = ∅ := by
      ext U₀; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hr, _⟩
      exact href hr
    rw [hemp]; exact MeasurableSet.empty

private theorem measurable_factoryBaseBlocks {d J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J)
    (Mbar εH εOcc : ℝ) (nBar : Fin J₀ × Fin J → ℝ)
    (perm : Equiv.Perm (Fin (2 ^ d))) (Q₀ : Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ) :
    Measurable fun U₀ : Fin J₀ → Matrix.unitaryGroup (Fin (2 ^ d / J₀)) ℂ =>
      factoryBaseBlocks hJ₀ hJ Mbar εH εOcc nBar perm U₀ Q₀ := by
  classical
  let s := jointSlot (2 ^ d) J₀ J hJ₀ hJ perm
  by_cases href : refAdmitted (2 ^ d) J₀ J Mbar εH εOcc Q₀
  · have hgood : Measurable fun U₀ : Fin J₀ → Matrix.unitaryGroup (Fin (2 ^ d / J₀)) ℂ =>
        calibrateBlocks (FibreOf s) ((2 ^ d : ℕ) : ℝ)
          (centerBlocks (asBlocks s (conjugateSample href.2.1 perm U₀ Q₀))) :=
      measurable_calibrateBlocks (FibreOf s) ((2 ^ d : ℕ) : ℝ)
        (measurable_centerBlocks (measurable_matrix_submatrix _ _
          (measurable_conjugateSample href.2.1 perm Q₀)))
    have heq : (fun U₀ : Fin J₀ → Matrix.unitaryGroup (Fin (2 ^ d / J₀)) ℂ =>
        factoryBaseBlocks hJ₀ hJ Mbar εH εOcc nBar perm U₀ Q₀) = fun U₀ =>
        if goodAdmitted hJ₀ hJ Mbar εH εOcc nBar perm U₀ Q₀ then
          calibrateBlocks (FibreOf s) ((2 ^ d : ℕ) : ℝ)
            (centerBlocks (asBlocks s (conjugateSample href.2.1 perm U₀ Q₀)))
        else fallbackBlocks d s := by
      funext U₀
      by_cases h : goodAdmitted hJ₀ hJ Mbar εH εOcc nBar perm U₀ Q₀
      · simp [factoryBaseBlocks, h, s]
      · simp [factoryBaseBlocks, h, s]
    rw [heq]
    exact Measurable.ite (measurableSet_goodAdmitted hJ₀ hJ Mbar εH εOcc nBar perm Q₀)
      hgood measurable_const
  · have heq : (fun U₀ : Fin J₀ → Matrix.unitaryGroup (Fin (2 ^ d / J₀)) ℂ =>
        factoryBaseBlocks hJ₀ hJ Mbar εH εOcc nBar perm U₀ Q₀) = fun _ => fallbackBlocks d s := by
      funext U₀
      exact factoryBaseBlocks_fallback_of_not_ref hJ₀ hJ Mbar εH εOcc nBar perm U₀ Q₀ href
    rw [heq]
    exact measurable_const

private theorem continuousOn_matrix_iff {α I J : Type*} [TopologicalSpace α]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {S : Set α} (f : α → Matrix I J ℂ) :
    ContinuousOn f S ↔ ∀ i j, ContinuousOn (fun x => f x i j) S := by
  constructor
  · intro hf i j
    exact (continuous_matrix_entry i j).comp_continuousOn hf
  · intro h
    let e : Matrix I J ℂ ≃ₜ (I × J → ℂ) :=
      { toFun := fun A p => A p.1 p.2
        invFun := fun g => Matrix.of fun i j => g (i, j)
        left_inv := fun A => by ext i j; rfl
        right_inv := fun g => by ext ⟨i, j⟩; rfl
        continuous_toFun := continuous_pi fun p => continuous_matrix_entry p.1 p.2
        continuous_invFun := continuous_matrix_from_entries }
    have hc : ContinuousOn (fun x => fun p : I × J => f x p.1 p.2) S :=
      continuousOn_pi.mpr fun p => h p.1 p.2
    exact e.symm.continuous.comp_continuousOn hc

private theorem continuous_matrix_iff {α I J : Type*} [TopologicalSpace α]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (f : α → Matrix I J ℂ) :
    Continuous f ↔ ∀ i j, Continuous fun x => f x i j := by
  rw [← continuousOn_univ, continuousOn_matrix_iff]
  simp only [continuousOn_univ]

private theorem continuous_coarseBlockMatrix {D J₀ : ℕ} (hJ₀D : J₀ ∣ D) :
    Continuous fun U₀ : Fin J₀ → Matrix.unitaryGroup (Fin (D / J₀)) ℂ =>
      coarseBlockMatrix hJ₀D U₀ := by
  refine (continuous_matrix_iff _).mpr fun i j => ?_
  simp only [coarseBlockMatrix, Matrix.submatrix_apply, Matrix.of_apply]
  by_cases h1 : ((coarseEquiv hJ₀D).symm i).1 = ((coarseEquiv hJ₀D).symm j).1
  · simp only [h1, ↓reduceIte]
    exact (continuous_matrix_entry ((coarseEquiv hJ₀D).symm i).2 ((coarseEquiv hJ₀D).symm j).2).comp
      (continuous_subtype_val.comp (continuous_apply ((coarseEquiv hJ₀D).symm j).1))
  · simp [h1]
    exact continuous_const

private theorem continuous_conjugateSample {D J₀ : ℕ} (hJ₀D : J₀ ∣ D)
    (perm : Equiv.Perm (Fin D)) (Q₀ : Matrix (Fin D) (Fin D) ℂ) :
    Continuous fun U₀ : Fin J₀ → Matrix.unitaryGroup (Fin (D / J₀)) ℂ =>
      conjugateSample hJ₀D perm U₀ Q₀ := by
  have hU := continuous_coarseBlockMatrix hJ₀D
  have hmul : Continuous fun U₀ : Fin J₀ → Matrix.unitaryGroup (Fin (D / J₀)) ℂ =>
      coarseBlockMatrix hJ₀D U₀ * Q₀ := by
    refine (continuous_matrix_iff _).mpr fun i j => ?_
    simp only [Matrix.mul_apply]
    exact continuous_finset_sum _ fun k _ =>
      ((continuous_matrix_iff _).mp hU i k).mul continuous_const
  have hconj : Continuous fun U₀ : Fin J₀ → Matrix.unitaryGroup (Fin (D / J₀)) ℂ =>
      coarseBlockMatrix hJ₀D U₀ * Q₀ * Matrix.conjTranspose (coarseBlockMatrix hJ₀D U₀) := by
    refine (continuous_matrix_iff _).mpr fun i j => ?_
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
    exact continuous_finset_sum _ fun k _ =>
      ((continuous_matrix_iff _).mp hmul i k).mul
        (Complex.continuous_conj.comp ((continuous_matrix_iff _).mp hU j k))
  refine (continuous_matrix_iff _).mpr fun i j => ?_
  exact (continuous_matrix_iff _).mp hconj (perm.symm i) (perm.symm j)

private theorem continuous_blockMean {α C : Type*} [TopologicalSpace α]
    [Fintype C] [DecidableEq C] {E : C → Type*} [∀ u, Fintype (E u)] [∀ u, DecidableEq (E u)]
    {Y : α → Matrix (Σ u, E u) (Σ u, E u) ℂ} (hY : Continuous Y) (u : C) :
    Continuous fun x => blockMean (Y x) u := by
  simp only [blockMean, rows, Matrix.trace, Matrix.diag, Matrix.submatrix_apply, Complex.re_sum]
  exact (continuous_finset_sum _ fun i _ =>
    Complex.continuous_re.comp ((continuous_matrix_iff _).mp hY ⟨u, i⟩ ⟨u, i⟩)).div_const _

private theorem continuous_centerBlocks {α C : Type*} [TopologicalSpace α]
    [Fintype C] [DecidableEq C] {E : C → Type*} [∀ u, Fintype (E u)] [∀ u, DecidableEq (E u)]
    {Y : α → Matrix (Σ u, E u) (Σ u, E u) ℂ} (hY : Continuous Y) :
    Continuous fun x => centerBlocks (Y x) := by
  refine (continuous_matrix_iff _).mpr fun p q => ?_
  simp only [centerBlocks, diagBlocks, Matrix.sub_apply, Matrix.of_apply]
  refine ((continuous_matrix_iff _).mp hY p q).sub ?_
  by_cases hpq : p.1 = q.1
  · simp only [hpq, ↓reduceDIte, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
    exact (Complex.continuous_ofReal.comp (continuous_blockMean hY q.1)).mul continuous_const
  · simp [hpq]; exact continuous_const

private theorem continuous_mass_rows {α C : Type*} [TopologicalSpace α]
    [Fintype C] [DecidableEq C] {E : C → Type*} [∀ u, Fintype (E u)] [∀ u, DecidableEq (E u)]
    {Y : α → Matrix (Σ u, E u) (Σ u, E u) ℂ} (hY : Continuous Y) (u v : C) :
    Continuous fun x => mass (rows (Y x) u v) := by
  simp only [mass, Joint.gram, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, rows, Matrix.submatrix_apply, Complex.re_sum]
  refine continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ => ?_
  exact Complex.continuous_re.comp
    (((continuous_matrix_iff _).mp hY ⟨u, i⟩ ⟨v, j⟩).mul
      (Complex.continuous_conj.comp ((continuous_matrix_iff _).mp hY ⟨u, i⟩ ⟨v, j⟩)))

private theorem continuous_calibFactor {α C : Type*} [TopologicalSpace α]
    [Fintype C] [DecidableEq C] (E : C → Type*) [∀ u, Fintype (E u)] [∀ u, DecidableEq (E u)]
    (D : ℝ) {Y : α → Matrix (Σ u, E u) (Σ u, E u) ℂ} (hY : Continuous Y) (u v : C) :
    Continuous fun x => calibFactor E D (Y x) u v := by
  unfold calibFactor
  by_cases hm : 0 < prescribedMass E D u v
  · simp only [hm, ↓reduceIte]
    exact Real.continuous_sqrt.comp ((continuous_mass_rows hY u v).div_const _)
  · simp [hm]; exact continuous_const

private theorem continuousOn_projCoeff {α C : Type*} [TopologicalSpace α]
    [Fintype C] [DecidableEq C] (E : C → Type*) [∀ u, Fintype (E u)] [∀ u, DecidableEq (E u)]
    (D : ℝ) {G : Set α} {Q Z : α → Matrix (Σ u, E u) (Σ u, E u) ℂ}
    (hQ : ContinuousOn Q G) (hZ : ContinuousOn Z G) :
    ContinuousOn (fun x => projCoeff E D (Q x) (Z x)) G := by
  refine continuousOn_pi.mpr fun u => continuousOn_pi.mpr fun v => ?_
  unfold projCoeff
  by_cases h : u ≠ v ∧ 0 < prescribedMass E D u v
  · simp_rw [if_pos h]
    simp only [hsInner, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, rows, Matrix.submatrix_apply]
    refine (continuousOn_finset_sum _ fun j _ => continuousOn_finset_sum _ fun i _ => ?_).div_const _
    exact (Complex.continuous_conj.comp_continuousOn
      ((continuousOn_matrix_iff _).mp hQ ⟨u, i⟩ ⟨v, j⟩)).mul
      ((continuousOn_matrix_iff _).mp hZ ⟨u, i⟩ ⟨v, j⟩)
  · simp_rw [if_neg h]; exact continuousOn_const

private theorem continuousOn_projTang {α C : Type*} [TopologicalSpace α]
    [Fintype C] [DecidableEq C] (E : C → Type*) [∀ u, Fintype (E u)] [∀ u, DecidableEq (E u)]
    (D : ℝ) {G : Set α} {Q Z : α → Matrix (Σ u, E u) (Σ u, E u) ℂ}
    (hQ : ContinuousOn Q G) (hZ : ContinuousOn Z G) :
    ContinuousOn (fun x => projTang E D (Q x) (Z x)) G := by
  have hpc := continuousOn_projCoeff E D hQ hZ
  refine (continuousOn_matrix_iff _).mpr fun p q => ?_
  simp only [projTang, Matrix.of_apply]
  by_cases h : p.1 ≠ q.1 ∧ 0 < prescribedMass E D p.1 q.1
  · simp_rw [if_pos h]
    have hpce : ContinuousOn (fun x => projCoeff E D (Q x) (Z x) p.1 q.1) G :=
      continuousOn_pi.mp (continuousOn_pi.mp hpc p.1) q.1
    exact ((continuousOn_matrix_iff _).mp hZ p q).sub
      (hpce.mul ((continuousOn_matrix_iff _).mp hQ p q))
  · simp_rw [if_neg h]; exact continuousOn_const

private theorem continuousOn_projCurve {α C : Type*} [TopologicalSpace α]
    [Fintype C] [DecidableEq C] (E : C → Type*) [∀ u, Fintype (E u)] [∀ u, DecidableEq (E u)]
    (D : ℝ) {G : Set α} {Q Z : α → Matrix (Σ u, E u) (Σ u, E u) ℂ}
    (hQ : ContinuousOn Q G) (hZ : ContinuousOn Z G) :
    ContinuousOn (fun x => fun u v => (projCurve E D (Q x) (Z x) u v : ℂ)) G := by
  have hpt := continuousOn_projTang E D hQ hZ
  refine continuousOn_pi.mpr fun u => continuousOn_pi.mpr fun v => ?_
  refine Complex.continuous_ofReal.comp_continuousOn ?_
  unfold projCurve
  by_cases h : u ≠ v ∧ 0 < prescribedMass E D u v
  · simp_rw [if_pos h]
    simp only [mass, Joint.gram, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, rows, Matrix.submatrix_apply, Complex.re_sum]
    refine (continuousOn_finset_sum _ fun i _ => continuousOn_finset_sum _ fun j _ => ?_).div_const _
    exact Complex.continuous_re.comp_continuousOn
      (((continuousOn_matrix_iff _).mp hpt ⟨u, i⟩ ⟨v, j⟩).mul
        (Complex.continuous_conj.comp_continuousOn
          ((continuousOn_matrix_iff _).mp hpt ⟨u, i⟩ ⟨v, j⟩)))
  · simp_rw [if_neg h]; exact continuousOn_const

private theorem continuousOn_physicalFourCycleGrad {α I : Type*} [TopologicalSpace α]
    [Fintype I] [DecidableEq I] (κ : I → I → I → I → ℂ) {G : Set α}
    {Q : α → Matrix I I ℂ} (hQ : ContinuousOn Q G) :
    ContinuousOn (fun x => physicalFourCycleGrad κ (Q x)) G := by
  refine (continuousOn_matrix_iff _).mpr fun i l => ?_
  unfold physicalFourCycleGrad
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply, Matrix.add_apply,
    Matrix.conjTranspose_apply]
  refine continuousOn_const.mul (continuousOn_finset_sum _ fun r _ => ?_)
  have ht : ∀ a b : I, ContinuousOn (fun x => tensorCubicTerm (cyclicShift4 κ r) (Q x) a b) G :=
    fun a b => by
      simp only [tensorCubicTerm, Matrix.of_apply]
      refine continuousOn_finset_sum _ fun j _ => continuousOn_finset_sum _ fun k _ => ?_
      exact ((continuousOn_const.mul ((continuousOn_matrix_iff _).mp hQ a j)).mul
        ((continuousOn_matrix_iff _).mp hQ j k)).mul
        ((continuousOn_matrix_iff _).mp hQ k b)
  exact (ht i l).add (Complex.continuous_conj.comp_continuousOn (ht l i))

private theorem isClosed_chartAdmitted_of_continuousOn {α C : Type*} [TopologicalSpace α]
    [Fintype C] [DecidableEq C] (E : C → Type*) [∀ u, Fintype (E u)] [∀ u, DecidableEq (E u)]
    (D A_b Z_b : ℝ) {G : Set α} (hG : IsClosed G)
    {Q Z : α → Matrix (Σ u, E u) (Σ u, E u) ℂ}
    (hQ : ContinuousOn Q G) (hZ : ContinuousOn Z G)
    (hZh : ∀ x ∈ G, (Z x).IsHermitian) :
    IsClosed {x : α | x ∈ G ∧ chartAdmitted E D A_b Z_b (Q x) (Z x)} := by
  have hpc := continuousOn_projCoeff E D hQ hZ
  have hcurv := continuousOn_projCurve E D hQ hZ
  have hset_eq : {x : α | x ∈ G ∧ chartAdmitted E D A_b Z_b (Q x) (Z x)} =
      (G ∩ (fun x => ‖Z x‖) ⁻¹' Set.Iic Z_b) ∩
      (G ∩ (fun x => ‖schurMulCLM (E := E) (projCoeff E D (Q x) (Z x))‖) ⁻¹' Set.Iic A_b) ∩
      (G ∩ (fun x => ‖schurMulCLM (E := E) (fun u v => (projCurve E D (Q x) (Z x) u v : ℂ))‖)
        ⁻¹' Set.Iic (1 / 8)) := by
    ext x
    simp only [chartAdmitted, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic]
    constructor
    · rintro ⟨hxG, _, h1, h2, h3⟩
      exact ⟨⟨⟨hxG, h1⟩, ⟨hxG, h2⟩⟩, ⟨hxG, h3⟩⟩
    · rintro ⟨⟨⟨hxG, h1⟩, ⟨_, h2⟩⟩, ⟨_, h3⟩⟩
      exact ⟨hxG, hZh x hxG, h1, h2, h3⟩
  rw [hset_eq]
  have h1 : IsClosed (G ∩ (fun x => ‖Z x‖) ⁻¹' Set.Iic Z_b) :=
    (continuous_norm.comp_continuousOn hZ).preimage_isClosed_of_isClosed hG isClosed_Iic
  have h2 : IsClosed (G ∩ (fun x => ‖schurMulCLM (E := E) (projCoeff E D (Q x) (Z x))‖) ⁻¹' Set.Iic A_b) :=
    ((continuous_schurOpNorm E).comp_continuousOn hpc).preimage_isClosed_of_isClosed hG isClosed_Iic
  have h3 : IsClosed (G ∩ (fun x => ‖schurMulCLM (E := E) (fun u v => (projCurve E D (Q x) (Z x) u v : ℂ))‖)
      ⁻¹' Set.Iic (1 / 8)) :=
    ((continuous_schurOpNorm E).comp_continuousOn hcurv).preimage_isClosed_of_isClosed hG isClosed_Iic
  exact (h1.inter h2).inter h3

/-- For fixed `perm`, the combined base-admitted and reference-level chart-admitted set in `U₀`
is closed (hence Borel measurable), uniformly over all raw draws `X` with `order lam X`, with no
continuity assumption on `κ` in `X`. -/
theorem isClosed_good_and_chartRefAdmitted (lam : ℝ) {d J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J)
    (Mbar εH εOcc A_b Z_b : ℝ) (nBar : Fin J₀ × Fin J → ℝ)
    (κ : (Fin (2 ^ d) → ℝ) → Fin (2 ^ d) → Fin (2 ^ d) → Fin (2 ^ d) → Fin (2 ^ d) → ℂ)
    (Q₀ : Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ) (perm : Equiv.Perm (Fin (2 ^ d))) :
    IsClosed {U₀ : Fin J₀ → Matrix.unitaryGroup (Fin (2 ^ d / J₀)) ℂ |
      goodAdmitted hJ₀ hJ Mbar εH εOcc nBar perm U₀ Q₀ ∧
      chartRefAdmitted lam hJ₀ hJ Mbar εH εOcc A_b Z_b nBar Q₀ κ perm U₀} := by
  classical
  let T := Fin J₀ → Matrix.unitaryGroup (Fin (2 ^ d / J₀)) ℂ
  by_cases href : refAdmitted (2 ^ d) J₀ J Mbar εH εOcc Q₀
  · by_cases hocc : occAdmitted hJ₀ hJ εOcc nBar perm
    · let s := jointSlot (2 ^ d) J₀ J hJ₀ hJ perm
      let Y : T → Matrix (Σ u, FibreOf s u) (Σ u, FibreOf s u) ℂ :=
        fun U₀ => asBlocks s (conjugateSample href.2.1 perm U₀ Q₀)
      have hY_cont : Continuous Y :=
        (continuous_matrix_iff _).mpr fun p q =>
          (continuous_matrix_iff _).mp (continuous_conjugateSample href.2.1 perm Q₀) _ _
      let G : Set T := {U₀ | goodAdmitted hJ₀ hJ Mbar εH εOcc nBar perm U₀ Q₀}
      have hG_eq : G =
          (⋂ u : Fin J₀ × Fin J, {U₀ : T | |blockMean (Y U₀) u| ≤ εH}) ∩
          (⋂ u : Fin J₀ × Fin J, ⋂ v : Fin J₀ × Fin J,
            if 0 < prescribedMass (FibreOf s) ((2 ^ d : ℕ) : ℝ) u v then
              {U₀ : T | |calibFactor (FibreOf s) ((2 ^ d : ℕ) : ℝ) (centerBlocks (Y U₀)) u v - 1| ≤ εH}
            else Set.univ) := by
        ext U₀
        simp only [G, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter]
        constructor
        · rintro ⟨_, _, hm1, hm2⟩
          refine ⟨fun u => by simpa [Y, s] using hm1 u, fun u v => ?_⟩
          split_ifs with hmv
          · simpa [Y, s] using hm2 u v hmv
          · exact Set.mem_univ _
        · rintro ⟨hm1, hm2⟩
          refine ⟨href, hocc, fun u => hm1 u, fun u v hmv => ?_⟩
          have h := hm2 u v
          rw [if_pos hmv] at h
          exact h
      have hG_closed : IsClosed G := by
        rw [hG_eq]
        refine IsClosed.inter (isClosed_iInter fun u => ?_)
          (isClosed_iInter fun u => isClosed_iInter fun v => ?_)
        · exact isClosed_le (continuous_abs.comp (continuous_blockMean hY_cont u)) continuous_const
        · split_ifs
          · exact isClosed_le
              (continuous_abs.comp ((continuous_calibFactor (FibreOf s) ((2 ^ d : ℕ) : ℝ)
                (continuous_centerBlocks hY_cont) u v).sub continuous_const))
              continuous_const
          · exact isClosed_univ
      let Q_good : T → Matrix (Σ u, FibreOf s u) (Σ u, FibreOf s u) ℂ :=
        fun U₀ => calibrateBlocks (FibreOf s) ((2 ^ d : ℕ) : ℝ) (centerBlocks (Y U₀))
      have hQ_good_contOn : ContinuousOn Q_good G := by
        refine (continuousOn_matrix_iff _).mpr fun p q => ?_
        simp only [Q_good, calibrateBlocks, schurMul, Matrix.of_apply]
        have hcf_cont : ContinuousOn (fun U₀ : T =>
            calibFactor (FibreOf s) ((2 ^ d : ℕ) : ℝ) (centerBlocks (Y U₀)) p.1 q.1) G :=
          (continuous_calibFactor (FibreOf s) ((2 ^ d : ℕ) : ℝ)
            (continuous_centerBlocks hY_cont) p.1 q.1).continuousOn
        have hcf_ne : ∀ U₀ ∈ G,
            calibFactor (FibreOf s) ((2 ^ d : ℕ) : ℝ) (centerBlocks (Y U₀)) p.1 q.1 ≠ 0 := by
          intro U₀ hU₀
          by_cases hmv : 0 < prescribedMass (FibreOf s) ((2 ^ d : ℕ) : ℝ) p.1 q.1
          · have hε12 : εH ≤ 1 / 2 := href.2.2.2.2.2.1
            have habs : |calibFactor (FibreOf s) ((2 ^ d : ℕ) : ℝ) (centerBlocks (Y U₀)) p.1 q.1 - 1| ≤ εH :=
              hU₀.choose_spec.2.2 p.1 q.1 hmv
            have hlo : 1 / 2 ≤ calibFactor (FibreOf s) ((2 ^ d : ℕ) : ℝ) (centerBlocks (Y U₀)) p.1 q.1 := by
              linarith [(abs_le.mp habs).1]
            linarith
          · unfold calibFactor; rw [if_neg hmv]; exact one_ne_zero
        exact (Complex.continuous_ofReal.comp_continuousOn (hcf_cont.inv₀ hcf_ne)).mul
          ((continuous_matrix_iff _).mp (continuous_centerBlocks hY_cont) p q).continuousOn
      have hQ_mat_contOn : ContinuousOn (fun U₀ => unblocks s (Q_good U₀)) G :=
        (continuousOn_matrix_iff _).mpr fun i j =>
          (continuousOn_matrix_iff _).mp hQ_good_contOn _ _
      have hX_closed : ∀ X : Fin (2 ^ d) → ℝ,
          IsClosed {U₀ : T | U₀ ∈ G ∧
            chartAdmitted (FibreOf s) ((2 ^ d : ℕ) : ℝ) A_b Z_b (Q_good U₀)
              (asBlocks s (factoryTangent κ X (unblocks s (Q_good U₀))))} := fun X => by
        have hZ_tan : ContinuousOn (fun U₀ => factoryTangent κ X (unblocks s (Q_good U₀))) G :=
          continuousOn_physicalFourCycleGrad (κ X) hQ_mat_contOn
        have hZ_blk : ContinuousOn (fun U₀ => asBlocks s (factoryTangent κ X (unblocks s (Q_good U₀)))) G :=
          (continuousOn_matrix_iff _).mpr fun p q =>
            (continuousOn_matrix_iff _).mp hZ_tan _ _
        exact isClosed_chartAdmitted_of_continuousOn (FibreOf s) ((2 ^ d : ℕ) : ℝ) A_b Z_b
          hG_closed hQ_good_contOn hZ_blk
          (fun U₀ _ => isHermitian_asBlocks s (physicalFourCycleGrad_isHermitian (κ X) _))
      have hfull : {U₀ : T | goodAdmitted hJ₀ hJ Mbar εH εOcc nBar perm U₀ Q₀ ∧
          chartRefAdmitted lam hJ₀ hJ Mbar εH εOcc A_b Z_b nBar Q₀ κ perm U₀} =
          G ∩ ⋂ (X : Fin (2 ^ d) → ℝ), ⋂ (_ : order lam X),
            {U₀ : T | U₀ ∈ G ∧
              chartAdmitted (FibreOf s) ((2 ^ d : ℕ) : ℝ) A_b Z_b (Q_good U₀)
                (asBlocks s (factoryTangent κ X (unblocks s (Q_good U₀))))} := by
        ext U₀
        simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter, chartRefAdmitted]
        constructor
        · rintro ⟨hgood, hch⟩
          have hgood' : goodAdmitted hJ₀ hJ Mbar εH εOcc nBar perm U₀ Q₀ := hgood
          refine ⟨hgood, fun X hX => ⟨hgood, ?_⟩⟩
          have hqb : factoryBaseBlocks hJ₀ hJ Mbar εH εOcc nBar perm U₀ Q₀ = Q_good U₀ := by
            unfold factoryBaseBlocks; rw [dif_pos hgood']
          simpa [hqb, s] using hch X hX
        · rintro ⟨hgood, hch⟩
          have hgood' : goodAdmitted hJ₀ hJ Mbar εH εOcc nBar perm U₀ Q₀ := hgood
          refine ⟨hgood, fun X hX => ?_⟩
          have hqb : factoryBaseBlocks hJ₀ hJ Mbar εH εOcc nBar perm U₀ Q₀ = Q_good U₀ := by
            unfold factoryBaseBlocks; rw [dif_pos hgood']
          simpa [hqb, s] using (hch X hX).2
      rw [hfull]
      exact hG_closed.inter (isClosed_iInter fun X => isClosed_iInter fun _ => hX_closed X)
    · have hemp : {U₀ : T | goodAdmitted hJ₀ hJ Mbar εH εOcc nBar perm U₀ Q₀ ∧
          chartRefAdmitted lam hJ₀ hJ Mbar εH εOcc A_b Z_b nBar Q₀ κ perm U₀} = ∅ := by
        ext U₀; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨⟨_, ho, _⟩, _⟩
        exact hocc ho
      rw [hemp]; exact isClosed_empty
  · have hemp : {U₀ : T | goodAdmitted hJ₀ hJ Mbar εH εOcc nBar perm U₀ Q₀ ∧
        chartRefAdmitted lam hJ₀ hJ Mbar εH εOcc A_b Z_b nBar Q₀ κ perm U₀} = ∅ := by
      ext U₀; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨⟨hr, _⟩, _⟩
      exact href hr
    rw [hemp]; exact isClosed_empty

theorem measurableSet_good_and_chartRefAdmitted (lam : ℝ) {d J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J)
    (Mbar εH εOcc A_b Z_b : ℝ) (nBar : Fin J₀ × Fin J → ℝ)
    (κ : (Fin (2 ^ d) → ℝ) → Fin (2 ^ d) → Fin (2 ^ d) → Fin (2 ^ d) → Fin (2 ^ d) → ℂ)
    (Q₀ : Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ) (perm : Equiv.Perm (Fin (2 ^ d))) :
    MeasurableSet {U₀ : Fin J₀ → Matrix.unitaryGroup (Fin (2 ^ d / J₀)) ℂ |
      goodAdmitted hJ₀ hJ Mbar εH εOcc nBar perm U₀ Q₀ ∧
      chartRefAdmitted lam hJ₀ hJ Mbar εH εOcc A_b Z_b nBar Q₀ κ perm U₀} :=
  (isClosed_good_and_chartRefAdmitted lam hJ₀ hJ Mbar εH εOcc A_b Z_b nBar κ Q₀ perm).measurableSet

private theorem measurable_factoryMatrixPerm (lam : ℝ) {d J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J)
    (Mbar εH εOcc A_b Z_b : ℝ) (nBar : Fin J₀ × Fin J → ℝ)
    {κ : (Fin (2 ^ d) → ℝ) → Fin (2 ^ d) → Fin (2 ^ d) → Fin (2 ^ d) → Fin (2 ^ d) → ℂ}
    (hκ : ∀ a b c e, Measurable fun X => κ X a b c e)
    (Q₀ : Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ) (perm : Equiv.Perm (Fin (2 ^ d))) :
    Measurable fun xu :
        (Fin (2 ^ d) → ℝ) × (Fin J₀ → Matrix.unitaryGroup (Fin (2 ^ d / J₀)) ℂ) =>
      factoryMatrixPerm lam hJ₀ hJ Mbar εH εOcc A_b Z_b nBar κ Q₀ perm xu.1 xu.2 := by
  classical
  let s := jointSlot (2 ^ d) J₀ J hJ₀ hJ perm
  let Q_base : ((Fin (2 ^ d) → ℝ) × (Fin J₀ → Matrix.unitaryGroup (Fin (2 ^ d / J₀)) ℂ)) →
      Matrix (Σ u, FibreOf s u) (Σ u, FibreOf s u) ℂ :=
    fun xu => factoryBaseBlocks hJ₀ hJ Mbar εH εOcc nBar perm xu.2 Q₀
  have hQ_base : Measurable Q_base :=
    (measurable_factoryBaseBlocks hJ₀ hJ Mbar εH εOcc nBar perm Q₀).comp measurable_snd
  let Q_mat := fun xu => unblocks s (Q_base xu)
  have hQ_mat : Measurable Q_mat := measurable_matrix_submatrix _ _ hQ_base
  let Z_blk := fun xu => asBlocks s (factoryTangent κ xu.1 (Q_mat xu))
  have hTan : Measurable fun xu => factoryTangent κ xu.1 (Q_mat xu) :=
    physicalFourCycleGrad_measurable (fun a b c e => (hκ a b c e).comp measurable_fst) hQ_mat
  have hZ_blk : Measurable Z_blk := measurable_matrix_submatrix _ _ hTan
  have hchart : Measurable fun xu =>
      unblocks s (chartBlocks (FibreOf s) ((2 ^ d : ℕ) : ℝ) (Q_base xu) (Z_blk xu)) :=
    measurable_matrix_submatrix _ _
      (measurable_chartBlocks (FibreOf s) ((2 ^ d : ℕ) : ℝ) hQ_base hZ_blk)
  have hset : MeasurableSet {xu : (Fin (2 ^ d) → ℝ) × (Fin J₀ → Matrix.unitaryGroup (Fin (2 ^ d / J₀)) ℂ) |
      goodAdmitted hJ₀ hJ Mbar εH εOcc nBar perm xu.2 Q₀ ∧
      chartRefAdmitted lam hJ₀ hJ Mbar εH εOcc A_b Z_b nBar Q₀ κ perm xu.2} :=
    (measurableSet_good_and_chartRefAdmitted lam hJ₀ hJ Mbar εH εOcc A_b Z_b nBar κ Q₀ perm).preimage
      measurable_snd
  exact Measurable.ite hset hchart hQ_mat

theorem factoryMatrix_measurable (lam : ℝ) {d J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J)
    (Mbar εH εOcc A_b Z_b : ℝ) (nBar : Fin J₀ × Fin J → ℝ)
    {κ : (Fin (2 ^ d) → ℝ) → Fin (2 ^ d) → Fin (2 ^ d) → Fin (2 ^ d) → Fin (2 ^ d) → ℂ}
    (hκ : ∀ a b c e, Measurable fun X => κ X a b c e)
    (Q₀ : Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ) :
    Measurable (factoryMatrix lam (d := d) hJ₀ hJ Mbar εH εOcc A_b Z_b nBar κ Q₀) := by
  intro s hs
  have heq : (factoryMatrix lam (d := d) hJ₀ hJ Mbar εH εOcc A_b Z_b nBar κ Q₀) ⁻¹' s =
      ⋃ perm : Equiv.Perm (Fin (2 ^ d)),
        ((fun w : FactorySpace (2 ^ d) J₀ => (w.1, w.2.1)) ⁻¹'
          ((fun xu : (Fin (2 ^ d) → ℝ) × (Fin J₀ → Matrix.unitaryGroup (Fin (2 ^ d / J₀)) ℂ) =>
            factoryMatrixPerm lam hJ₀ hJ Mbar εH εOcc A_b Z_b nBar κ Q₀ perm xu.1 xu.2) ⁻¹' s)) ∩
        ((fun w : FactorySpace (2 ^ d) J₀ => w.2.2) ⁻¹' {perm}) := by
    ext w
    simp [factoryMatrix]
  rw [heq]
  refine MeasurableSet.iUnion fun perm => MeasurableSet.inter ?_ ?_
  · exact (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
      (measurable_factoryMatrixPerm lam hJ₀ hJ Mbar εH εOcc A_b Z_b nBar hκ Q₀ perm hs)
  · exact (measurable_snd.comp measurable_snd) (measurableSet_singleton perm)

end Measurability

#print axioms rateOff_nonneg
#print axioms totalSwapRate_nonneg
#print axioms swapKernel_nonneg
#print axioms swapKernel_sum
#print axioms iterSwapDist_nonneg
#print axioms iterSwapDist_sum
#print axioms poissonWeight_tsum
#print axioms interchangeProb_nonneg
#print axioms interchangeProb_sum
#print axioms interchangeMeasure_isProbability
#print axioms physicalSwapRates
#print axioms physicalSwapRates_nonneg
#print axioms physicalInterchangeRate_nonneg
#print axioms physicalInterchangeMeasure_isProbability
#print axioms factoryMeasure_isProbability
#print axioms factoryRaw_measurePreserving
#print axioms factorySlot_measurable
#print axioms interchangeMeanCount
#print axioms refAdmitted
#print axioms occAdmitted
#print axioms occAdmitted_iff_div
#print axioms haarAdmitted
#print axioms goodAdmitted
#print axioms factoryBaseBlocks_fallback_of_not_occ
#print axioms factoryBaseBlocks_fallback_of_not_ref
#print axioms factoryBaseBlocks_core
#print axioms factoryNormCeil_ge_base
#print axioms chartRefAdmitted
#print axioms factoryMatrixPerm_of_not_occ
#print axioms factoryMatrixPerm_of_not_ref
#print axioms factoryMatrixPerm_of_not_haar
#print axioms factoryMatrixPerm_of_not_chartRef
#print axioms factoryMatrixPerm_chartCore
#print axioms isClosed_good_and_chartRefAdmitted
#print axioms measurableSet_good_and_chartRefAdmitted
#print axioms factoryMatrix_measurable

end SixBirdsBH.Replica.Gravitational.WallFactory