import SixBirdsBH.Replica.Gravitational.WallFactoryLaw
import SixBirdsBH.Replica.Gravitational.WallGramReturn

/-! Unconditional `factory_chartCore` on every branch, M3 instantiation of `WallGramReturn`
(`physical_gram_width_return`, `physical_gram_width_posterior`,
`physical_gram_width_posterior_const`), centered middle-block Gram interface
`centeredMiddle` linking `Tr(A^\circ_{vu} A^\circ_{vw}) = Joint.cumulant`, and an
explicit 2×2 non-descent witness. -/
noncomputable section
namespace SixBirdsBH.Replica.Gravitational.WallFactory
open Filter MeasureTheory MeasureTheory.Measure Set Real ProbabilityTheory
open scoped ENNReal Topology BigOperators ComplexConjugate Matrix.Norms.L2Operator
open SixBirdsBH.Replica.Gravitational
open SixBirdsBH.Replica.Gravitational.WallInverse
open SixBirdsBH.Replica.Gravitational.Joint
open SixBirdsBH.Replica.Scrambling
open BohrBeyRigidity
set_option maxHeartbeats 650000

local instance {I : Type*} : MeasurableSpace (Matrix I I ℂ) := borel _
local instance {I : Type*} : BorelSpace (Matrix I I ℂ) := ⟨rfl⟩
local instance {I : Type*} [Fintype I] [DecidableEq I] :
    CompactSpace (Matrix.unitaryGroup I ℂ) := matrixUnitary_compact
local instance {I : Type*} [Fintype I] [DecidableEq I] :
    IsProbabilityMeasure (frameHaar (I := I)) := isProbabilityMeasure_frameHaar
local instance {D : ℕ} : MeasurableSpace (Equiv.Perm (Fin D)) := ⊤
local instance {D : ℕ} : MeasurableSingletonClass (Equiv.Perm (Fin D)) := ⟨fun _ => trivial⟩

section WidthReturn

theorem slotsAt_pos {c : ℝ} {D J₀ : ℕ} (hJ₀ : 0 < J₀) : 0 < slotsAt c D J₀ := by
  unfold slotsAt
  exact Nat.mul_pos hJ₀ (by positivity)

/-- Canonical shrinking Haar tolerance schedule `ε_H(i) = D_i^{-1/4}` (`D_i = 2^{d i}`). -/
def factoryHaarTol (d : ℕ → ℕ) (i : ℕ) : ℝ :=
  ((2 ^ d i : ℕ) : ℝ) ^ (-(1 / 4 : ℝ))

/-- Canonical shrinking occupancy tolerance schedule `ε_occ(i) = D_i^{-1/8}` (`D_i = 2^{d i}`). -/
def factoryOccTol (d : ℕ → ℕ) (i : ℕ) : ℝ :=
  ((2 ^ d i : ℕ) : ℝ) ^ (-(1 / 8 : ℝ))

/-- Expected occupancy count `n̄_u` under `physicalInterchangeMeasure lam (b i) (τ i) (2^{d i})`. -/
def factoryMeanCount (lam : ℝ) {c : ℝ} (b τ : ℕ → ℝ) (d k : ℕ → ℕ) (i : ℕ)
    (u : Fin (2 ^ k i) × Fin (slotsAt c (2 ^ d i) (2 ^ k i))) : ℝ :=
  interchangeMeanCount (Nat.pow_pos (by norm_num) : 0 < 2 ^ k i)
    (slotsAt_pos (c := c) (D := 2 ^ d i) (J₀ := 2 ^ k i) (Nat.pow_pos (by norm_num)))
    (physicalInterchangeMeasure lam (b i) (τ i) (2 ^ d i)) u

theorem factoryHaarTol_nonneg (d : ℕ → ℕ) (i : ℕ) : 0 ≤ factoryHaarTol d i :=
  Real.rpow_nonneg (Nat.cast_nonneg _) _

theorem factoryOccTol_nonneg (d : ℕ → ℕ) (i : ℕ) : 0 ≤ factoryOccTol d i :=
  Real.rpow_nonneg (Nat.cast_nonneg _) _

theorem factoryHaarTol_tendsto_zero {d : ℕ → ℕ}
    (hd : Tendsto (fun i => (2 ^ d i : ℕ)) atTop atTop) :
    Tendsto (factoryHaarTol d) atTop (𝓝 0) := by
  have hD : Tendsto (fun i => ((2 ^ d i : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hd
  have hpow : Tendsto (fun i => ((2 ^ d i : ℕ) : ℝ) ^ (1 / 4 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp hD
  have hinv := hpow.inv_tendsto_atTop
  exact hinv.congr fun i => (Real.rpow_neg (Nat.cast_nonneg _) (1 / 4 : ℝ)).symm

theorem factoryHaarTol_eventually_le_half {d : ℕ → ℕ}
    (hd : Tendsto (fun i => (2 ^ d i : ℕ)) atTop atTop) :
    ∀ᶠ i in atTop, factoryHaarTol d i ≤ 1 / 2 :=
  (factoryHaarTol_tendsto_zero hd).eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))

/-- Subpower head-cell count estimate `log (J₀ * slotsAt c D J₀) ≤ (3/16) * log D`. -/
theorem log_cell_count_tight {c D J₀ : ℝ} (hc : 0 < c) (hd : 1 < D) (hn : 1 ≤ J₀)
    (h₀ : J₀ ≤ Real.log D) (hy : 1 ≤ Real.log (Real.log D))
    (hh : 96 * c ≤ Real.log (Real.log D))
    (hD : 128 * Real.log (Real.log D) ≤ Real.log D)
    (hD32 : 32 ≤ Real.log D) :
    Real.log (J₀ * Joint.head c D J₀) ≤ Real.log D * (3 / 16) := by
  let y := Real.log (Real.log D)
  have he : 0 < y := lt_of_lt_of_le zero_lt_one hy
  have ht : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ht' : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hp := Real.log_pos hd
  have hj : 0 < J₀ := lt_of_lt_of_le zero_lt_one hn
  have hc_le : c ≤ Real.log D / 12288 := by
    have hcy : c ≤ y / 96 := by linarith
    have hyD : y ≤ Real.log D / 128 := by linarith
    linarith
  have h₁ : c * (12 * Real.log D / y) ≤ Real.log D / 8 := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ he).mpr
    nlinarith only [mul_le_mul_of_nonneg_right hh hp.le,
      show y = Real.log (Real.log D) from rfl,
      show y * Real.log D = Real.log (Real.log D) * Real.log D from rfl]
  have h₂ := mul_le_mul_of_nonneg_left (Nat.ceil_lt_add_one
    (by positivity : 0 ≤ 12 * Real.log D / y)).le hc.le
  let r := c * (⌈12 * Real.log D / y⌉₊ : ℝ)
  have h₃ := mul_le_mul_of_nonneg_right
    (Nat.ceil_lt_add_one (by unfold r; positivity : 0 ≤ r / Real.log 2)).le ht.le
  rw [add_mul, div_mul_cancel₀ _ ht.ne', one_mul] at h₃
  have hp' : 0 < Joint.head c D J₀ := lt_of_lt_of_le zero_lt_one (head_one hn)
  rw [Real.log_mul hj.ne' hp'.ne',
    Joint.head, Real.log_mul hj.ne' (by positivity), Real.log_pow]
  have hk := Real.log_le_log hj h₀
  unfold r y at *
  linarith

/-- Eventual deterministic Haar admission bound `(2 * Mbar + 3) * K_D * D^{-1/4} ≤ 1`. -/
theorem factoryHaarTol_eventually_admitted {c : ℝ} (hc : 0 < c) (Mbar : ℝ)
    {d k : ℕ → ℕ} (hd : Tendsto (fun i => (2 ^ d i : ℕ)) atTop atTop)
    (hk : ∀ᶠ i in atTop, (1 : ℝ) ≤ (2 ^ k i : ℕ) ∧ ((2 ^ k i : ℕ) : ℝ) ≤ Real.log (2 ^ d i)) :
    ∀ᶠ i in atTop,
      (2 * Mbar + 3) * (Fintype.card (Fin (2 ^ k i) × Fin (slotsAt c (2 ^ d i) (2 ^ k i))) : ℝ) *
        factoryHaarTol d i ≤ 1 := by
  have hD_real : Tendsto (fun i => ((2 ^ d i : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hd
  have hlogD : Tendsto (fun i => Real.log ((2 ^ d i : ℕ) : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp hD_real
  have hloglogD : Tendsto (fun i => Real.log (Real.log ((2 ^ d i : ℕ) : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlogD
  have hC_pos : 0 < 2 * max Mbar 0 + 3 := by positivity
  have h_log_sqrt : ∀ y : ℝ, 0 < y → Real.log y ≤ 2 * Real.sqrt y := fun y hy => by
    have hs : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy
    have hl : Real.log y = 2 * Real.log (Real.sqrt y) := by
      calc Real.log y = Real.log ((Real.sqrt y) ^ 2) := by rw [Real.sq_sqrt hy.le]
        _ = 2 * Real.log (Real.sqrt y) := Real.log_pow (Real.sqrt y) 2
    have hsub := Real.log_le_sub_one_of_pos hs
    linarith
  have h_inv_exp : Tendsto (fun i => (2 * max Mbar 0 + 3) *
      Real.exp (-(1 / 16 : ℝ) * Real.log ((2 ^ d i : ℕ) : ℝ))) atTop (𝓝 0) := by
    have hneg : Tendsto (fun i => -(1 / 16 : ℝ) * Real.log ((2 ^ d i : ℕ) : ℝ)) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (by norm_num : -(1 / 16 : ℝ) < 0) hlogD
    simpa [mul_zero] using (Real.tendsto_exp_atBot.comp hneg).const_mul (2 * max Mbar 0 + 3)
  filter_upwards [hk,
    hD_real.eventually (eventually_ge_atTop (2 : ℝ)),
    hlogD.eventually (eventually_ge_atTop (65536 : ℝ)),
    hloglogD.eventually (eventually_ge_atTop (max 1 (96 * c))),
    h_inv_exp.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1))] with
    i hki hD2 hlogbig hybig hexp
  have hD1 : (1 : ℝ) < ((2 ^ d i : ℕ) : ℝ) := by linarith
  have hD0 : (0 : ℝ) < ((2 ^ d i : ℕ) : ℝ) := by linarith
  have hlog_pos : (0 : ℝ) < Real.log ((2 ^ d i : ℕ) : ℝ) := by linarith
  have h128 : 128 * Real.log (Real.log ((2 ^ d i : ℕ) : ℝ)) ≤ Real.log ((2 ^ d i : ℕ) : ℝ) := by
    have hls := h_log_sqrt (Real.log ((2 ^ d i : ℕ) : ℝ)) hlog_pos
    have hsq : Real.sqrt (Real.log ((2 ^ d i : ℕ) : ℝ)) ≤ Real.log ((2 ^ d i : ℕ) : ℝ) / 256 := by
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 256)]
      nlinarith [Real.sq_sqrt hlog_pos.le]
    linarith
  have hy1 : 1 ≤ Real.log (Real.log ((2 ^ d i : ℕ) : ℝ)) := (le_max_left _ _).trans hybig
  have h96 : 96 * c ≤ Real.log (Real.log ((2 ^ d i : ℕ) : ℝ)) := (le_max_right _ _).trans hybig
  have htight := log_cell_count_tight hc hD1 hki.1 (by simpa using hki.2) hy1 h96 h128
    (by linarith)
  have hcard_eq : (Fintype.card (Fin (2 ^ k i) × Fin (slotsAt c (2 ^ d i) (2 ^ k i))) : ℝ) =
      ((2 ^ k i : ℕ) : ℝ) * Joint.head c ((2 ^ d i : ℕ) : ℝ) ((2 ^ k i : ℕ) : ℝ) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, slotsAt, Joint.head]
    push_cast
    rfl
  have hcard_pos : 0 < (Fintype.card (Fin (2 ^ k i) × Fin (slotsAt c (2 ^ d i) (2 ^ k i))) : ℝ) := by
    rw [hcard_eq]
    have hj : (0 : ℝ) < ((2 ^ k i : ℕ) : ℝ) := by linarith [hki.1]
    have hh_pos : 0 < Joint.head c ((2 ^ d i : ℕ) : ℝ) ((2 ^ k i : ℕ) : ℝ) :=
      lt_of_lt_of_le zero_lt_one (head_one hki.1)
    positivity
  have htol_eq : factoryHaarTol d i = Real.exp (-(1 / 4 : ℝ) * Real.log ((2 ^ d i : ℕ) : ℝ)) := by
    rw [factoryHaarTol, Real.rpow_def_of_pos hD0]
    congr 1; ring
  have hprod_le : (Fintype.card (Fin (2 ^ k i) × Fin (slotsAt c (2 ^ d i) (2 ^ k i))) : ℝ) *
      factoryHaarTol d i ≤ Real.exp (-(1 / 16 : ℝ) * Real.log ((2 ^ d i : ℕ) : ℝ)) := by
    rw [← Real.exp_log hcard_pos, htol_eq, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    rw [← hcard_eq] at htight
    linarith
  have h2M : 2 * Mbar + 3 ≤ 2 * max Mbar 0 + 3 := by linarith [le_max_left Mbar 0]
  have hnn : 0 ≤ (Fintype.card (Fin (2 ^ k i) × Fin (slotsAt c (2 ^ d i) (2 ^ k i))) : ℝ) *
      factoryHaarTol d i := mul_nonneg hcard_pos.le (factoryHaarTol_nonneg d i)
  calc (2 * Mbar + 3) * (Fintype.card (Fin (2 ^ k i) × Fin (slotsAt c (2 ^ d i) (2 ^ k i))) : ℝ) *
        factoryHaarTol d i
      = (2 * Mbar + 3) * ((Fintype.card (Fin (2 ^ k i) × Fin (slotsAt c (2 ^ d i) (2 ^ k i))) : ℝ) *
          factoryHaarTol d i) := by ring
    _ ≤ (2 * max Mbar 0 + 3) *
        ((Fintype.card (Fin (2 ^ k i) × Fin (slotsAt c (2 ^ d i) (2 ^ k i))) : ℝ) *
          factoryHaarTol d i) := mul_le_mul_of_nonneg_right h2M hnn
    _ ≤ (2 * max Mbar 0 + 3) * Real.exp (-(1 / 16 : ℝ) * Real.log ((2 ^ d i : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left hprod_le hC_pos.le
    _ ≤ 1 := hexp

theorem factory_chartCore {lam c Mbar A_b Z_b : ℝ} (hc : 0 < c)
    (hA : 0 ≤ A_b) (hZ : 0 ≤ Z_b)
    {d k : ℕ → ℕ} (hd : Tendsto (fun i => (2 ^ d i : ℕ)) atTop atTop)
    (hd1 : ∀ i, 1 ≤ d i)
    (hk : ∀ᶠ i in atTop, (1 : ℝ) ≤ (2 ^ k i : ℕ) ∧ ((2 ^ k i : ℕ) : ℝ) ≤ Real.log (2 ^ d i))
    (L : ℕ → ℝ) (hL : ∀ i, 0 ≤ L i) (r : ∀ i, Fin (2 ^ d i) → Fin (2 ^ d i) → ℝ)
    (εH εOcc : ℕ → ℝ)
    (nBar : ∀ i, Fin (2 ^ k i) × Fin (slotsAt c (2 ^ d i) (2 ^ k i)) → ℝ)
    (κ : ∀ i, (Fin (2 ^ d i) → ℝ) → Fin (2 ^ d i) → Fin (2 ^ d i) → Fin (2 ^ d i) → Fin (2 ^ d i) → ℂ)
    (Q₀ : ∀ i, Matrix (Fin (2 ^ d i)) (Fin (2 ^ d i)) ℂ) :
    ∀ᶠ i in atTop, ∀ᵐ w ∂(factoryMeasure lam (2 ^ d i) (2 ^ k i) (L i) (r i)),
      chartCore
        (factorySlot (Nat.pow_pos (by norm_num) : 0 < 2 ^ k i)
          (slotsAt_pos (c := c) (D := 2 ^ d i) (J₀ := 2 ^ k i) (Nat.pow_pos (by norm_num))) w)
        (factoryMatrix lam (hJ₀ := (Nat.pow_pos (by norm_num) : 0 < 2 ^ k i))
          (hJ := slotsAt_pos (c := c) (D := 2 ^ d i) (J₀ := 2 ^ k i) (Nat.pow_pos (by norm_num)))
          Mbar (εH i) (εOcc i) A_b Z_b (nBar i) (κ i) (Q₀ i) w)
        (slotsAt c (2 ^ d i) (2 ^ k i))
        ((factoryNormCeil Mbar A_b Z_b) ^ 2) := by
  have hdvd := dyadic_stages_dvd hc hd hk
  filter_upwards [hdvd] with i hi
  rcases hi with ⟨hjpos, hJ₀D, hJD, _⟩
  have hX : ∀ᵐ w ∂(factoryMeasure lam (2 ^ d i) (2 ^ k i) (L i) (r i)), order lam w.1 :=
    (factoryRaw_measurePreserving lam (hL i) (r i)).quasiMeasurePreserving.ae
      (WallInverse.inside lam (2 ^ d i))
  filter_upwards [hX] with w hw
  exact factoryMatrixPerm_chartCore lam (hd1 i) (Nat.pow_pos (by norm_num) : 0 < 2 ^ k i)
    (slotsAt_pos (c := c) (D := 2 ^ d i) (J₀ := 2 ^ k i) (Nat.pow_pos (by norm_num)))
    hJ₀D hJD Mbar (εH i) (εOcc i) A_b Z_b hA hZ (nBar i) (κ i) (Q₀ i) w.2.2 hw w.2.1

theorem factory_physical_chartCore {lam c Mbar A_b Z_b : ℝ} (hc : 0 < c)
    (hA : 0 ≤ A_b) (hZ : 0 ≤ Z_b)
    {d k : ℕ → ℕ} (hd : Tendsto (fun i => (2 ^ d i : ℕ)) atTop atTop)
    (hd1 : ∀ i, 1 ≤ d i)
    (hk : ∀ᶠ i in atTop, (1 : ℝ) ≤ (2 ^ k i : ℕ) ∧ ((2 ^ k i : ℕ) : ℝ) ≤ Real.log (2 ^ d i))
    (b τ : ℕ → ℝ)
    (κ : ∀ i, (Fin (2 ^ d i) → ℝ) → Fin (2 ^ d i) → Fin (2 ^ d i) → Fin (2 ^ d i) → Fin (2 ^ d i) → ℂ)
    (Q₀ : ∀ i, Matrix (Fin (2 ^ d i)) (Fin (2 ^ d i)) ℂ) :
    ∀ᶠ i in atTop, ∀ᵐ w ∂(factoryMeasure lam (2 ^ d i) (2 ^ k i)
        (physicalInterchangeRate (τ i) (physicalSwapRates lam (b i) (2 ^ d i)))
        (physicalSwapRates lam (b i) (2 ^ d i))),
      chartCore
        (factorySlot (Nat.pow_pos (by norm_num) : 0 < 2 ^ k i)
          (slotsAt_pos (c := c) (D := 2 ^ d i) (J₀ := 2 ^ k i) (Nat.pow_pos (by norm_num))) w)
        (factoryMatrix lam (hJ₀ := (Nat.pow_pos (by norm_num) : 0 < 2 ^ k i))
          (hJ := slotsAt_pos (c := c) (D := 2 ^ d i) (J₀ := 2 ^ k i) (Nat.pow_pos (by norm_num)))
          Mbar (factoryHaarTol d i) (factoryOccTol d i) A_b Z_b
          (factoryMeanCount lam (c := c) b τ d k i) (κ i) (Q₀ i) w)
        (slotsAt c (2 ^ d i) (2 ^ k i))
        ((factoryNormCeil Mbar A_b Z_b) ^ 2) :=
  factory_chartCore hc hA hZ hd hd1 hk _
    (fun i => physicalInterchangeRate_nonneg (τ i) _) _
    (factoryHaarTol d) (factoryOccTol d) (factoryMeanCount lam b τ d k) κ Q₀

theorem factory_gram_width_return {lam b₀ c Mbar A_b Z_b : ℝ}
    (hl : 0 < lam) (h₀ : 0 < b₀) (hc : 0 < c) (hA : 0 ≤ A_b) (hZ : 0 ≤ Z_b)
    (bey : BeyTheorem24)
    (p : Tags) (hΦ : 0 < p.Φ) (hΩ : 0 < p.Ω)
    (h₁ : ContDiff ℝ 2 p.χ₁) (h₂ : ContDiff ℝ 2 p.χ₂)
    {N : Type*} [MeasurableSpace N] (w : Kernel ℝ N) (l : N → ℕ → ℝ)
    (nc : ResCollarSpec b₀ N l)
    (hm : Measurable l)
    (hvol : ∀ L, b₀ ≤ L → w L univ = ENNReal.ofReal (wpVolume L))
    (hg : ∀ L, b₀ ≤ L → ∀ᵐ X ∂w L, (∀ i, b₀ ≤ l X i) → marked b₀ L (l X))
    {d k : ℕ → ℕ} (hd : Tendsto (fun i => (2 ^ d i : ℕ)) atTop atTop)
    (hd1 : ∀ i, 1 ≤ d i)
    (hk : ∀ᶠ i in atTop, (1 : ℝ) ≤ (2 ^ k i : ℕ) ∧ ((2 ^ k i : ℕ) : ℝ) ≤ Real.log (2 ^ d i))
    (b τ εH εOcc : ℕ → ℝ)
    (nBar : ∀ i, Fin (2 ^ k i) × Fin (slotsAt c (2 ^ d i) (2 ^ k i)) → ℝ)
    (κ : ∀ i, (Fin (2 ^ d i) → ℝ) → Fin (2 ^ d i) → Fin (2 ^ d i) → Fin (2 ^ d i) → Fin (2 ^ d i) → ℂ)
    (hκ : ∀ i a b c e, Measurable fun X => κ i X a b c e)
    (Q₀ : ∀ i, Matrix (Fin (2 ^ d i)) (Fin (2 ^ d i)) ℂ) :
    let D := fun i => 2 ^ d i
    let J₀ := fun i => 2 ^ k i
    let μ := fun i => factoryMeasure lam (D i) (J₀ i)
      (physicalInterchangeRate (τ i) (physicalSwapRates lam (b i) (D i)))
      (physicalSwapRates lam (b i) (D i))
    let raw := fun i => factoryRaw (D := D i) (J₀ := J₀ i)
    let slot := fun i => factorySlot (D := D i) (hJ₀ := (Nat.pow_pos (by norm_num) : 0 < J₀ i))
      (hJ := slotsAt_pos (c := c) (D := D i) (J₀ := J₀ i) (Nat.pow_pos (by norm_num)))
    let q0 := fun i => factoryMatrix lam (d := d i) (hJ₀ := (Nat.pow_pos (by norm_num) : 0 < J₀ i))
      (hJ := slotsAt_pos (c := c) (D := D i) (J₀ := J₀ i) (Nat.pow_pos (by norm_num)))
      Mbar (εH i) (εOcc i) A_b Z_b (nBar i) (κ i) (Q₀ i)
    Tendsto (fun i => (D i : ℝ) *
      (avgFirst hl h₀ p (physicalSourcePoly lam b₀ hl w l nc) (μ i)
          (torusSpectrum hl b₀ (wpProfile w l b₀) (D i)) (raw i) (slot i) (q0 i) -
        leadingOne hl p)) atTop (𝓝 0) ∧
    Tendsto (fun i => (D i : ℝ) *
      (avgSecond hl h₀ p (physicalSourcePoly lam b₀ hl w l nc) (μ i)
          (torusSpectrum hl b₀ (wpProfile w l b₀) (D i)) (raw i) (slot i) (q0 i) -
        leadingTwo hl p) -
      avgTrace p (μ i) (torusSpectrum hl b₀ (wpProfile w l b₀) (D i)) lam
        (raw i) (slot i) (q0 i)) atTop (𝓝 0) ∧
    (∃ B : ℝ, ∀ᶠ i in atTop,
      |avgTrace p (μ i) (torusSpectrum hl b₀ (wpProfile w l b₀) (D i)) lam
          (raw i) (slot i) (q0 i) / (D i : ℝ)| ≤ B) ∧
    (∀ᶠ i in atTop, ∀ᵐ X ∂law lam (D i),
      StrictMono (torusSpectrum hl b₀ (wpProfile w l b₀) (D i) X) ∧
      ∀ n, |torusSpectrum hl b₀ (wpProfile w l b₀) (D i) X n| ≤ chamber lam) := by
  intro D J₀ μ raw slot q0
  have hd2 : ∀ i, 2 ≤ D i := fun i => by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ d i := Nat.pow_le_pow_right (by norm_num) (hd1 i)
  haveI : ∀ i, IsProbabilityMeasure (μ i) := fun i =>
    factoryMeasure_isProbability hl (hd2 i) (physicalInterchangeRate_nonneg (τ i) _) _
  have hst : Stages c D J₀ (fun i => slotsAt c (D i) (J₀ i)) (fun i => CellsAt c (D i) (J₀ i)) :=
    actual_stages c (by
      filter_upwards [hk] with i hi
      exact ⟨hi.1, by simpa only [D, J₀, Nat.cast_pow, Nat.cast_ofNat] using hi.2⟩)
  have hraw : ∀ i, MeasurePreserving (raw i) (μ i) (law lam (D i)) := fun i =>
    factoryRaw_measurePreserving lam (physicalInterchangeRate_nonneg (τ i) _) _
  have hs : ∀ i, Measurable (slot i) := fun i =>
    factorySlot_measurable (Nat.pow_pos (by norm_num) : 0 < J₀ i)
      (slotsAt_pos (c := c) (D := D i) (J₀ := J₀ i) (Nat.pow_pos (by norm_num)))
  have hq : ∀ i, Measurable (q0 i) := fun i =>
    factoryMatrix_measurable lam (Nat.pow_pos (by norm_num) : 0 < J₀ i)
      (slotsAt_pos (c := c) (D := D i) (J₀ := J₀ i) (Nat.pow_pos (by norm_num)))
      Mbar (εH i) (εOcc i) A_b Z_b (nBar i) (hκ i) (Q₀ i)
  have hQ : ∀ᶠ i in atTop, ∀ᵐ x ∂μ i,
      chartCore (slot i x) (q0 i x) (slotsAt c (D i) (J₀ i)) ((factoryNormCeil Mbar A_b Z_b) ^ 2) :=
    factory_chartCore hc hA hZ hd hd1 hk _
      (fun i => physicalInterchangeRate_nonneg (τ i) _) _ εH εOcc nBar κ Q₀
  exact physical_gram_width_return hl h₀ hc bey p hΦ hΩ h₁ h₂ w l nc hm hvol hg
    hd hst μ raw hraw slot hs q0 hq hQ

/-- WIDTH return specialized to literal shrinking `factoryHaarTol`
(`D_i^{-1/4}`), literal shrinking `factoryOccTol` (`D_i^{-1/8}`), and `factoryMeanCount`. -/
theorem factory_physical_gram_width_return {lam b₀ c Mbar A_b Z_b : ℝ}
    (hl : 0 < lam) (h₀ : 0 < b₀) (hc : 0 < c) (hA : 0 ≤ A_b) (hZ : 0 ≤ Z_b)
    (bey : BeyTheorem24)
    (p : Tags) (hΦ : 0 < p.Φ) (hΩ : 0 < p.Ω)
    (h₁ : ContDiff ℝ 2 p.χ₁) (h₂ : ContDiff ℝ 2 p.χ₂)
    {N : Type*} [MeasurableSpace N] (w : Kernel ℝ N) (l : N → ℕ → ℝ)
    (nc : ResCollarSpec b₀ N l)
    (hm : Measurable l)
    (hvol : ∀ L, b₀ ≤ L → w L univ = ENNReal.ofReal (wpVolume L))
    (hg : ∀ L, b₀ ≤ L → ∀ᵐ X ∂w L, (∀ i, b₀ ≤ l X i) → marked b₀ L (l X))
    {d k : ℕ → ℕ} (hd : Tendsto (fun i => (2 ^ d i : ℕ)) atTop atTop)
    (hd1 : ∀ i, 1 ≤ d i)
    (hk : ∀ᶠ i in atTop, (1 : ℝ) ≤ (2 ^ k i : ℕ) ∧ ((2 ^ k i : ℕ) : ℝ) ≤ Real.log (2 ^ d i))
    (b τ : ℕ → ℝ)
    (κ : ∀ i, (Fin (2 ^ d i) → ℝ) → Fin (2 ^ d i) → Fin (2 ^ d i) → Fin (2 ^ d i) → Fin (2 ^ d i) → ℂ)
    (hκ : ∀ i a b c e, Measurable fun X => κ i X a b c e)
    (Q₀ : ∀ i, Matrix (Fin (2 ^ d i)) (Fin (2 ^ d i)) ℂ) :
    let D := fun i => 2 ^ d i
    let J₀ := fun i => 2 ^ k i
    let μ := fun i => factoryMeasure lam (D i) (J₀ i)
      (physicalInterchangeRate (τ i) (physicalSwapRates lam (b i) (D i)))
      (physicalSwapRates lam (b i) (D i))
    let raw := fun i => factoryRaw (D := D i) (J₀ := J₀ i)
    let slot := fun i => factorySlot (D := D i) (hJ₀ := (Nat.pow_pos (by norm_num) : 0 < J₀ i))
      (hJ := slotsAt_pos (c := c) (D := D i) (J₀ := J₀ i) (Nat.pow_pos (by norm_num)))
    let q0 := fun i => factoryMatrix lam (d := d i) (hJ₀ := (Nat.pow_pos (by norm_num) : 0 < J₀ i))
      (hJ := slotsAt_pos (c := c) (D := D i) (J₀ := J₀ i) (Nat.pow_pos (by norm_num)))
      Mbar (factoryHaarTol d i) (factoryOccTol d i) A_b Z_b
      (factoryMeanCount lam (c := c) b τ d k i) (κ i) (Q₀ i)
    Tendsto (fun i => (D i : ℝ) *
      (avgFirst hl h₀ p (physicalSourcePoly lam b₀ hl w l nc) (μ i)
          (torusSpectrum hl b₀ (wpProfile w l b₀) (D i)) (raw i) (slot i) (q0 i) -
        leadingOne hl p)) atTop (𝓝 0) ∧
    Tendsto (fun i => (D i : ℝ) *
      (avgSecond hl h₀ p (physicalSourcePoly lam b₀ hl w l nc) (μ i)
          (torusSpectrum hl b₀ (wpProfile w l b₀) (D i)) (raw i) (slot i) (q0 i) -
        leadingTwo hl p) -
      avgTrace p (μ i) (torusSpectrum hl b₀ (wpProfile w l b₀) (D i)) lam
        (raw i) (slot i) (q0 i)) atTop (𝓝 0) ∧
    (∃ B : ℝ, ∀ᶠ i in atTop,
      |avgTrace p (μ i) (torusSpectrum hl b₀ (wpProfile w l b₀) (D i)) lam
          (raw i) (slot i) (q0 i) / (D i : ℝ)| ≤ B) ∧
    (∀ᶠ i in atTop, ∀ᵐ X ∂law lam (D i),
      StrictMono (torusSpectrum hl b₀ (wpProfile w l b₀) (D i) X) ∧
      ∀ n, |torusSpectrum hl b₀ (wpProfile w l b₀) (D i) X n| ≤ chamber lam) :=
  factory_gram_width_return hl h₀ hc hA hZ bey p hΦ hΩ h₁ h₂ w l nc hm hvol hg hd hd1 hk b τ
    (factoryHaarTol d) (factoryOccTol d) (factoryMeanCount lam b τ d k) κ hκ Q₀

theorem factory_gram_width_posterior {lam b₀ c Mbar A_b Z_b : ℝ}
    (hl : 0 < lam) (h₀ : 0 < b₀) (hc : 0 < c) (hA : 0 ≤ A_b) (hZ : 0 ≤ Z_b)
    (bey : BeyTheorem24)
    (p : Tags) (hΦ : 0 < p.Φ) (hΩ : 0 < p.Ω)
    (h₁ : ContDiff ℝ 2 p.χ₁) (h₂ : ContDiff ℝ 2 p.χ₂)
    (hA₀ : 0 < leadingOne hl p)
    {N : Type*} [MeasurableSpace N] (w : Kernel ℝ N) (l : N → ℕ → ℝ)
    (nc : ResCollarSpec b₀ N l)
    (hm : Measurable l)
    (hvol : ∀ L, b₀ ≤ L → w L univ = ENNReal.ofReal (wpVolume L))
    (hg : ∀ L, b₀ ≤ L → ∀ᵐ X ∂w L, (∀ i, b₀ ≤ l X i) → marked b₀ L (l X))
    {d k : ℕ → ℕ} (hd : Tendsto (fun i => (2 ^ d i : ℕ)) atTop atTop)
    (hd1 : ∀ i, 1 ≤ d i)
    (hk : ∀ᶠ i in atTop, (1 : ℝ) ≤ (2 ^ k i : ℕ) ∧ ((2 ^ k i : ℕ) : ℝ) ≤ Real.log (2 ^ d i))
    (b τ εH εOcc : ℕ → ℝ)
    (nBar : ∀ i, Fin (2 ^ k i) × Fin (slotsAt c (2 ^ d i) (2 ^ k i)) → ℝ)
    (κ : ∀ i, (Fin (2 ^ d i) → ℝ) → Fin (2 ^ d i) → Fin (2 ^ d i) → Fin (2 ^ d i) → Fin (2 ^ d i) → ℂ)
    (hκ : ∀ i a b c e, Measurable fun X => κ i X a b c e)
    (Q₀ : ∀ i, Matrix (Fin (2 ^ d i)) (Fin (2 ^ d i)) ℂ) :
    let D := fun i => 2 ^ d i
    let J₀ := fun i => 2 ^ k i
    let μ := fun i => factoryMeasure lam (D i) (J₀ i)
      (physicalInterchangeRate (τ i) (physicalSwapRates lam (b i) (D i)))
      (physicalSwapRates lam (b i) (D i))
    let raw := fun i => factoryRaw (D := D i) (J₀ := J₀ i)
    let slot := fun i => factorySlot (D := D i) (hJ₀ := (Nat.pow_pos (by norm_num) : 0 < J₀ i))
      (hJ := slotsAt_pos (c := c) (D := D i) (J₀ := J₀ i) (Nat.pow_pos (by norm_num)))
    let q0 := fun i => factoryMatrix lam (d := d i) (hJ₀ := (Nat.pow_pos (by norm_num) : 0 < J₀ i))
      (hJ := slotsAt_pos (c := c) (D := D i) (J₀ := J₀ i) (Nat.pow_pos (by norm_num)))
      Mbar (εH i) (εOcc i) A_b Z_b (nBar i) (κ i) (Q₀ i)
    (∀ᶠ i in atTop,
      0 < avgFirst hl h₀ p (physicalSourcePoly lam b₀ hl w l nc) (μ i)
        (torusSpectrum hl b₀ (wpProfile w l b₀) (D i)) (raw i) (slot i) (q0 i)) ∧
    Tendsto (fun i => (D i : ℝ) *
      (avgSecond hl h₀ p (physicalSourcePoly lam b₀ hl w l nc) (μ i)
          (torusSpectrum hl b₀ (wpProfile w l b₀) (D i)) (raw i) (slot i) (q0 i) /
        avgFirst hl h₀ p (physicalSourcePoly lam b₀ hl w l nc) (μ i)
          (torusSpectrum hl b₀ (wpProfile w l b₀) (D i)) (raw i) (slot i) (q0 i) -
        leadingTwo hl p / leadingOne hl p) -
      avgTrace p (μ i) (torusSpectrum hl b₀ (wpProfile w l b₀) (D i)) lam
          (raw i) (slot i) (q0 i) / leadingOne hl p) atTop (𝓝 0) := by
  intro D J₀ μ raw slot q0
  have hd2 : ∀ i, 2 ≤ D i := fun i => by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ d i := Nat.pow_le_pow_right (by norm_num) (hd1 i)
  haveI : ∀ i, IsProbabilityMeasure (μ i) := fun i =>
    factoryMeasure_isProbability hl (hd2 i) (physicalInterchangeRate_nonneg (τ i) _) _
  have hst : Stages c D J₀ (fun i => slotsAt c (D i) (J₀ i)) (fun i => CellsAt c (D i) (J₀ i)) :=
    actual_stages c (by
      filter_upwards [hk] with i hi
      exact ⟨hi.1, by simpa only [D, J₀, Nat.cast_pow, Nat.cast_ofNat] using hi.2⟩)
  have hraw : ∀ i, MeasurePreserving (raw i) (μ i) (law lam (D i)) := fun i =>
    factoryRaw_measurePreserving lam (physicalInterchangeRate_nonneg (τ i) _) _
  have hs : ∀ i, Measurable (slot i) := fun i =>
    factorySlot_measurable (Nat.pow_pos (by norm_num) : 0 < J₀ i)
      (slotsAt_pos (c := c) (D := D i) (J₀ := J₀ i) (Nat.pow_pos (by norm_num)))
  have hq : ∀ i, Measurable (q0 i) := fun i =>
    factoryMatrix_measurable lam (Nat.pow_pos (by norm_num) : 0 < J₀ i)
      (slotsAt_pos (c := c) (D := D i) (J₀ := J₀ i) (Nat.pow_pos (by norm_num)))
      Mbar (εH i) (εOcc i) A_b Z_b (nBar i) (hκ i) (Q₀ i)
  have hQ : ∀ᶠ i in atTop, ∀ᵐ x ∂μ i,
      chartCore (slot i x) (q0 i x) (slotsAt c (D i) (J₀ i)) ((factoryNormCeil Mbar A_b Z_b) ^ 2) :=
    factory_chartCore hc hA hZ hd hd1 hk _
      (fun i => physicalInterchangeRate_nonneg (τ i) _) _ εH εOcc nBar κ Q₀
  exact physical_gram_width_posterior hl h₀ hc bey p hΦ hΩ h₁ h₂ hA₀ w l nc hm hvol hg
    hd hst μ raw hraw slot hs q0 hq hQ

/-- Posterior WIDTH return specialized to literal shrinking
`factoryHaarTol` (`D_i^{-1/4}`), `factoryOccTol` (`D_i^{-1/8}`), and `factoryMeanCount`. -/
theorem factory_physical_gram_width_posterior {lam b₀ c Mbar A_b Z_b : ℝ}
    (hl : 0 < lam) (h₀ : 0 < b₀) (hc : 0 < c) (hA : 0 ≤ A_b) (hZ : 0 ≤ Z_b)
    (bey : BeyTheorem24)
    (p : Tags) (hΦ : 0 < p.Φ) (hΩ : 0 < p.Ω)
    (h₁ : ContDiff ℝ 2 p.χ₁) (h₂ : ContDiff ℝ 2 p.χ₂)
    (hA₀ : 0 < leadingOne hl p)
    {N : Type*} [MeasurableSpace N] (w : Kernel ℝ N) (l : N → ℕ → ℝ)
    (nc : ResCollarSpec b₀ N l)
    (hm : Measurable l)
    (hvol : ∀ L, b₀ ≤ L → w L univ = ENNReal.ofReal (wpVolume L))
    (hg : ∀ L, b₀ ≤ L → ∀ᵐ X ∂w L, (∀ i, b₀ ≤ l X i) → marked b₀ L (l X))
    {d k : ℕ → ℕ} (hd : Tendsto (fun i => (2 ^ d i : ℕ)) atTop atTop)
    (hd1 : ∀ i, 1 ≤ d i)
    (hk : ∀ᶠ i in atTop, (1 : ℝ) ≤ (2 ^ k i : ℕ) ∧ ((2 ^ k i : ℕ) : ℝ) ≤ Real.log (2 ^ d i))
    (b τ : ℕ → ℝ)
    (κ : ∀ i, (Fin (2 ^ d i) → ℝ) → Fin (2 ^ d i) → Fin (2 ^ d i) → Fin (2 ^ d i) → Fin (2 ^ d i) → ℂ)
    (hκ : ∀ i a b c e, Measurable fun X => κ i X a b c e)
    (Q₀ : ∀ i, Matrix (Fin (2 ^ d i)) (Fin (2 ^ d i)) ℂ) :
    let D := fun i => 2 ^ d i
    let J₀ := fun i => 2 ^ k i
    let μ := fun i => factoryMeasure lam (D i) (J₀ i)
      (physicalInterchangeRate (τ i) (physicalSwapRates lam (b i) (D i)))
      (physicalSwapRates lam (b i) (D i))
    let raw := fun i => factoryRaw (D := D i) (J₀ := J₀ i)
    let slot := fun i => factorySlot (D := D i) (hJ₀ := (Nat.pow_pos (by norm_num) : 0 < J₀ i))
      (hJ := slotsAt_pos (c := c) (D := D i) (J₀ := J₀ i) (Nat.pow_pos (by norm_num)))
    let q0 := fun i => factoryMatrix lam (d := d i) (hJ₀ := (Nat.pow_pos (by norm_num) : 0 < J₀ i))
      (hJ := slotsAt_pos (c := c) (D := D i) (J₀ := J₀ i) (Nat.pow_pos (by norm_num)))
      Mbar (factoryHaarTol d i) (factoryOccTol d i) A_b Z_b
      (factoryMeanCount lam (c := c) b τ d k i) (κ i) (Q₀ i)
    (∀ᶠ i in atTop,
      0 < avgFirst hl h₀ p (physicalSourcePoly lam b₀ hl w l nc) (μ i)
        (torusSpectrum hl b₀ (wpProfile w l b₀) (D i)) (raw i) (slot i) (q0 i)) ∧
    Tendsto (fun i => (D i : ℝ) *
      (avgSecond hl h₀ p (physicalSourcePoly lam b₀ hl w l nc) (μ i)
          (torusSpectrum hl b₀ (wpProfile w l b₀) (D i)) (raw i) (slot i) (q0 i) /
        avgFirst hl h₀ p (physicalSourcePoly lam b₀ hl w l nc) (μ i)
          (torusSpectrum hl b₀ (wpProfile w l b₀) (D i)) (raw i) (slot i) (q0 i) -
        leadingTwo hl p / leadingOne hl p) -
      avgTrace p (μ i) (torusSpectrum hl b₀ (wpProfile w l b₀) (D i)) lam
          (raw i) (slot i) (q0 i) / leadingOne hl p) atTop (𝓝 0) :=
  factory_gram_width_posterior hl h₀ hc hA hZ bey p hΦ hΩ h₁ h₂ hA₀ w l nc hm hvol hg hd hd1 hk b τ
    (factoryHaarTol d) (factoryOccTol d) (factoryMeanCount lam b τ d k) κ hκ Q₀

theorem factory_gram_width_posterior_const {lam b₀ c Mbar A_b Z_b Cχ : ℝ}
    (hl : 0 < lam) (h₀ : 0 < b₀) (hc : 0 < c) (hA : 0 ≤ A_b) (hZ : 0 ≤ Z_b)
    (bey : BeyTheorem24)
    (p : Tags) (hΦ : 0 < p.Φ) (hΩ : 0 < p.Ω)
    (h₁ : ContDiff ℝ 2 p.χ₁) (h₂ : ContDiff ℝ 2 p.χ₂)
    (hA₀ : 0 < leadingOne hl p)
    {N : Type*} [MeasurableSpace N] (w : Kernel ℝ N) (l : N → ℕ → ℝ)
    (nc : ResCollarSpec b₀ N l)
    (hm : Measurable l)
    (hvol : ∀ L, b₀ ≤ L → w L univ = ENNReal.ofReal (wpVolume L))
    (hg : ∀ L, b₀ ≤ L → ∀ᵐ X ∂w L, (∀ i, b₀ ≤ l X i) → marked b₀ L (l X))
    {d k : ℕ → ℕ} (hd : Tendsto (fun i => (2 ^ d i : ℕ)) atTop atTop)
    (hd1 : ∀ i, 1 ≤ d i)
    (hk : ∀ᶠ i in atTop, (1 : ℝ) ≤ (2 ^ k i : ℕ) ∧ ((2 ^ k i : ℕ) : ℝ) ≤ Real.log (2 ^ d i))
    (b τ εH εOcc : ℕ → ℝ)
    (nBar : ∀ i, Fin (2 ^ k i) × Fin (slotsAt c (2 ^ d i) (2 ^ k i)) → ℝ)
    (κ : ∀ i, (Fin (2 ^ d i) → ℝ) → Fin (2 ^ d i) → Fin (2 ^ d i) → Fin (2 ^ d i) → Fin (2 ^ d i) → ℂ)
    (hκ : ∀ i a b c e, Measurable fun X => κ i X a b c e)
    (Q₀ : ∀ i, Matrix (Fin (2 ^ d i)) (Fin (2 ^ d i)) ℂ)
    (hT : Tendsto (fun i =>
      avgTrace p
        (factoryMeasure lam (2 ^ d i) (2 ^ k i)
          (physicalInterchangeRate (τ i) (physicalSwapRates lam (b i) (2 ^ d i)))
          (physicalSwapRates lam (b i) (2 ^ d i)))
        (torusSpectrum hl b₀ (wpProfile w l b₀) (2 ^ d i)) lam
        (factoryRaw (D := 2 ^ d i) (J₀ := 2 ^ k i))
        (factorySlot (D := 2 ^ d i) (hJ₀ := (Nat.pow_pos (by norm_num) : 0 < 2 ^ k i))
          (hJ := slotsAt_pos (c := c) (D := 2 ^ d i) (J₀ := 2 ^ k i) (Nat.pow_pos (by norm_num))))
        (factoryMatrix lam (d := d i) (hJ₀ := (Nat.pow_pos (by norm_num) : 0 < 2 ^ k i))
          (hJ := slotsAt_pos (c := c) (D := 2 ^ d i) (J₀ := 2 ^ k i) (Nat.pow_pos (by norm_num)))
          Mbar (εH i) (εOcc i) A_b Z_b (nBar i) (κ i) (Q₀ i)))
      atTop (𝓝 Cχ)) :
    let D := fun i => 2 ^ d i
    let J₀ := fun i => 2 ^ k i
    let μ := fun i => factoryMeasure lam (D i) (J₀ i)
      (physicalInterchangeRate (τ i) (physicalSwapRates lam (b i) (D i)))
      (physicalSwapRates lam (b i) (D i))
    let raw := fun i => factoryRaw (D := D i) (J₀ := J₀ i)
    let slot := fun i => factorySlot (D := D i) (hJ₀ := (Nat.pow_pos (by norm_num) : 0 < J₀ i))
      (hJ := slotsAt_pos (c := c) (D := D i) (J₀ := J₀ i) (Nat.pow_pos (by norm_num)))
    let q0 := fun i => factoryMatrix lam (d := d i) (hJ₀ := (Nat.pow_pos (by norm_num) : 0 < J₀ i))
      (hJ := slotsAt_pos (c := c) (D := D i) (J₀ := J₀ i) (Nat.pow_pos (by norm_num)))
      Mbar (εH i) (εOcc i) A_b Z_b (nBar i) (κ i) (Q₀ i)
    (∀ᶠ i in atTop,
      0 < avgFirst hl h₀ p (physicalSourcePoly lam b₀ hl w l nc) (μ i)
        (torusSpectrum hl b₀ (wpProfile w l b₀) (D i)) (raw i) (slot i) (q0 i)) ∧
    Tendsto (fun i => (D i : ℝ) *
      (avgSecond hl h₀ p (physicalSourcePoly lam b₀ hl w l nc) (μ i)
          (torusSpectrum hl b₀ (wpProfile w l b₀) (D i)) (raw i) (slot i) (q0 i) /
        avgFirst hl h₀ p (physicalSourcePoly lam b₀ hl w l nc) (μ i)
          (torusSpectrum hl b₀ (wpProfile w l b₀) (D i)) (raw i) (slot i) (q0 i) -
        leadingTwo hl p / leadingOne hl p)) atTop (𝓝 (Cχ / leadingOne hl p)) := by
  intro D J₀ μ raw slot q0
  have hd2 : ∀ i, 2 ≤ D i := fun i => by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ d i := Nat.pow_le_pow_right (by norm_num) (hd1 i)
  haveI : ∀ i, IsProbabilityMeasure (μ i) := fun i =>
    factoryMeasure_isProbability hl (hd2 i) (physicalInterchangeRate_nonneg (τ i) _) _
  have hst : Stages c D J₀ (fun i => slotsAt c (D i) (J₀ i)) (fun i => CellsAt c (D i) (J₀ i)) :=
    actual_stages c (by
      filter_upwards [hk] with i hi
      exact ⟨hi.1, by simpa only [D, J₀, Nat.cast_pow, Nat.cast_ofNat] using hi.2⟩)
  have hraw : ∀ i, MeasurePreserving (raw i) (μ i) (law lam (D i)) := fun i =>
    factoryRaw_measurePreserving lam (physicalInterchangeRate_nonneg (τ i) _) _
  have hs : ∀ i, Measurable (slot i) := fun i =>
    factorySlot_measurable (Nat.pow_pos (by norm_num) : 0 < J₀ i)
      (slotsAt_pos (c := c) (D := D i) (J₀ := J₀ i) (Nat.pow_pos (by norm_num)))
  have hq : ∀ i, Measurable (q0 i) := fun i =>
    factoryMatrix_measurable lam (Nat.pow_pos (by norm_num) : 0 < J₀ i)
      (slotsAt_pos (c := c) (D := D i) (J₀ := J₀ i) (Nat.pow_pos (by norm_num)))
      Mbar (εH i) (εOcc i) A_b Z_b (nBar i) (hκ i) (Q₀ i)
  have hQ : ∀ᶠ i in atTop, ∀ᵐ x ∂μ i,
      chartCore (slot i x) (q0 i x) (slotsAt c (D i) (J₀ i)) ((factoryNormCeil Mbar A_b Z_b) ^ 2) :=
    factory_chartCore hc hA hZ hd hd1 hk _
      (fun i => physicalInterchangeRate_nonneg (τ i) _) _ εH εOcc nBar κ Q₀
  exact physical_gram_width_posterior_const hl h₀ hc bey p hΦ hΩ h₁ h₂ hA₀ w l nc hm hvol hg
    hd hst μ raw hraw slot hs q0 hq hQ hT

/-- Constant-limit posterior WIDTH return specialized to
literal shrinking `factoryHaarTol` (`D_i^{-1/4}`), `factoryOccTol` (`D_i^{-1/8}`), and `factoryMeanCount`,
consuming the original `physicalSourcePoly` with the physical conditional final law. -/
theorem factory_physical_gram_width_posterior_const {lam b₀ c Mbar A_b Z_b Cχ : ℝ}
    (hl : 0 < lam) (h₀ : 0 < b₀) (hc : 0 < c) (hA : 0 ≤ A_b) (hZ : 0 ≤ Z_b)
    (bey : BeyTheorem24)
    (p : Tags) (hΦ : 0 < p.Φ) (hΩ : 0 < p.Ω)
    (h₁ : ContDiff ℝ 2 p.χ₁) (h₂ : ContDiff ℝ 2 p.χ₂)
    (hA₀ : 0 < leadingOne hl p)
    {N : Type*} [MeasurableSpace N] (w : Kernel ℝ N) (l : N → ℕ → ℝ)
    (nc : ResCollarSpec b₀ N l)
    (hm : Measurable l)
    (hvol : ∀ L, b₀ ≤ L → w L univ = ENNReal.ofReal (wpVolume L))
    (hg : ∀ L, b₀ ≤ L → ∀ᵐ X ∂w L, (∀ i, b₀ ≤ l X i) → marked b₀ L (l X))
    {d k : ℕ → ℕ} (hd : Tendsto (fun i => (2 ^ d i : ℕ)) atTop atTop)
    (hd1 : ∀ i, 1 ≤ d i)
    (hk : ∀ᶠ i in atTop, (1 : ℝ) ≤ (2 ^ k i : ℕ) ∧ ((2 ^ k i : ℕ) : ℝ) ≤ Real.log (2 ^ d i))
    (b τ : ℕ → ℝ)
    (κ : ∀ i, (Fin (2 ^ d i) → ℝ) → Fin (2 ^ d i) → Fin (2 ^ d i) → Fin (2 ^ d i) → Fin (2 ^ d i) → ℂ)
    (hκ : ∀ i a b c e, Measurable fun X => κ i X a b c e)
    (Q₀ : ∀ i, Matrix (Fin (2 ^ d i)) (Fin (2 ^ d i)) ℂ)
    (hT : Tendsto (fun i =>
      avgTrace p
        (factoryMeasure lam (2 ^ d i) (2 ^ k i)
          (physicalInterchangeRate (τ i) (physicalSwapRates lam (b i) (2 ^ d i)))
          (physicalSwapRates lam (b i) (2 ^ d i)))
        (torusSpectrum hl b₀ (wpProfile w l b₀) (2 ^ d i)) lam
        (factoryRaw (D := 2 ^ d i) (J₀ := 2 ^ k i))
        (factorySlot (D := 2 ^ d i) (hJ₀ := (Nat.pow_pos (by norm_num) : 0 < 2 ^ k i))
          (hJ := slotsAt_pos (c := c) (D := 2 ^ d i) (J₀ := 2 ^ k i) (Nat.pow_pos (by norm_num))))
        (factoryMatrix lam (d := d i) (hJ₀ := (Nat.pow_pos (by norm_num) : 0 < 2 ^ k i))
          (hJ := slotsAt_pos (c := c) (D := 2 ^ d i) (J₀ := 2 ^ k i) (Nat.pow_pos (by norm_num)))
          Mbar (factoryHaarTol d i) (factoryOccTol d i) A_b Z_b
          (factoryMeanCount lam (c := c) b τ d k i) (κ i) (Q₀ i)))
      atTop (𝓝 Cχ)) :
    let D := fun i => 2 ^ d i
    let J₀ := fun i => 2 ^ k i
    let μ := fun i => factoryMeasure lam (D i) (J₀ i)
      (physicalInterchangeRate (τ i) (physicalSwapRates lam (b i) (D i)))
      (physicalSwapRates lam (b i) (D i))
    let raw := fun i => factoryRaw (D := D i) (J₀ := J₀ i)
    let slot := fun i => factorySlot (D := D i) (hJ₀ := (Nat.pow_pos (by norm_num) : 0 < J₀ i))
      (hJ := slotsAt_pos (c := c) (D := D i) (J₀ := J₀ i) (Nat.pow_pos (by norm_num)))
    let q0 := fun i => factoryMatrix lam (d := d i) (hJ₀ := (Nat.pow_pos (by norm_num) : 0 < J₀ i))
      (hJ := slotsAt_pos (c := c) (D := D i) (J₀ := J₀ i) (Nat.pow_pos (by norm_num)))
      Mbar (factoryHaarTol d i) (factoryOccTol d i) A_b Z_b
      (factoryMeanCount lam (c := c) b τ d k i) (κ i) (Q₀ i)
    (∀ᶠ i in atTop,
      0 < avgFirst hl h₀ p (physicalSourcePoly lam b₀ hl w l nc) (μ i)
        (torusSpectrum hl b₀ (wpProfile w l b₀) (D i)) (raw i) (slot i) (q0 i)) ∧
    Tendsto (fun i => (D i : ℝ) *
      (avgSecond hl h₀ p (physicalSourcePoly lam b₀ hl w l nc) (μ i)
          (torusSpectrum hl b₀ (wpProfile w l b₀) (D i)) (raw i) (slot i) (q0 i) /
        avgFirst hl h₀ p (physicalSourcePoly lam b₀ hl w l nc) (μ i)
          (torusSpectrum hl b₀ (wpProfile w l b₀) (D i)) (raw i) (slot i) (q0 i) -
        leadingTwo hl p / leadingOne hl p)) atTop (𝓝 (Cχ / leadingOne hl p)) :=
  factory_gram_width_posterior_const hl h₀ hc hA hZ bey p hΦ hΩ h₁ h₂ hA₀ w l nc hm hvol hg hd hd1 hk b τ
    (factoryHaarTol d) (factoryOccTol d) (factoryMeanCount lam b τ d k) κ hκ Q₀ hT

end WidthReturn

section CenteredGramInterface

/-- Middle-space block Gram matrix `A_{vu} = Q_{vu} Q_{uv}`. -/
def middleGram {C : Type*} {E : C → Type*} [∀ u, Fintype (E u)]
    (Q : Matrix (Σ u, E u) (Σ u, E u) ℂ) (v u : C) : Matrix (E v) (E v) ℂ :=
  rows Q v u * rows Q u v

/-- Centered middle-space block Gram matrix `A^\circ_{vu} = A_{vu} - (n_u / D) I_v`. -/
def centeredMiddle {C : Type*} {E : C → Type*} [∀ u, Fintype (E u)] [∀ u, DecidableEq (E u)]
    (Q : Matrix (Σ u, E u) (Σ u, E u) ℂ) (D : ℝ) (v u : C) : Matrix (E v) (E v) ℂ :=
  middleGram Q v u - ((size (E u) / D : ℝ) : ℂ) • (1 : Matrix (E v) (E v) ℂ)

theorem middleGram_eq_gram {C : Type*} {E : C → Type*} [∀ u, Fintype (E u)]
    {Q : Matrix (Σ u, E u) (Σ u, E u) ℂ} (hQ : Q.IsHermitian) (v u : C) :
    middleGram Q v u = Joint.gram (rows Q v u) := by
  have hrow : rows Q u v = Matrix.conjTranspose (rows Q v u) := by
    ext j i
    have h := congrArg (fun M => M ⟨u, j⟩ ⟨v, i⟩) hQ.eq.symm
    simpa [rows, Matrix.conjTranspose_apply] using h
  rw [middleGram, hrow, Joint.gram]

theorem centeredMiddle_isHermitian {C : Type*} {E : C → Type*} [∀ u, Fintype (E u)]
    [∀ u, DecidableEq (E u)] {Q : Matrix (Σ u, E u) (Σ u, E u) ℂ} (hQ : Q.IsHermitian)
    (D : ℝ) (v u : C) :
    (centeredMiddle Q D v u).IsHermitian := by
  unfold centeredMiddle
  rw [middleGram_eq_gram hQ]
  have hG : (Joint.gram (rows Q v u)).IsHermitian := by
    unfold Joint.gram
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  refine Matrix.IsHermitian.sub hG ?_
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
    StarMul.star_mul, Complex.star_def, Complex.conj_ofReal]
  by_cases hij : j = i
  · subst hij; simp
  · have hij' : i ≠ j := fun h => hij h.symm
    simp [hij, hij']

theorem centeredMiddle_trace {C : Type*} [Fintype C] [DecidableEq C]
    {E : C → Type*} [∀ u, Fintype (E u)] [∀ u, DecidableEq (E u)] {D M : ℝ}
    {Q : Matrix (Σ u, E u) (Σ u, E u) ℂ} (hQ : Core Q D M)
    {v u : C} (jv : E v) (huv : u ≠ v) :
    (centeredMiddle Q D v u).trace = 0 := by
  unfold centeredMiddle
  rw [middleGram_eq_gram hQ.self_adjoint, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one,
    smul_eq_mul]
  have htr : (Joint.gram (rows Q v u)).trace = ((mass (rows Q v u) : ℝ) : ℂ) :=
    (mass_cast (rows Q v u)).symm
  have hmass : mass (rows Q v u) = size (E v) * size (E u) / D := by
    have hm := hQ.masses v jv u
    rw [if_neg huv, sub_zero] at hm
    exact hm
  have hcard : (Fintype.card (E v) : ℂ) = (size (E v) : ℂ) := by simp [size]
  rw [htr, hmass, hcard]
  push_cast
  ring

theorem centeredMiddle_cross_eq_cumulant {C : Type*} [Fintype C] [DecidableEq C]
    {E : C → Type*} [∀ u, Fintype (E u)] [∀ u, DecidableEq (E u)] {D M : ℝ}
    {Q : Matrix (Σ u, E u) (Σ u, E u) ℂ} (hQ : Core Q D M)
    {v u w : C} (jv : E v) (huv : u ≠ v) (hwv : w ≠ v) :
    ((centeredMiddle Q D v u * centeredMiddle Q D v w).trace).re = cumulant Q D v u w := by
  let au : ℂ := ((size (E u) / D : ℝ) : ℂ)
  let aw : ℂ := ((size (E w) / D : ℝ) : ℂ)
  let Gu := Joint.gram (rows Q v u)
  let Gw := Joint.gram (rows Q v w)
  have hAu : centeredMiddle Q D v u = Gu - au • (1 : Matrix (E v) (E v) ℂ) := by
    simp [centeredMiddle, middleGram_eq_gram hQ.self_adjoint, Gu, au]
  have hAw : centeredMiddle Q D v w = Gw - aw • (1 : Matrix (E v) (E v) ℂ) := by
    simp [centeredMiddle, middleGram_eq_gram hQ.self_adjoint, Gw, aw]
  have hmul : centeredMiddle Q D v u * centeredMiddle Q D v w =
      Gu * Gw - au • Gw - aw • Gu + (au * aw) • (1 : Matrix (E v) (E v) ℂ) := by
    rw [hAu, hAw, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    simp only [Matrix.one_mul, Matrix.mul_one]
    abel
  have hGu_tr : Gu.trace = ((size (E v) * size (E u) / D : ℝ) : ℂ) := by
    have hm := hQ.masses v jv u
    rw [if_neg huv, sub_zero] at hm
    rw [← hm, mass_cast]
  have hGw_tr : Gw.trace = ((size (E v) * size (E w) / D : ℝ) : ℂ) := by
    have hm := hQ.masses v jv w
    rw [if_neg hwv, sub_zero] at hm
    rw [← hm, mass_cast]
  have hcard : (Fintype.card (E v) : ℂ) = (size (E v) : ℂ) := by simp [size]
  have htr : (centeredMiddle Q D v u * centeredMiddle Q D v w).trace =
      (Gu * Gw).trace - ((size (E u) * size (E v) * size (E w) / D ^ 2 : ℝ) : ℂ) := by
    rw [hmul, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_smul,
      Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, hGu_tr, hGw_tr, hcard]
    dsimp only [au, aw]
    push_cast
    ring
  rw [htr, Complex.sub_re, Complex.ofReal_re]
  simp only [cumulant, cross, Gu, Gw]

/-- Concrete 2×2 non-descent witness: two pairs of positive Hermitian matrices
with identical individual traces `1` and zero centered traces can have distinct centered
cross-traces (`+1/2` vs `-1/2`). -/
theorem non_descent_centered_cross_witness :
    let A₁ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, 0]
    let B₁ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, 0]
    let A₂ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, 0]
    let B₂ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![0, 1]
    let c : ℂ := (1 / 2 : ℂ)
    A₁.trace = 1 ∧ B₁.trace = 1 ∧ A₂.trace = 1 ∧ B₂.trace = 1 ∧
    (A₁ - c • 1).trace = 0 ∧ (B₁ - c • 1).trace = 0 ∧
    (A₂ - c • 1).trace = 0 ∧ (B₂ - c • 1).trace = 0 ∧
    ((A₁ - c • 1) * (B₁ - c • 1)).trace = (1 / 2 : ℂ) ∧
    ((A₂ - c • 1) * (B₂ - c • 1)).trace = (-1 / 2 : ℂ) ∧
    ((A₁ - c • 1) * (B₁ - c • 1)).trace ≠ ((A₂ - c • 1) * (B₂ - c • 1)).trace := by
  dsimp only
  have htr1 : ((Matrix.diagonal (![(1 : ℂ), 0]) - (2⁻¹ : ℂ) • 1) *
      (Matrix.diagonal (![(1 : ℂ), 0]) - (2⁻¹ : ℂ) • 1)).trace = (2⁻¹ : ℂ) := by
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.sub_apply, Matrix.diagonal_apply,
      Fin.sum_univ_two]; norm_num
  have htr2 : ((Matrix.diagonal (![(1 : ℂ), 0]) - (2⁻¹ : ℂ) • 1) *
      (Matrix.diagonal (![(0 : ℂ), 1]) - (2⁻¹ : ℂ) • 1)).trace = (-1 / 2 : ℂ) := by
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.sub_apply, Matrix.diagonal_apply,
      Fin.sum_univ_two]; norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Matrix.trace_diagonal, Fin.sum_univ_two]
  · simp [Matrix.trace_diagonal, Fin.sum_univ_two]
  · simp [Matrix.trace_diagonal, Fin.sum_univ_two]
  · simp [Matrix.trace_diagonal, Fin.sum_univ_two]
  · simp [Matrix.trace_sub, Matrix.trace_diagonal, Matrix.trace_smul, Fin.sum_univ_two]
  · simp [Matrix.trace_sub, Matrix.trace_diagonal, Matrix.trace_smul, Fin.sum_univ_two]
  · simp [Matrix.trace_sub, Matrix.trace_diagonal, Matrix.trace_smul, Fin.sum_univ_two]
  · simp [Matrix.trace_sub, Matrix.trace_diagonal, Matrix.trace_smul, Fin.sum_univ_two]
  · simpa [one_div] using htr1
  · simpa [one_div] using htr2
  · simp only [one_div]; rw [htr1, htr2]; norm_num

end CenteredGramInterface

end SixBirdsBH.Replica.Gravitational.WallFactory