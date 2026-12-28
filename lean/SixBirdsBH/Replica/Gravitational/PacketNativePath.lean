import SixBirdsBH.Replica.Gravitational.PacketSpreadSource

/-!
# Admissible Coupled Native-Wall Path and Unscaled Packet Laplace Transform

Constructs the explicit coupled native-wall path `(q_n, M_n)` for any fixed finite
intensity `κ > 0` without rate inversion or special rounding:
  `ℓ_n = 1 / (n + 1)`, `q_n = exp(-ℓ_n)`,
  `b_n = 2 ℓ_n (q_n; q_n)_∞³ (1 - q_n)²`,
  `M_n = ⌈κ / b_n⌉₊`,
proving `q_n → 1`, `M_n → ∞`, and `nativeIntensity q_n M_n → κ` while preserving
the factor `2`, the original hard wall `wall q_n`, and the physical energy map
`physicalEnergy q_n`.

Also establishes the exact inverse `physicalCoord` of `physicalEnergy`, shows
`physicalCoord q '' Icc 1 2 ⊆ wall q` whenever `-log q ≤ 1`, and records the exact
unscaled (`κ = 1`) raw packet Laplace transform identity via
`CanonicalPacketTilt.native_wall_packet_transform`.
-/

noncomputable section

namespace SixBirdsBH.Replica.Gravitational.PacketNative

open Matrix MeasureTheory Set Filter Real
open SixBirdsBH.Replica.Gravitational
open SixBirdsBH.Replica.Gravitational.PacketSpread
open SixBirdsBH.Replica.Gravitational.CanonicalPacketFrame
open SixBirdsBH.Replica.Gravitational.CanonicalPacketTilt
open SixBirdsBH.Replica.Gravitational.BohrThermalEmissionContinuumReturn
open scoped ENNReal Topology Matrix BigOperators

set_option maxHeartbeats 1000000

/-! ### Section 1: Explicit Coupled Path `(q_n, M_n)` -/

/-- Sequence of spacing parameters `ℓ_n = 1 / (n + 1)`. -/
def nativeEll (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

theorem nativeEll_pos (n : ℕ) : 0 < nativeEll n := by
  unfold nativeEll; positivity

theorem nativeEll_le_one (n : ℕ) : nativeEll n ≤ 1 := by
  unfold nativeEll
  rw [div_le_one (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
  linarith [Nat.cast_nonneg (α := ℝ) n]

theorem nativeEll_tendsto_zero : Tendsto nativeEll atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)) atTop atTop :=
    tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop
  exact (tendsto_inv_atTop_zero.comp h1).congr fun n => by simp [nativeEll, one_div]

/-- Coupled deformation parameters `q_n = exp(-ℓ_n) ∈ (0, 1)`. -/
def nativeQ (n : ℕ) : ℝ := Real.exp (-nativeEll n)

theorem nativeQ_pos (n : ℕ) : 0 < nativeQ n := Real.exp_pos _

theorem nativeQ_lt_one (n : ℕ) : nativeQ n < 1 :=
  Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (nativeEll_pos n))

theorem neg_log_nativeQ (n : ℕ) : -Real.log (nativeQ n) = nativeEll n := by
  unfold nativeQ; rw [Real.log_exp, neg_neg]

theorem nativeQ_tendsto_one : Tendsto nativeQ atTop (𝓝 1) := by
  have h0 : Tendsto (fun n => -nativeEll n) atTop (𝓝 0) := by
    simpa using nativeEll_tendsto_zero.neg
  simpa [nativeQ, Real.exp_zero] using (Real.continuous_exp.tendsto 0).comp h0

/-- Per-particle intensity step `b_n = 2 ℓ_n (q_n; q_n)_∞³ (1 - q_n)²`. -/
def nativeUnitIntensity (n : ℕ) : ℝ :=
  2 * nativeEll n * (canonicalHeatPochhammer (nativeEll n)) ^ 3 * (1 - nativeQ n) ^ 2

theorem nativeUnitIntensity_pos (n : ℕ) : 0 < nativeUnitIntensity n := by
  have hℓ := nativeEll_pos n
  have hp := (canonical_heat_pochhammer_range (nativeEll n) hℓ).1
  have hq : 0 < 1 - nativeQ n := sub_pos.mpr (nativeQ_lt_one n)
  unfold nativeUnitIntensity; positivity

theorem nativeUnitIntensity_le (n : ℕ) : nativeUnitIntensity n ≤ 2 * nativeEll n := by
  have hℓ := nativeEll_pos n
  have hp := canonical_heat_pochhammer_range (nativeEll n) hℓ
  have hq0 := nativeQ_pos n
  have hq1 := nativeQ_lt_one n
  have hp3 : (canonicalHeatPochhammer (nativeEll n)) ^ 3 ≤ 1 := pow_le_one₀ hp.1.le hp.2
  have hq2 : (1 - nativeQ n) ^ 2 ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  unfold nativeUnitIntensity
  calc 2 * nativeEll n * (canonicalHeatPochhammer (nativeEll n)) ^ 3 * (1 - nativeQ n) ^ 2
      ≤ 2 * nativeEll n * 1 * 1 := by gcongr
    _ = 2 * nativeEll n := by ring

theorem nativeUnitIntensity_tendsto_zero : Tendsto nativeUnitIntensity atTop (𝓝 0) :=
  squeeze_zero (fun n => (nativeUnitIntensity_pos n).le) nativeUnitIntensity_le
    (by simpa [mul_zero] using nativeEll_tendsto_zero.const_mul 2)

/-- Coupled particle count `M_n = ⌈κ / b_n⌉₊`. -/
def nativeM (κ : ℝ) (n : ℕ) : ℕ := Nat.ceil (κ / nativeUnitIntensity n)

theorem nativeM_pos {κ : ℝ} (hκ : 0 < κ) (n : ℕ) : 0 < nativeM κ n :=
  Nat.ceil_pos.mpr (div_pos hκ (nativeUnitIntensity_pos n))

/-- Explicit coupled native-wall `Gas` sequence at target finite intensity `κ > 0`. -/
def nativeGas (κ : ℝ) (hκ : 0 < κ) (n : ℕ) : Gas where
  q := nativeQ n
  M := nativeM κ n
  h0 := nativeQ_pos n
  h1 := nativeQ_lt_one n
  hm := nativeM_pos hκ n

theorem nativeGas_intensity_eq {κ : ℝ} (hκ : 0 < κ) (n : ℕ) :
    nativeIntensity (nativeGas κ hκ n).q (nativeGas κ hκ n).M =
      (nativeM κ n : ℝ) * nativeUnitIntensity n := by
  unfold nativeGas nativeIntensity nativeUnitIntensity
  dsimp only
  rw [neg_log_nativeQ n]
  ring

theorem nativeGas_intensity_bounds {κ : ℝ} (hκ : 0 < κ) (n : ℕ) :
    κ ≤ nativeIntensity (nativeGas κ hκ n).q (nativeGas κ hκ n).M ∧
    nativeIntensity (nativeGas κ hκ n).q (nativeGas κ hκ n).M < κ + nativeUnitIntensity n := by
  rw [nativeGas_intensity_eq hκ n]
  have hb := nativeUnitIntensity_pos n
  have h1 : κ / nativeUnitIntensity n ≤ (nativeM κ n : ℝ) := Nat.le_ceil _
  have h2 : (nativeM κ n : ℝ) < κ / nativeUnitIntensity n + 1 :=
    Nat.ceil_lt_add_one (div_nonneg hκ.le hb.le)
  constructor
  · exact (div_le_iff₀ hb).mp h1
  · calc (nativeM κ n : ℝ) * nativeUnitIntensity n
        < (κ / nativeUnitIntensity n + 1) * nativeUnitIntensity n :=
          mul_lt_mul_of_pos_right h2 hb
      _ = κ + nativeUnitIntensity n := by field_simp [hb.ne']

theorem nativeGas_q_tendsto {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (fun n => (nativeGas κ hκ n).q) atTop (𝓝 1) :=
  nativeQ_tendsto_one

theorem nativeGas_M_tendsto {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (fun n => (nativeGas κ hκ n).M) atTop atTop := by
  have hdiv : Tendsto (fun n => κ / nativeUnitIntensity n) atTop atTop := by
    have hinv : Tendsto (fun n => (nativeUnitIntensity n)⁻¹) atTop atTop :=
      tendsto_inv_nhdsGT_zero.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ nativeUnitIntensity_tendsto_zero
          (Eventually.of_forall fun n => nativeUnitIntensity_pos n))
    simpa [div_eq_mul_inv] using hinv.const_mul_atTop hκ
  rw [tendsto_atTop_atTop]
  intro N
  obtain ⟨i, hi⟩ := eventually_atTop.mp (hdiv.eventually_ge_atTop (N : ℝ))
  exact ⟨i, fun n hn => (Nat.cast_le (α := ℝ)).mp ((hi n hn).trans (Nat.le_ceil _))⟩

theorem nativeGas_intensity_tendsto {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (fun n => nativeIntensity (nativeGas κ hκ n).q (nativeGas κ hκ n).M) atTop (𝓝 κ) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa [add_zero] using nativeUnitIntensity_tendsto_zero.const_add κ)
    (fun n => (nativeGas_intensity_bounds hκ n).1)
    (fun n => (nativeGas_intensity_bounds hκ n).2.le)

/-! ### Section 2: Physical Energy Coordinate Inversion and Wall Containment -/

/-- Exact inverse of `physicalEnergy q`: `x(E) = a_q (1 - ℓ² E)`. -/
def physicalCoord (q E : ℝ) : ℝ :=
  bohrRawWallScale q * (1 - (-Real.log q) ^ 2 * E)

theorem physicalScale_pos {q : ℝ} (hq1 : q < 1) : 0 < bohrRawWallScale q :=
  div_pos (by norm_num) (Real.sqrt_pos.mpr (sub_pos.mpr hq1))

theorem physicalJacobian_pos {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    0 < bohrRawWallScale q * (-Real.log q) ^ 2 := by
  have ha := physicalScale_pos hq1
  have hℓ : 0 < -Real.log q := neg_pos.mpr (Real.log_neg hq0 hq1)
  positivity

theorem physicalEnergy_physicalCoord {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (E : ℝ) :
    physicalEnergy q (physicalCoord q E) = E := by
  have ha : bohrRawWallScale q ≠ 0 := (physicalScale_pos hq1).ne'
  have hlog : Real.log q ≠ 0 := (Real.log_neg hq0 hq1).ne
  unfold physicalEnergy physicalCoord
  field_simp [ha, hlog]
  ring

theorem physicalCoord_physicalEnergy {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (x : ℝ) :
    physicalCoord q (physicalEnergy q x) = x := by
  have ha : bohrRawWallScale q ≠ 0 := (physicalScale_pos hq1).ne'
  have hlog : Real.log q ≠ 0 := (Real.log_neg hq0 hq1).ne
  unfold physicalEnergy physicalCoord
  field_simp [ha, hlog]
  ring

/-- Whenever `-log q ≤ 1` (in particular for every `n : ℕ` on `nativeGas`), the entire packet
band `E ∈ [1, 2]` maps strictly inside the native hard wall `wall q`. -/
theorem physicalCoord_mem_wall {q E : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hℓ1 : -Real.log q ≤ 1) (hE : E ∈ Icc (1 : ℝ) 2) :
    physicalCoord q E ∈ wall q := by
  have ha := physicalScale_pos hq1
  have hL : 1 ≤ bohrRawWallFactor q := bohr_raw_wall_factor_ge_one q
  have hℓ0 : 0 < -Real.log q := neg_pos.mpr (Real.log_neg hq0 hq1)
  have hℓsq : (-Real.log q) ^ 2 ≤ 1 := by nlinarith
  have hprod_nn : 0 ≤ (-Real.log q) ^ 2 * E := by nlinarith [hE.1]
  have hprod_le : (-Real.log q) ^ 2 * E ≤ 2 := by nlinarith [hE.2]
  have hcoord_lo : -1 ≤ 1 - (-Real.log q) ^ 2 * E := by linarith
  have hcoord_hi : 1 - (-Real.log q) ^ 2 * E ≤ 1 := by linarith
  unfold wall physicalCoord
  refine ⟨?_, ?_⟩
  · calc -(bohrRawWallScale q * bohrRawWallFactor q)
        ≤ -(bohrRawWallScale q * 1) := by nlinarith
      _ = bohrRawWallScale q * (-1) := by ring
      _ ≤ bohrRawWallScale q * (1 - (-Real.log q) ^ 2 * E) :=
          mul_le_mul_of_nonneg_left hcoord_lo ha.le
  · calc bohrRawWallScale q * (1 - (-Real.log q) ^ 2 * E)
        ≤ bohrRawWallScale q * 1 := mul_le_mul_of_nonneg_left hcoord_hi ha.le
      _ ≤ bohrRawWallScale q * bohrRawWallFactor q := mul_le_mul_of_nonneg_left hL ha.le

/-! ### Section 3: Exact Unscaled Raw Packet Laplace Transform -/

/-- Exact unscaled (`κ = 1`) joint Laplace transform of `full d` under the full native-wall law
`d.law`, with zero rescaling loss. -/
theorem native_wall_raw_packet_laplace (d : Gas) (θ : Fin 8 → ℝ) :
    (∫ x, Real.exp (-∑ j, θ j * full d x j) ∂d.law) =
      (hankel d.q d.M (fun j => -θ j)).det / (hankel d.q d.M 0).det := by
  have h1 := native_wall_packet_transform d.h0 d.h1 d.hm 1 (fun j => -θ j)
  have heq : (fun x : Fin d.M → ℝ => Real.exp (-∑ j, θ j * full d x j)) =
      fun x => Real.exp (∑ j, (-θ j) * weights 1 ⟨d.M, physicalEnergy d.q ∘ x⟩ j) := by
    funext x
    congr 1
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => by simp [full, packet]
  rw [heq]
  simpa only [inv_one, mul_one] using h1

end SixBirdsBH.Replica.Gravitational.PacketNative
