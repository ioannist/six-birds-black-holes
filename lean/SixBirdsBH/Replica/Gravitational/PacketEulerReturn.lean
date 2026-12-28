import SixBirdsBH.Replica.Gravitational.PacketContourTransfer
import SixBirdsBH.Replica.Gravitational.PacketNativeReturn
import SixBirdsBH.Replica.Gravitational.PacketSpreadReturn

/-!
# Eight-Packet Raw Cumulant Estimates and First-Euler Native Return

Assembles `PacketPhysicalDisk`, `PacketLaplaceJets`, `PacketContourTransfer`, `PacketNativeReturn`,
and `PacketSpreadReturn` on the single limiting native-wall DPP `(dpp hκ).μ` to establish:
1. `physicalAnnulusCoeff_add`: polarization identity for the limiting physical annulus bilinear
   form `physicalAnnulusCoeff (w₁ + w₂) (w₁ + w₂) = S(w₁, w₁) + 2 S(w₁, w₂) + S(w₂, w₂)`.
2. Uniform raw eight-packet estimates on `(dpp hκ).μ` for all `κ ≥ ci.κ₀`:
   - `raw_eight_packet_mean_expansion`: `|E L_i - κ - κ⁻¹ m_i| ≤ C₁ κ⁻³`,
   - `raw_eight_packet_cov_expansion`: `|Cov(L_i, L_j) - S_{ij}| ≤ C₂ κ⁻²` (including `i = j`),
   - `raw_eight_packet_cum3_bound`: `|cum_3(L_i, L_j, L_k)| ≤ C₃ κ⁻¹` (signed, including repeated indices).
3. `euler_native_return`: applies `PacketSpread.packet_down`, `PacketNative.native_limit_from_dpp`,
   and `PacketSpread.native_return` to return all five conclusions of the original receiver
   (installation, integrability, positive own denominator, `D(1)/2` floor, and the source-specific
   first-Euler expansion with uniform `O(κ⁻⁴)` error) at literal `0 < δ`, `0 < g`, `20 * g < T`,
   and arbitrary `p : Program`.
-/

noncomputable section

namespace SixBirdsBH.Replica.Gravitational.PacketEuler

open MeasureTheory Set Filter Real
open SixBirdsBH.Replica.Gravitational
open SixBirdsBH.Replica.Gravitational.CanonicalPacketFrame
open SixBirdsBH.Replica.Gravitational.CanonicalPacketTilt
open SixBirdsBH.Replica.Gravitational.EulerGaussianReceiver
open SixBirdsBH.Replica.Gravitational.CanonicalFormationBall
open SixBirdsBH.Replica.Gravitational.EulerRayJets
open SixBirdsBH.Replica.Gravitational.JtDysonAndEnsembleReturn
open SixBirdsBH.Replica.Gravitational.PacketCircuit
open SixBirdsBH.Replica.Gravitational.PacketCircuit.Realized
open SixBirdsBH.Replica.Gravitational.PacketSpread
open SixBirdsBH.Replica.Gravitational.PacketNative
open SixBirdsBH.Replica.Gravitational.PacketBG
open SixBirdsBH.Replica.Gravitational.PacketWard
open SixBirdsBH.Replica.Gravitational.BohrBeyRigidity
open SixBirdsBH.Replica.Gravitational.BohrThermalEmissionContinuumReturn
open scoped Topology BigOperators

set_option maxHeartbeats 1600000

/-! ### Section 1: Bilinear Polarization of `physicalAnnulusCoeff` and Eight-Packet Weights -/

section WeightsAndAnnulus

/-- Source-specific physical handle mean vector `m_i = physicalHandleCoeff (eightPacketWeight i)`. -/
def physicalPacketHandleMean (i : Fin 8) : ℝ :=
  physicalHandleCoeff (eightPacketWeight i)

/-- Source-specific physical annulus covariance matrix `S_{ij} = physicalAnnulusCoeff w_i w_j`. -/
def physicalPacketAnnulusCov (i j : Fin 8) : ℝ :=
  physicalAnnulusCoeff (eightPacketWeight i) (eightPacketWeight j)

/-- Exact smoothness `ContDiff ℝ 24` for each canonical eight-packet squared amplitude. -/
theorem eightPacketWeight_contDiff24 (j : Fin 8) : ContDiff ℝ 24 (eightPacketWeight j) := by
  unfold eightPacketWeight amplitude bump scaled
  have hsc : ContDiff ℝ 24 (fun E : ℝ =>
      1 - (2 * ((8 : ℝ) * (E - 1) - ((j.val : ℝ) + 1 / 2))) ^ 2) := by fun_prop
  exact (((expNegInvGlue.contDiff (n := 24)).comp hsc).div_const _).pow 2

/-- Pointwise agreement `packet s i = linearStat (eightPacketWeight i) s`. -/
theorem packet_eq_linearStat (s : Spectrum) (i : Fin 8) :
    packet s i = linearStat (eightPacketWeight i) s := by
  simp [packet, weights, linearStat, eightPacketWeight]

/-- Exact polarization identity for `physicalAnnulusCoeff` on compact `C^2` weights in `[1, 2]`,
proved by passing the fixed-`ℓ` Chebyshev-series bilinearity through `tendsto_fixedEllAnnulusCov_physical`. -/
theorem physicalAnnulusCoeff_add {w₁ w₂ : ℝ → ℝ}
    (hw₁ : ContDiff ℝ 2 w₁) (hw₂ : ContDiff ℝ 2 w₂)
    (hsupp₁ : ∀ E ∉ Icc (1 : ℝ) 2, w₁ E = 0) (hsupp₂ : ∀ E ∉ Icc (1 : ℝ) 2, w₂ E = 0) :
    physicalAnnulusCoeff (fun E => w₁ E + w₂ E) (fun E => w₁ E + w₂ E) =
      physicalAnnulusCoeff w₁ w₁ + 2 * physicalAnnulusCoeff w₁ w₂ + physicalAnnulusCoeff w₂ w₂ := by
  have hL := tendsto_fixedEllAnnulusCov_physical (E₁ := 1) (E₂ := 2) zero_lt_one (by norm_num)
    (hw₁.add hw₂) (hw₁.add hw₂)
    (fun E hE => by simp [hsupp₁ E hE, hsupp₂ E hE])
    (fun E hE => by simp [hsupp₁ E hE, hsupp₂ E hE])
  have h11 := tendsto_fixedEllAnnulusCov_physical (E₁ := 1) (E₂ := 2) zero_lt_one (by norm_num) hw₁ hw₁ hsupp₁ hsupp₁
  have h12 := tendsto_fixedEllAnnulusCov_physical (E₁ := 1) (E₂ := 2) zero_lt_one (by norm_num) hw₁ hw₂ hsupp₁ hsupp₂
  have h22 := tendsto_fixedEllAnnulusCov_physical (E₁ := 1) (E₂ := 2) zero_lt_one (by norm_num) hw₂ hw₂ hsupp₂ hsupp₂
  have hR := (h11.add (h12.const_mul 2)).add h22
  refine tendsto_nhds_unique hL (hR.congr' (eventually_nhdsWithin_of_forall fun lam hl => ?_))
  have hl' : 0 < lam := hl
  let a := bohrRawRadius lam
  have ha : 0 < a := div_pos two_pos (Real.sqrt_pos.mpr (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hl'))))
  let F : ℝ → ℝ := fun x => w₁ (physicalEnergy (canonicalHeatQ lam) x)
  let G : ℝ → ℝ := fun x => w₂ (physicalEnergy (canonicalHeatQ lam) x)
  have hpe_cd : ContDiff ℝ 2 (physicalEnergy (canonicalHeatQ lam)) := by
    unfold physicalEnergy; fun_prop
  have hF_cd : ContDiff ℝ 2 F := hw₁.comp hpe_cd
  have hG_cd : ContDiff ℝ 2 G := hw₂.comp hpe_cd
  have hcheb_add : ∀ k : ℕ, chebFourierCoeff a (fun x => F x + G x) k =
      chebFourierCoeff a F k + chebFourierCoeff a G k := fun k => by
    unfold chebFourierCoeff
    have h1 : IntervalIntegrable (fun θ => F (a * Real.cos θ) * Real.cos ((k : ℝ) * θ)) volume 0 Real.pi :=
      ((hF_cd.continuous.comp (continuous_const.mul Real.continuous_cos)).mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 Real.pi
    have h2 : IntervalIntegrable (fun θ => G (a * Real.cos θ) * Real.cos ((k : ℝ) * θ)) volume 0 Real.pi :=
      ((hG_cd.continuous.comp (continuous_const.mul Real.continuous_cos)).mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 Real.pi
    have heq : (fun θ => (F (a * Real.cos θ) + G (a * Real.cos θ)) * Real.cos ((k : ℝ) * θ)) =
        fun θ => F (a * Real.cos θ) * Real.cos ((k : ℝ) * θ) + G (a * Real.cos θ) * Real.cos ((k : ℝ) * θ) :=
      funext fun θ => add_mul _ _ _
    rw [heq, intervalIntegral.integral_add h1 h2, mul_add]
  have hs11 := fixedEllAnnulusCov_summable ha hF_cd hF_cd
  have hs12 := fixedEllAnnulusCov_summable ha hF_cd hG_cd
  have hs22 := fixedEllAnnulusCov_summable ha hG_cd hG_cd
  change fixedEllAnnulusCov a F F + 2 * fixedEllAnnulusCov a F G + fixedEllAnnulusCov a G G =
    fixedEllAnnulusCov a (fun x => F x + G x) (fun x => F x + G x)
  unfold fixedEllAnnulusCov
  rw [← tsum_mul_left, ← hs11.tsum_add (hs12.mul_left 2), ← (hs11.add (hs12.mul_left 2)).tsum_add hs22]
  refine tsum_congr fun k => ?_
  rw [hcheb_add k]; ring

private theorem integrable_sub_const_pow3 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (h1 : Integrable (fun ω => X ω ^ 1) μ) (h2 : Integrable (fun ω => X ω ^ 2) μ)
    (h3 : Integrable (fun ω => X ω ^ 3) μ) (c : ℝ) :
    Integrable (fun ω => (X ω - c) ^ 3) μ := by
  have h1' : Integrable X μ := by simpa only [pow_one] using h1
  have hpt : (fun ω => (X ω - c) ^ 3) = fun ω => X ω ^ 3 - 3 * c * X ω ^ 2 + 3 * c ^ 2 * X ω - c ^ 3 :=
    funext fun ω => by ring
  rw [hpt]
  exact ((h3.sub (h2.const_mul _)).add (h1'.const_mul _)).sub (integrable_const _)

end WeightsAndAnnulus

/-! ### Section 2: Uniform Raw Eight-Packet Mean, Covariance, and Signed Third Cumulant -/

section RawEightPackets

/-- **Raw Eight-Packet Mean Expansion (`O(κ⁻³)`):**
uniform over all `i : Fin 8` and `κ ≥ ci.κ₀`. -/
theorem raw_eight_packet_mean_expansion
    {K_src : ℝ} {dpp : ∀ {κ : ℝ} (hκ : 0 < κ), K_src ≤ κ → NativeLimitingDpp κ hκ}
    (bey : BeyTheorem24) (bg : ∀ {lam : ℝ} (hl : 0 < lam), BGProp11Input lam hl)
    {rh : ∀ {lam : ℝ} (hl : 0 < lam), WeightedRHFixedEllExpansion lam hl}
    (ci : LimitingContourInterface dpp rh) :
    ∃ C1, 0 ≤ C1 ∧ ∀ {κ : ℝ} (hκ : 0 < κ) (hsrc : K_src ≤ κ), ci.κ₀ ≤ κ → ∀ i : Fin 8,
      |(∫ s, packet s i ∂(dpp hκ hsrc).μ) - κ - κ⁻¹ * physicalPacketHandleMean i| ≤ C1 * κ⁻¹ ^ 3 := by
  have heach : ∀ i : Fin 8, ∃ C, 0 ≤ C ∧ ∀ {κ : ℝ} (hκ : 0 < κ) (hsrc : K_src ≤ κ), ci.κ₀ ≤ κ →
      |(∫ s, packet s i ∂(dpp hκ hsrc).μ) - κ - κ⁻¹ * physicalPacketHandleMean i| ≤ C * κ⁻¹ ^ 3 := fun i => by
    obtain ⟨C, hC, hbd⟩ := raw_mean_expansion bey bg ci (eightPacketWeight_contDiff24 i)
      (eightPacketWeight_nonneg i) (eightPacketWeight_supp i)
    refine ⟨C, hC, fun {κ} hκ hsrc hκ₀ => ?_⟩
    have h := hbd hκ hsrc hκ₀
    rw [eightPacketWeight_disk_integral i, mul_one] at h
    simpa only [packet_eq_linearStat, physicalPacketHandleMean] using h
  choose Ci hCi_nn hCi using heach
  let C1 : ℝ := ∑ i : Fin 8, Ci i
  refine ⟨C1, Finset.sum_nonneg fun i _ => hCi_nn i, fun {κ} hκ hsrc hκ₀ i => ?_⟩
  refine (hCi i hκ hsrc hκ₀).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  exact Finset.single_le_sum (fun j _ => hCi_nn j) (Finset.mem_univ i)

/-- **Raw Eight-Packet Covariance Expansion (`O(κ⁻²)`):**
uniform over all `i, j : Fin 8` (including `i = j`) and `κ ≥ ci.κ₀`. -/
theorem raw_eight_packet_cov_expansion
    {K_src : ℝ} {dpp : ∀ {κ : ℝ} (hκ : 0 < κ), K_src ≤ κ → NativeLimitingDpp κ hκ}
    (bey : BeyTheorem24) (bg : ∀ {lam : ℝ} (hl : 0 < lam), BGProp11Input lam hl)
    {rh : ∀ {lam : ℝ} (hl : 0 < lam), WeightedRHFixedEllExpansion lam hl}
    (ci : LimitingContourInterface dpp rh) :
    ∃ C2, 0 ≤ C2 ∧ ∀ {κ : ℝ} (hκ : 0 < κ) (hsrc : K_src ≤ κ), ci.κ₀ ≤ κ → ∀ i j : Fin 8,
      |(∫ s, (packet s i - ∫ z, packet z i ∂(dpp hκ hsrc).μ) *
          (packet s j - ∫ z, packet z j ∂(dpp hκ hsrc).μ) ∂(dpp hκ hsrc).μ) -
        physicalPacketAnnulusCov i j| ≤ C2 * κ⁻¹ ^ 2 := by
  have h1 : ∀ i : Fin 8, ∃ C, 0 ≤ C ∧ ∀ {κ : ℝ} (hκ : 0 < κ) (hsrc : K_src ≤ κ), ci.κ₀ ≤ κ →
      (∀ n : ℕ, Integrable (fun s => linearStat (eightPacketWeight i) s ^ n) (dpp hκ hsrc).μ) ∧
      |(∫ s, (linearStat (eightPacketWeight i) s - ∫ z, linearStat (eightPacketWeight i) z ∂(dpp hκ hsrc).μ) ^ 2 ∂(dpp hκ hsrc).μ) -
        physicalAnnulusCoeff (eightPacketWeight i) (eightPacketWeight i)| ≤ C * κ⁻¹ ^ 2 := fun i => by
    obtain ⟨C2, _, hC2, _, hbd⟩ := raw_var_and_cum3_expansion bey bg ci (eightPacketWeight_contDiff24 i)
      (eightPacketWeight_nonneg i) (eightPacketWeight_supp i)
    exact ⟨C2, hC2, fun hκ hsrc hκ₀ => ⟨(hbd hκ hsrc hκ₀).1, (hbd hκ hsrc hκ₀).2.1⟩⟩
  have h2 : ∀ i j : Fin 8, ∃ C, 0 ≤ C ∧ ∀ {κ : ℝ} (hκ : 0 < κ) (hsrc : K_src ≤ κ), ci.κ₀ ≤ κ →
      (∀ n : ℕ, Integrable (fun s => linearStat (fun E => eightPacketWeight i E + eightPacketWeight j E) s ^ n) (dpp hκ hsrc).μ) ∧
      |(∫ s, (linearStat (fun E => eightPacketWeight i E + eightPacketWeight j E) s -
          ∫ z, linearStat (fun E => eightPacketWeight i E + eightPacketWeight j E) z ∂(dpp hκ hsrc).μ) ^ 2 ∂(dpp hκ hsrc).μ) -
        physicalAnnulusCoeff (fun E => eightPacketWeight i E + eightPacketWeight j E)
          (fun E => eightPacketWeight i E + eightPacketWeight j E)| ≤ C * κ⁻¹ ^ 2 := fun i j => by
    obtain ⟨C2, _, hC2, _, hbd⟩ := raw_var_and_cum3_expansion bey bg ci
      ((eightPacketWeight_contDiff24 i).add (eightPacketWeight_contDiff24 j))
      (fun E => add_nonneg (eightPacketWeight_nonneg i E) (eightPacketWeight_nonneg j E))
      (fun E hE => by simp [eightPacketWeight_supp i E hE, eightPacketWeight_supp j E hE])
    exact ⟨C2, hC2, fun hκ hsrc hκ₀ => ⟨(hbd hκ hsrc hκ₀).1, (hbd hκ hsrc hκ₀).2.1⟩⟩
  choose C1 hC1_nn hC1 using h1
  choose C12 hC12_nn hC12 using h2
  let C2 : ℝ := ∑ i : Fin 8, ∑ j : Fin 8, (C12 i j + C1 i + C1 j) / 2
  have hterm_nn : ∀ i j : Fin 8, 0 ≤ (C12 i j + C1 i + C1 j) / 2 := fun i j => by
    have := hC12_nn i j; have := hC1_nn i; have := hC1_nn j; positivity
  refine ⟨C2, Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hterm_nn i j, fun {κ} hκ hsrc hκ₀ i j => ?_⟩
  obtain ⟨hmi, hvi⟩ := hC1 i hκ hsrc hκ₀
  obtain ⟨hmj, hvj⟩ := hC1 j hκ hsrc hκ₀
  obtain ⟨hmij, hvij⟩ := hC12 i j hκ hsrc hκ₀
  have hsum_eq : ∀ s : Spectrum,
      linearStat (fun E => eightPacketWeight i E + eightPacketWeight j E) s =
        linearStat (eightPacketWeight i) s + linearStat (eightPacketWeight j) s := fun s =>
    Finset.sum_add_distrib
  have hXi1 : Integrable (linearStat (eightPacketWeight i)) (dpp hκ hsrc).μ := by simpa only [pow_one] using hmi 1
  have hXj1 : Integrable (linearStat (eightPacketWeight j)) (dpp hκ hsrc).μ := by simpa only [pow_one] using hmj 1
  have hXij2 : Integrable (fun s => (linearStat (eightPacketWeight i) s + linearStat (eightPacketWeight j) s) ^ 2) (dpp hκ hsrc).μ := by
    simpa only [hsum_eq] using hmij 2
  have hXij_mul : Integrable (fun s => linearStat (eightPacketWeight i) s * linearStat (eightPacketWeight j) s) (dpp hκ hsrc).μ := by
    have hpt : (fun s => linearStat (eightPacketWeight i) s * linearStat (eightPacketWeight j) s) =
        fun s => ((linearStat (eightPacketWeight i) s + linearStat (eightPacketWeight j) s) ^ 2 -
          linearStat (eightPacketWeight i) s ^ 2 - linearStat (eightPacketWeight j) s ^ 2) / 2 := funext fun s => by ring
    rw [hpt]; exact ((hXij2.sub (hmi 2)).sub (hmj 2)).div_const 2
  have hpol := cov_eq_polarize hXi1 hXj1 (hmi 2) (hmj 2) hXij_mul
  have hSpol := physicalAnnulusCoeff_add
    ((eightPacketWeight_contDiff24 i).of_le (by norm_num))
    ((eightPacketWeight_contDiff24 j).of_le (by norm_num))
    (eightPacketWeight_supp i) (eightPacketWeight_supp j)
  simp_rw [packet_eq_linearStat]
  rw [hpol]
  simp_rw [hsum_eq] at hvij
  have hsub : ((∫ s, (linearStat (eightPacketWeight i) s + linearStat (eightPacketWeight j) s -
        ∫ z, (linearStat (eightPacketWeight i) z + linearStat (eightPacketWeight j) z) ∂(dpp hκ hsrc).μ) ^ 2 ∂(dpp hκ hsrc).μ) -
      (∫ s, (linearStat (eightPacketWeight i) s - ∫ z, linearStat (eightPacketWeight i) z ∂(dpp hκ hsrc).μ) ^ 2 ∂(dpp hκ hsrc).μ) -
      (∫ s, (linearStat (eightPacketWeight j) s - ∫ z, linearStat (eightPacketWeight j) z ∂(dpp hκ hsrc).μ) ^ 2 ∂(dpp hκ hsrc).μ)) / 2 -
      physicalPacketAnnulusCov i j =
      (((∫ s, (linearStat (eightPacketWeight i) s + linearStat (eightPacketWeight j) s -
          ∫ z, (linearStat (eightPacketWeight i) z + linearStat (eightPacketWeight j) z) ∂(dpp hκ hsrc).μ) ^ 2 ∂(dpp hκ hsrc).μ) -
        physicalAnnulusCoeff (fun E => eightPacketWeight i E + eightPacketWeight j E)
          (fun E => eightPacketWeight i E + eightPacketWeight j E)) -
       ((∫ s, (linearStat (eightPacketWeight i) s - ∫ z, linearStat (eightPacketWeight i) z ∂(dpp hκ hsrc).μ) ^ 2 ∂(dpp hκ hsrc).μ) -
        physicalAnnulusCoeff (eightPacketWeight i) (eightPacketWeight i)) -
       ((∫ s, (linearStat (eightPacketWeight j) s - ∫ z, linearStat (eightPacketWeight j) z ∂(dpp hκ hsrc).μ) ^ 2 ∂(dpp hκ hsrc).μ) -
        physicalAnnulusCoeff (eightPacketWeight j) (eightPacketWeight j))) / 2 := by
    unfold physicalPacketAnnulusCov; linarith
  rw [hsub, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have htri : |((∫ s, (linearStat (eightPacketWeight i) s + linearStat (eightPacketWeight j) s -
        ∫ z, (linearStat (eightPacketWeight i) z + linearStat (eightPacketWeight j) z) ∂(dpp hκ hsrc).μ) ^ 2 ∂(dpp hκ hsrc).μ) -
      physicalAnnulusCoeff (fun E => eightPacketWeight i E + eightPacketWeight j E)
        (fun E => eightPacketWeight i E + eightPacketWeight j E)) -
     ((∫ s, (linearStat (eightPacketWeight i) s - ∫ z, linearStat (eightPacketWeight i) z ∂(dpp hκ hsrc).μ) ^ 2 ∂(dpp hκ hsrc).μ) -
      physicalAnnulusCoeff (eightPacketWeight i) (eightPacketWeight i)) -
     ((∫ s, (linearStat (eightPacketWeight j) s - ∫ z, linearStat (eightPacketWeight j) z ∂(dpp hκ hsrc).μ) ^ 2 ∂(dpp hκ hsrc).μ) -
      physicalAnnulusCoeff (eightPacketWeight j) (eightPacketWeight j))| ≤
      (C12 i j + C1 i + C1 j) * κ⁻¹ ^ 2 := by
    have htri3 : ∀ a b c : ℝ, |a - b - c| ≤ |a| + |b| + |c| := fun a b c => by
      linarith [abs_sub (a - b) c, abs_sub a b]
    refine (htri3 _ _ _).trans ?_
    linarith [hvij, hvi, hvj]
  have hle_sum : (C12 i j + C1 i + C1 j) / 2 ≤ C2 := by
    have hrow : (C12 i j + C1 i + C1 j) / 2 ≤ ∑ j' : Fin 8, (C12 i j' + C1 i + C1 j') / 2 :=
      Finset.single_le_sum (fun j' _ => hterm_nn i j') (Finset.mem_univ j)
    exact hrow.trans (Finset.single_le_sum (fun i' _ => Finset.sum_nonneg fun j' _ => hterm_nn i' j') (Finset.mem_univ i))
  calc _ ≤ ((C12 i j + C1 i + C1 j) * κ⁻¹ ^ 2) / 2 := div_le_div_of_nonneg_right htri zero_le_two
    _ = ((C12 i j + C1 i + C1 j) / 2) * κ⁻¹ ^ 2 := by ring
    _ ≤ C2 * κ⁻¹ ^ 2 := mul_le_mul_of_nonneg_right hle_sum (by positivity)

/-- **Raw Eight-Packet Signed Third Cumulant Bound (`O(κ⁻¹)`):**
uniform over all `i, j, k : Fin 8` (including all repeated indices) and `κ ≥ ci.κ₀`. -/
theorem raw_eight_packet_cum3_bound
    {K_src : ℝ} {dpp : ∀ {κ : ℝ} (hκ : 0 < κ), K_src ≤ κ → NativeLimitingDpp κ hκ}
    (bey : BeyTheorem24) (bg : ∀ {lam : ℝ} (hl : 0 < lam), BGProp11Input lam hl)
    {rh : ∀ {lam : ℝ} (hl : 0 < lam), WeightedRHFixedEllExpansion lam hl}
    (ci : LimitingContourInterface dpp rh) :
    ∃ C3, 0 ≤ C3 ∧ ∀ {κ : ℝ} (hκ : 0 < κ) (hsrc : K_src ≤ κ), ci.κ₀ ≤ κ → ∀ i j k : Fin 8,
      |∫ s, (packet s i - ∫ z, packet z i ∂(dpp hκ hsrc).μ) *
          (packet s j - ∫ z, packet z j ∂(dpp hκ hsrc).μ) *
          (packet s k - ∫ z, packet z k ∂(dpp hκ hsrc).μ) ∂(dpp hκ hsrc).μ| ≤ C3 * κ⁻¹ := by
  have h1 : ∀ i : Fin 8, ∃ C, 0 ≤ C ∧ ∀ {κ : ℝ} (hκ : 0 < κ) (hsrc : K_src ≤ κ), ci.κ₀ ≤ κ →
      (∀ n : ℕ, Integrable (fun s => linearStat (eightPacketWeight i) s ^ n) (dpp hκ hsrc).μ) ∧
      |∫ s, (linearStat (eightPacketWeight i) s - ∫ z, linearStat (eightPacketWeight i) z ∂(dpp hκ hsrc).μ) ^ 3 ∂(dpp hκ hsrc).μ| ≤ C * κ⁻¹ := fun i => by
    obtain ⟨_, C3, _, hC3, hbd⟩ := raw_var_and_cum3_expansion bey bg ci (eightPacketWeight_contDiff24 i)
      (eightPacketWeight_nonneg i) (eightPacketWeight_supp i)
    exact ⟨C3, hC3, fun hκ hsrc hκ₀ => ⟨(hbd hκ hsrc hκ₀).1, (hbd hκ hsrc hκ₀).2.2⟩⟩
  have h2 : ∀ i j : Fin 8, ∃ C, 0 ≤ C ∧ ∀ {κ : ℝ} (hκ : 0 < κ) (hsrc : K_src ≤ κ), ci.κ₀ ≤ κ →
      (∀ n : ℕ, Integrable (fun s => linearStat (fun E => eightPacketWeight i E + eightPacketWeight j E) s ^ n) (dpp hκ hsrc).μ) ∧
      |∫ s, (linearStat (fun E => eightPacketWeight i E + eightPacketWeight j E) s -
          ∫ z, linearStat (fun E => eightPacketWeight i E + eightPacketWeight j E) z ∂(dpp hκ hsrc).μ) ^ 3 ∂(dpp hκ hsrc).μ| ≤ C * κ⁻¹ := fun i j => by
    obtain ⟨_, C3, _, hC3, hbd⟩ := raw_var_and_cum3_expansion bey bg ci
      ((eightPacketWeight_contDiff24 i).add (eightPacketWeight_contDiff24 j))
      (fun E => add_nonneg (eightPacketWeight_nonneg i E) (eightPacketWeight_nonneg j E))
      (fun E hE => by simp [eightPacketWeight_supp i E hE, eightPacketWeight_supp j E hE])
    exact ⟨C3, hC3, fun hκ hsrc hκ₀ => ⟨(hbd hκ hsrc hκ₀).1, (hbd hκ hsrc hκ₀).2.2⟩⟩
  have h3 : ∀ i j k : Fin 8, ∃ C, 0 ≤ C ∧ ∀ {κ : ℝ} (hκ : 0 < κ) (hsrc : K_src ≤ κ), ci.κ₀ ≤ κ →
      (∀ n : ℕ, Integrable (fun s => linearStat (fun E => eightPacketWeight i E + eightPacketWeight j E + eightPacketWeight k E) s ^ n) (dpp hκ hsrc).μ) ∧
      |∫ s, (linearStat (fun E => eightPacketWeight i E + eightPacketWeight j E + eightPacketWeight k E) s -
          ∫ z, linearStat (fun E => eightPacketWeight i E + eightPacketWeight j E + eightPacketWeight k E) z ∂(dpp hκ hsrc).μ) ^ 3 ∂(dpp hκ hsrc).μ| ≤ C * κ⁻¹ := fun i j k => by
    obtain ⟨_, C3, _, hC3, hbd⟩ := raw_var_and_cum3_expansion bey bg ci
      (((eightPacketWeight_contDiff24 i).add (eightPacketWeight_contDiff24 j)).add (eightPacketWeight_contDiff24 k))
      (fun E => add_nonneg (add_nonneg (eightPacketWeight_nonneg i E) (eightPacketWeight_nonneg j E)) (eightPacketWeight_nonneg k E))
      (fun E hE => by simp [eightPacketWeight_supp i E hE, eightPacketWeight_supp j E hE, eightPacketWeight_supp k E hE])
    exact ⟨C3, hC3, fun hκ hsrc hκ₀ => ⟨(hbd hκ hsrc hκ₀).1, (hbd hκ hsrc hκ₀).2.2⟩⟩
  choose B1 hB1_nn hB1 using h1
  choose B2 hB2_nn hB2 using h2
  choose B3 hB3_nn hB3 using h3
  let term : Fin 8 → Fin 8 → Fin 8 → ℝ := fun i j k =>
    (B3 i j k + B2 i j + B2 i k + B2 j k + B1 i + B1 j + B1 k) / 6
  have hterm_nn : ∀ i j k, 0 ≤ term i j k := fun i j k => by
    have := hB3_nn i j k; have := hB2_nn i j; have := hB2_nn i k; have := hB2_nn j k
    have := hB1_nn i; have := hB1_nn j; have := hB1_nn k; dsimp only [term]; positivity
  let C3 : ℝ := ∑ i : Fin 8, ∑ j : Fin 8, ∑ k : Fin 8, term i j k
  refine ⟨C3, Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => hterm_nn i j k,
    fun {κ} hκ hsrc hκ₀ i j k => ?_⟩
  obtain ⟨hmi, hci⟩ := hB1 i hκ hsrc hκ₀
  obtain ⟨hmj, hcj⟩ := hB1 j hκ hsrc hκ₀
  obtain ⟨hmk, hck⟩ := hB1 k hκ hsrc hκ₀
  obtain ⟨hmij, hcij⟩ := hB2 i j hκ hsrc hκ₀
  obtain ⟨hmik, hcik⟩ := hB2 i k hκ hsrc hκ₀
  obtain ⟨hmjk, hcjk⟩ := hB2 j k hκ hsrc hκ₀
  obtain ⟨hmijk, hcijk⟩ := hB3 i j k hκ hsrc hκ₀
  have hsum2 : ∀ a b : Fin 8, ∀ s : Spectrum,
      linearStat (fun E => eightPacketWeight a E + eightPacketWeight b E) s =
        linearStat (eightPacketWeight a) s + linearStat (eightPacketWeight b) s := fun _ _ _ => Finset.sum_add_distrib
  have hsum3 : ∀ s : Spectrum,
      linearStat (fun E => eightPacketWeight i E + eightPacketWeight j E + eightPacketWeight k E) s =
        linearStat (eightPacketWeight i) s + linearStat (eightPacketWeight j) s + linearStat (eightPacketWeight k) s := fun s => by
    simp only [linearStat, Finset.sum_add_distrib]
  simp_rw [hsum2] at hmij hcij hmik hcik hmjk hcjk
  simp_rw [hsum3] at hmijk hcijk
  have hpol := cum3_eq_polarize
    (by simpa only [pow_one] using hmi 1) (by simpa only [pow_one] using hmj 1) (by simpa only [pow_one] using hmk 1)
    (integrable_sub_const_pow3 (hmi 1) (hmi 2) (hmi 3) _)
    (integrable_sub_const_pow3 (hmj 1) (hmj 2) (hmj 3) _)
    (integrable_sub_const_pow3 (hmk 1) (hmk 2) (hmk 3) _)
    (integrable_sub_const_pow3 (hmij 1) (hmij 2) (hmij 3) _)
    (integrable_sub_const_pow3 (hmik 1) (hmik 2) (hmik 3) _)
    (integrable_sub_const_pow3 (hmjk 1) (hmjk 2) (hmjk 3) _)
    (integrable_sub_const_pow3 (hmijk 1) (hmijk 2) (hmijk 3) _)
  simp_rw [packet_eq_linearStat]
  rw [hpol, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
  have htri : ∀ a b c d e f g : ℝ,
      |a - b - c - d + e + f + g| ≤ |a| + |b| + |c| + |d| + |e| + |f| + |g| := fun a b c d e f g => by
    have h1 := abs_add_le (a - b - c - d + e + f) g
    have h2 := abs_add_le (a - b - c - d + e) f
    have h3 := abs_add_le (a - b - c - d) e
    have h4 := abs_sub (a - b - c) d
    have h5 := abs_sub (a - b) c
    have h6 := abs_sub a b
    linarith
  have hle_sum : term i j k ≤ C3 := by
    have h1' : term i j k ≤ ∑ k' : Fin 8, term i j k' := Finset.single_le_sum (fun k' _ => hterm_nn i j k') (Finset.mem_univ k)
    have h2' : ∑ k' : Fin 8, term i j k' ≤ ∑ j' : Fin 8, ∑ k' : Fin 8, term i j' k' :=
      Finset.single_le_sum (fun j' _ => Finset.sum_nonneg fun k' _ => hterm_nn i j' k') (Finset.mem_univ j)
    exact (h1'.trans h2').trans (Finset.single_le_sum (fun i' _ => Finset.sum_nonneg fun j' _ => Finset.sum_nonneg fun k' _ => hterm_nn i' j' k') (Finset.mem_univ i))
  calc _ ≤ ((B3 i j k + B2 i j + B2 i k + B2 j k + B1 i + B1 j + B1 k) * κ⁻¹) / 6 :=
        div_le_div_of_nonneg_right ((htri _ _ _ _ _ _ _).trans (by linarith [hcijk, hcij, hcik, hcjk, hci, hcj, hck])) (by norm_num)
    _ = term i j k * κ⁻¹ := by dsimp only [term]; ring
    _ ≤ C3 * κ⁻¹ := mul_le_mul_of_nonneg_right hle_sum (by positivity)

end RawEightPackets

/-! ### Section 3: Exact Consumer Return (`PacketSpread.native_return`) -/

section ConsumerReturn

/-- **Main First-Euler Native Return (`prop:replica` (v)):**
Composes the source-specific raw mean (`O(κ⁻³)`), covariance (`O(κ⁻²)`), and signed third
cumulant (`O(κ⁻¹)`) estimates with `PacketSpread.packet_down`, `PacketNative.native_limit_from_dpp`,
and `PacketSpread.native_return` to return all five conclusions at literal `0 < δ`, `0 < g`,
`20 * g < T`, and arbitrary `p : Program`. -/
theorem euler_native_return
    {K_src : ℝ} {dpp : ∀ {κ : ℝ} (hκ : 0 < κ), K_src ≤ κ → NativeLimitingDpp κ hκ}
    (bey : BeyTheorem24) (bg : ∀ {lam : ℝ} (hl : 0 < lam), BGProp11Input lam hl)
    {rh : ∀ {lam : ℝ} (hl : 0 < lam), WeightedRHFixedEllExpansion lam hl}
    (ci : LimitingContourInterface dpp rh)
    {g T δ : ℝ} (hd : 0 < δ) (hg : 0 < g) (hT : 20 * g < T) (p : Program) :
    let N := numerator g T p.score
    let D := denominator g T
    let m := physicalPacketHandleMean
    let S := physicalPacketAnnulusCov
    ∃ R₀ K C : ℝ, 0 < R₀ ∧ 1 ≤ K ∧ K_src ≤ K ∧ ∀ {κ : ℝ} (hκ : 0 < κ) (hsrc : K_src ≤ κ), K ≤ κ →
      (∀ z, Installed R₀ κ p δ z) ∧
      IntegrableOn (atTimes κ p δ) (accepts κ g T) (law (dpp hκ hsrc).μ) ∧
      0 < D 1 ∧ D 1 / 2 ≤ (law (dpp hκ hsrc).μ).real (accepts κ g T) ∧
      |(∫ z in accepts κ g T, atTimes κ p δ z ∂law (dpp hκ hsrc).μ) /
          (law (dpp hκ hsrc).μ).real (accepts κ g T) - N 1 / D 1 -
          κ ^ (-2 : ℤ) * eulerCoefficient N D m S| ≤ C * κ ^ (-4 : ℤ) := by
  intro N D m S
  obtain ⟨C1, hC1, hMean⟩ := raw_eight_packet_mean_expansion bey bg ci
  obtain ⟨C2, hC2, hCov⟩ := raw_eight_packet_cov_expansion bey bg ci
  obtain ⟨C3, hC3, hCum3⟩ := raw_eight_packet_cum3_bound bey bg ci
  obtain ⟨R₀, K_ret, C, hR₀, hRet⟩ := native_return hd hg hT p m S C1 C2 C3 hC1 hC2 hC3
  refine ⟨R₀, max ci.κ₀ K_ret, C, hR₀, (ci.hK_src.trans ci.hκ₀).trans (le_max_left _ _),
    ci.hκ₀.trans (le_max_left _ _), fun {κ} hκ hsrc hK => ?_⟩
  have hκ₀ : ci.κ₀ ≤ κ := (le_max_left _ _).trans hK
  have hK_ret : K_ret ≤ κ := (le_max_right _ _).trans hK
  have hInt : ∀ i : Fin 8, Integrable (fun s => packet s i) (dpp hκ hsrc).μ := fun i => by
    simpa only [packet_eq_linearStat] using
      (expect_eq_diag_kernel_integral (dpp hκ hsrc) (eightPacketWeight_continuous i)
        (eightPacketWeight_nonneg i) (eightPacketWeight_supp i)).1
  have hΔ_eq : ∀ s (i : Fin 8), (weights (N := 8) κ s - 1) i = κ⁻¹ * packet s i - 1 := fun s i => by
    simp only [Pi.sub_apply, Pi.one_apply, packet_down]
  have hΔ_mean : ∀ i : Fin 8, (∫ s, (weights (N := 8) κ s - 1) i ∂(dpp hκ hsrc).μ) =
      κ⁻¹ * (∫ s, packet s i ∂(dpp hκ hsrc).μ) - 1 := fun i => by
    simp_rw [hΔ_eq]
    rw [integral_sub ((hInt i).const_mul κ⁻¹) (integrable_const (1 : ℝ)), integral_const_mul,
      integral_const, probReal_univ, one_smul]
  have hΔ_cent : ∀ s (i : Fin 8),
      (weights (N := 8) κ s - 1) i - (∫ z, (weights (N := 8) κ z - 1) i ∂(dpp hκ hsrc).μ) =
        κ⁻¹ * (packet s i - ∫ z, packet z i ∂(dpp hκ hsrc).μ) := fun s i => by
    rw [hΔ_eq, hΔ_mean]; ring
  have hpow2 : κ ^ (-2 : ℤ) = κ⁻¹ ^ 2 := by rw [zpow_neg, zpow_ofNat, inv_pow]
  have hpow4 : κ ^ (-4 : ℤ) = κ⁻¹ ^ 4 := by rw [zpow_neg, zpow_ofNat, inv_pow]
  refine hRet κ hK_ret (dpp hκ hsrc).μ (native_limit_from_dpp hκ (dpp hκ hsrc)) ?_ ?_ ?_
  · intro i
    rw [hΔ_mean i, hpow2, hpow4]
    have heq : κ⁻¹ * (∫ s, packet s i ∂(dpp hκ hsrc).μ) - 1 - κ⁻¹ ^ 2 * m i =
        κ⁻¹ * ((∫ s, packet s i ∂(dpp hκ hsrc).μ) - κ - κ⁻¹ * m i) := by
      field_simp [hκ.ne']
    rw [heq, abs_mul, abs_of_pos (inv_pos.mpr hκ)]
    exact (mul_le_mul_of_nonneg_left (hMean hκ hsrc hκ₀ i) (inv_nonneg.mpr hκ.le)).trans_eq (by ring)
  · intro i j
    simp_rw [hΔ_cent]
    have hmul : (fun s => (κ⁻¹ * (packet s i - ∫ z, packet z i ∂(dpp hκ hsrc).μ)) *
        (κ⁻¹ * (packet s j - ∫ z, packet z j ∂(dpp hκ hsrc).μ))) =
        fun s => κ⁻¹ ^ 2 * ((packet s i - ∫ z, packet z i ∂(dpp hκ hsrc).μ) *
          (packet s j - ∫ z, packet z j ∂(dpp hκ hsrc).μ)) := funext fun s => by ring
    rw [hmul, integral_const_mul, hpow2, hpow4, ← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < κ⁻¹ ^ 2)]
    exact (mul_le_mul_of_nonneg_left (hCov hκ hsrc hκ₀ i j) (by positivity)).trans_eq (by ring)
  · intro i j k
    simp_rw [hΔ_cent]
    have hmul : (fun s => (κ⁻¹ * (packet s i - ∫ z, packet z i ∂(dpp hκ hsrc).μ)) *
        (κ⁻¹ * (packet s j - ∫ z, packet z j ∂(dpp hκ hsrc).μ)) *
        (κ⁻¹ * (packet s k - ∫ z, packet z k ∂(dpp hκ hsrc).μ))) =
        fun s => κ⁻¹ ^ 3 * ((packet s i - ∫ z, packet z i ∂(dpp hκ hsrc).μ) *
          (packet s j - ∫ z, packet z j ∂(dpp hκ hsrc).μ) *
          (packet s k - ∫ z, packet z k ∂(dpp hκ hsrc).μ)) := funext fun s => by ring
    rw [hmul, integral_const_mul, hpow4, abs_mul, abs_of_pos (by positivity : 0 < κ⁻¹ ^ 3)]
    exact (mul_le_mul_of_nonneg_left (hCum3 hκ hsrc hκ₀ i j k) (by positivity)).trans_eq (by ring)

end ConsumerReturn

end SixBirdsBH.Replica.Gravitational.PacketEuler
