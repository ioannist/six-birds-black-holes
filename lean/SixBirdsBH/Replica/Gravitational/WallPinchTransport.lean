import SixBirdsBH.Replica.Gravitational.WallPinchReturn

/-!
# M4C.2 File 2: Actual Displaced-Coordinate to Old-Centroid Transport (`WallPinchTransport`)

Replaces the sample-dependent displaced coordinates `Y i` inside the uncollided `D⁻³` physical
triple sum and thermal denominator `sample Y (thermal p lam)` by the old-cell centroids
`coarseCentroid hl hJ₀ ((jointSlot perm i).1)`:

1. `empProb_mul_weightMean_eq_rankSum`: undoes `Joint.weightMean` using `rankEquiv`, canceling the
   three empirical fiber sizes against `p_v p_u p_w` to produce the exact `D⁻³` rank sum.
2. `pinchRankNumSum_centroid_eq_quad` and `sample_centroid_eq_quad`: collapses the old-centroid sum
   to the deterministic `J₀⁻³` and `J₀⁻¹` quadratures via `WallFactoryCells.card_old_marginal`.
3. `classicalLocation_sub_oldCentroid_le`: proves `classicalLocation hl j ∈ coarseCellSet hl hJ₀ α`
   when `j.val / (D / J₀) = α.val`, bounding `|classicalLocation hl j - coarseCentroid hl hJ₀ α|`
   by `coarseMeshDiam hl hJ₀`.
4. `interchangeExpect_l1_disp_le`: combines `WallExclusion.interchangeExpect_occInd_eq_tagSemigroup`
   with `WallSwapTransport.physical_semigroup_displacement_le` and Cauchy–Schwarz to bound
   `E_{perm}[D⁻¹ ∑_i |q_i - q_{perm.symm i}|] ≤ √(τ * (3 C'_q b + 6 (C_w D^{-2/3})^2))`.
5. `physical_weights_uniformContinuousOn`: uses `WallMehlerBath.tag_matches` and `chamber_fits`
   (preserving the continuous positive-part emission bath at `0`, with NO support restriction!) to
   get a truncated Lipschitz bound `|f(x) - f(x₀)| ≤ ε + (2 M / δ) * ∑ |x_r - x_{0,r}|` on
   `[-chamber lam, chamber lam]`, bounding `pinchRankNumSum / sample - pinchQuadNumSum / quadThermal`.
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
open BohrSpectralQuantiles BohrBeyEquilibrium BohrThermalEmissionContinuumReturn

set_option maxHeartbeats 800000

local instance instPinchTrMeasPerm {D : ℕ} : MeasurableSpace (Equiv.Perm (Fin D)) := ⊤
local instance instPinchTrSingPerm {D : ℕ} : MeasurableSingletonClass (Equiv.Perm (Fin D)) :=
  ⟨fun _ => trivial⟩

section RankSumAndQuadrature

/-- Uncollided `D⁻³` physical triple numerator with displaced coordinates `Y` in `incoming`/`outgoing`
and old-cell centroids in `nativeQCumulantDensity`. -/
def pinchRankNum {lam : ℝ} (hl : 0 < lam) {D J₀ : ℕ} (hJ₀ : 0 < J₀)
    (p : Tags) (Y : Fin D → ℝ) (old : Fin D → Fin J₀) : ℝ :=
  ((D : ℝ) ^ 3)⁻¹ *
    ∑ i : Fin D, ∑ j : Fin D, ∑ k : Fin D,
      (incoming p lam (Y j) (Y i) * outgoing p lam (Y j) (Y k)) *
        nativeQCumulantDensity hl
          ![coarseCentroid hl hJ₀ (old i), coarseCentroid hl hJ₀ (old j),
            coarseCentroid hl hJ₀ (old k), coarseCentroid hl hJ₀ (old j)]

/-- Deterministic `J₀⁻³` coarse-centroid triple quadrature numerator. -/
def pinchQuadNum {lam : ℝ} (hl : 0 < lam) {J₀ : ℕ} (hJ₀ : 0 < J₀) (p : Tags) : ℝ :=
  ((J₀ : ℝ) ^ 3)⁻¹ *
    ∑ a : Fin J₀, ∑ b : Fin J₀, ∑ c : Fin J₀,
      (incoming p lam (coarseCentroid hl hJ₀ b) (coarseCentroid hl hJ₀ a) *
        outgoing p lam (coarseCentroid hl hJ₀ b) (coarseCentroid hl hJ₀ c)) *
        nativeQCumulantDensity hl
          ![coarseCentroid hl hJ₀ a, coarseCentroid hl hJ₀ b,
            coarseCentroid hl hJ₀ c, coarseCentroid hl hJ₀ b]

/-- Deterministic `J₀⁻¹` coarse-centroid thermal denominator quadrature. -/
def pinchQuadDen {lam : ℝ} (hl : 0 < lam) {J₀ : ℕ} (hJ₀ : 0 < J₀) (p : Tags) : ℝ :=
  (J₀ : ℝ)⁻¹ * ∑ a : Fin J₀, thermal p lam (coarseCentroid hl hJ₀ a)

/-- Exact cancellation of fiber sizes in `Joint.weightMean` against `p_v * p_u * p_w` via `rankEquiv`. -/
theorem empProb_mul_weightMean_eq_rankSum {D : ℕ} {C : Type*} [Fintype C] [DecidableEq C]
    (hD : 0 < D) (sl : Fin D → C)
    (F : ∀ v, FibreOf sl v → ∀ u w, FibreOf sl u → FibreOf sl w → ℝ)
    (g : C → C → C → ℝ) :
    let p : C → ℝ := fun u => Joint.size (FibreOf sl u) / (D : ℝ)
    ∑ v : C, ∑ u : C, ∑ w : C,
      Joint.weightMean F v u w * (p v * p u * p w) * g v u w =
    ((D : ℝ) ^ 3)⁻¹ *
      ∑ j : Fin D, ∑ i : Fin D, ∑ k : Fin D,
        F (sl j) ⟨j, rfl⟩ (sl i) (sl k) ⟨i, rfl⟩ ⟨k, rfl⟩ * g (sl j) (sl i) (sl k) := by
  intro p
  have hDp : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  have hcell : ∀ v u w : C,
      Joint.weightMean F v u w * (p v * p u * p w) * g v u w =
      ((D : ℝ) ^ 3)⁻¹ *
        ∑ j : FibreOf sl v, ∑ i : FibreOf sl u, ∑ k : FibreOf sl w,
          F v j u w i k * g v u w := by
    intro v u w
    unfold Joint.weightMean Joint.size
    dsimp only [p, Joint.size]
    simp only [← Finset.sum_mul]
    by_cases h0 : Fintype.card (FibreOf sl u) = 0 ∨
        Fintype.card (FibreOf sl v) = 0 ∨ Fintype.card (FibreOf sl w) = 0
    · rcases h0 with hu | hv | hw
      · haveI : IsEmpty (FibreOf sl u) := Fintype.card_eq_zero_iff.mp hu
        simp [hu]
      · haveI : IsEmpty (FibreOf sl v) := Fintype.card_eq_zero_iff.mp hv
        simp [hv]
      · haveI : IsEmpty (FibreOf sl w) := Fintype.card_eq_zero_iff.mp hw
        simp [hw]
    · push_neg at h0
      have hu : (Fintype.card (FibreOf sl u) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h0.1
      have hv : (Fintype.card (FibreOf sl v) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h0.2.1
      have hw : (Fintype.card (FibreOf sl w) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h0.2.2
      field_simp [hu, hv, hw, hDp]
  simp_rw [hcell, ← Finset.mul_sum]
  congr 1
  have hsum_sigma : ∀ (h : Fin D → ℝ),
      (∑ x : Fin D, h x) = ∑ c : C, ∑ r : FibreOf sl c, h r.1 := fun h => by
    rw [← (rankEquiv sl).sum_comp, Fintype.sum_sigma]; rfl
  rw [hsum_sigma]
  refine Finset.sum_congr rfl fun v _ => ?_
  calc ∑ u, ∑ w, ∑ j : FibreOf sl v, ∑ i : FibreOf sl u, ∑ k : FibreOf sl w, F v j u w i k * g v u w
      = ∑ j : FibreOf sl v, ∑ u, ∑ w, ∑ i : FibreOf sl u, ∑ k : FibreOf sl w, F v j u w i k * g v u w := by
        conv_lhs => enter [2, u]; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
    _ = ∑ j : FibreOf sl v, ∑ i : Fin D, ∑ k : Fin D,
          F (sl j.1) ⟨j.1, rfl⟩ (sl i) (sl k) ⟨i, rfl⟩ ⟨k, rfl⟩ * g (sl j.1) (sl i) (sl k) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hsum_sigma]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hsum_sigma]
        refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun k _ => ?_
        cases j with | mk jv jh => cases jh; cases i with | mk iv ih => cases ih; cases k with | mk kv kh => cases kh; rfl

/-- Exact collapse of a `Fin D` average of a function depending only on the old cell `(jointSlot perm i).1`. -/
theorem sum_oldCoord_eq_avg {D J₀ J : ℕ} (hD : 0 < D) (hJ₀ : 0 < J₀) (hJ : 0 < J)
    (hJ₀D : J₀ ∣ D) (hJD : J ∣ D) (perm : Equiv.Perm (Fin D)) (f : Fin J₀ → ℝ) :
    (D : ℝ)⁻¹ * ∑ i : Fin D, f ((jointSlot D J₀ J hJ₀ hJ perm i).1) =
      (J₀ : ℝ)⁻¹ * ∑ a : Fin J₀, f a := by
  let sl := jointSlot D J₀ J hJ₀ hJ perm
  have hDp : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  have hJ₀p : (J₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hJ₀.ne'
  have hre : (∑ i : Fin D, f (sl i).1) =
      ∑ a : Fin J₀, ((D / J₀ : ℕ) : ℝ) * f a := by
    rw [← (rankEquiv sl).sum_comp, Fintype.sum_sigma, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hinner : ∀ b : Fin J,
        (∑ r : FibreOf sl (a, b), f (sl r.1).1) = (Fintype.card (FibreOf sl (a, b)) : ℝ) * f a := by
      intro b
      calc (∑ r : FibreOf sl (a, b), f (sl r.1).1)
          = ∑ _r : FibreOf sl (a, b), f a := Finset.sum_congr rfl fun r _ => by rw [r.2]
        _ = (Fintype.card (FibreOf sl (a, b)) : ℝ) * f a := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    change (∑ b : Fin J, ∑ r : FibreOf sl (a, b), f (sl r.1).1) = _
    rw [Finset.sum_congr rfl fun b _ => hinner b, ← Finset.sum_mul]
    rw [← Nat.cast_sum, card_old_marginal hD hJ₀ hJ hJ₀D hJD perm a]
  rw [hre, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Nat.cast_div hJ₀D hJ₀p]
  field_simp [hDp, hJ₀p]

/-- `pinchRankNum` evaluated at old-cell centroids equals `pinchQuadNum`. -/
theorem pinchRankNum_centroid_eq_quad {lam : ℝ} (hl : 0 < lam) {D J₀ J : ℕ}
    (hD : 0 < D) (hJ₀ : 0 < J₀) (hJ : 0 < J) (hJ₀D : J₀ ∣ D) (hJD : J ∣ D)
    (perm : Equiv.Perm (Fin D)) (p : Tags) :
    let old : Fin D → Fin J₀ := fun i => (jointSlot D J₀ J hJ₀ hJ perm i).1
    pinchRankNum hl hJ₀ p (fun i => coarseCentroid hl hJ₀ (old i)) old =
      pinchQuadNum hl hJ₀ p := by
  intro old
  let K : Fin J₀ → Fin J₀ → Fin J₀ → ℝ := fun a b c =>
    (incoming p lam (coarseCentroid hl hJ₀ b) (coarseCentroid hl hJ₀ a) *
      outgoing p lam (coarseCentroid hl hJ₀ b) (coarseCentroid hl hJ₀ c)) *
      nativeQCumulantDensity hl
        ![coarseCentroid hl hJ₀ a, coarseCentroid hl hJ₀ b,
          coarseCentroid hl hJ₀ c, coarseCentroid hl hJ₀ b]
  change ((D : ℝ) ^ 3)⁻¹ * ∑ i, ∑ j, ∑ k, K (old i) (old j) (old k) =
    ((J₀ : ℝ) ^ 3)⁻¹ * ∑ a, ∑ b, ∑ c, K a b c
  have h1 : ∀ a b : Fin J₀, (D : ℝ)⁻¹ * ∑ k, K a b (old k) = (J₀ : ℝ)⁻¹ * ∑ c, K a b c :=
    fun a b => sum_oldCoord_eq_avg hD hJ₀ hJ hJ₀D hJD perm (K a b)
  have h2 : ∀ a : Fin J₀, (D : ℝ)⁻¹ * ∑ j, (J₀ : ℝ)⁻¹ * ∑ c, K a (old j) c =
      (J₀ : ℝ)⁻¹ * ∑ b, (J₀ : ℝ)⁻¹ * ∑ c, K a b c :=
    fun a => sum_oldCoord_eq_avg hD hJ₀ hJ hJ₀D hJD perm (fun b => (J₀ : ℝ)⁻¹ * ∑ c, K a b c)
  have h3 := sum_oldCoord_eq_avg hD hJ₀ hJ hJ₀D hJD perm
    (fun a => (J₀ : ℝ)⁻¹ * ∑ b, (J₀ : ℝ)⁻¹ * ∑ c, K a b c)
  have hL : ((D : ℝ) ^ 3)⁻¹ * ∑ i, ∑ j, ∑ k, K (old i) (old j) (old k) =
      (D : ℝ)⁻¹ * ∑ i, (D : ℝ)⁻¹ * ∑ j, (D : ℝ)⁻¹ * ∑ k, K (old i) (old j) (old k) := by
    simp_rw [← Finset.mul_sum]; ring
  have hR : ((J₀ : ℝ) ^ 3)⁻¹ * ∑ a, ∑ b, ∑ c, K a b c =
      (J₀ : ℝ)⁻¹ * ∑ a, (J₀ : ℝ)⁻¹ * ∑ b, (J₀ : ℝ)⁻¹ * ∑ c, K a b c := by
    simp_rw [← Finset.mul_sum]; ring
  rw [hL, hR]
  simp_rw [h1, h2]
  exact h3

/-- `sample` of `thermal p lam` evaluated at old-cell centroids equals `pinchQuadDen`. -/
theorem sample_centroid_eq_quadDen {lam : ℝ} (hl : 0 < lam) {D J₀ J : ℕ}
    (hD : 0 < D) (hJ₀ : 0 < J₀) (hJ : 0 < J) (hJ₀D : J₀ ∣ D) (hJD : J ∣ D)
    (perm : Equiv.Perm (Fin D)) (p : Tags) :
    let old : Fin D → Fin J₀ := fun i => (jointSlot D J₀ J hJ₀ hJ perm i).1
    sample (fun i => coarseCentroid hl hJ₀ (old i)) (thermal p lam) =
      pinchQuadDen hl hJ₀ p :=
  sum_oldCoord_eq_avg hD hJ₀ hJ hJ₀D hJD perm (fun a => thermal p lam (coarseCentroid hl hJ₀ a))

end RankSumAndQuadrature

section DisplacementBounds

/-- Any classical quantile `classicalLocation hl j` in old block `α` lies in `coarseCellSet hl hJ₀ α`
and is within `coarseMeshDiam hl hJ₀` of `coarseCentroid hl hJ₀ α`. -/
theorem classicalLocation_sub_coarseCentroid_le {lam : ℝ} (hl : 0 < lam)
    {D J₀ : ℕ} (hD : 0 < D) (hJ₀ : 0 < J₀) (hJ₀D : J₀ ∣ D)
    (j : Fin D) (α : Fin J₀) (hblk : j.val / (D / J₀) = α.val) :
    |classicalLocation hl j - coarseCentroid hl hJ₀ α| ≤ coarseMeshDiam hl hJ₀ := by
  refine abs_sub_coarseCentroid_le hl hJ₀ α ?_
  unfold coarseCellSet
  obtain ⟨hmem_j, hcum_j, _⟩ := raw_locations hl j
  have hmem_j' : classicalLocation hl j ∈ Icc (-bohrRawRadius lam) (bohrRawRadius lam) :=
    abs_le.mp hmem_j
  have hmem_lo := coarseEndpoint_mem hl hJ₀ α.val α.isLt.le
  have hmem_hi := coarseEndpoint_mem hl hJ₀ (α.val + 1) α.isLt
  have hcum_lo := coarseEndpoint_cumulative hl hJ₀ α.val α.isLt.le
  have hcum_hi := coarseEndpoint_cumulative hl hJ₀ (α.val + 1) α.isLt
  have hsm : StrictMonoOn (cumulative lam) (Icc (-bohrRawRadius lam) (bohrRawRadius lam)) :=
    (cumulative_geometry hl).2.1
  let q := D / J₀
  have hq : 0 < q := Nat.div_pos (Nat.le_of_dvd hD hJ₀D) hJ₀
  have hDq : J₀ * q = D := Nat.mul_div_cancel' hJ₀D
  have hnat_lo : α.val * q ≤ j.val := by
    rw [← hblk]; exact Nat.div_mul_le_self j.val q
  have hnat_hi : j.val + 1 ≤ (α.val + 1) * q := by
    have hm := Nat.div_add_mod j.val q
    have hlt := Nat.mod_lt j.val hq
    rw [hblk, mul_comm] at hm
    nlinarith
  have hDp : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hJ₀p : (0 : ℝ) < (J₀ : ℝ) := Nat.cast_pos.mpr hJ₀
  have hDr : (D : ℝ) = (J₀ : ℝ) * (q : ℝ) := by exact_mod_cast hDq.symm
  have hqp : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hr_lo : (α.val : ℝ) / (J₀ : ℝ) < (j.val + 1 : ℝ) / (D : ℝ) := by
    rw [hDr, div_lt_div_iff₀ hJ₀p (mul_pos hJ₀p hqp)]
    have h1 : (α.val : ℝ) * (q : ℝ) < (j.val : ℝ) + 1 := by exact_mod_cast Nat.lt_succ_of_le hnat_lo
    nlinarith
  have hr_hi : (j.val + 1 : ℝ) / (D : ℝ) ≤ ((α.val + 1 : ℕ) : ℝ) / (J₀ : ℝ) := by
    rw [hDr, div_le_div_iff₀ (mul_pos hJ₀p hqp) hJ₀p]
    have h1 : (j.val : ℝ) + 1 ≤ ((α.val + 1 : ℕ) : ℝ) * (q : ℝ) := by exact_mod_cast hnat_hi
    nlinarith
  constructor
  · by_contra hle
    exact not_lt_of_ge (hsm.monotoneOn hmem_j' hmem_lo (not_lt.mp hle)) (by linarith [hcum_j, hcum_lo, hr_lo])
  · by_contra hlt
    exact not_le_of_gt (hsm hmem_hi hmem_j' (not_le.mp hlt)) (by linarith [hcum_j, hcum_hi, hr_hi])

/-- Average `L¹` permutation displacement of `classicalLocation hl` under `perm.symm`. -/
def permL1Disp {lam : ℝ} (hl : 0 < lam) {D : ℕ} (perm : Equiv.Perm (Fin D)) : ℝ :=
  (D : ℝ)⁻¹ * ∑ i : Fin D, |classicalLocation hl i - classicalLocation hl (perm.symm i)|

theorem permL1Disp_nonneg {lam : ℝ} (hl : 0 < lam) {D : ℕ} (perm : Equiv.Perm (Fin D)) :
    0 ≤ permL1Disp hl perm :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg D)) (Finset.sum_nonneg fun _ _ => abs_nonneg _)

/-- Exact `L²` interchange displacement bound from `physical_semigroup_displacement_le`. -/
theorem interchangeExpect_l2_disp_le {lam b τ : ℝ} (hl : 0 < lam)
    (hb0 : 0 < b) (hb1 : b ≤ 1) (hτ : 0 ≤ τ) {D : ℕ} (hD : 0 < D) :
    let r := physicalSwapRates lam b D
    interchangeExpect (physicalInterchangeRate τ r) r
      (fun σ => (D : ℝ)⁻¹ * ∑ i : Fin D, (classicalLocation hl i - classicalLocation hl (σ.symm i)) ^ 2) ≤
      τ * (3 * mehlerDispConst lam * b +
        6 * (quantileWidthConst hl * ((D : ℝ) ^ (-(2 / 3 : ℝ)))) ^ 2) := by
  intro r
  have hrate : physicalInterchangeRate τ r = τ * totalSwapRate r := by
    unfold physicalInterchangeRate; rw [max_eq_left hτ]
  have hr_sym := physicalSwapRates_symm lam b D
  have hr_nn := physicalSwapRates_nonneg lam b D
  have hpt : ∀ σ : Equiv.Perm (Fin D),
      ∑ i : Fin D, (classicalLocation hl i - classicalLocation hl (σ.symm i)) ^ 2 =
      ∑ j : Fin D, ∑ i : Fin D,
        occInd {i} σ j * (classicalLocation hl j - classicalLocation hl i) ^ 2 := by
    intro σ
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    have heq : ∀ j : Fin D, occInd {i} σ j * (classicalLocation hl j - classicalLocation hl i) ^ 2 =
        if j = σ.symm i then (classicalLocation hl j - classicalLocation hl i) ^ 2 else 0 := by
      intro j
      unfold occInd
      by_cases h : j = σ.symm i
      · subst h; simp
      · have hne : σ j ≠ i := fun he => h (by rw [← he, Equiv.symm_apply_apply])
        simp [h, hne]
    simp_rw [heq]
    rw [Finset.sum_ite_eq' Finset.univ (σ.symm i)]
    simp only [Finset.mem_univ, ↓reduceIte]; ring
  have hE : interchangeExpect (physicalInterchangeRate τ r) r
      (fun σ => (D : ℝ)⁻¹ * ∑ i : Fin D, (classicalLocation hl i - classicalLocation hl (σ.symm i)) ^ 2) =
      (1 / (D : ℝ)) * ∑ j : Fin D, ∑ i : Fin D,
        tagSemigroup r τ j i * (classicalLocation hl j - classicalLocation hl i) ^ 2 := by
    rw [hrate, one_div]
    unfold interchangeExpect
    simp_rw [hpt, mul_left_comm (interchangeProb _ _ _), ← Finset.mul_sum]
    congr 1
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp_rw [← mul_assoc, ← Finset.sum_mul]
    congr 1
    have hocc := interchangeExpect_occInd_eq_tagSemigroup hr_sym hr_nn {i} hτ j
    simpa [interchangeExpect, Matrix.mulVec, dotProduct] using hocc
  rw [hE]
  exact physical_semigroup_displacement_le hl hb0 hb1 hτ hD

/-- Expected `L¹` permutation displacement bound via Cauchy–Schwarz. -/
theorem interchangeExpect_l1_disp_le {lam b τ : ℝ} (hl : 0 < lam)
    (hb0 : 0 < b) (hb1 : b ≤ 1) (hτ : 0 ≤ τ) {D : ℕ} (hD : 0 < D) :
    let r := physicalSwapRates lam b D
    interchangeExpect (physicalInterchangeRate τ r) r (permL1Disp hl) ≤
      Real.sqrt (τ * (3 * mehlerDispConst lam * b +
        6 * (quantileWidthConst hl * ((D : ℝ) ^ (-(2 / 3 : ℝ)))) ^ 2)) := by
  intro r
  have hL : 0 ≤ physicalInterchangeRate τ r := physicalInterchangeRate_nonneg τ r
  have hDp : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hpt_cs : ∀ σ : Equiv.Perm (Fin D),
      (permL1Disp hl σ) ^ 2 ≤
        (D : ℝ)⁻¹ * ∑ i : Fin D, (classicalLocation hl i - classicalLocation hl (σ.symm i)) ^ 2 := by
    intro σ
    unfold permL1Disp
    rw [mul_pow]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := (Finset.univ : Finset (Fin D)))
      (f := fun _ => (1 : ℝ))
      (g := fun i => |classicalLocation hl i - classicalLocation hl (σ.symm i)|)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, sq_abs] at hcs
    calc ((D : ℝ)⁻¹) ^ 2 * (∑ i, |classicalLocation hl i - classicalLocation hl (σ.symm i)|) ^ 2
        ≤ ((D : ℝ)⁻¹) ^ 2 * ((D : ℝ) * ∑ i, (classicalLocation hl i - classicalLocation hl (σ.symm i)) ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
      _ = (D : ℝ)⁻¹ * ∑ i, (classicalLocation hl i - classicalLocation hl (σ.symm i)) ^ 2 := by
          field_simp [hDp.ne']
  have hE_cs : (interchangeExpect (physicalInterchangeRate τ r) r (permL1Disp hl)) ^ 2 ≤
      interchangeExpect (physicalInterchangeRate τ r) r (fun σ => (permL1Disp hl σ) ^ 2) := by
    unfold interchangeExpect
    have hp_nn : ∀ σ, 0 ≤ interchangeProb (physicalInterchangeRate τ r) r σ :=
      fun σ => interchangeProb_nonneg hL r σ
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := (Finset.univ : Finset (Equiv.Perm (Fin D))))
      (f := fun σ => Real.sqrt (interchangeProb (physicalInterchangeRate τ r) r σ))
      (g := fun σ => Real.sqrt (interchangeProb (physicalInterchangeRate τ r) r σ) * permL1Disp hl σ)
    have hL_eq : ∑ σ, Real.sqrt (interchangeProb (physicalInterchangeRate τ r) r σ) *
        (Real.sqrt (interchangeProb (physicalInterchangeRate τ r) r σ) * permL1Disp hl σ) =
        ∑ σ, interchangeProb (physicalInterchangeRate τ r) r σ * permL1Disp hl σ :=
      Finset.sum_congr rfl fun σ _ => by rw [← mul_assoc, Real.mul_self_sqrt (hp_nn σ)]
    have hR1 : ∑ σ, (Real.sqrt (interchangeProb (physicalInterchangeRate τ r) r σ)) ^ 2 = 1 := by
      simp_rw [Real.sq_sqrt (hp_nn _)]; exact interchangeProb_sum hL r
    have hR2 : ∑ σ, (Real.sqrt (interchangeProb (physicalInterchangeRate τ r) r σ) * permL1Disp hl σ) ^ 2 =
        ∑ σ, interchangeProb (physicalInterchangeRate τ r) r σ * (permL1Disp hl σ) ^ 2 :=
      Finset.sum_congr rfl fun σ _ => by rw [mul_pow, Real.sq_sqrt (hp_nn σ)]
    rw [hL_eq, hR1, hR2, one_mul] at hcs
    exact hcs
  have hmono : interchangeExpect (physicalInterchangeRate τ r) r (fun σ => (permL1Disp hl σ) ^ 2) ≤
      interchangeExpect (physicalInterchangeRate τ r) r
        (fun σ => (D : ℝ)⁻¹ * ∑ i, (classicalLocation hl i - classicalLocation hl (σ.symm i)) ^ 2) :=
    Finset.sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left (hpt_cs σ) (interchangeProb_nonneg hL r σ)
  exact Real.le_sqrt_of_sq_le ((hE_cs.trans hmono).trans (interchangeExpect_l2_disp_le hl hb0 hb1 hτ hD))

/-- Vanishing of the expected `L¹` permutation displacement on the effective M4B.1 slow schedule. -/
theorem eff_interchangeExpect_l1_disp_tendsto_zero {lam c : ℝ} (hl : 0 < lam) (hc : 0 < c)
    (L : ComplexLaboratory lam) :
    Tendsto (fun i =>
      let r := physicalSwapRates lam (effB hl c L i) (2 ^ L.N i)
      interchangeExpect (physicalInterchangeRate (effTau hl c L i) r) r (permL1Disp hl))
      atTop (𝓝 0) := by
  have hD_top : Tendsto (fun i => (2 ^ L.N i : ℕ)) atTop atTop := by
    simpa [Quenched.dimension] using (Quenched.increasing L.size).tendsto_atTop
  have hDr_top : Tendsto (fun i => ((2 ^ L.N i : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hD_top
  have hε_zero : Tendsto (selectedEpsilonTotal hl L) atTop (𝓝 0) :=
    selectedEpsilonTotal_tendsto_zero hl L
  have hθ_zero : Tendsto (selectedTheta hl L) atTop (𝓝 0) := by
    unfold selectedTheta slowScheduleTheta
    refine squeeze_zero' (Eventually.of_forall fun i => (slowScheduleTheta_pos (selectedEpsilonTotal_pos hl L i) _).le)
      (Eventually.of_forall fun _ => le_rfl) ?_
    have h1 : Tendsto (fun i => 1 / Real.log (Real.log (((2 ^ L.N i : ℕ) : ℝ) + Real.exp (Real.exp 2)))) atTop (𝓝 0) := by
      have ht1 : Tendsto (fun i => ((2 ^ L.N i : ℕ) : ℝ) + Real.exp (Real.exp 2)) atTop atTop :=
        tendsto_atTop_add_const_right atTop _ hDr_top
      exact tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp ht1))
    have h2 : Tendsto (fun i => 1 / Real.log (Real.exp 1 + 1 / selectedEpsilonTotal hl L i)) atTop (𝓝 0) := by
      have hinv : Tendsto (fun i => (selectedEpsilonTotal hl L i)⁻¹) atTop atTop :=
        Tendsto.inv_tendsto_nhdsGT_zero (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          hε_zero (Eventually.of_forall fun i => selectedEpsilonTotal_pos hl L i))
      have ht2 : Tendsto (fun i => Real.exp 1 + 1 / selectedEpsilonTotal hl L i) atTop atTop :=
        tendsto_atTop_add_const_left atTop _ (by simpa [one_div] using hinv)
      exact tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp ht2)
    simpa [Quenched.dim, Quenched.dimension] using h1.max h2
  have hlog_pow : Tendsto (fun i =>
      selectedTau L i * (quantileWidthConst hl * (((2 ^ L.N i : ℕ) : ℝ) ^ (-(2 / 3 : ℝ)))) ^ 2)
      atTop (𝓝 0) := by
    have hbase : Tendsto (fun x : ℝ => Real.log x / x ^ (4 / 3 : ℝ)) atTop (𝓝 0) := by
      refine squeeze_zero' ?_ ?_ (show Tendsto (fun x : ℝ => 3 * x⁻¹) atTop (𝓝 0) from by
        simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul 3)
      · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
        exact div_nonneg (Real.log_nonneg hx) (Real.rpow_nonneg (by linarith) _)
      · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
        have hx0 : 0 < x := by linarith
        have h1 : Real.log x ≤ 3 * x ^ (1 / 3 : ℝ) := by
          have := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx0 (1 / 3 : ℝ))
          rw [Real.log_rpow hx0] at this; linarith
        calc Real.log x / x ^ (4 / 3 : ℝ)
            ≤ (3 * x ^ (1 / 3 : ℝ)) / x ^ (4 / 3 : ℝ) :=
              div_le_div_of_nonneg_right h1 (Real.rpow_nonneg hx0.le _)
          _ = 3 * (x ^ (1 / 3 : ℝ) / x ^ (4 / 3 : ℝ)) := by ring
          _ = 3 * x⁻¹ := by
              rw [← Real.rpow_sub hx0, show (1 / 3 : ℝ) - 4 / 3 = -1 by norm_num, Real.rpow_neg_one]
    have hcomp : Tendsto (fun i =>
        4 * (quantileWidthConst hl) ^ 2 *
          (Real.log (((2 ^ L.N i : ℕ) : ℝ) + Real.exp 1) /
            (((2 ^ L.N i : ℕ) : ℝ) ^ (4 / 3 : ℝ)))) atTop (𝓝 0) := by
      have hlog_le : Tendsto (fun i =>
          Real.log (((2 ^ L.N i : ℕ) : ℝ) + Real.exp 1) /
            (((2 ^ L.N i : ℕ) : ℝ) + Real.exp 1) ^ (4 / 3 : ℝ)) atTop (𝓝 0) :=
        hbase.comp (tendsto_atTop_add_const_right atTop _ hDr_top)
      have hratio : Tendsto (fun i =>
          ((((2 ^ L.N i : ℕ) : ℝ) + Real.exp 1) / ((2 ^ L.N i : ℕ) : ℝ)) ^ (4 / 3 : ℝ))
          atTop (𝓝 (1 ^ (4 / 3 : ℝ))) := by
        refine (Real.continuousAt_rpow_const 1 (4 / 3 : ℝ) (Or.inl one_ne_zero)).tendsto.comp ?_
        have hinv : Tendsto (fun i => Real.exp 1 / ((2 ^ L.N i : ℕ) : ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop hDr_top
        have hadd1 : Tendsto (fun i => 1 + Real.exp 1 / ((2 ^ L.N i : ℕ) : ℝ)) atTop (𝓝 1) := by
          simpa using hinv.const_add 1
        refine hadd1.congr' ?_
        filter_upwards [hDr_top.eventually (eventually_gt_atTop 0)] with i hi
        field_simp [hi.ne']
      have hmul := (hlog_le.mul hratio).const_mul (4 * (quantileWidthConst hl) ^ 2)
      rw [zero_mul, mul_zero] at hmul
      refine hmul.congr' ?_
      filter_upwards [hDr_top.eventually (eventually_gt_atTop 0)] with i hi
      rw [Real.div_rpow (by linarith [Real.exp_pos 1]) hi.le]
      have hden : (((2 ^ L.N i : ℕ) : ℝ) + Real.exp 1) ^ (4 / 3 : ℝ) ≠ 0 :=
        (Real.rpow_pos_of_pos (by linarith [Real.exp_pos 1]) _).ne'
      field_simp [hden]
    refine hcomp.congr' ?_
    filter_upwards [hDr_top.eventually (eventually_gt_atTop 0)] with i hi
    unfold selectedTau slowScheduleTau
    rw [mul_pow, ← Real.rpow_natCast (((2 ^ L.N i : ℕ) : ℝ) ^ (-(2 / 3 : ℝ))) 2,
      ← Real.rpow_mul hi.le, show (-(2 / 3 : ℝ)) * ((2 : ℕ) : ℝ) = -(4 / 3 : ℝ) by norm_num,
      Real.rpow_neg hi.le]
    simp only [Quenched.dim, Quenched.dimension]; ring
  have hinside : Tendsto (fun i =>
      selectedTau L i * (3 * mehlerDispConst lam * selectedB hl L i +
        6 * (quantileWidthConst hl * (((2 ^ L.N i : ℕ) : ℝ) ^ (-(2 / 3 : ℝ)))) ^ 2))
      atTop (𝓝 0) := by
    have hcomb := (hθ_zero.const_mul (3 * mehlerDispConst lam)).add (hlog_pow.const_mul 6)
    rw [mul_zero, mul_zero, add_zero] at hcomb
    refine hcomb.congr' (Eventually.of_forall fun i => ?_)
    have htb : selectedTau L i * selectedB hl L i = selectedTheta hl L i := by
      unfold selectedB slowScheduleB selectedTau
      exact mul_div_cancel₀ _ (slowScheduleTau_pos _).ne'
    linarith only [show selectedTau L i * (3 * mehlerDispConst lam * selectedB hl L i +
        6 * (quantileWidthConst hl * ((2 ^ L.N i : ℕ) : ℝ) ^ (-(2 / 3 : ℝ))) ^ 2) =
      3 * mehlerDispConst lam * selectedTheta hl L i +
        6 * (selectedTau L i * (quantileWidthConst hl * ((2 ^ L.N i : ℕ) : ℝ) ^ (-(2 / 3 : ℝ))) ^ 2) by
      rw [← htb]; ring]
  have hsqrt : Tendsto (fun i =>
      Real.sqrt (selectedTau L i * (3 * mehlerDispConst lam * selectedB hl L i +
        6 * (quantileWidthConst hl * (((2 ^ L.N i : ℕ) : ℝ) ^ (-(2 / 3 : ℝ)))) ^ 2)))
      atTop (𝓝 0) := by
    simpa using (Real.continuous_sqrt.tendsto 0).comp hinside
  refine squeeze_zero' (Eventually.of_forall fun i => ?_) ?_ hsqrt
  · exact Finset.sum_nonneg fun σ _ => mul_nonneg
      (interchangeProb_nonneg (physicalInterchangeRate_nonneg _ _) _ σ) (permL1Disp_nonneg hl σ)
  · filter_upwards [eff_eq_selected_eventually hl hc L] with i ⟨_, _, _, _, hB_eq, hT_eq⟩
    rw [hB_eq, hT_eq]
    have hεp := selectedEpsilonTotal_pos hl L i
    exact interchangeExpect_l1_disp_le hl (slowScheduleB_pos hεp _) (slowScheduleB_le_one hεp _)
      (slowScheduleTau_pos _).le (Nat.two_pow_pos (L.N i))

end DisplacementBounds

section UniformContinuityAndRatio

private theorem truncated_lip_one {f : ℝ → ℝ} {S : Set ℝ} {M ε δ : ℝ}
    (hM : 0 ≤ M) (hδ : 0 < δ)
    (hbd : ∀ x ∈ S, |f x| ≤ M)
    (huc : ∀ x ∈ S, ∀ y ∈ S, |x - y| < δ → |f x - f y| ≤ ε)
    {x y : ℝ} (hx : x ∈ S) (hy : y ∈ S) :
    |f x - f y| ≤ ε + (2 * M / δ) * |x - y| := by
  by_cases hlt : |x - y| < δ
  · exact (huc x hx y hy hlt).trans (le_add_of_nonneg_right
      (mul_nonneg (div_nonneg (mul_nonneg zero_le_two hM) hδ.le) (abs_nonneg _)))
  · have hge : δ ≤ |x - y| := not_lt.mp hlt
    have hε : 0 ≤ ε := by simpa using huc x hx x hx (by simpa using hδ)
    have h2 : |f x - f y| ≤ 2 * M := (abs_sub _ _).trans (by linarith only [hbd x hx, hbd y hy])
    have h1 : 1 ≤ |x - y| / δ := (one_le_div hδ).mpr hge
    calc |f x - f y| ≤ 2 * M := h2
      _ ≤ 2 * M * (|x - y| / δ) := le_mul_of_one_le_right (mul_nonneg zero_le_two hM) h1
      _ = (2 * M / δ) * |x - y| := by ring
      _ ≤ ε + (2 * M / δ) * |x - y| := le_add_of_nonneg_left hε

/-- Uniform continuity and bounds of the physical weights `incoming`, `outgoing`, and `thermal`
on `Icc (-chamber lam) (chamber lam)` (preserving the continuous positive-part bath at `0`). -/
theorem physical_weights_uc_on_chamber {lam : ℝ} (hl : 0 < lam)
    (p : Tags) (hΦ : 0 < p.Φ) (hΩ : 0 < p.Ω)
    (h₁ : ContDiff ℝ 2 p.χ₁) (h₂ : ContDiff ℝ 2 p.χ₂) :
    ∃ A L m M_th : ℝ, 0 ≤ A ∧ 0 ≤ L ∧ 0 < m ∧ 0 ≤ M_th ∧
      (∀ x, |x| ≤ chamber lam → m ≤ thermal p lam x ∧ thermal p lam x ≤ M_th) ∧
      (∀ x, |x| ≤ chamber lam → ∀ y, |y| ≤ chamber lam →
        |incoming p lam y x| ≤ A ∧ |outgoing p lam y x| ≤ L) ∧
      (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        (∀ x y, |x| ≤ chamber lam → |y| ≤ chamber lam → |x - y| < δ →
          |thermal p lam x - thermal p lam y| ≤ ε) ∧
        (∀ x y z x₀ y₀ z₀,
          |x| ≤ chamber lam → |y| ≤ chamber lam → |z| ≤ chamber lam →
          |x₀| ≤ chamber lam → |y₀| ≤ chamber lam → |z₀| ≤ chamber lam →
          |x - x₀| < δ → |y - y₀| < δ → |z - z₀| < δ →
          |incoming p lam y x * outgoing p lam y z -
            incoming p lam y₀ x₀ * outgoing p lam y₀ z₀| ≤ ε)) := by
  obtain ⟨A, L, m, hb⟩ := bare_bound hl p h₁ h₂
  let K := Icc (-chamber lam) (chamber lam)
  have hKc : IsCompact K := isCompact_Icc
  have hth_c : Continuous (thermal p lam) := (thermal_reg p lam).continuous
  obtain ⟨M_th, hM_th⟩ := hKc.exists_bound_of_continuousOn hth_c.continuousOn
  have hMth_nn : 0 ≤ M_th := by
    have h0 : (0 : ℝ) ∈ K := by
      have hc := (chamber_positive hl).le; exact ⟨by linarith, hc⟩
    exact (norm_nonneg _).trans (hM_th 0 h0)
  have hresp_le1 : ∀ w : ℝ, |Joint.response p.Ω (fun _ => 1) w| ≤ 1 := by
    intro w
    unfold Joint.response emissionBath
    rw [mul_one]
    rcases le_or_gt w 0 with hw | hw
    · rw [max_eq_right hw, zero_div, abs_zero]; exact zero_le_one
    · have hden : 0 < p.Ω + w := add_pos hΩ hw
      rw [max_eq_left hw.le, abs_of_nonneg (div_nonneg hw.le hden.le), div_le_one hden]
      linarith only [hΩ]
  let gExt (z : (ℝ × ℝ) × ℝ) : ℝ :=
    (thermal p lam z.1.1 * extendedTag p lam p.χ₁ z.1.1 z.1.2 * rise z.1.1 z.1.2) *
      (extendedTag p lam p.χ₂ z.1.2 z.2 * rise z.1.2 z.2)
  have hgExt_c : Continuous gExt := by
    have hc1 := (extended_smooth hl p hΩ h₁).continuous
    have hc2 := (extended_smooth hl p hΩ h₂).continuous
    have hrise : Continuous (fun q : ℝ × ℝ => rise q.1 q.2) := by
      unfold rise; fun_prop
    exact (((hth_c.comp (continuous_fst.comp continuous_fst)).mul (hc1.comp continuous_fst)).mul
      (hrise.comp continuous_fst)).mul
      ((hc2.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)).mul
        (hrise.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))
  have hgExt_eq : ∀ x y z : ℝ, x ∈ K → y ∈ K → z ∈ K →
      gExt ((x, y), z) = incoming p lam y x * outgoing p lam y z := by
    intro x y z hx hy hz
    have hxw := (abs_le.mpr hx).trans (chamber_fits lam)
    have hyw := (abs_le.mpr hy).trans (chamber_fits lam)
    have hzw := (abs_le.mpr hz).trans (chamber_fits lam)
    dsimp only [gExt, incoming, outgoing]
    rw [mul_assoc (thermal p lam x), tag_matches hl p hΦ hΩ hxw hyw, tag_matches hl p hΦ hΩ hyw hzw]
  have hK3c : IsCompact ((K ×ˢ K) ×ˢ K) := (hKc.prod hKc).prod hKc
  refine ⟨A, L, m, M_th, hb.nn, hb.nn₂, hb.pos, hMth_nn,
    fun x hx => ⟨hb.floor x hx, (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hM_th x (abs_le.mp hx))⟩,
    fun x hx y hy => ⟨?_, ?_⟩, fun ε hε => ?_⟩
  · rw [incoming_factor, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hresp_le1 _)).trans (hb.first x hx y hy)
  · rw [outgoing_factor, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hresp_le1 _)).trans (hb.last y hy x hx)
  · obtain ⟨δ₁, hδ₁, huc₁⟩ := Metric.uniformContinuousOn_iff.mp (hKc.uniformContinuousOn_of_continuous hth_c.continuousOn) ε hε
    obtain ⟨δ₂, hδ₂, huc₂⟩ := Metric.uniformContinuousOn_iff.mp (hK3c.uniformContinuousOn_of_continuous hgExt_c.continuousOn) ε hε
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun x y hx hy hxy => ?_, fun x y z x₀ y₀ z₀ hx hy hz hx₀ hy₀ hz₀ hxx hyy hzz => ?_⟩
    · exact (huc₁ x (abs_le.mp hx) y (abs_le.mp hy) (by simpa [Real.dist_eq] using hxy.trans_le (min_le_left _ _))).le
    · rw [← hgExt_eq x y z (abs_le.mp hx) (abs_le.mp hy) (abs_le.mp hz),
        ← hgExt_eq x₀ y₀ z₀ (abs_le.mp hx₀) (abs_le.mp hy₀) (abs_le.mp hz₀)]
      have hdist : dist ((x, y), z) ((x₀, y₀), z₀) < δ₂ := by
        simp only [Prod.dist_eq, Real.dist_eq, max_lt_iff]
        exact ⟨⟨hxx.trans_le (min_le_right _ _), hyy.trans_le (min_le_right _ _)⟩,
          hzz.trans_le (min_le_right _ _)⟩
      exact (huc₂ _ ⟨⟨abs_le.mp hx, abs_le.mp hy⟩, abs_le.mp hz⟩
        _ ⟨⟨abs_le.mp hx₀, abs_le.mp hy₀⟩, abs_le.mp hz₀⟩ hdist).le

/-- Pointwise comparison between the displaced-coordinate `D⁻³` rank ratio and the deterministic
`J₀⁻³` centroid quadrature ratio on any `(Y, perm)` staying inside `[-chamber lam, chamber lam]`. -/
theorem pinchRankRatio_sub_quadRatio_le {lam : ℝ} (hl : 0 < lam)
    {p : Tags} {A L m M_th M₄ ε δ : ℝ}
    (hA : 0 ≤ A) (hL : 0 ≤ L) (hm : 0 < m) (hMth : 0 ≤ M_th) (hM₄ : 0 ≤ M₄)
    (hε : 0 < ε) (hδ : 0 < δ)
    (hth : ∀ x, |x| ≤ chamber lam → m ≤ thermal p lam x ∧ thermal p lam x ≤ M_th)
    (hw : ∀ x, |x| ≤ chamber lam → ∀ y, |y| ≤ chamber lam →
      |incoming p lam y x| ≤ A ∧ |outgoing p lam y x| ≤ L)
    (hc4 : ∀ xs : Fin 4 → ℝ, (∀ i, xs i ∈ Icc (-bohrRawRadius lam) (bohrRawRadius lam)) →
      |nativeQCumulantDensity hl xs| ≤ M₄)
    (huc_th : ∀ x y, |x| ≤ chamber lam → |y| ≤ chamber lam → |x - y| < δ →
      |thermal p lam x - thermal p lam y| ≤ ε)
    (huc_g : ∀ x y z x₀ y₀ z₀,
      |x| ≤ chamber lam → |y| ≤ chamber lam → |z| ≤ chamber lam →
      |x₀| ≤ chamber lam → |y₀| ≤ chamber lam → |z₀| ≤ chamber lam →
      |x - x₀| < δ → |y - y₀| < δ → |z - z₀| < δ →
      |incoming p lam y x * outgoing p lam y z -
        incoming p lam y₀ x₀ * outgoing p lam y₀ z₀| ≤ ε)
    {D J₀ J : ℕ} (hD : 0 < D) (hJ₀ : 0 < J₀) (hJ : 0 < J) (hJ₀D : J₀ ∣ D) (hJD : J ∣ D)
    (Y : Fin D → ℝ) (hY : ∀ i, |Y i| ≤ chamber lam)
    (perm : Equiv.Perm (Fin D)) {r_X : ℝ} (hrX : 0 ≤ r_X)
    (hclose : (D : ℝ)⁻¹ * ∑ i : Fin D, |Y i - classicalLocation hl i| ≤ r_X) :
    let old : Fin D → Fin J₀ := fun i => (jointSlot D J₀ J hJ₀ hJ perm i).1
    let ρ := r_X + permL1Disp hl perm + coarseMeshDiam hl hJ₀
    |pinchRankNum hl hJ₀ p Y old / sample Y (thermal p lam) -
      pinchQuadNum hl hJ₀ p / pinchQuadDen hl hJ₀ p| ≤
      M₄ * (1 / m * (ε + (6 * (A * L) / δ) * ρ) +
        (A * L) / m ^ 2 * (ε + (2 * M_th / δ) * ρ)) := by
  intro old ρ
  have hDp : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hJ₀p : (0 : ℝ) < (J₀ : ℝ) := Nat.cast_pos.mpr hJ₀
  let c : Fin D → ℝ := fun i => coarseCentroid hl hJ₀ (old i)
  have hc_raw : ∀ i, c i ∈ Icc (-bohrRawRadius lam) (bohrRawRadius lam) := fun i =>
    coarseCentroid_mem hl hJ₀ (old i)
  have hraw_ch : bohrRawRadius lam ≤ chamber lam := (band_inside hl).le.trans (chamber_large hl).le
  have hc_ch : ∀ i, |c i| ≤ chamber lam := fun i => (abs_le.mpr (hc_raw i)).trans hraw_ch
  have havg_dist : (D : ℝ)⁻¹ * ∑ i : Fin D, |Y i - c i| ≤ ρ := by
    have hpt : ∀ i : Fin D, |Y i - c i| ≤
        |Y i - classicalLocation hl i| +
        |classicalLocation hl i - classicalLocation hl (perm.symm i)| +
        coarseMeshDiam hl hJ₀ := by
      intro i
      have h3 : |classicalLocation hl (perm.symm i) - c i| ≤ coarseMeshDiam hl hJ₀ :=
        classicalLocation_sub_coarseCentroid_le hl hD hJ₀ hJ₀D (perm.symm i) (old i)
          (jointSlot_oldCoord hD hJ₀ hJ hJ₀D hJD perm i).symm
      linarith only [abs_sub_le (Y i) (classicalLocation hl i) (c i),
        abs_sub_le (classicalLocation hl i) (classicalLocation hl (perm.symm i)) (c i), h3]
    calc (D : ℝ)⁻¹ * ∑ i : Fin D, |Y i - c i|
        ≤ (D : ℝ)⁻¹ * ∑ i : Fin D,
            (|Y i - classicalLocation hl i| +
             |classicalLocation hl i - classicalLocation hl (perm.symm i)| +
             coarseMeshDiam hl hJ₀) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hpt i) (inv_nonneg.mpr hDp.le)
      _ = ((D : ℝ)⁻¹ * ∑ i, |Y i - classicalLocation hl i|) + permL1Disp hl perm + coarseMeshDiam hl hJ₀ := by
          unfold permL1Disp
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
          field_simp [hDp.ne']
      _ ≤ ρ := add_le_add_left (add_le_add_left hclose _) _
  have hden_Y : m ≤ sample Y (thermal p lam) := sample_cap hD hY (fun x hx => (hth x hx).1)
  have hden_Q : m ≤ pinchQuadDen hl hJ₀ p := by
    rw [← sample_centroid_eq_quadDen hl hD hJ₀ hJ hJ₀D hJD perm p]
    exact sample_cap hD hc_ch (fun x hx => (hth x hx).1)
  have hden_diff : |sample Y (thermal p lam) - pinchQuadDen hl hJ₀ p| ≤ ε + (2 * M_th / δ) * ρ := by
    rw [← sample_centroid_eq_quadDen hl hD hJ₀ hJ hJ₀D hJD perm p, WallInverse.sample, WallInverse.sample, ← mul_sub,
      ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg (inv_nonneg.mpr hDp.le)]
    have hpt : ∀ i : Fin D, |thermal p lam (Y i) - thermal p lam (c i)| ≤
        ε + (2 * M_th / δ) * |Y i - c i| := fun i =>
      truncated_lip_one (S := Icc (-chamber lam) (chamber lam)) hMth hδ
        (fun x hx => by have := hth x (abs_le.mpr hx); rw [abs_of_pos (hm.trans_le this.1)]; exact this.2)
        (fun x hx y hy hxy => huc_th x y (abs_le.mpr hx) (abs_le.mpr hy) hxy)
        (abs_le.mp (hY i)) (abs_le.mp (hc_ch i))
    calc (D : ℝ)⁻¹ * |∑ i, (thermal p lam (Y i) - thermal p lam (c i))|
        ≤ (D : ℝ)⁻¹ * ∑ i, (ε + (2 * M_th / δ) * |Y i - c i|) :=
          mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => hpt i))
            (inv_nonneg.mpr hDp.le)
      _ = ε + (2 * M_th / δ) * ((D : ℝ)⁻¹ * ∑ i, |Y i - c i|) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← Finset.mul_sum]
          field_simp [hDp.ne']
      _ ≤ ε + (2 * M_th / δ) * ρ := add_le_add le_rfl
          (mul_le_mul_of_nonneg_left havg_dist (div_nonneg (mul_nonneg zero_le_two hMth) hδ.le))
  have hnum_Q_bd : |pinchQuadNum hl hJ₀ p| ≤ A * L * M₄ := by
    rw [← pinchRankNum_centroid_eq_quad hl hD hJ₀ hJ hJ₀D hJD perm p, pinchRankNum, abs_mul,
      abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hDp.le 3))]
    have hpt : ∀ i j k : Fin D,
        |(incoming p lam (c j) (c i) * outgoing p lam (c j) (c k)) *
          nativeQCumulantDensity hl ![c i, c j, c k, c j]| ≤ A * L * M₄ := by
      intro i j k
      rw [abs_mul, abs_mul]
      refine mul_le_mul (mul_le_mul (hw (c i) (hc_ch i) (c j) (hc_ch j)).1
        (hw (c k) (hc_ch k) (c j) (hc_ch j)).2 (abs_nonneg _) hA)
        (hc4 _ (fun r => by fin_cases r <;> exact hc_raw _)) (abs_nonneg _) (mul_nonneg hA hL)
    calc ((D : ℝ) ^ 3)⁻¹ * |∑ i, ∑ j, ∑ k, _|
        ≤ ((D : ℝ) ^ 3)⁻¹ * ∑ _i : Fin D, ∑ _j : Fin D, ∑ _k : Fin D, A * L * M₄ :=
          mul_le_mul_of_nonneg_left
            ((Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun i _ =>
              (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun j _ =>
                (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun k _ => hpt i j k)
            (inv_nonneg.mpr (pow_nonneg hDp.le 3))
      _ = A * L * M₄ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hDp.ne']
  have hnum_diff : |pinchRankNum hl hJ₀ p Y old - pinchQuadNum hl hJ₀ p| ≤
      M₄ * (ε + (6 * (A * L) / δ) * ρ) := by
    rw [← pinchRankNum_centroid_eq_quad hl hD hJ₀ hJ hJ₀D hJD perm p, pinchRankNum, pinchRankNum,
      ← mul_sub, abs_mul, abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hDp.le 3))]
    have hpt : ∀ i j k : Fin D,
        |(incoming p lam (Y j) (Y i) * outgoing p lam (Y j) (Y k)) *
            nativeQCumulantDensity hl ![c i, c j, c k, c j] -
          (incoming p lam (c j) (c i) * outgoing p lam (c j) (c k)) *
            nativeQCumulantDensity hl ![c i, c j, c k, c j]| ≤
        M₄ * (ε + (2 * (A * L) / δ) * (|Y i - c i| + |Y j - c j| + |Y k - c k|)) := by
      intro i j k
      rw [← sub_mul, abs_mul, mul_comm (M₄)]
      have hg_lip : |incoming p lam (Y j) (Y i) * outgoing p lam (Y j) (Y k) -
          incoming p lam (c j) (c i) * outgoing p lam (c j) (c k)| ≤
          ε + (2 * (A * L) / δ) * (|Y i - c i| + |Y j - c j| + |Y k - c k|) := by
        by_cases hlt : |Y i - c i| < δ ∧ |Y j - c j| < δ ∧ |Y k - c k| < δ
        · exact (huc_g _ _ _ _ _ _ (hY i) (hY j) (hY k) (hc_ch i) (hc_ch j) (hc_ch k)
            hlt.1 hlt.2.1 hlt.2.2).trans (le_add_of_nonneg_right (mul_nonneg
              (div_nonneg (mul_nonneg zero_le_two (mul_nonneg hA hL)) hδ.le)
              (add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _))))
        · have hge : δ ≤ |Y i - c i| + |Y j - c j| + |Y k - c k| := by
            by_cases h1 : |Y i - c i| < δ
            · by_cases h2 : |Y j - c j| < δ
              · have h3 : δ ≤ |Y k - c k| := not_lt.mp fun h3 => hlt ⟨h1, h2, h3⟩
                linarith only [h3, abs_nonneg (Y i - c i), abs_nonneg (Y j - c j)]
              · linarith only [not_lt.mp h2, abs_nonneg (Y i - c i), abs_nonneg (Y k - c k)]
            · linarith only [not_lt.mp h1, abs_nonneg (Y j - c j), abs_nonneg (Y k - c k)]
          have hb1 := mul_le_mul (hw (Y i) (hY i) (Y j) (hY j)).1 (hw (Y k) (hY k) (Y j) (hY j)).2 (abs_nonneg _) hA
          have hb2 := mul_le_mul (hw (c i) (hc_ch i) (c j) (hc_ch j)).1 (hw (c k) (hc_ch k) (c j) (hc_ch j)).2 (abs_nonneg _) hA
          have h2 : |incoming p lam (Y j) (Y i) * outgoing p lam (Y j) (Y k) -
              incoming p lam (c j) (c i) * outgoing p lam (c j) (c k)| ≤ 2 * (A * L) := by
            have := abs_sub (incoming p lam (Y j) (Y i) * outgoing p lam (Y j) (Y k))
              (incoming p lam (c j) (c i) * outgoing p lam (c j) (c k))
            rw [abs_mul, abs_mul] at this; linarith only [this, hb1, hb2]
          have h1 : 1 ≤ (|Y i - c i| + |Y j - c j| + |Y k - c k|) / δ := (one_le_div hδ).mpr hge
          calc _ ≤ 2 * (A * L) := h2
            _ ≤ 2 * (A * L) * ((|Y i - c i| + |Y j - c j| + |Y k - c k|) / δ) :=
                le_mul_of_one_le_right (mul_nonneg zero_le_two (mul_nonneg hA hL)) h1
            _ = (2 * (A * L) / δ) * (|Y i - c i| + |Y j - c j| + |Y k - c k|) := by ring
            _ ≤ _ := le_add_of_nonneg_left hε.le
      exact mul_le_mul hg_lip (hc4 _ (fun r => by fin_cases r <;> exact hc_raw _))
        (abs_nonneg _) (add_nonneg hε.le (mul_nonneg (div_nonneg (mul_nonneg zero_le_two (mul_nonneg hA hL)) hδ.le)
          (add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _))))
    have hsum_eq : ((D : ℝ) ^ 3)⁻¹ * ∑ i : Fin D, ∑ j : Fin D, ∑ k : Fin D,
        (M₄ * (ε + (2 * (A * L) / δ) * (|Y i - c i| + |Y j - c j| + |Y k - c k|))) =
        M₄ * (ε + (6 * (A * L) / δ) * ((D : ℝ)⁻¹ * ∑ i : Fin D, |Y i - c i|)) := by
      have htri3 : (∑ i : Fin D, ∑ j : Fin D, ∑ k : Fin D, (|Y i - c i| + |Y j - c j| + |Y k - c k|)) =
          3 * (D : ℝ) ^ 2 * ∑ i : Fin D, |Y i - c i| := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← Finset.mul_sum]
        ring
      simp_rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, htri3,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hDp.ne', hδ.ne']; ring
    have habs : |∑ i : Fin D, ∑ j : Fin D, ∑ k : Fin D,
          incoming p lam (Y j) (Y i) * outgoing p lam (Y j) (Y k) *
            nativeQCumulantDensity hl ![c i, c j, c k, c j] -
        ∑ i : Fin D, ∑ j : Fin D, ∑ k : Fin D,
          incoming p lam (c j) (c i) * outgoing p lam (c j) (c k) *
            nativeQCumulantDensity hl ![c i, c j, c k, c j]| ≤
        ∑ i : Fin D, ∑ j : Fin D, ∑ k : Fin D,
          M₄ * (ε + 2 * (A * L) / δ * (|Y i - c i| + |Y j - c j| + |Y k - c k|)) := by
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun i _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun j _ => ?_
      rw [← Finset.sum_sub_distrib]
      exact (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun k _ => hpt i j k
    refine (mul_le_mul_of_nonneg_left habs (inv_nonneg.mpr (pow_nonneg hDp.le 3))).trans ?_
    rw [hsum_eq]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left havg_dist
      (div_nonneg (mul_nonneg (by norm_num) (mul_nonneg hA hL)) hδ.le))) hM₄
  -- Combine numerator and denominator differences: `a / b - c / d = (a - c) / b + c * (d - b) / (b * d)`.
  have hb_pos : 0 < sample Y (thermal p lam) := hm.trans_le hden_Y
  have hd_pos : 0 < pinchQuadDen hl hJ₀ p := hm.trans_le hden_Q
  rw [show pinchRankNum hl hJ₀ p Y old / sample Y (thermal p lam) -
        pinchQuadNum hl hJ₀ p / pinchQuadDen hl hJ₀ p =
      (pinchRankNum hl hJ₀ p Y old - pinchQuadNum hl hJ₀ p) / sample Y (thermal p lam) +
        pinchQuadNum hl hJ₀ p * (pinchQuadDen hl hJ₀ p - sample Y (thermal p lam)) /
          (sample Y (thermal p lam) * pinchQuadDen hl hJ₀ p) by field_simp [hb_pos.ne', hd_pos.ne']; ring]
  have ht1 : |(pinchRankNum hl hJ₀ p Y old - pinchQuadNum hl hJ₀ p) / sample Y (thermal p lam)| ≤
      M₄ * (1 / m * (ε + (6 * (A * L) / δ) * ρ)) := by
    rw [abs_div, abs_of_pos hb_pos]
    calc _ ≤ M₄ * (ε + (6 * (A * L) / δ) * ρ) / sample Y (thermal p lam) :=
          div_le_div_of_nonneg_right hnum_diff hb_pos.le
      _ ≤ M₄ * (ε + (6 * (A * L) / δ) * ρ) / m :=
          div_le_div_of_nonneg_left ((abs_nonneg _).trans hnum_diff) hm hden_Y
      _ = _ := by ring
  have ht2 : |pinchQuadNum hl hJ₀ p * (pinchQuadDen hl hJ₀ p - sample Y (thermal p lam)) /
        (sample Y (thermal p lam) * pinchQuadDen hl hJ₀ p)| ≤
      M₄ * ((A * L) / m ^ 2 * (ε + (2 * M_th / δ) * ρ)) := by
    rw [abs_div, abs_mul, abs_of_pos (mul_pos hb_pos hd_pos), abs_sub_comm]
    have hprod_ge : m ^ 2 ≤ sample Y (thermal p lam) * pinchQuadDen hl hJ₀ p := by
      rw [sq]; exact mul_le_mul hden_Y hden_Q hm.le hb_pos.le
    calc _ ≤ (A * L * M₄) * (ε + (2 * M_th / δ) * ρ) /
            (sample Y (thermal p lam) * pinchQuadDen hl hJ₀ p) :=
          div_le_div_of_nonneg_right
            (mul_le_mul hnum_Q_bd hden_diff (abs_nonneg _) (mul_nonneg (mul_nonneg hA hL) hM₄))
            (mul_pos hb_pos hd_pos).le
      _ ≤ (A * L * M₄) * (ε + (2 * M_th / δ) * ρ) / m ^ 2 :=
          div_le_div_of_nonneg_left
            (mul_nonneg (mul_nonneg (mul_nonneg hA hL) hM₄) ((abs_nonneg _).trans hden_diff))
            (sq_pos_of_pos hm) hprod_ge
      _ = _ := by ring
  have hma : M₄ * (1 / m * (ε + (6 * (A * L) / δ) * ρ) + (A * L) / m ^ 2 * (ε + (2 * M_th / δ) * ρ)) =
      M₄ * (1 / m * (ε + (6 * (A * L) / δ) * ρ)) + M₄ * ((A * L) / m ^ 2 * (ε + (2 * M_th / δ) * ρ)) := mul_add _ _ _
  exact (abs_add_le _ _).trans (by linarith only [ht1, ht2, hma])

end UniformContinuityAndRatio

end SixBirdsBH.Replica.Gravitational.WallChart
