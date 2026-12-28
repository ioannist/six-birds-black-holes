import SixBirdsBH.Replica.Gravitational.BohrRawPotential
import SixBirdsBH.Replica.Gravitational.BohrSoftSpectrum

/-! Return from the ordered raw spacing event through the same monotone
latent map and the exact soft energies. -/
noncomputable section
open Set

namespace SixBirdsBH.Replica.Gravitational

theorem bohr_raw_spacing_separates {D : ℕ} (x : Fin D → ℝ) (hx : StrictMono x) {s : ℝ}
    (hgap : x ∉ bohrRawAdjacentGaps D s) {i j : Fin D} (hij : i < j) : s ≤ x j - x i := by
  let k : Fin (D - 1) := ⟨i.val, by have hi := i.isLt; have hj := j.isLt; omega⟩
  have hl : bohrAdjacentLower k = i := rfl
  have hu : bohrAdjacentUpper k ≤ j := by
    change i.val + 1 ≤ j.val
    omega
  have hstep : i < bohrAdjacentUpper k := by
    change i.val < i.val + 1
    omega
  have hp := sub_pos.mpr (hx hstep)
  have hd : s ≤ x (bohrAdjacentUpper k) - x i := by
    by_contra hn
    exact hgap (mem_iUnion.mpr ⟨k, by
      change x (bohrAdjacentUpper k) - x (bohrAdjacentLower k) ∈ Set.Ioo 0 s
      rw [hl]
      exact ⟨hp, lt_of_not_ge hn⟩⟩)
  exact hd.trans (sub_le_sub_right (hx.monotone hu) _)

/-- Quantitative lower bound for all the soft energy gaps after the
same compact latent map. The hypotheses on the map are its deterministic
value and derivative prices on the raw wall. -/
theorem bohr_soft_spectral_gap_return {D : ℕ} (hD : 2 ≤ D) {q Φ S s : ℝ}
    (hq₀ : 0 < q) (hq₁ : q < 1) (hΦ : 0 < Φ) (hS : 0 ≤ S) (hs : 0 < s)
    (x : Fin D → ℝ) (f : ℝ → ℝ)
    (hx : x ∈ bohrOrderedSpectrum D (-(bohrRawWallScale q * bohrRawWallFactor q))
      (bohrRawWallScale q * bohrRawWallFactor q))
    (hgap : x ∉ bohrRawAdjacentGaps D s)
    (hf : Differentiable ℝ f)
    (hDisp : ∀ t ∈ Set.Icc (-(bohrRawWallScale q * bohrRawWallFactor q))
      (bohrRawWallScale q * bohrRawWallFactor q), |f t - t| ≤ S)
    (hSlope : ∀ t ∈ Set.Icc (-(bohrRawWallScale q * bohrRawWallFactor q))
      (bohrRawWallScale q * bohrRawWallFactor q), 1 / 2 ≤ deriv f t) :
    let c := 1 / (2 * Φ * (-Real.log q) ^ 2)
    let dstar := 1 / (4 * Φ)
    let Aq := c * (bohrRawWallFactor q - 1 + S / bohrRawWallScale q)
    let R := 2 * c + Aq
    let Δ := (2 * c * (dstar * plusBohrEpsilon D) ^ 2 /
      (2 * (Real.sqrt (R ^ 2 + dstar ^ 2)) ^ 3)) * (c / bohrRawWallScale q * (s / 2))
    let E := softBohrEnergy q Φ (fun i => f (x i))
    0 < Δ ∧ StrictAnti E ∧
      ∀ i j : Fin D, i < j → E i - E j ∈ Set.Icc Δ (2 * c) := by
  let a := bohrRawWallScale q
  let L := bohrRawWallFactor q
  let c := 1 / (2 * Φ * (-Real.log q) ^ 2)
  let dstar := 1 / (4 * Φ)
  let d := dstar * plusBohrEpsilon D
  let Aq := c * (L - 1 + S / a)
  let R := 2 * c + Aq
  let m := 2 * c * d ^ 2 / (2 * (Real.sqrt (R ^ 2 + dstar ^ 2)) ^ 3)
  let Δ := m * (c / a * (s / 2))
  let y (i : Fin D) := f (x i)
  let u (i : Fin D) := selectedBohrEnergy q Φ y i
  let E := softBohrEnergy q Φ y
  have ha : 0 < a := div_pos (by norm_num) (Real.sqrt_pos.mpr (sub_pos.mpr hq₁))
  have hL : 1 ≤ L := bohr_raw_wall_factor_ge_one q
  have hlambda : 0 < -Real.log q := neg_pos.mpr (Real.log_neg hq₀ hq₁)
  have hc : 0 < c := by dsimp [c]; positivity
  have hc₂ : 0 < 2 * c := by positivity
  have hdstar : 0 < dstar := by dsimp [dstar]; positivity
  have hD₁ : (1 : ℝ) ≤ D := by exact_mod_cast (show 1 ≤ D by omega)
  have hD0 : (0 : ℝ) < D := by linarith
  have heps : 0 < plusBohrEpsilon D := by unfold plusBohrEpsilon; positivity
  have heps₁ : plusBohrEpsilon D ≤ 1 := by
    unfold plusBohrEpsilon
    exact inv_le_one_of_one_le₀ (one_le_pow₀ hD₁)
  have hd : 0 < d := mul_pos hdstar heps
  have hdmax : d ≤ dstar := mul_le_of_le_one_right hdstar.le heps₁
  have hm : 0 < m := by dsimp [m]; positivity
  have hΔ : 0 < Δ := by dsimp [Δ]; positivity
  have hE (i : Fin D) : E i = softBohrEnergyTransform d (2 * c) (u i) := by
    have hC : 1 / (Φ * (-Real.log q) ^ 2) = 2 * c := by
      unfold c
      field_simp [hΦ.ne', hlambda.ne']
    change softBohrEnergyTransform d (1 / (Φ * (-Real.log q) ^ 2)) (u i) = _
    rw [hC]
  have hu (i : Fin D) : u i = c * (1 - y i / a) := by
    simp [u, c, selectedBohrEnergy, a, bohrRawWallScale, div_eq_mul_inv, mul_comm]
  have hcompact (i : Fin D) : u i ∈ Set.Icc (-Aq) R := by
    have hb (i : Fin D) : y i / a ∈ Set.Icc (-L - S / a) (L + S / a) := by
      have hh := abs_le.mp (hDisp (x i) (hx.2 i))
      constructor
      · apply (le_div_iff₀ ha).mpr
        have he : (-L - S / a) * a = -(a * L) - S := by field_simp [ha.ne']
        rw [he]
        have hLower : -S ≤ y i - x i := hh.1
        linarith [(hx.2 i).1]
      · apply (div_le_iff₀ ha).mpr
        have he : (L + S / a) * a = a * L + S := by field_simp [ha.ne']
        rw [he]
        have hUpper : y i - x i ≤ S := hh.2
        linarith [(hx.2 i).2]
    rw [hu]
    constructor
    · have h := mul_le_mul_of_nonneg_left (hb i).2 hc.le
      dsimp [Aq]
      nlinarith only [h]
    · have h := mul_le_mul_of_nonneg_left (hb i).1 hc.le
      dsimp [R, Aq]
      nlinarith only [h]
  have hsep {i j : Fin D} (hij : i < j) : E i - E j ∈ Set.Icc Δ (2 * c) := by
    have hxgap := bohr_raw_spacing_separates x hx.1 hgap hij
    have hsa : (1 / 2 : ℝ) * (x j - x i) ≤ y j - y i :=
      (convex_Icc _ _).mul_sub_le_image_sub_of_le_deriv hf.continuous.continuousOn
        hf.differentiableOn (fun t ht => hSlope t (interior_subset ht))
        (x i) (hx.2 i) (x j) (hx.2 j) (hx.1.monotone hij.le)
    have hdiff : u i - u j = c / a * (y j - y i) := by
      rw [hu, hu]
      ring
    have hLgap : c / a * (s / 2) ≤ u i - u j := by
      rw [hdiff]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have horder : u j ≤ u i := by
      have h : 0 < c / a * (s / 2) := by positivity
      linarith
    have hflo := soft_bohr_energy_gap hd hc₂ hdmax horder
      (show -R ≤ u j - 2 * c by dsimp [R]; linarith [(hcompact j).1]) (hcompact i).2
    have hhiI := (soft_bohr_energy_range hd hc₂ (u i)).2
    have hhiJ := (soft_bohr_energy_range hd hc₂ (u j)).1
    rw [hE, hE]
    exact ⟨(mul_le_mul_of_nonneg_left hLgap hm.le).trans hflo, by linarith⟩
  exact ⟨hΔ, (fun _ _ h => sub_pos.mp (hΔ.trans_le (hsep h).1)), fun _ _ h => hsep h⟩

#print axioms bohr_raw_spacing_separates
#print axioms bohr_soft_spectral_gap_return

end SixBirdsBH.Replica.Gravitational
