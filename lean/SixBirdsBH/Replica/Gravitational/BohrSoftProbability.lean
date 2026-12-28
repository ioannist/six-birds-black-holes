import SixBirdsBH.Replica.Gravitational.BohrSoftNorm
import SixBirdsBH.Replica.Gravitational.BohrSoftSpectralReturn
import Mathlib.MeasureTheory.Measure.Prod

/-! The three source-draw allowances use one original draw and one
shared independent perturbation. -/
noncomputable section
open Matrix Finset MeasureTheory Set
open scoped Matrix BigOperators ENNReal Matrix.Norms.L2Operator

namespace SixBirdsBH.Replica.Gravitational

def softBohrUniform : Measure ℝ := volume.restrict (Set.Icc (1 : ℝ) 2)

theorem soft_bohr_uniform_probability : IsProbabilityMeasure softBohrUniform :=
  ⟨by norm_num [softBohrUniform, Real.volume_Icc]⟩

def softBohrBadCoupling {W : Type*} {D : ℕ} (B : W → Matrix (Fin D) (Fin D) ℂ)
    (ground : Fin D) : Set (W × ℝ) :=
  {p | ∃ i : Fin D, i ≠ ground ∧
      ‖softBohrCoupling (B p.1) p.2 ground i‖ < softBohrSmallBallRadius D}

private theorem soft_bohr_bad_coupling_measurable {W : Type*} [MeasurableSpace W] {D : ℕ}
    (B : W → Matrix (Fin D) (Fin D) ℂ) (ground : Fin D)
    (hB : ∀ i, Measurable fun x => B x ground i) :
    MeasurableSet (softBohrBadCoupling B ground) := by
  have h (i : Fin D) (hi : i ≠ ground) :
      MeasurableSet {p : W × ℝ | ‖softBohrCoupling (B p.1) p.2 ground i‖ < softBohrSmallBallRadius D} := by
    change MeasurableSet {p : W × ℝ | ‖B p.1 ground i +
      (if ground = i then 0 else ((plusBohrEpsilon D / (D : ℝ) * p.2 : ℝ) : ℂ))‖ <
        softBohrSmallBallRadius D}
    simp only [if_neg hi.symm]
    have hn : Measurable (fun p : W × ℝ => ‖B p.1 ground i +
        ((plusBohrEpsilon D / (D : ℝ) * p.2 : ℝ) : ℂ)‖) :=
      ((hB i).comp measurable_fst).add
        (Complex.measurable_ofReal.comp (measurable_const.mul measurable_snd)) |>.norm
    exact measurableSet_Iio.preimage hn
  rw [show softBohrBadCoupling B ground =
    ⋃ i : {i : Fin D // i ≠ ground},
      {p : W × ℝ | ‖softBohrCoupling (B p.1) p.2 ground i.val‖ < softBohrSmallBallRadius D} by
    ext p
    simp [softBohrBadCoupling]]
  exact MeasurableSet.iUnion fun i => h i.val i.property

theorem soft_bohr_joint_ground_small_ball {W : Type*} [MeasurableSpace W] (μ : Measure W)
    [IsProbabilityMeasure μ] {D : ℕ} (hD : 0 < D) (B : W → Matrix (Fin D) (Fin D) ℂ)
    (ground : Fin D) (hB : ∀ i, Measurable fun x => B x ground i) :
    (μ.prod softBohrUniform) (softBohrBadCoupling B ground) ≤
      ENNReal.ofReal ((D - 1 : ℝ) / (D : ℝ) ^ 2) := by
  letI : IsProbabilityMeasure softBohrUniform := soft_bohr_uniform_probability
  rw [Measure.prod_apply (soft_bohr_bad_coupling_measurable B ground hB)]
  calc
    _ ≤ ∫⁻ _ : W, ENNReal.ofReal ((D - 1 : ℝ) / (D : ℝ) ^ 2) ∂μ :=
      lintegral_mono fun x => soft_bohr_ground_small_ball hD (B x) ground
    _ = _ := by simp

def softBohrGoodDraw {W : Type*} {D : ℕ} (raw : W → Fin D → ℝ)
    (B : W → Matrix (Fin D) (Fin D) ℂ) (ground : Fin D) (q M : ℝ) : Set (W × ℝ) :=
  let b := bohrRawWallScale q * bohrRawWallFactor q
  let s := bohrRawSafeSpacing D (2 * b) (bohrRawPotentialMajorant q)
  {p | raw p.1 ∉ bohrRawAdjacentGaps D s ∧ p ∉ softBohrBadCoupling B ground ∧
    ‖B p.1‖ ≤ M * Real.sqrt (D : ℝ)}

theorem soft_bohr_good_draw_measurable {W : Type*} [MeasurableSpace W] {D : ℕ}
    (raw : W → Fin D → ℝ) (hraw : Measurable raw)
    (B : W → Matrix (Fin D) (Fin D) ℂ) (ground : Fin D) (q M : ℝ)
    (hB : ∀ i, Measurable fun x => B x ground i) (hNorm : Measurable fun x => ‖B x‖) :
    MeasurableSet (softBohrGoodDraw raw B ground q M) :=
  ((bohrRawAdjacentGaps_measurable D _).preimage (hraw.comp measurable_fst)).compl.inter
    ((soft_bohr_bad_coupling_measurable B ground hB).compl.inter
      (measurableSet_le (hNorm.comp measurable_fst) measurable_const))

/-- The success-event probability on the product law, with the original
normalized raw marginal and the old matrix moment price. There is only
one new real draw, irrespective of how many coupling entries are checked. -/
theorem soft_bohr_good_draw_probability {W : Type*} [MeasurableSpace W] (μ : Measure W)
    [IsProbabilityMeasure μ] {D : ℕ} (hD : 2 ≤ D) {q M : ℝ}
    (hq₀ : 0 < q) (hq₁ : q < 1) (hM : 0 < M) (raw : W → Fin D → ℝ) (hraw : Measurable raw)
    (hRawLaw : let b := bohrRawWallScale q * bohrRawWallFactor q
      Measure.map raw μ = bohrRawSpectrumLaw D (bohrRawPotential q) (-b) b)
    (B : W → Matrix (Fin D) (Fin D) ℂ) (ground : Fin D)
    (hB : ∀ i, Measurable fun x => B x ground i) (hNorm : Measurable fun x => ‖B x‖)
    (hMoment : (∫⁻ x, ENNReal.ofReal (‖B x‖ ^ 2) ∂μ) ≤ ENNReal.ofReal (M ^ 2)) :
    ENNReal.ofReal (1 - 2 / (D : ℝ) - (D - 1 : ℝ) / (D : ℝ) ^ 2) ≤
      (μ.prod softBohrUniform) (softBohrGoodDraw raw B ground q M) := by
  let ν := μ.prod softBohrUniform
  letI : IsProbabilityMeasure softBohrUniform := soft_bohr_uniform_probability
  let b := bohrRawWallScale q * bohrRawWallFactor q
  let s := bohrRawSafeSpacing D (2 * b) (bohrRawPotentialMajorant q)
  let A := raw ⁻¹' bohrRawAdjacentGaps D s
  let C := softBohrBadCoupling B ground
  let N := {x : W | M * Real.sqrt (D : ℝ) < ‖B x‖}
  have hA : MeasurableSet A := (bohrRawAdjacentGaps_measurable D s).preimage hraw
  have hC : MeasurableSet C := soft_bohr_bad_coupling_measurable B ground hB
  have hN : MeasurableSet N := measurableSet_lt measurable_const hNorm
  have hAm : μ A ≤ ENNReal.ofReal (1 / (D : ℝ)) := by
    rw [show μ A = Measure.map raw μ (bohrRawAdjacentGaps D s) from
      (Measure.map_apply hraw (bohrRawAdjacentGaps_measurable D s)).symm]
    rw [show Measure.map raw μ = bohrRawSpectrumLaw D (bohrRawPotential q) (-b) b from hRawLaw]
    exact (bohr_soft_actual_raw_spacing_normalized hD hq₀ hq₁).2
  have hCm := soft_bohr_joint_ground_small_ball μ (by omega : 0 < D) B ground hB
  have hNm := soft_bohr_norm_tail μ (by omega : 0 < D) B hNorm hM hMoment
  let bad := ((A ×ˢ (Set.univ : Set ℝ)) ∪ C) ∪ (N ×ˢ (Set.univ : Set ℝ))
  have hb : MeasurableSet bad := ((hA.prod MeasurableSet.univ).union hC).union
    (hN.prod MeasurableSet.univ)
  have he : softBohrGoodDraw raw B ground q M = badᶜ := by
    ext p
    simp [softBohrGoodDraw, bad, A, C, N, b, s, not_lt, and_assoc]
  have hD' : (1 : ℝ) ≤ D := by exact_mod_cast (show 1 ≤ D by omega)
  have ha : 0 ≤ (1 : ℝ) / D := by positivity
  have hc : 0 ≤ (D - 1 : ℝ) / (D : ℝ) ^ 2 := div_nonneg (sub_nonneg.mpr hD') (sq_nonneg _)
  have hbad : ν bad ≤ ENNReal.ofReal (2 / (D : ℝ) + (D - 1 : ℝ) / (D : ℝ) ^ 2) := by
    calc
      _ ≤ ν ((A ×ˢ (Set.univ : Set ℝ)) ∪ C) + ν (N ×ˢ (Set.univ : Set ℝ)) := measure_union_le _ _
      _ ≤ ν (A ×ˢ (Set.univ : Set ℝ)) + ν C + ν (N ×ˢ (Set.univ : Set ℝ)) :=
        add_le_add_left (measure_union_le _ _) _
      _ ≤ ENNReal.ofReal (1 / (D : ℝ)) + ENNReal.ofReal ((D - 1 : ℝ) / (D : ℝ) ^ 2) +
          ENNReal.ofReal (1 / (D : ℝ)) := by
        dsimp [ν]
        simp only [Measure.prod_prod, measure_univ, mul_one]
        exact add_le_add (add_le_add hAm hCm) hNm
      _ = _ := by
        rw [← ENNReal.ofReal_add ha hc, ← ENNReal.ofReal_add (add_nonneg ha hc) ha]
        congr 1
        ring
  rw [he, measure_compl hb (measure_ne_top ν bad), measure_univ]
  rw [show 1 - 2 / (D : ℝ) - (D - 1 : ℝ) / (D : ℝ) ^ 2 =
    1 - (2 / (D : ℝ) + (D - 1 : ℝ) / (D : ℝ) ^ 2) by ring,
    ENNReal.ofReal_sub 1 (add_nonneg (by positivity) hc), ENNReal.ofReal_one]
  exact tsub_le_tsub_left hbad _

#print axioms soft_bohr_uniform_probability
#print axioms soft_bohr_joint_ground_small_ball
#print axioms soft_bohr_good_draw_probability

end SixBirdsBH.Replica.Gravitational
