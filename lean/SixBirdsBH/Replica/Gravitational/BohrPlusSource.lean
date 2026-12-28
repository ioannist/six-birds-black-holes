import SixBirdsBH.Replica.Gravitational.BohrDarkRecovery
import SixBirdsBH.Replica.Gravitational.BohrClockCoupling
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! The selected PLUS perturbation of the same DARK source. -/
noncomputable section
open Matrix MeasureTheory Set
open scoped Matrix

namespace SixBirdsBH.Replica.Gravitational

def plusBohrEpsilon (D : ℕ) : ℝ := ((D : ℝ) ^ 3)⁻¹

def plusBohrEnergy {D : ℕ} (E : Fin D → ℝ) (Φ ξ : ℝ) (i : Fin D) : ℝ :=
  darkBohrEnergy E i + (1 / (4 * Φ)) * plusBohrEpsilon D * ξ * ((i.val : ℝ) / D)

def plusBohrCoupling {D : ℕ} (B : Matrix (Fin D) (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ :=
  fun j i => darkBohrCoupling B j i +
    if (j.val = 0 ∧ i.val ≠ 0) ∨ (i.val = 0 ∧ j.val ≠ 0) then
      ((plusBohrEpsilon D / Real.sqrt (D - 1 : ℝ) : ℝ) : ℂ) else 0

theorem plus_bohr_ground_coupling {D : ℕ} (hD : 0 < D) (B : Matrix (Fin D) (Fin D) ℂ)
    {i : Fin D} (hi : i.val ≠ 0) :
    plusBohrCoupling B ⟨0, hD⟩ i = ((plusBohrEpsilon D / Real.sqrt (D - 1 : ℝ) : ℝ) : ℂ) := by
  simp [plusBohrCoupling, darkBohrCoupling, hi]

theorem plus_bohr_energy_bounds {D : ℕ} (hD : 0 < D) (E : Fin D → ℝ)
    {Φ ξ cap : ℝ} (hΦ : 0 < Φ) (hξ : ξ ∈ Icc 1 2) (hcap : 0 ≤ cap)
    (hE : ∀ i, E i ∈ Icc 0 cap) :
    plusBohrEnergy E Φ ξ ⟨0, hD⟩ = 0 ∧
      ∀ i : Fin D, i.val ≠ 0 →
        plusBohrEnergy E Φ ξ i ∈ Icc ((1 / (4 * Φ)) * plusBohrEpsilon D / D)
          (cap + 2 * (1 / (4 * Φ)) * plusBohrEpsilon D) := by
  let a := (1 / (4 * Φ)) * plusBohrEpsilon D
  have hD' : 0 < (D : ℝ) := by exact_mod_cast hD
  have ha : 0 ≤ a := by dsimp [a, plusBohrEpsilon]; positivity
  refine ⟨by simp [plusBohrEnergy, darkBohrEnergy], ?_⟩
  intro i hi
  have hi₀ : (1 : ℝ) ≤ i.val := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hi
  have hi₁ : (i.val : ℝ) ≤ D := by exact_mod_cast i.isLt.le
  have hdark : darkBohrEnergy E i ∈ Icc 0 cap := by
    unfold darkBohrEnergy
    split
    · exact ⟨le_rfl, hcap⟩
    · exact hE i
  rw [Set.mem_Icc, plusBohrEnergy, mul_assoc 2 (1 / (4 * Φ)) (plusBohrEpsilon D)]
  change a / D ≤ darkBohrEnergy E i + a * ξ * (i.val / D) ∧
    darkBohrEnergy E i + a * ξ * (i.val / D) ≤ cap + 2 * a
  have hξ₀ : 0 ≤ ξ := zero_le_one.trans hξ.1
  have hb₀ : 0 ≤ (i.val : ℝ) / D := by positivity
  have hb₁ : (i.val : ℝ) / D ≤ 1 := (div_le_one hD').mpr hi₁
  have hl := mul_le_mul hξ.1 (div_le_div_of_nonneg_right hi₀ hD'.le)
    (by positivity : 0 ≤ (1 : ℝ) / D) hξ₀
  have hu := mul_le_mul hξ.2 hb₁ hb₀ (by norm_num : (0 : ℝ) ≤ 2)
  constructor
  · have h := mul_le_mul_of_nonneg_left hl ha
    rw [one_mul, ← mul_div_assoc, mul_one] at h
    rw [mul_assoc]
    exact h.trans (le_add_of_nonneg_left hdark.1)
  · have h := mul_le_mul_of_nonneg_left hu ha
    rw [mul_one, mul_comm a 2] at h
    rw [mul_assoc]
    exact add_le_add hdark.2 h

private def plusBohrCollision {D : ℕ} (E : Fin D → ℝ) (Φ : ℝ)
    (p : Fin D × Fin D) : ℝ :=
  (darkBohrEnergy E p.2 - darkBohrEnergy E p.1) /
    ((1 / (4 * Φ)) * plusBohrEpsilon D * ((p.1.val : ℝ) / D - (p.2.val : ℝ) / D))

/-- Conditional on any fixed original draw, independent uniform
perturbation of the slope gives a simple PLUS spectrum almost surely. -/
theorem plus_bohr_simple_almost_sure {D : ℕ} (hD : 0 < D) (E : Fin D → ℝ)
    {Φ : ℝ} (hΦ : 0 < Φ) :
    ∀ᵐ ξ ∂(volume.restrict (Icc (1 : ℝ) 2)), Function.Injective (plusBohrEnergy E Φ ξ) := by
  let bad : Finset ℝ := Finset.univ.image (plusBohrCollision E Φ)
  have hnull : volume (bad : Set ℝ) = 0 := bad.finite_toSet.measure_zero volume
  have hr : (volume.restrict (Icc (1 : ℝ) 2)) (bad : Set ℝ) = 0 :=
    le_antisymm ((Measure.restrict_le_self (s := Icc (1 : ℝ) 2) (μ := volume) bad).trans_eq hnull) bot_le
  apply ae_iff.mpr
  apply measure_mono_null (t := (bad : Set ℝ)) _ hr
  intro ξ hξ
  change ¬ Function.Injective (plusBohrEnergy E Φ ξ) at hξ
  unfold Function.Injective at hξ
  push_neg at hξ
  obtain ⟨i, j, he, hij⟩ := hξ
  have hD' : 0 < (D : ℝ) := by exact_mod_cast hD
  have hne : (i.val : ℝ) ≠ j.val := by
    intro h
    exact hij (Fin.ext (by exact_mod_cast h))
  have hdiv : (i.val : ℝ) / D - (j.val : ℝ) / D ≠ 0 :=
    sub_ne_zero.mpr fun h => hne ((div_left_inj' hD'.ne').mp h)
  have hpos : 0 < (1 / (4 * Φ)) * plusBohrEpsilon D := by unfold plusBohrEpsilon; positivity
  have hroot : plusBohrCollision E Φ (i, j) = ξ := by
    unfold plusBohrCollision
    apply (div_eq_iff (mul_ne_zero hpos.ne' hdiv)).mpr
    unfold plusBohrEnergy at he
    linear_combination -he
  exact Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, hroot⟩

def plusBohrGroundRate (D : ℕ) (q Φ g Ω cap : ℝ) : ℝ :=
  let a := (1 / (4 * Φ)) * plusBohrEpsilon D
  g ^ 2 * selectedBohrCouplingScale q ^ 2 * plusBohrEpsilon D ^ 2 / (D - 1 : ℝ) *
    (a / D) / (Ω + cap + 2 * a)

/-- Every excited source level of the explicit PLUS modification has the
same added direct-ground coupling and the stated positive rate minorant. -/
theorem plus_bohr_ground_rate_bound {D : ℕ} (hD : 2 ≤ D) (E : Fin D → ℝ)
    (B : Matrix (Fin D) (Fin D) ℂ) {q Φ g Ω ξ cap : ℝ}
    (hq₀ : 0 < q) (hq₁ : q < 1) (hΦ : 0 < Φ) (hg : 0 < g) (hΩ : 0 < Ω)
    (hξ : ξ ∈ Icc 1 2) (hcap : 0 ≤ cap) (hE : ∀ i, E i ∈ Icc 0 cap)
    (i : Fin D) (hi : i.val ≠ 0) :
    0 < plusBohrGroundRate D q Φ g Ω cap ∧
      plusBohrGroundRate D q Φ g Ω cap ≤
        bohrSimpleTransitionRate (plusBohrEnergy E Φ ξ)
          (selectedBohrCoupling q (plusBohrCoupling B)) g Ω i ⟨0, by omega⟩ := by
  let a := (1 / (4 * Φ)) * plusBohrEpsilon D
  let u := plusBohrEnergy E Φ ξ i
  let d : ℝ := D
  have hd : 0 < d := by dsimp [d]; exact_mod_cast (show 0 < D by omega)
  have hd₁ : 0 < d - 1 := by
    have h : (2 : ℝ) ≤ d := by dsimp [d]; exact_mod_cast hD
    linarith
  have heps : 0 < plusBohrEpsilon D := by unfold plusBohrEpsilon; positivity
  have ha : 0 < a := by dsimp [a]; positivity
  have halpha : 0 < selectedBohrCouplingScale q := by
    unfold selectedBohrCouplingScale
    apply inv_pos.mpr
    apply Real.sqrt_pos.mpr
    exact mul_pos (neg_pos.mpr (Real.log_neg hq₀ hq₁)) (pow_pos (sub_pos.mpr hq₁) _)
  have hD₀ : 0 < D := by omega
  obtain ⟨h0, hu⟩ := plus_bohr_energy_bounds hD₀ E hΦ hξ hcap hE
  have hl : a / d ≤ u := (hu i hi).1
  have hh : u ≤ cap + 2 * a := by
    dsimp [u, a]
    nlinarith only [(hu i hi).2]
  have hu₀ : 0 ≤ u := (div_pos ha hd).le.trans hl
  have hb : a / d / (Ω + cap + 2 * a) ≤ emissionBath Ω u := by
    rw [emissionBath, max_eq_left hu₀]
    apply div_le_div₀ (by positivity) hl (by positivity)
    linarith
  have hr : 0 < plusBohrGroundRate D q Φ g Ω cap := by
    unfold plusBohrGroundRate
    dsimp only
    positivity
  refine ⟨hr, ?_⟩
  unfold bohrSimpleTransitionRate selectedBohrCoupling
  rw [Matrix.smul_apply, smul_eq_mul, Complex.normSq_mul, Complex.normSq_ofReal,
    plus_bohr_ground_coupling hD₀ B hi, Complex.normSq_ofReal, h0, sub_zero,
    ← pow_two (plusBohrEpsilon D / Real.sqrt (D - 1 : ℝ)),
    div_pow, Real.sq_sqrt hd₁.le]
  change _ ≤ g ^ 2 * emissionBath Ω u *
    (selectedBohrCouplingScale q * selectedBohrCouplingScale q *
      (plusBohrEpsilon D ^ 2 / (d - 1)))
  calc
    _ = (g ^ 2 * selectedBohrCouplingScale q ^ 2 * (plusBohrEpsilon D ^ 2 / (d - 1))) *
        (a / d / (Ω + cap + 2 * a)) := by dsimp [plusBohrGroundRate, a, d]; ring
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left hb
        (by positivity : 0 ≤ g ^ 2 * selectedBohrCouplingScale q ^ 2 *
          (plusBohrEpsilon D ^ 2 / (d - 1)))
      convert h using 1 <;> ring

#print axioms plus_bohr_ground_coupling
#print axioms plus_bohr_energy_bounds
#print axioms plus_bohr_simple_almost_sure
#print axioms plus_bohr_ground_rate_bound

end SixBirdsBH.Replica.Gravitational
