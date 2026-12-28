import SixBirdsBH.Replica.Gravitational.BohrPlusSource
import Mathlib.Analysis.Complex.Norm

/-! The shared real perturbation of the corrected soft source and its
source-conditional ground-coupling bound. -/
noncomputable section
open Matrix Finset MeasureTheory Set
open scoped Matrix BigOperators

namespace SixBirdsBH.Replica.Gravitational

def softBohrCoupling {D : ℕ} (B : Matrix (Fin D) (Fin D) ℂ) (ξ : ℝ) :
    Matrix (Fin D) (Fin D) ℂ :=
  fun j i => B j i + if j = i then 0 else ((plusBohrEpsilon D / D * ξ : ℝ) : ℂ)

def softBohrSmallBallRadius (D : ℕ) : ℝ := plusBohrEpsilon D / (2 * (D : ℝ) ^ 3)

private theorem affine_complex_small_ball (z : ℂ) {k b : ℝ} (hk : 0 < k) :
    volume {ξ : ℝ | ‖z + ((k * ξ : ℝ) : ℂ)‖ < b} ≤ ENNReal.ofReal (2 * b / k) := by
  have hsub : {ξ : ℝ | ‖z + ((k * ξ : ℝ) : ℂ)‖ < b} ⊆
      Set.Ioo ((-b - z.re) / k) ((b - z.re) / k) := by
    intro ξ hξ
    have h := (Complex.abs_re_le_norm (z + ((k * ξ : ℝ) : ℂ))).trans_lt hξ
    rw [Complex.add_re, Complex.ofReal_re, abs_lt] at h
    exact ⟨(div_lt_iff₀ hk).mpr (by linarith), (lt_div_iff₀ hk).mpr (by linarith)⟩
  refine (measure_mono hsub).trans_eq ?_
  rw [Real.volume_Ioo]
  congr 1
  ring

/-- Conditional on the entire old draw, the one shared `ξ` has the
uniform law on `[1,2]`. The probability of any small ground coupling is
at most `(D-1)/D^2`, even when the cancellation intervals coincide. -/
theorem soft_bohr_ground_small_ball {D : ℕ} (hD : 0 < D)
    (B : Matrix (Fin D) (Fin D) ℂ) (ground : Fin D) :
    (volume.restrict (Set.Icc (1 : ℝ) 2))
      {ξ : ℝ | ∃ i : Fin D, i ≠ ground ∧ ‖softBohrCoupling B ξ ground i‖ < softBohrSmallBallRadius D}
        ≤ ENNReal.ofReal (((D : ℝ) - 1) / (D : ℝ) ^ 2) := by
  let μ := volume.restrict (Set.Icc (1 : ℝ) 2)
  let bad (i : Fin D) := {ξ : ℝ | ‖softBohrCoupling B ξ ground i‖ < softBohrSmallBallRadius D}
  let k := plusBohrEpsilon D / (D : ℝ)
  let b := softBohrSmallBallRadius D
  have hD' : 0 < (D : ℝ) := by exact_mod_cast hD
  have hε : 0 < plusBohrEpsilon D := by unfold plusBohrEpsilon; positivity
  have hk : 0 < k := div_pos hε hD'
  have hid : 2 * b / k = 1 / (D : ℝ) ^ 2 := by
    unfold b k softBohrSmallBallRadius
    field_simp
  have hbound (i : Fin D) (hi : i ≠ ground) : μ (bad i) ≤ ENNReal.ofReal (1 / (D : ℝ) ^ 2) := by
    have he : bad i = {ξ : ℝ | ‖B ground i + ((k * ξ : ℝ) : ℂ)‖ < b} := by
      ext ξ
      simp [bad, softBohrCoupling, hi.symm, b, k]
    rw [he, ← hid]
    exact (Measure.restrict_le_self _).trans (affine_complex_small_ball (B ground i) hk)
  have hset : {ξ : ℝ | ∃ i : Fin D, i ≠ ground ∧ ‖softBohrCoupling B ξ ground i‖ < b} =
      ⋃ i ∈ (univ.erase ground : Finset (Fin D)), bad i := by
    ext ξ
    simp [bad, b]
  change μ {ξ : ℝ | ∃ i : Fin D, i ≠ ground ∧ ‖softBohrCoupling B ξ ground i‖ < b} ≤ _
  rw [hset]
  calc
    _ ≤ ∑ i ∈ univ.erase ground, μ (bad i) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _i ∈ univ.erase ground, ENNReal.ofReal (1 / (D : ℝ) ^ 2) :=
      Finset.sum_le_sum fun i hi => hbound i (mem_erase.mp hi).1
    _ = _ := by
      rw [Finset.sum_const, Finset.card_erase_of_mem (mem_univ _), Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [Nat.cast_sub (by omega : 1 ≤ D)]
      simp [div_eq_mul_inv]

#print axioms soft_bohr_ground_small_ball

end SixBirdsBH.Replica.Gravitational
