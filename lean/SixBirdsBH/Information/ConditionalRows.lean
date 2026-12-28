import SixBirdsBH.Information.FiniteKL
import Mathlib.Tactic

noncomputable section
open scoped BigOperators ENNReal

namespace SixBirdsBH.Information

variable {X Y Z : Type*} [Fintype X] [Fintype Y] [DecidableEq Y] [Fintype Z]

theorem micro_le_weighted_conditional (μ : FiniteLaw X) (q : X → Y)
    (P : X → FiniteLaw Z) (x : X) (z : Z) :
    μ.mass x * (P x).mass z ≤
      (μ.push q).mass (q x) * (μ.conditional q P (q x)).mass z := by
  rw [FiniteLaw.weighted_conditional]
  have h := Finset.single_le_sum
    (f := fun a : X => if q a = q x then μ.mass a * (P a).mass z else 0)
    (s := Finset.univ)
    (fun a _ => by dsimp only; split; exact mul_nonneg (μ.nonneg a) ((P a).nonneg z); exact le_rfl)
    (Finset.mem_univ x)
  simpa using h

theorem conditional_pos_of_micro_pos (μ : FiniteLaw X) (q : X → Y)
    (P : X → FiniteLaw Z) (x : X) (z : Z)
    (hx : 0 < μ.mass x) (hz : 0 < (P x).mass z) :
    0 < (μ.conditional q P (q x)).mass z := by
  have hprod : 0 < (μ.push q).mass (q x) * (μ.conditional q P (q x)).mass z :=
    lt_of_lt_of_le (mul_pos hx hz) (micro_le_weighted_conditional μ q P x z)
  exact (mul_pos_iff.mp hprod).resolve_right (by
    rintro ⟨hneg, _⟩
    exact (not_lt_of_ge ((μ.push q).nonneg (q x))) hneg) |>.2

theorem micro_supported_by_conditional (μ : FiniteLaw X) (q : X → Y)
    (P : X → FiniteLaw Z) (x : X) (hx : 0 < μ.mass x) :
    SupportedBy (P x) (μ.conditional q P (q x)) := by
  intro z hz
  by_contra hp
  have hpos := conditional_pos_of_micro_pos μ q P x z hx
    (lt_of_le_of_ne ((P x).nonneg z) (Ne.symm hp))
  exact (ne_of_gt hpos) hz

/-- All real test functions are integrated against the derived conditional
rows. This is a finite-sum theorem, not a supplied disintegration premise. -/
theorem conditional_expectation (μ : FiniteLaw X) (q : X → Y)
    (P : X → FiniteLaw Z) (g : Y → Z → ℝ) :
    (∑ x, μ.mass x * ∑ z, (P x).mass z * g (q x) z) =
      ∑ y, (μ.push q).mass y * ∑ z, (μ.conditional q P y).mass z * g y z := by
  simp_rw [Finset.mul_sum]
  symm
  calc
    _ = ∑ y, ∑ z, ((μ.push q).mass y * (μ.conditional q P y).mass z) * g y z := by
      apply Finset.sum_congr rfl
      intro y _
      apply Finset.sum_congr rfl
      intro z _
      ring
    _ = ∑ y, ∑ z, (∑ x, if q x = y then μ.mass x * (P x).mass z else 0) * g y z := by
      simp_rw [FiniteLaw.weighted_conditional]
    _ = ∑ z, ∑ x, μ.mass x * ((P x).mass z * g (q x) z) := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro z _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      simp [ite_mul, mul_assoc]
    _ = _ := by rw [Finset.sum_comm]

theorem conditional_supported_by_kernel (μ : FiniteLaw X) (q : X → Y)
    (P : X → FiniteLaw Z) (K : Y → FiniteLaw Z)
    (hs : ∀ x, 0 < μ.mass x → SupportedBy (P x) (K (q x))) :
    ∀ y, 0 < (μ.push q).mass y → SupportedBy (μ.conditional q P y) (K y) := by
  intro y hy z hz
  have hjoint : (μ.push q).mass y * (μ.conditional q P y).mass z = 0 := by
    rw [FiniteLaw.weighted_conditional]
    apply Finset.sum_eq_zero
    intro x _
    split_ifs with hxy
    · by_cases hx : μ.mass x = 0
      · simp [hx]
      · have hpx := hs x (lt_of_le_of_ne (μ.nonneg x) (Ne.symm hx))
        rw [hxy] at hpx
        simp [hpx z hz]
    · rfl
  exact (mul_eq_zero.mp hjoint).resolve_left (ne_of_gt hy)

theorem micro_supported_by_kernel_iff (μ : FiniteLaw X) (q : X → Y)
    (P : X → FiniteLaw Z) (K : Y → FiniteLaw Z) :
    (∀ x, 0 < μ.mass x → SupportedBy (P x) (K (q x))) ↔
      ∀ y, 0 < (μ.push q).mass y → SupportedBy (μ.conditional q P y) (K y) := by
  refine ⟨conditional_supported_by_kernel μ q P K, ?_⟩
  intro h x hx z hz
  have hy : 0 < (μ.push q).mass (q x) := lt_of_lt_of_le hx (μ.mass_le_push q x)
  have hc := h (q x) hy z hz
  exact micro_supported_by_conditional μ q P x hx z hc

end SixBirdsBH.Information
