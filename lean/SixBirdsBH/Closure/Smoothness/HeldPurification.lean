import SixBirdsBH.Closure.Smoothness.HeldCalibration

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.HeldDiary
open scoped Matrix Kronecker Matrix.Norms.L2Operator InnerProductSpace
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Replica.Scrambling
open SixBirdsBH.Access SixBirdsBH.Recovery
open Filter
open scoped Topology
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 750000
variable {F R J : Type} [Fintype F] [DecidableEq F] [Fintype R] [DecidableEq R]
    [Fintype J] [DecidableEq J] {n m : ℕ} {d η τ t r : ℝ}

open NormalRecordPrices
variable {A : Type*} [Norm A] {X Y : A → ℝ}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Purifications with a common downstream test, before restriction.
The representation may include all environments, reference factors
and the classical displacement variable. -/
structure Variation (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (X Y : A → ℝ) (cost : ℝ) where
  x : H
  y : H
  hx : ‖x‖ ≤ 1
  hy : ‖y‖ ≤ 1
  gap : ‖x - y‖ ≤ cost
  read : A → H →L[ℂ] H
  contract : ∀ a, ‖a‖ ≤ 1 → ‖read a‖ ≤ 1
  left : ∀ a, X a = (⟪x, read a x⟫_ℂ).re
  right : ∀ a, Y a = (⟪y, read a y⟫_ℂ).re

theorem state_bound (v : Variation H X Y d) : Price X Y d := by
  intro a ha
  have hc := v.contract a ha
  have he (z : H) : ‖v.read a z‖ ≤ ‖z‖ :=
    ((v.read a).le_opNorm z).trans (mul_le_of_le_one_left (norm_nonneg _) hc)
  have h₁ := (Complex.re_le_norm ⟪v.x-v.y, v.read a v.x⟫_ℂ).trans
    ((norm_inner_le_norm _ _).trans ((mul_le_of_le_one_right
      (norm_nonneg _) ((he _).trans v.hx)).trans v.gap))
  have h₂ := (Complex.re_le_norm ⟪v.y, v.read a (v.x-v.y)⟫_ℂ).trans
    ((norm_inner_le_norm _ _).trans ((mul_le_of_le_one_left
      (norm_nonneg _) v.hy).trans ((he _).trans v.gap)))
  rw [inner_sub_left,Complex.sub_re] at h₁
  rw [map_sub,inner_sub_right,Complex.sub_re] at h₂
  rw [v.left,v.right]
  linarith

theorem paid (v : Variation H X Y d) (hd : d ≤ η) : Price X Y η :=
  fun a ha => (state_bound v a ha).trans (by linarith)

#print axioms state_bound
#print axioms paid
end SixBirdsBH.Closure.Smoothness.HeldDiary
