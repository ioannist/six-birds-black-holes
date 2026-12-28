import SixBirdsBH.Closure.Smoothness.NormalCollarRicci

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.NormalCollar
open Filter Set
open scoped Topology ContDiff
set_option maxHeartbeats 1000000
variable {δ r t a b u v : ℝ}

/-- The compensator is evaluated on the *whole* known load,
including the controls, with the classical rank losses subtracted. -/
def KE (M ρ z : ℝ) (loss : V → ℝ) (T : Form) (x : V) :=
  (ricci ρ z x - loss x)/M^2 - form T x

def density (A D μ κ q r : ℝ) := (A*q + D*μ^2*tail r)/κ

theorem residual {A D μ κ q C M z : ℝ} (ha : 0 ≤ A) (hd : 0 < D)
    (hu : 0 < μ) (hk : 0 < κ) (hq : 0 ≤ q) (hc : 0 ≤ C)
    (hm : scale C (D*μ^2/κ) ≤ M) (hz : z < 1/10) (r : ℝ)
    (loss : V → ℝ) (l₁ l₂ : ℝ) (h : ∀ x, loss x ≤ (l₁+l₂)*norm2 x)
    (hs : l₁ ≤ density A D μ κ q r/32) (ht : l₂ ≤ density A D μ κ q r/32)
    (T : Form) (htensor : ∀ i j, |T i j| ≤ C*(1+|Real.log M|)/M^4*tail r) :
    let ρ := density A D μ κ q r
    0 < ρ ∧ ∀ x, ρ/(16*M^2)*norm2 x ≤ KE M ρ z loss T x := by
  let ρ := density A D μ κ q r
  have hw := tail_pos r
  have hp : 0 < ρ := by unfold ρ density; positivity
  obtain ⟨hb,he⟩ := suppress hc (by positivity : 0 < D*μ^2/κ) hm
  have hmpos : 0 < M := by linarith
  have hρ : D*μ^2/κ * tail r ≤ ρ := by
    unfold ρ density
    rw [add_div,div_mul_eq_mul_div]
    exact le_add_of_nonneg_left (by positivity)
  have he' : 4*(C*(1+|Real.log M|)/M^4*tail r) ≤ ρ/(16*M^2) := by
    rw [← mul_assoc]
    apply (mul_le_mul_of_nonneg_right he hw.le).trans
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hρ (by positivity)
  refine ⟨hp,?_⟩
  intro x
  have hr := div_le_div_of_nonneg_right (macro_lb hz hp.le loss l₁ l₂ h hs ht x) (sq_nonneg M)
  have ht' := (entry_price (by positivity) T htensor x).trans
    (mul_le_mul_of_nonneg_right he' (norm2_nn x))
  change ρ/(16*M^2)*norm2 x ≤ (ricci ρ z x-loss x)/M^2-form T x
  rw [show ρ/(16*M^2)*norm2 x = (ρ/8*norm2 x)/M^2/2 by ring] at ht' ⊢
  linarith

/-- Sufficient final length for the whole family of frames and
points, with any earlier finite hardware and geometry requirement. -/
theorem one_scale {C D μ κ : ℝ} (hc : 0 ≤ C) (hD : 0 < D)
    (hu : 0 < μ) (hk : 0 < κ) (L : ℝ) :
    ∃ M : ℝ, 0 < M ∧ L < M ∧ scale C (D*μ^2/κ) ≤ M := by
  refine ⟨max (L+1) (scale C (D*μ^2/κ)),?_,?_,le_max_right _ _⟩
  · have hh := (suppress hc (by positivity : 0 < D*μ^2/κ)
      (le_max_right (L+1) (scale C (D*μ^2/κ)))).1
    linarith
  exact lt_of_lt_of_le (by linarith : L < L+1) (le_max_left _ _)

#print axioms residual
#print axioms one_scale
end SixBirdsBH.Closure.Smoothness.NormalCollar
