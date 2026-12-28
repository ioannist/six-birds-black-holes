import SixBirdsBH.Closure.Smoothness.NormalCollarRates

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.NormalCollar
open Filter Set
open scoped Topology ContDiff
set_option maxHeartbeats 1000000
variable {δ r t a b u v : ℝ}

variable (δ r : ℝ) (α β : ℝ → ℝ)
def inward := timeRate δ r α β / α r - spaceRate δ r α β / β r

theorem cancellation (hδ : 0 < δ) (hr : 0 < r) (ha : 0 < α r) (hb : 0 < β r)
    (h : 4*β r*r*profile δ r = α r) :
    (α r * δ) * spaceRate δ r α β =
      12 + δ * (deriv α r/(β r*r) - α r/(β r*r^2) - α r*deriv β r/((β r)^2*r)) ∧
    (α r * β r * r * δ) * inward δ r α β =
      -1 + δ * (6*α r/(β r*r) - deriv α r/β r + α r*deriv β r/(β r)^2) := by
  have he : profile δ r = α r/(4*β r*r) := by
    apply (eq_div_iff (by positivity)).mpr
    rwa [mul_comm]
  unfold inward spaceRate timeRate
  rw [he]
  constructor <;> field_simp <;> ring

variable {K : ℝ}
theorem small_error {x y : ℝ} (hx : |x| ≤ K) (hy : 1 ≤ y) : |x/y| ≤ K := by
  rw [abs_div,abs_of_pos (by linarith : 0 < y)]
  exact (div_le_self (abs_nonneg _) hy).trans hx

theorem signs (h : Annulus α β K) (hr : r ∈ place) (hd : 0 < δ)
    (hu : δ ≤ 1/(16*(K+1))) (he : 4*β r*r*profile δ r = α r) :
    0 < spaceRate δ r α β ∧ inward δ r α β < 0 := by
  obtain ⟨hl,ha,hb,_⟩ := h.bound r hr
  obtain ⟨h₁,h₂⟩ := h.gradient r hr
  have hk : 0 ≤ K := (abs_nonneg _).trans h₁
  have hδ := (le_div_iff₀ (by positivity)).mp hu
  have hr' : 1 ≤ r := hr.1
  have hpa : 0 < α r := by linarith
  have hpb : 0 < β r := by linarith
  have hpr : 0 < r := by linarith
  have h₃ : |α r * deriv β r| ≤ K := by
    rw [abs_mul,abs_of_pos hpa]
    exact (mul_le_of_le_one_left (abs_nonneg _) ha).trans h₂
  have h₄ : |α r| ≤ 1 := by rwa [abs_of_pos hpa]
  have hbr := one_le_mul_of_one_le_of_one_le hb hr'
  have hb' := one_le_mul_of_one_le_of_one_le hb hb
  rw [← sq] at hb'
  have hs := (abs_le.mp (small_error h₁ hbr)).1
  have ht := (abs_le.mp (small_error h₄
    (one_le_mul_of_one_le_of_one_le hb (one_le_pow₀ hr' (n:=2))))).2
  have hv := (abs_le.mp (small_error h₃ (one_le_mul_of_one_le_of_one_le hb' hr'))).2
  have hw := (abs_le.mp (small_error h₁ hb)).1
  have hx := (abs_le.mp (small_error h₃ hb')).2
  have hy : 6*α r/(β r*r) ≤ 6 := by
    rw [mul_div_assoc]
    linarith [(abs_le.mp (small_error h₄ hbr)).2]
  obtain ⟨hp,hq⟩ := cancellation δ r α β hd hpr hpa hpb he
  constructor
  · apply pos_of_mul_pos_right (a:=α r * δ) _ (by positivity)
    rw [hp]
    nlinarith
  · apply neg_of_mul_neg_right (a:=α r * β r * r * δ) _ (by positivity)
    rw [hq]
    nlinarith

#print axioms cancellation
#print axioms small_error
#print axioms signs
end SixBirdsBH.Closure.Smoothness.NormalCollar
