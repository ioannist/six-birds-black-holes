import SixBirdsBH.Closure.Approximate.ReceiverDrive
import SixBirdsBH.Closure.Approximate.ReceiverStationB

noncomputable section
namespace SixBirdsBH.Closure.Approximate.ReceiverClock
open Filter Set Real
open scoped Topology ContDiff
set_option maxHeartbeats 1300000
variable {M T t x y s V w u v d : ℝ}

open scoped Matrix Matrix.Norms.L2Operator
open ReceiverNumericCap MeasureTheory

def price {I : Type} [Fintype I] [DecidableEq I] (P : Matrix I I ℂ) (a : ℝ) :=
  ‖((π*a:ℝ):ℂ) • P‖

theorem projection {I : Type} [Fintype I] [DecidableEq I] (P : Matrix I I ℂ) (a : ℝ)
    (h : Pᴴ=P ∧ P*P=P) (ha : 0 ≤ a) (hu : a ≤ 2) :
    0 ≤ price P a ∧ price P a ≤ 2*π := by
  have hh : ‖star P * P‖ = ‖P‖ * ‖P‖ := CStarRing.norm_star_mul_self
  rw [Matrix.star_eq_conjTranspose,h.1,h.2] at hh
  have hp : ‖P‖ ≤ 1 := by nlinarith
  unfold price
  refine ⟨norm_nonneg _,?_⟩
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact (mul_le_of_le_one_right (by positivity) hp).trans (by nlinarith [Real.pi_pos])

theorem prices :
    0 ≤ price occProjH 1 ∧ price occProjH 1 ≤ 2*π ∧
    0 ≤ price occProjS (3/2) ∧ price occProjS (3/2) ≤ 2*π ∧
    0 ≤ price occProjT (7/4) ∧ price occProjT (7/4) ≤ 2*π ∧
    0 ≤ price occProjCX 1 ∧ price occProjCX 1 ≤ 2*π := by
  obtain ⟨h,s,t,x,_⟩ := occupied_cell_native_generators_and_exponentials
  obtain ⟨h₁,h₂⟩ := projection _ 1 h (by norm_num) (by norm_num)
  obtain ⟨s₁,s₂⟩ := projection _ (3/2) s (by norm_num) (by norm_num)
  obtain ⟨t₁,t₂⟩ := projection _ (7/4) t (by norm_num) (by norm_num)
  exact ⟨h₁,h₂,s₁,s₂,t₁,t₂,projection _ 1 x (by norm_num) (by norm_num)⟩

/-- The area is measured in proper time. Multiplication by
the true lapse in the coordinate integral is essential. -/
theorem inside_pulse (hm : 0 < M) (ht : 0 ≤ t) (hd : 0 < d) (hu : t+d ≤ M/40) :
    (∫ y in t..t+d, rate (A M) t d y * A M y) = 1 ∧
    ∀ y ∈ Icc t (t+d), ∀ a : ℝ, 0 ≤ a → a ≤ 2*π →
      0 ≤ rate (A M) t d y ∧ a * rate (A M) t d y ≤ 16*π/d := by
  have hn : ∀ y ∈ Icc t (t+d), 1 ≤ A M y :=
    fun _ hy => (actual hm (ht.trans hy.1) (hy.2.trans hu)).1
  constructor
  · rw [← normalized t hd]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (by linarith : t ≤ t+d)]
    intro y hy
    exact div_mul_cancel₀ _ (by linarith [hn y hy] : A M y ≠ 0)
  intro y hy a ha hc
  obtain ⟨hr,_,he⟩ := capped hd (A M) (by linarith [hn y hy] : 0 < A M y) t a ha hc
  exact ⟨hr,he.trans (div_le_div_of_nonneg_left (by positivity) hd
    (le_mul_of_one_le_right hd.le (hn y hy)))⟩

theorem outside_pulse (hm : 0 < M) (hd : 0 < d) (t : ℝ) :
    let N := fun _ : ℝ => B M
    (∫ y in t..t+d, rate N t d y * B M) = 1 ∧
    ∀ y a : ℝ, 0 ≤ a → a ≤ 2*π →
      0 ≤ rate N t d y ∧ a * rate N t d y ≤ 16*π/(d*B M) := by
  have hb := (slow hm).2.2.1
  intro N
  constructor
  · simpa only [N,rate,div_mul_cancel₀ _ hb.ne'] using normalized t hd
  intro y a ha hc
  have hh := capped (u:=y) hd N hb t a ha hc
  exact ⟨hh.1,hh.2.2⟩

#print axioms projection
#print axioms prices
#print axioms inside_pulse
#print axioms outside_pulse
end SixBirdsBH.Closure.Approximate.ReceiverClock
