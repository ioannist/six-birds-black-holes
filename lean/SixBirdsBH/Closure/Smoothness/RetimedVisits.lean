import SixBirdsBH.Closure.Smoothness.RetimedCalendar
import Mathlib.Analysis.Real.Pi.Bounds

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.NarrowStation
set_option maxHeartbeats 1100000
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
variable (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (skew : ∀ x y, B x y = -B y x)
variable {x y v w t z : E} {r : ℝ} {S : Submodule ℝ E}

theorem connector {A ρ arc : ℝ} (ha : 96/100 < A) (hr : ρ ≤ 69)
    (hl : 0 ≤ arc) (hp : arc ≤ Real.pi + 2/10) :
    4*ρ*arc/(3*A) < 321 ∧ (4:ℝ)*9/3 < 20 ∧
    (20:ℝ)+325 < 350 ∧ (405:ℝ)+350+45 ≤ 800 := by
  refine ⟨?_,by norm_num,by norm_num,by norm_num⟩
  apply (div_lt_iff₀ (by linarith : 0 < 3*A)).mpr
  linarith [Real.pi_lt_d4,mul_le_mul_of_nonneg_right hr hl]

/-- Divide the delays by M, but keep the lapse on proper intervals. -/
def visit (A y : ℝ) (i : ℕ) := A * (370 + (65-y)) + 8*i

theorem visits {A f d : ℝ} (ha : 96/100 < A) (hu : A < 1001/1000)
    (hf : f < 65) (hd : 57 < d) (ho : d < f) (hw : f-d < 36/10) :
    ∃ ε : ℝ, 0 < ε ∧ 369*A < visit A f 0 - ε ∧
      visit A d 2 + ε < 396*A ∧
      (∀ j, visit A f j + ε < visit A d j - ε ∧
        visit A d j + ε < visit A f (j+1) - ε) ∧
      350*A + 16*(1+ε) < 369*A := by
  have ha' : 0 < A := by linarith
  have hw' : 0 < A*(f-d) := mul_pos ha' (by linarith)
  have he : A*(f-d) < 361/100 := by
    linarith [mul_lt_mul_of_pos_left hw ha']
  let ε := min (1/100:ℝ) (A*(f-d)/4)
  have hε : 0 < ε := lt_min (by norm_num) (by linarith)
  have h₁ : ε ≤ 1/100 := min_le_left _ _
  have h₂ : ε ≤ A*(f-d)/4 := min_le_right _ _
  refine ⟨ε,hε,?_,?_,?_,by linarith⟩
  · simp only [visit,Nat.cast_zero]; linarith [mul_lt_mul_of_pos_left hf ha']
  · norm_num [visit]; linarith [mul_lt_mul_of_pos_left hd ha']
  · intro j
    simp only [visit,Nat.cast_add,Nat.cast_one]
    constructor <;> linarith

theorem proper_phase {U V A M σ : ℝ} (ha : 0 < A) (hm : 0 < M) :
    M*A*(V+65)+σ = M*A*(U+65)+σ + 800*A*M ↔ V = U+800 := by
  constructor
  · intro h
    apply (mul_left_cancel₀ (mul_pos hm ha).ne')
    linarith
  · intro h; rw [h]; ring

#print axioms connector
#print axioms visits
#print axioms proper_phase
end SixBirdsBH.Closure.Smoothness.NarrowStation
