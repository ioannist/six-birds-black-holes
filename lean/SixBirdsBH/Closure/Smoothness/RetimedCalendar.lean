import SixBirdsBH.Closure.Smoothness.RetimedMounted

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.NarrowStation
set_option maxHeartbeats 1100000
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
variable (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (skew : ∀ x y, B x y = -B y x)
variable {x y v w t z : E} {r : ℝ} {S : Submodule ℝ E}

/-- The measured center and the two physical ends. The clock
conversion on the closed intervening train is the MVT slope. -/
theorem clearance {S M h p f d a b : ℝ} (hM : 0 < M) (hh : |h-(S-4*M)| < M/20)
    (hp : |p-(S+45*M/100)| < 25*M/1000) (hf : f < h+3*M) (hd : h+5*M ≤ d)
    (ha : 997/1000*(p-f) ≤ a*M) (hb : 997/1000*(d-p) ≤ b*M) :
    135*M/100 < p-f ∧ 45*M/100 < d-p ∧ 44/100 < a ∧ 44/100 < b := by
  obtain ⟨hl,hu⟩ := abs_lt.mp hh
  obtain ⟨h₁,h₂⟩ := abs_lt.mp hp
  refine ⟨by linarith, by linarith, ?_, ?_⟩
  · apply (mul_lt_mul_iff_left₀ hM).mp; linarith
  · apply (mul_lt_mul_iff_left₀ hM).mp; linarith

theorem plates {d r l : ℝ} (hd : 0 < d) (hr : 0 < r) (hl : 0 < l) :
    ∃ e : ℝ, 0 < e ∧ 16*e < min d (min (44/100) r) ∧
      0 < l*(d-2*e) ∧ (∀ t : ℝ, |t| < e/4 → |t|+e/4 < 2*e) ∧
      2*(4*e) < d ∧ 4*e < r ∧ 4*e < 44/100 := by
  let m := min d (min (44/100) r)
  have hm : 0 < m := lt_min hd (lt_min (by norm_num) hr)
  have h₁ : m ≤ d := min_le_left _ _
  have h₂ : m ≤ 44/100 := le_trans (min_le_right _ _) (min_le_left _ _)
  have h₃ : m ≤ r := le_trans (min_le_right _ _) (min_le_right _ _)
  refine ⟨m/32,by positivity,?_,mul_pos hl (by linarith),?_,by linarith,by linarith,by linarith⟩
  · change 16*(m/32) < m; linarith
  · intro t h; linarith

theorem stations {a s : ℝ} (ha : 96/100 < a) (hs : 830 ≤ s) :
    (16:ℝ) < (369-350)*a ∧ (396:ℝ) < 410 ∧
    410+350+70 ≤ s ∧ 800+30 ≤ s := by
  refine ⟨by linarith,by norm_num,by linarith,by linarith⟩

theorem service {a D C T L r : ℝ} (ha : 96/100 < a) (hD : 0 < D)
    (hc : 0 < C) (ht : 0 < T) (hl : 0 < L) (hr : 0 < r) :
    ∃ d l : ℝ, 0 < d ∧ 0 < l ∧ D < 96/100*d/4 ∧
      l*L < r/4 ∧ l*C*T < 96/100*d/4 ∧ D + 2*(l*C*T) < a*d := by
  let d := 5*D
  have hd : 0 < d := by unfold d; positivity
  let l := min (r/(8*L)) (d/(8*(C*T)))
  have hp : 0 < l := lt_min (by positivity) (by positivity)
  have hu : l*(8*L) ≤ r := (le_div_iff₀ (by positivity)).mp (min_le_left _ _)
  have hv : l*(8*(C*T)) ≤ d := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hh := mul_lt_mul_of_pos_right ha hd
  refine ⟨d,l,hd,hp,?_,?_,?_,?_⟩ <;> unfold d at * <;> linarith

theorem chronology {d s : ℝ} (hd : 0 < d) (j : Fin 4) (k : Fin 16) :
    let a := s+16*j.val*d
    a ≤ a+k.val*d ∧ a+k.val*d < a+(k.val+1)*d ∧
      a+(k.val+1)*d ≤ s+16*((j.val:ℝ)+1)*d := by
  intro a
  have hk : (k.val:ℝ)+1 ≤ 16 := by exact_mod_cast k.isLt
  refine ⟨le_add_of_nonneg_right (by positivity),by linarith,?_⟩
  unfold a
  linarith [mul_le_mul_of_nonneg_right hk hd.le]

#print axioms clearance
#print axioms plates
#print axioms stations
#print axioms service
#print axioms chronology
end SixBirdsBH.Closure.Smoothness.NarrowStation
