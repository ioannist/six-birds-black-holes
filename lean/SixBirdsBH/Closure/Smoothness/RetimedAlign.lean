import SixBirdsBH.Closure.Smoothness.RetimedShear

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.NarrowStation
set_option maxHeartbeats 1100000
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
variable (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (skew : ∀ x y, B x y = -B y x)
variable {x y v w t z : E} {r : ℝ} {S : Submodule ℝ E}

include skew in
theorem middle (hx : x ∈ S) (hy : y ∈ S) (ha : B v x = 1) (hb : B w y = 1) :
    ∃ t ∈ S, 1/2 ≤ |B t v| ∧ 1/2 ≤ |B w t| := by
  by_cases h : 1/2 ≤ |B w x|
  · exact ⟨x,hx,by rw [skew x v,ha]; norm_num,h⟩
  by_cases k : 1/2 ≤ |B y v|
  · exact ⟨y,hy,k,by rw [hb]; norm_num⟩
  obtain ⟨h₁,h₂⟩ := abs_lt.mp (lt_of_not_ge h)
  obtain ⟨k₁,k₂⟩ := abs_lt.mp (lt_of_not_ge k)
  refine ⟨x+y,S.add_mem hx hy,?_,?_⟩
  · rw [map_add,LinearMap.add_apply,skew x v,ha]
    exact le_trans (by linarith) (neg_le_abs _)
  · rw [map_add,hb]
    exact le_trans (by linarith) (le_abs_self _)

include skew in
theorem second (hv : v ∈ S) (hw : w ∈ S) (hx : x ∈ S)
    (ha : B x v = 1) (hb : B x w = 1) :
    ∃ l : List (Move E), l.length ≤ 2 ∧ (∀ q ∈ l, localMove S q) ∧
      play B l x = x ∧ play B l v = w := by
  have fx (a b : E) (i : B x a = 1) (j : B x b = 1) :
      shear B (move B a b).1 (move B a b).2 x = x := by
    apply fixes
    change B (b-a) x = 0
    rw [skew,map_sub,i,j]
    ring
  by_cases h : 1/2 ≤ |B w v|
  · refine ⟨[move B v w],by simp,?_,fx _ _ ha hb,arrives B skew h⟩
    simpa using valid B hv hw h
  have ht := S.add_mem hv hx
  have ht' : B x (v+x) = 1 := by rw [map_add,alt B skew,ha,add_zero]
  have h₁ : 1/2 ≤ |B (v+x) v| := by
    rw [map_add,LinearMap.add_apply,alt B skew,ha]; norm_num
  have h₂ : 1/2 ≤ |B w (v+x)| := by
    rw [map_add,skew w x,hb]
    have := (abs_lt.mp (lt_of_not_ge h)).2
    exact le_trans (by linarith) (neg_le_abs _)
  refine ⟨[move B v (v+x),move B (v+x) w],by simp,?_,?_,?_⟩
  · simp [valid B hv ht h₁,valid B ht hw h₂]
  · simp only [play,fx _ _ ha ht',fx _ _ ht' hb]
  · simp only [play,arrives B skew h₁,arrives B skew h₂]

include skew in
/-- At most sixteen pulses. S can be the span of the four supplied
rows in a degenerate ambient. No nondegeneracy of that span is used. -/
theorem align (hv : v ∈ S) (hx : x ∈ S) (hw : w ∈ S) (hy : y ∈ S)
    (ha : B v x = 1) (hb : B w y = 1) :
    ∃ l : List (Move E), 4*l.length ≤ 16 ∧ (∀ q ∈ l, localMove S q) ∧
      play B l v = w ∧ play B l x = y := by
  obtain ⟨t,ht,h₁,h₂⟩ := middle B skew hx hy ha hb
  let k := [move B v t,move B t w]
  have hh : ∀ q ∈ k, localMove S q := by simp [k,valid B hv ht h₁,valid B ht hw h₂]
  have he : play B k v = w := by simp only [k,play,arrives B skew h₁,arrives B skew h₂]
  have hs : B w (play B k x) = 1 := by rw [← he,paired B skew,ha]
  obtain ⟨l,hl,hr,hf,hg⟩ := second B skew (supported B k hh hx) hy hw hs hb
  refine ⟨k ++ l,?_,?_,?_,?_⟩
  · rw [List.length_append,show k.length = 2 from rfl]; omega
  · intro q h; exact (List.mem_append.mp h).elim (hh q) (hr q)
  · rw [along,he,hf]
  · rw [along,hg]

#print axioms middle
#print axioms second
#print axioms align
end SixBirdsBH.Closure.Smoothness.NarrowStation
