import SixBirdsBH.Closure.Smoothness.RetimedAlign

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.NarrowStation
set_option maxHeartbeats 1100000
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
variable (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (skew : ∀ x y, B x y = -B y x)
variable {x y v w t z : E} {r : ℝ} {S : Submodule ℝ E}

variable {Q P q p : E}
def contact (a b : E) (r : ℝ) (x : E) : E :=
  x + (r * B b x) • a + (r * B a x) • b

theorem idle (a b : E) (r : ℝ) (x : E) (ha : B a x = 0) (hb : B b x = 0) :
    contact B a b r x = x := by simp [contact,ha,hb]

def loop (Q P z : E) (a b : ℝ) (x : E) :=
  contact B Q z a (contact B P z b (contact B Q z (-a) (contact B P z (-b) x)))

include skew in
/-- Rightmost signed pulse first. The identity holds on the
entire joint phase space including the memory coordinates. -/
theorem closed (h : B Q P = 1) (hq : B Q z = 0) (hp : B P z = 0)
    (a b : ℝ) (x : E) :
    loop B Q P z a b x = shear B z (2*a*b) x := by
  have hpq : B P Q = -1 := by rw [skew,h]
  have hzq : B z Q = 0 := by rw [skew,hq,neg_zero]
  have hzp : B z P = 0 := by rw [skew,hp,neg_zero]
  simp only [loop,contact,shear,map_add,map_smul,smul_eq_mul,alt B skew,
    h,hq,hp,hpq,hzq,hzp,mul_zero,add_zero,mul_one,mul_neg,neg_mul]
  module

def reverse (l : List (Move E)) := (l.map (fun q => (q.1,-q.2))).reverse

include skew in
theorem back (l : List (Move E)) (x : E) : play B (reverse l) (play B l x) = x := by
  induction l generalizing x with
  | nil => rfl
  | cons a l ih =>
    rw [show reverse (a::l) = reverse l ++ [(a.1,-a.2)] by simp [reverse],along,
      play,play,play,ih]
    exact undo B skew _ _ _

include skew in
theorem onto (l : List (Move E)) (x : E) : play B l (play B (reverse l) x) = x := by
  induction l generalizing x with
  | nil => rfl
  | cons a l ih =>
    rw [show reverse (a::l) = reverse l ++ [(a.1,-a.2)] by simp [reverse],along]
    change play B l (shear B a.1 a.2 (shear B a.1 (-a.2) _)) = _
    have h := undo B skew a.1 (-a.2) (play B (reverse l) x)
    rw [neg_neg] at h
    rw [h,ih]

theorem unmoved (l : List (Move E)) (h : ∀ q ∈ l, localMove S q)
    (hx : ∀ y ∈ S, B y x = 0) : play B l x = x := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [play,fixes B (hx a.1 (h a (by simp)).1)]
    exact ih fun q hq => h q (List.mem_cons_of_mem _ hq)

#print axioms idle
#print axioms closed
#print axioms back
#print axioms onto
#print axioms unmoved
end SixBirdsBH.Closure.Smoothness.NarrowStation
