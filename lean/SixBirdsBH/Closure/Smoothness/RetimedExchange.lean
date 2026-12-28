import SixBirdsBH.Closure.Smoothness.RetimedLoop

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.NarrowStation
set_option maxHeartbeats 1100000
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
variable (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (skew : ∀ x y, B x y = -B y x)
variable {x y v w t z : E} {r : ℝ} {S : Submodule ℝ E}

variable {Q P q p : E}

structure Station (Q P q p : E) : Prop where
  memory : B Q P = 1
  field : B q p = 1
  qq : B Q q = 0
  qp : B Q p = 0
  pq : B P q = 0
  pp : B P p = 0

def localPhase (Q P : E) (x : E) :=
  x + (2 * B P x) • Q - (2 * B Q x) • P

def exchange (Q P q p : E) (x : E) :=
  localPhase B Q P (contact B Q p 1 (contact B P q (-1) (contact B Q p 1 x)))

def remote (X Y Q P x : E) := B X x = 0 ∧ B Y x = 0 ∧ B Q x = 0 ∧ B P x = 0

include skew in
/-- Signs of the three compensated SUM gates, followed by the
material π rotation. Both phases in each plane are returned. -/
theorem exchanges (h : Station B Q P q p) :
    exchange B Q P q p Q = q ∧ exchange B Q P q p P = p ∧
    exchange B Q P q p q = Q ∧ exchange B Q P q p p = P := by
  obtain ⟨hm,hf,ha,hb,hc,hd⟩ := h
  have h₁ : B P Q = -1 := by rw [skew,hm]
  have h₂ : B p q = -1 := by rw [skew,hf]
  have h₃ : B q Q = 0 := by rw [skew,ha,neg_zero]
  have h₄ : B q P = 0 := by rw [skew,hc,neg_zero]
  have h₅ : B p Q = 0 := by rw [skew,hb,neg_zero]
  have h₆ : B p P = 0 := by rw [skew,hd,neg_zero]
  simp only [exchange,localPhase,contact,map_add,map_smul,smul_eq_mul,alt B skew,
    hm,hf,ha,hb,hc,hd,h₁,h₂,h₃,h₄,h₅,h₆,mul_zero,add_zero,mul_one,mul_neg,neg_mul,
    zero_smul,one_smul,zero_add]
  first | done | (refine ⟨?_,?_,?_,?_⟩ <;> module)

theorem remote_fixed (h : remote B q p Q P x) :
    exchange B Q P q p x = x := by
  obtain ⟨hq,hp,ha,hb⟩ := h
  unfold exchange
  rw [idle B _ _ _ _ ha hp,idle B _ _ _ _ hb hq,idle B _ _ _ _ ha hp]
  simp [localPhase,ha,hb]

include skew in
theorem map_remote (l : List (Move E)) (h : ∀ a ∈ l, localMove S a)
    (hu : ∀ z ∈ S, B z Q = 0) (hd : ∀ z ∈ S, B z P = 0)
    (hv : play B l v = q) (hw : play B l w = p) :
    remote B q p Q P (play B l x) ↔ remote B v w Q P x := by
  have hQ := unmoved B l h hu
  have hP := unmoved B l h hd
  have tm (z y : E) (hz : play B l z = y) : B y (play B l x) = B z x := by
    rw [← hz,paired B skew]
  simp only [remote,tm v q hv,tm w p hw,tm Q Q hQ,tm P P hP]

#print axioms exchanges
#print axioms remote_fixed
#print axioms map_remote
end SixBirdsBH.Closure.Smoothness.NarrowStation
