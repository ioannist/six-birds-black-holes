import SixBirdsBH.Closure.Smoothness.RetimedResponse
import Mathlib.LinearAlgebra.Matrix.Kronecker

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.NarrowStation
set_option maxHeartbeats 1050000
open scoped Matrix Kronecker Topology
open Filter
namespace Source
variable {A : Type*} [Ring A] [Algebra ℂ A]
variable {P F G Z : A}

/-- This tests support of the input including the reference. -/
structure OnCode (P : A) (φ : A →ₗ[ℂ] ℂ) : Prop where
  unit : φ 1 = 1
  proj : P * P = P
  support : ∀ X, φ (P*X*P) = φ X

theorem OnCode.at_code {φ : A →ₗ[ℂ] ℂ} (h : OnCode P φ) : φ P = 1 := by
  simpa only [mul_one,h.proj,h.unit] using h.support 1

/-- An old observable or a second simultaneous bank. -/
theorem crossed (h : P*F*P = 0) (hz : Commute P Z) :
    P*(Z*F)*P = 0 ∧ P*(F*Z)*P = 0 := by
  constructor
  · rw [← mul_assoc,hz.eq,mul_assoc, mul_assoc Z, ← mul_assoc P,h,mul_zero]
  · rw [mul_assoc P, mul_assoc F,hz.eq.symm,← mul_assoc F,← mul_assoc,
      ← mul_assoc P,h,zero_mul]

theorem subbank {Q : A} (hl : P*Q = P) (hr : Q*P = P) (hp : P*P = P) {a : ℂ}
    (h : Q*F*Q = a • Q) : P*F*P = a • P := by
  calc
    _ = P*(Q*F*Q)*P := by rw [← mul_assoc P,← mul_assoc P,hl,mul_assoc (P*F) Q,hr]
    _ = _ := by rw [h,Algebra.mul_smul_comm,hl,Algebra.smul_mul_assoc,hp]

theorem value {φ : A →ₗ[ℂ] ℂ} (hp : OnCode P φ) {a : ℂ}
    (h : P*F*P = a • P) : φ F = a := by
  rw [← hp.support,h,map_smul,hp.at_code,smul_eq_mul,mul_one]

theorem ordered {φ : A →ₗ[ℂ] ℂ} (hp : OnCode P φ)
    (hf : P*F*P = 0) (hg : P*G*P = 0) {Y : A}
    (hz : Commute P Z) (hy : Commute P Y) {k : ℂ} (hq : P*(F*G)*P = k • P) :
    φ (Z+F) = φ Z ∧ φ ((Z+F)*(Y+G)) = φ (Z*Y)+k := by
  have vanish (a : A) (h : P*a*P = 0) : φ a = 0 := by rw [← hp.support,h,map_zero]
  rw [map_add,vanish _ hf,add_zero,add_mul,mul_add,mul_add,map_add,map_add,map_add,
    vanish _ (crossed hg hz).1, vanish _ (crossed hf hy).2, value hp hq,add_zero,zero_add]
  exact ⟨rfl,rfl⟩
end Source

#print axioms Source.OnCode.at_code
#print axioms Source.crossed
#print axioms Source.subbank
#print axioms Source.value
#print axioms Source.ordered
end SixBirdsBH.Closure.Smoothness.NarrowStation
