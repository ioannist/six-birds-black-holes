import SixBirdsBH.Closure.Smoothness.RetimedOrdered

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.NarrowStation
set_option maxHeartbeats 1050000
open scoped Matrix Kronecker Topology
open Filter
namespace Source
variable {A : Type*} [Ring A] [Algebra ℂ A]
variable {P F G Z : A}

variable {I : Type*} [Fintype I]

def signal (a : I → ℂ) (F : I → A) := ∑ i, a i • F i
def pair (a b : I → ℂ) (K : I → I → ℂ) := ∑ i, ∑ j, (a i*b j)*K i j

theorem signal_single (F : I → A) (hf : ∀ i, P*F i*P = 0) (a : I → ℂ) :
    P*signal a F*P = 0 := by
  simp [signal,Finset.mul_sum,Finset.sum_mul,Algebra.mul_smul_comm,
    Algebra.smul_mul_assoc,hf]

theorem signal_double (F : I → A) (K : I → I → ℂ)
    (hk : ∀ i j, P*(F i*F j)*P = K i j • P) (a b : I → ℂ) :
    P*(signal a F*signal b F)*P = pair a b K • P := by
  unfold signal pair
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum,Finset.sum_mul,Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [Algebra.smul_mul_assoc,Algebra.mul_smul_comm,hk,smul_smul,mul_assoc]
  rw [mul_left_comm]

/-- Lift the per-pair ordered test to a joint code. The other
projection can carry all simultaneous and entangled banks. -/
theorem assembly (Q : I → A) (F : I → A) (K : I → I → ℂ)
    (hp : P*P = P) (hl : ∀ i, P*Q i = P) (hr : ∀ i, Q i*P = P)
    (hf : ∀ i, Q i*F i*Q i = 0)
    (hk : ∀ i j, (Q i*(F i*F j)*Q i = K i j • Q i) ∨
      (Commute (Q i) (F j) ∧ K i j = 0)) :
    (∀ i, P*F i*P = 0) ∧ ∀ i j, P*(F i*F j)*P = K i j • P := by
  constructor
  · intro i
    simpa using subbank (F:=F i) (a:=0) (hl i) (hr i) hp (by simp [hf i])
  intro i j
  apply subbank (hl i) (hr i) hp
  rcases hk i j with h|⟨hc,h⟩
  · exact h
  rw [(crossed (hf i) hc).2,h,zero_smul]

theorem drive {φ : A →ₗ[ℂ] ℂ} (h : OnCode P φ) (F : I → A) (K : I → I → ℂ)
    (hf : ∀ i, P*F i*P = 0) (hk : ∀ i j, P*(F i*F j)*P = K i j • P)
    (a b : I → ℂ) {Y : A} (hz : Commute P Z) (hy : Commute P Y) :
    φ (Z+signal a F) = φ Z ∧ φ ((Z+signal a F)*(Y+signal b F)) = φ (Z*Y)+pair a b K :=
  ordered h (signal_single F hf a) (signal_single F hf b) hz hy (signal_double F K hk a b)
end Source

#print axioms Source.signal_single
#print axioms Source.signal_double
#print axioms Source.assembly
#print axioms Source.drive
end SixBirdsBH.Closure.Smoothness.NarrowStation
