import SixBirdsBH.Replica.PhysicalSYKSource
import SixBirdsBH.Replica.SynchronizedReplicaMoments

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.Fermion
open SixBirdsBH.Evaporation Matrix Filter MeasureTheory
open scoped BigOperators Matrix Topology ComplexConjugate
set_option maxHeartbeats 580000
variable {n m k d : ℕ}


abbrev Mat (n : ℕ) := Matrix (Basis (Fin n)) (Basis (Fin n)) ℂ

def unit (l : List (MajoranaLabel n)) : Mat n :=
  Complex.I ^ (l.length / 2) • majoranaWord l

def order (S : Finset (MajoranaLabel n)) := majoranaSupportWord (n:=n) (k:=S.card) ⟨S,rfl⟩
def atom (S : Finset (MajoranaLabel n)) : Mat n := unit (order S)

variable {S U V : Finset (MajoranaLabel n)} {X Y : Mat n}
variable {l r : List (MajoranaLabel n)} {a b : MajoranaLabel n}

@[simp] theorem order_mem : a ∈ order S ↔ a ∈ S := by simp [order,majoranaSupportWord]
@[simp] theorem order_length : (order S).length = S.card := majorana_support_word_length _
theorem order_nd (S : Finset (MajoranaLabel n)) : (order S).Nodup := majorana_support_word_nodup _

theorem phase (d : ℕ) :
    (-1:ℂ)^((2*d).choose 2) = (-1:ℂ)^d := by
  induction d with
  | zero => norm_num
  | succ d ih =>
    rw [Nat.mul_succ,Nat.choose_succ_succ',Nat.choose_succ_succ' (2*d) 1,
      Nat.choose_one_right,Nat.choose_one_right,pow_add,pow_add,pow_add,ih]
    rw [pow_mul,show (-1:ℂ)^2 = 1 by norm_num, one_pow, pow_succ]
    ring

theorem hermitian (he : Even S.card) : (atom S)ᴴ = atom S := by
  rw [atom,unit,Matrix.conjTranspose_smul,majorana_distinct_word_adjoint _ (order_nd S),
    order_length]
  obtain ⟨d,hd⟩ := even_iff_exists_two_mul.mp he
  rw [hd,Nat.mul_div_cancel_left _ (by decide : (0:ℕ)<2),phase,smul_smul]
  simp [← mul_pow]

theorem square (he : Even S.card) : atom S * atom S = 1 := by
  conv_lhs => lhs;rw [←hermitian he]
  rw [atom,unit,Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    majorana_word_isometry]
  simp [←mul_pow]

#print axioms order_mem
#print axioms phase
#print axioms hermitian
#print axioms square
end SixBirdsBH.Replica.Gravitational.Fermion
