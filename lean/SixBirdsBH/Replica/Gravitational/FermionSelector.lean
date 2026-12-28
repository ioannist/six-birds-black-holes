import SixBirdsBH.Replica.Gravitational.FermionTrace

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.Fermion
open SixBirdsBH.Evaporation Matrix Filter MeasureTheory
open scoped BigOperators Matrix Topology ComplexConjugate
set_option maxHeartbeats 580000
variable {n m k d : ℕ}


variable {S U V : Finset (MajoranaLabel n)} {X Y : Mat n}
variable {l r : List (MajoranaLabel n)} {a b : MajoranaLabel n}

variable {α : Type*} {L R : α → Mat n} {w : List α}
variable {P Q A B : Mat n}

theorem apart (hp : P * P = 1) (hq : Q * Q = 1) (hc : Commute P Q) :
    blade P Q * blade P (-Q) = 0 := by
  unfold blade
  rw [smul_mul_assoc,mul_smul_comm,add_mul,mul_add,mul_add,mul_neg,mul_neg,hp,hq,←hc.eq]
  simp [add_assoc]

theorem cover (hp : P * P = 1) (hq : Q * Q = 1) (hc : Commute P Q) :
    blade P Q * blade P Q + blade P (-Q) * blade P (-Q) = 1 := by
  rw [expand P Q hp hq hc,expand P (-Q) hp (by simpa using hq) hc.neg_right,←smul_add,mul_neg]
  have he : (1:Mat n) + P * Q + (1 + -(P * Q)) = (2:ℝ) • (1:Mat n) := by
    rw [two_smul]; abel
  rw [he,inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0)]

theorem sector (hab : A*B = 0) (h1 : A*A + B*B = 1) (hc : ∀ i, Commute A (L i))
    (w : List α) :
    A * word (join A B L R) w =
      if Even w.length then A * word L w else A*A * word L w := by
  have ha : A*(A*A) = A := by
    have hh := congrArg (A * ·) h1
    dsimp only at hh
    rwa [mul_add,←mul_assoc A B,hab,zero_mul,add_zero,mul_one] at hh
  induction w with
  | nil => simp
  | cons i w ih =>
    rw [word_cons,←mul_assoc,join,mul_add,←mul_assoc,←mul_assoc A B,hab,zero_mul,
      add_zero,mul_assoc A A,(hc i).eq,←mul_assoc,mul_assoc _ A,ih,
      word_cons,List.length_cons]
    simp only [Nat.even_add_one]
    by_cases hw : Even w.length
    · rw [if_pos hw,if_neg (not_not.mpr hw),←mul_assoc,mul_assoc A (L i),←(hc i).eq]
      simp only [mul_assoc]
    rw [if_neg hw,if_pos hw,←mul_assoc,mul_assoc A (L i),
      ←((hc i).mul_left (hc i)).eq,←mul_assoc,ha,mul_assoc]

#print axioms apart
#print axioms cover
#print axioms sector
end SixBirdsBH.Replica.Gravitational.Fermion
