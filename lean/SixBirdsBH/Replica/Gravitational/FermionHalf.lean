import SixBirdsBH.Replica.Gravitational.FermionSelector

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

theorem compressed (hab : A*B = 0) (h1 : A*A + B*B = 1) (hc : ∀ i, Commute A (L i))
    (w : List α) :
    A*A * word (join A B L R) w =
      if Even w.length then A*A * word L w else A * word L w := by
  rw [mul_assoc,sector hab h1 hc]
  split
  · rw [mul_assoc]
  have hh := congrArg (A * ·) h1
  dsimp only at hh
  rw [mul_add,←mul_assoc A B,hab,zero_mul,add_zero,mul_one] at hh
  rw [←mul_assoc,hh]

def parity (L : α → Mat n) := ∀ w : List α, ¬Even w.length → law L w = 0

def clean (P Q : Mat n) (L : α → Mat n) :=
  ∀ w, (P * word L w).trace = 0 ∧ (Q * word L w).trace = 0 ∧
    (P * Q * word L w).trace = 0

theorem half (hp : P * P = 1) (hq : Q * Q = 1) (hc : Commute P Q)
    (hL : ∀ i, Commute (blade P Q) (L i)) (ht : clean P Q L) (ho : parity L)
    (w : List α) :
    τ (blade P Q * blade P Q * word (join (blade P Q) (blade P (-Q)) L R) w) =
      law L w / 2 := by
  obtain ⟨hl,hr,hz⟩ := ht w
  rw [compressed (apart hp hq hc) (cover hp hq hc) hL]
  split
  · rw [expand P Q hp hq hc,smul_mul_assoc,add_mul,one_mul,τ,trace_smul,trace_add,hz,
      add_zero,law,τ,Complex.smul_re,smul_eq_mul]
    ring
  · rename_i h
    rw [ho w h,blade,smul_mul_assoc,add_mul,τ,trace_smul,trace_add,hl,hr]
    simp

#print axioms compressed
#print axioms half
end SixBirdsBH.Replica.Gravitational.Fermion
