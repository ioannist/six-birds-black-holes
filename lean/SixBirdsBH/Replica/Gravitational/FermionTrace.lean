import SixBirdsBH.Replica.Gravitational.FermionMarker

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

def word (L : α → Mat n) (w : List α) := (w.map L).prod
def τ (X : Mat n) := X.trace.re / (Fintype.card (Basis (Fin n)) : ℝ)
def law (L : α → Mat n) (w : List α) := τ (word L w)

@[simp] theorem word_nil (L : α → Mat n) : word L [] = 1 := rfl
@[simp] theorem word_cons (L : α → Mat n) (x : α) (w : List α) :
    word L (x::w) = L x * word L w := rfl
theorem word_comm (h : ∀ i, Commute P (L i)) (w : List α) : Commute P (word L w) := by
  induction w with
  | nil => simp
  | cons i w ih => exact (h i).mul_right ih

@[simp] theorem tau_one : τ (1:Mat n) = 1 := by
  rw [τ,Matrix.trace_one,Complex.natCast_re,div_self (by positivity)]
theorem anti (a : MajoranaLabel n) (h : majoranaMatrix a * X = -(X * majoranaMatrix a)) :
    X.trace = 0 := by
  have he := congrArg (fun Z => Matrix.trace (Z * majoranaMatrix a)) h
  dsimp at he
  rw [Matrix.trace_mul_comm,←mul_assoc (majoranaMatrix a),majorana_square,one_mul,
    neg_mul,mul_assoc,majorana_square,mul_one,Matrix.trace_neg] at he
  linear_combination he / 2

theorem zero_marker (a : MajoranaLabel n) (h : majoranaMatrix a * P = -(P * majoranaMatrix a))
    (hf : Commute (majoranaMatrix a) X) : (P * X).trace = 0 := by
  apply anti a
  rw [←mul_assoc,h,neg_mul,mul_assoc,hf.eq,mul_assoc]

def blade (P Q : Mat n) := (2:ℝ)⁻¹ • (P+Q)
def join (A B : Mat n) (L R : α → Mat n) (i : α) := A * L i + B * R i

theorem compatible (h : Commute P X) (k : Commute Q X) : Commute (blade P Q) X :=
  (h.add_left k).smul_left _

theorem expand (P Q : Mat n) (hp : P * P = 1) (hq : Q * Q = 1) (hc : Commute P Q) :
    blade P Q * blade P Q = (2:ℝ)⁻¹ • (1 + P * Q) := by
  unfold blade
  rw [smul_mul_assoc,mul_smul_comm,add_mul,mul_add,mul_add,hp,hq,←hc.eq]
  have he : (1:Mat n) + P * Q + (P * Q + 1) = (2:ℝ) • (1 + P * Q) := by
    rw [two_smul]; abel
  rw [he,inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0)]

#print axioms anti
#print axioms word_comm
#print axioms zero_marker
#print axioms expand
end SixBirdsBH.Replica.Gravitational.Fermion
