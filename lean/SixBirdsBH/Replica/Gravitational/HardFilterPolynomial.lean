import SixBirdsBH.Replica.Gravitational.HardFilterMatrix

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.HardFilter
open SixBirdsBH.Access.ThermalCoolingHeralded SixBirdsQGGR SixBirdsBH.Replica.Scrambling Filter
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology InnerProductSpace Kronecker
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1300000
variable {k R K : ℕ}

variable {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G]

abbrev Poly (k : ℕ) := List (ℂ × Word k)

def degree : Poly k → ℕ
  | [] => 0
  | (_,w)::l => max w.length (degree l)

def bill (R : ℕ) : Poly k → ℝ
  | [] => 0
  | (x,w)::l => ‖x‖ * cap R w.length + bill R l

def filterRow (R K : ℕ) : Poly k → Matrix (Box k K) (Box k K) ℂ
  | [] => 0
  | (x,w)::l => x • row R K w + filterRow R K l

theorem bill_pos (R : ℕ) (p : Poly k) : 0 ≤ bill R p := by
  induction p with
  | nil => exact le_rfl
  | cons h t ih =>
    rcases h with ⟨x,w⟩
    exact add_nonneg (mul_nonneg (norm_nonneg _) (cap_pos _ _)) ih

theorem filter_bound (p : Poly k) (h : R + degree p ≤ K) :
    ‖filterRow R K p‖ ≤ bill R p := by
  induction p with
  | nil => simp [filterRow,bill]
  | cons h' t ih =>
    rcases h' with ⟨x,w⟩
    rw [degree] at h
    rw [filterRow,bill]
    refine (norm_add_le _ _).trans (add_le_add ?_ (ih (by omega)))
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (row_norm w (by omega)) (norm_nonneg _)

def lower (b : Fin k) (X : Occ k → G) (m : Occ k) :=
  (↑(Real.sqrt (m b+1 : ℝ)) : ℂ) • X (step b m)

def applyWord : Word k → (Occ k → G) → (Occ k → G)
  | [], X => X
  | b::w, X => lower b (applyWord w X)

def applied : Poly k → (Occ k → G) → (Occ k → G)
  | [], _ => 0
  | (x,w)::l, X => x • applyWord w X + applied l X

theorem applyWord_eq (w : Word k) (X : Occ k → G) (m : Occ k) :
    applyWord w X m = (weight w m : ℂ) • X (parent w m) := by
  induction w generalizing m with
  | nil => simp [applyWord,weight,parent]
  | cons b w ih => rw [applyWord,lower,ih,weight,parent,Complex.ofReal_mul,mul_smul]

theorem vacuum_control :
    lower (k := 1) 0 (fun m => if number m = 1 then (1:ℂ) else 0) 0 = 1 := by
  rw [lower,number_step]
  simp [number]

#print axioms degree
#print axioms bill
#print axioms filterRow
#print axioms bill_pos
#print axioms filter_bound
#print axioms applyWord_eq
#print axioms vacuum_control
end SixBirdsBH.Replica.Gravitational.HardFilter
