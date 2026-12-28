import SixBirdsBH.Replica.Gravitational.HardFilterShift

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.HardFilter
open SixBirdsBH.Access.ThermalCoolingHeralded SixBirdsQGGR SixBirdsBH.Replica.Scrambling Filter
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology InnerProductSpace Kronecker
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1300000
variable {k R K : ℕ}

/-- Projection on the left. The larger input box includes the
entire preimage of every tested output occupation. -/
def row (R K : ℕ) (w : Word k) : Matrix (Box k K) (Box k K) ℂ :=
  Matrix.of fun m n =>
    if number m.val ≤ R ∧ n.val = parent w m.val then (weight w m.val : ℂ) else 0

def pick (w : Word k) (m : Box k K) (h : number m.val + w.length ≤ K) : Box k K :=
  ⟨parent w m.val,by rw [number_parent]; exact h⟩

theorem at_row (w : Word k) (x : Box k K → ℂ) (m : Box k K)
    (hm : number m.val ≤ R) (h : number m.val + w.length ≤ K) :
    (row R K w *ᵥ x) m = (weight w m.val : ℂ) * x (pick w m h) := by
  simp only [Matrix.mulVec,dotProduct,row,Matrix.of_apply]
  rw [Finset.sum_eq_single (pick w m h)]
  · rw [if_pos ⟨hm,rfl⟩]
  · intro j _ hj
    rw [if_neg (fun e => hj (Subtype.ext e.2)),zero_mul]
  · simp

theorem other (w : Word k) (m n : Box k K) (h : m ≠ n) :
    (row R K w * (row R K w)ᴴ) m n = 0 := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  simp only [Matrix.conjTranspose_apply,row,Matrix.of_apply]
  split_ifs with hx hy
  · exact False.elim (h (Subtype.ext (unique w (hx.2.symm.trans hy.2))))
  all_goals simp

theorem diag (w : Word k) (m : Box k K) (hk : R + w.length ≤ K) :
    ‖(row R K w * (row R K w)ᴴ) m m‖ ≤ cap R w.length ^ 2 := by
  rw [Matrix.mul_apply]
  by_cases hm : number m.val ≤ R
  · let j := pick w m (by omega)
    rw [Finset.sum_eq_single j]
    · have he : row R K w m j = (weight w m.val : ℂ) := if_pos ⟨hm,rfl⟩
      rw [Matrix.conjTranspose_apply,he,norm_mul,norm_star,Complex.norm_real,← sq]
      exact pow_le_pow_left₀ (norm_nonneg _) (weight_le w m.val hm) 2
    · intro u _ hu
      have hz : row R K w m u = 0 := if_neg fun e => hu (Subtype.ext e.2)
      rw [hz,zero_mul]
    · simp
  · simp [row,hm,sq_nonneg]

theorem row_norm (w : Word k) (h : R + w.length ≤ K) : ‖row R K w‖ ≤ cap R w.length := by
  let A := row R K w
  have he : A * Aᴴ = Matrix.diagonal (fun m => (A*Aᴴ) m m) := by
    ext m n
    by_cases hmn : m = n
    · subst n
      simp
    rw [Matrix.diagonal_apply_ne _ hmn,other w m n hmn]
  apply le_of_sq_le_sq _ (cap_pos _ _)
  change ‖A‖^2 ≤ _
  rw [← Matrix.l2_opNorm_conjTranspose A,sq,← Matrix.l2_opNorm_conjTranspose_mul_self,
    Matrix.conjTranspose_conjTranspose,he,Matrix.l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg (sq_nonneg _)).mpr fun m => diag w m h

#print axioms row
#print axioms at_row
#print axioms other
#print axioms diag
#print axioms row_norm
end SixBirdsBH.Replica.Gravitational.HardFilter
