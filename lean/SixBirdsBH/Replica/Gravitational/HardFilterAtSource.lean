import SixBirdsBH.Replica.Gravitational.HardFilterPolynomial

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.HardFilter
open SixBirdsBH.Access.ThermalCoolingHeralded SixBirdsQGGR SixBirdsBH.Replica.Scrambling Filter
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology InnerProductSpace Kronecker
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1300000
variable {k R K : ℕ}

variable {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G]

def leftCut (R : ℕ) (X : Occ k → G) (m : Occ k) : G :=
  if number m ≤ R then X m else 0

def sample (K : ℕ) (X : Occ k → G) (m : Box k K) : G := X m.val

theorem word_apply (w : Word k) (X : Occ k → G) (m : Box k K) (h : R+w.length ≤ K) :
    ∑ n, row R K w m n • sample K X n = leftCut R (applyWord w X) m.val := by
  by_cases hm : number m.val ≤ R
  · let j : Box k K := pick w m (by omega)
    rw [leftCut,if_pos hm,applyWord_eq,Finset.sum_eq_single j]
    · have he : row R K w m j = (weight w m.val : ℂ) := if_pos ⟨hm,rfl⟩
      rw [he]
      rfl
    · intro u _ hu
      have hz : row R K w m u = 0 := if_neg fun e => hu (Subtype.ext e.2)
      rw [hz,zero_smul]
    · simp
  · simp [row,hm,leftCut]

theorem filter_apply (p : Poly k) (X : Occ k → G) (m : Box k K) (h : R+degree p ≤ K) :
    ∑ n, filterRow R K p m n • sample K X n = leftCut R (applied p X) m.val := by
  induction p with
  | nil => simp [filterRow,applied,leftCut]
  | cons h' t ih =>
    rcases h' with ⟨c,w⟩
    rw [degree] at h
    simp only [filterRow,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,add_smul,
      Finset.sum_add_distrib,mul_smul,← Finset.smul_sum]
    rw [word_apply w X m (R := R) (by omega),ih (by omega)]
    by_cases hm : number m.val ≤ R <;> simp [leftCut,hm,applied]

theorem filter_at (p : Poly k) (X : Occ k → G) (m : Box k K) (h : R+degree p ≤ K)
    (f : G →ₗ[ℂ] ℂ) :
    ∑ n, filterRow R K p m n * f (X n.val) = f (leftCut R (applied p X) m.val) := by
  rw [← filter_apply p X m h,map_sum]
  exact Finset.sum_congr rfl fun n _ => by rw [map_smul]; rfl

theorem finite_support (p : Poly k) (X : Occ k → G) (h : R ≤ K)
    (m : Occ k) (hm : K < number m) : leftCut R (applied p X) m = 0 :=
  if_neg (by omega)

#print axioms word_apply
#print axioms filter_apply
#print axioms filter_at
#print axioms finite_support
end SixBirdsBH.Replica.Gravitational.HardFilter
