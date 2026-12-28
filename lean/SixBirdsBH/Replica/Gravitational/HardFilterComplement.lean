import SixBirdsBH.Replica.Gravitational.HardFilterRest

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.HardFilter
open SixBirdsBH.Access.ThermalCoolingHeralded SixBirdsQGGR SixBirdsBH.Replica.Scrambling Filter
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology InnerProductSpace Kronecker
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1300000
variable {k R K : ℕ}

variable {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
variable {I J : Type} [Fintype I] [Fintype J] (M : Matrix I J ℂ)
def act (x : J → G) (i : I) := ∑ j, M i j • x j

theorem pull (x y : J → G) :
    ∑ i, ⟪act M x i,act M y i⟫_ℂ =
    ∑ j, ∑ l, (Mᴴ * M) j l * ⟪x j,y l⟫_ℂ := by
  simp only [act,sum_inner]
  simp only [inner_sum,inner_smul_left,inner_smul_right]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Matrix.mul_apply,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.conjTranspose_apply,Complex.star_def]
  ring

variable (P : Fin 2 → Poly k)

/-- All multiplicity coordinates pass unchanged, and the entire
orthogonal tail goes to failure by the identity. -/
theorem whole {Z : Type} [NormedAddCommGroup Z] [InnerProductSpace ℂ Z]
    (h : ∀ i, R + degree (P i) ≤ K) (x y : Box k K → G) (z z' : Z) :
    (∑ i, ⟪act (success P R K) x i,act (success P R K) y i⟫_ℂ) +
    ((∑ i, ⟪act (failure P R K) x i,act (failure P R K) y i⟫_ℂ) + ⟪z,z'⟫_ℂ) =
    (∑ i, ⟪x i,y i⟫_ℂ) + ⟪z,z'⟫_ℂ := by
  rw [← add_assoc,pull,pull,← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_add_distrib]
  simp_rw [← add_mul,← Matrix.add_apply,(complete P h).2]
  simp [Matrix.one_apply]

theorem realize (h : ∀ i, R + degree (P i) ≤ K) (X : Fin 2 → Occ k → G)
    (i j : Fin 2) (m : Box k K) :
    act (success P R K) (sample K (X j)) (i,m) = out X P R i j m.val := by
  rw [act,out,← filter_apply (P i) (X j) m (h i),Finset.smul_sum]
  exact Finset.sum_congr rfl fun n _ => by rw [amps,mul_smul]

#print axioms act
#print axioms pull
#print axioms whole
#print axioms realize
end SixBirdsBH.Replica.Gravitational.HardFilter
