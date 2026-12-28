import SixBirdsBH.Replica.Gravitational.HardFilterPair

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.HardFilter
open SixBirdsBH.Access.ThermalCoolingHeralded SixBirdsQGGR SixBirdsBH.Replica.Scrambling Filter
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology InnerProductSpace Kronecker
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1300000
variable {k R K : ℕ}

variable {D : Type*} [Fintype D] [DecidableEq D]
variable {E : Type} [Fintype E] (M : Matrix (Fin 2 × E) (Fin 2) ℂ)

theorem slice_entry (ρ : WithRef D) (p q : D × Fin 2) (u : E) :
    let B := (1 : Matrix D D ℂ) ⊗ₖ M
    (B * ρ * Bᴴ) (p.1,p.2,u) (q.1,q.2,u) =
    ∑ j, ∑ a, ρ (p.1,j) (q.1,a) * (M (p.2,u) j * star (M (q.2,u) a)) := by
  dsimp only
  rw [Matrix.mul_apply,Fintype.sum_prod_type,Finset.sum_eq_single q.1]
  · symm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.mul_apply,Fintype.sum_prod_type,Finset.sum_eq_single p.1]
    · rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Matrix.conjTranspose_apply,Matrix.kronecker_apply,
        Matrix.one_apply_eq,one_mul]
      ring
    · intro t _ ht
      simp [Matrix.kronecker_apply,Matrix.one_apply,Ne.symm ht]
    · simp
  · intro t _ ht
    simp [Matrix.kronecker_apply,Matrix.one_apply,Ne.symm ht]
  · simp

variable {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
variable (X : Fin 2 → Occ k → G)
variable (P : Fin 2 → Poly k)
theorem original (h : ∀ i, R + degree (P i) ≤ K) (ρ : WithRef D) :
    reduced (amp X P R K) ρ = branch X P R ρ := by
  ext p q
  rw [reduced,branch,Matrix.of_apply,Matrix.of_apply]
  simp_rw [slice_entry]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.mul_sum,pair X P h]

#print axioms slice_entry
#print axioms original
end SixBirdsBH.Replica.Gravitational.HardFilter
