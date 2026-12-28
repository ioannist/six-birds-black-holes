import SixBirdsBH.Replica.Gravitational.HardFilterRest

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.HardFilter
open SixBirdsBH.Access.ThermalCoolingHeralded SixBirdsQGGR SixBirdsBH.Replica.Scrambling Filter
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology InnerProductSpace Kronecker
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1300000
variable {k R K : ℕ}

variable {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
variable (X : Fin 2 → Occ k → G)
variable (P : Fin 2 → Poly k)

def cross (R : ℕ) (i j l a : Fin 2) :=
  ∑' m, ⟪out X P R l a m,out X P R i j m⟫_ℂ

theorem pair (h : ∀ i, R + degree (P i) ≤ K) (i j l a : Fin 2) :
    ∑ u, amp X P R K (i,u) j * star (amp X P R K (l,u) a) = cross X P R i j l a := by
  rw [Fintype.sum_prod_type,Fintype.sum_option]
  simp only [reserve_empty,zero_mul,Finset.sum_const_zero,zero_add]
  rw [Finset.sum_comm,cross,tsum_eq_sum (s := layer k K),layer,Finset.sum_map]
  · refine Finset.sum_congr rfl fun m _ => ?_
    simp_rw [seen X P h]
    exact coords_inner _ _ _ (in_chart X P h i j m) (in_chart X P h l a m)
  · intro m hm
    have hh := Nat.lt_of_not_ge (mt (mem_layer m).mpr hm)
    have hl := (Nat.le_add_right R _).trans (h i)
    rw [out_support X P i j hl m hh,inner_zero_right]

variable {D : Type*} [Fintype D] [DecidableEq D]
abbrev WithRef (D : Type*) := Matrix (D × Fin 2) (D × Fin 2) ℂ

/-- All four input matrix units, with the original outgoing vectors and untouched reference. -/
def branch (R : ℕ) (ρ : WithRef D) : WithRef D :=
  Matrix.of fun p q => ∑ j, ∑ a, ρ (p.1,j) (q.1,a) * cross X P R p.2 j q.2 a

def reduced {E : Type} [Fintype E] (M : Matrix (Fin 2 × E) (Fin 2) ℂ)
    (ρ : WithRef D) : WithRef D :=
  let B := (1 : Matrix D D ℂ) ⊗ₖ M
  Matrix.of fun p q => ∑ u : E, (B * ρ * Bᴴ) (p.1,p.2,u) (q.1,q.2,u)

#print axioms cross
#print axioms pair
#print axioms branch
#print axioms reduced
end SixBirdsBH.Replica.Gravitational.HardFilter
