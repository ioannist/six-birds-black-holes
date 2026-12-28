import SixBirdsBH.Replica.Gravitational.HardFilterOccupied

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.HardFilter
open SixBirdsBH.Access.ThermalCoolingHeralded SixBirdsQGGR SixBirdsBH.Replica.Scrambling Filter
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology InnerProductSpace Kronecker
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1300000
variable {k R K : ℕ}

theorem column_bill {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
    (M : Matrix I J ℂ) {d : ℝ} (hd : 0 ≤ d)
    (h : ∑ i, ∑ j, ‖M i j‖^2 ≤ d^2) : ‖M‖ ≤ d := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hd fun v => ?_
  change ‖Matrix.toLpLin 2 2 M v‖ ≤ d * ‖v‖
  rw [Matrix.toLpLin_apply]
  apply le_of_sq_le_sq _ (mul_nonneg hd (norm_nonneg _))
  rw [EuclideanSpace.norm_sq_eq,mul_pow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h (sq_nonneg ‖v‖))
  rw [Finset.sum_mul,EuclideanSpace.norm_sq_eq]
  refine Finset.sum_le_sum fun i _ => ?_
  change ‖∑ j, M i j * v j‖^2 ≤ _
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simp_rw [norm_mul]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

variable {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
variable (X : Fin 2 → Occ k → G) (c : Chart X K) (P : Fin 2 → Poly k)

omit [InnerProductSpace ℂ G] in
def Good (δ : ℝ) : Prop :=
  ∀ i j, ∃ s : ℝ, HasSum (fun m => ‖defect X (fun j => applied (P i) (X j)) i j m‖^2) s ∧
    s ≤ δ^2

theorem stack {τ : ℝ} (hτ : 0 < τ)
    (h : HasSum (fun m => ‖X 0 m‖^2) 1) (hp : Good X P (τ/64))
    (hr : 1 - (τ/64)^2 < mass R (X 0)) (hc : ∀ i, R + degree (P i) ≤ K) :
    ‖miss X c P R‖ ≤ τ/16 := by
  have he (i j : Fin 2) : ∑ u, ‖miss X c P R (i,u) j‖^2 ≤ 2*(τ/64)^2 := by
    obtain ⟨s,hs,hle⟩ := hp i j
    refine (row_error X c P h hc i j).trans ?_
    have hb := mass_le (X := defect X (fun j => applied (P i) (X j)) i j) hs K
    linarith
  apply column_bill _ (by positivity)
  rw [Fintype.sum_prod_type,Fin.sum_univ_two,Finset.sum_comm,
    Finset.sum_comm (f := fun u j => ‖miss X c P R (1,u) j‖^2),
    Fin.sum_univ_two,Fin.sum_univ_two]
  nlinarith [he 0 0,he 0 1,he 1 0,he 1 1]

def width (R : ℕ) := R + max (degree (P 0)) (degree (P 1))

theorem enough (R : ℕ) (i : Fin 2) : R + degree (P i) ≤ width P R := by
  fin_cases i
  · exact Nat.add_le_add_left (le_max_left _ _) _
  · exact Nat.add_le_add_left (le_max_right _ _) _

#print axioms column_bill
#print axioms Good
#print axioms stack
#print axioms width
#print axioms enough
end SixBirdsBH.Replica.Gravitational.HardFilter
