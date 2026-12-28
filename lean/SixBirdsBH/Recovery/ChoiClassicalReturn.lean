import SixBirdsBH.Recovery.CoherentBudgets

noncomputable section
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Recovery
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Prediction

variable {P R : Type*} [Fintype P] [DecidableEq P] [Fintype R] [DecidableEq R]

theorem physical_encode_entry (ρ : Density (P × R)) (U : CMatrix P P) (hU : IsEncoding U)
    (p q : P) (r s : R) :
    (ρ.encode (U ⊗ₖ (1 : CMatrix R R))
      (local_product_isometry U 1 hU (by simp [IsEncoding]))).matrix (p,r) (q,s)=
      ∑ u,∑ v,U p u*ρ.matrix (u,r) (v,s)*star (U q v) := by
  simp only [Density.encode,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
    Matrix.mul_apply,Matrix.kronecker_apply,Matrix.one_apply,Fintype.sum_prod_type,
    Matrix.conjTranspose_apply,ite_mul,mul_ite,mul_zero,mul_one,zero_mul,one_mul,
    Finset.sum_ite_eq,Finset.sum_ite_eq',Finset.mem_univ,if_true,Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_irrel,Finset.sum_const_zero]
  rw [Finset.sum_eq_single s]
  · simp only [if_pos rfl]
    exact Finset.sum_comm
  · intro b _ hbs
    simp only [if_neg hbs]
  · simp

variable {D F Z : Type*} [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]
  [Fintype Z] [DecidableEq Z]

def diaryPart (p : Basis (ClassicalWires D F Z)) : Basis D := fun d => p (.inl d)
def restPart (p : Basis (ClassicalWires D F Z)) : Basis (F ⊕ Z) := fun fz => p (.inr fz)

theorem quantum_initial_kernel (f : F → Bool) (p q : Basis (ClassicalWires D F Z)) (r s : Basis D) :
    (quantumScheduleInitial f).matrix (p,r) (q,s)=
      (bellDensity (Basis D)).matrix (diaryPart p,r) (diaryPart q,s)*
        (basisState (flagWord (formationFlags (Z:=Z) f))).matrix (restPart p) (restPart q) := rfl

theorem classical_seed_factor (d : D → Bool) (f : F → Bool) :
    (classicalConditioned (Z:=Z) d f).reindex (sumBasisEquiv D (F ⊕ Z))=
      (basisState (flagWord d)).tensor (basisState (flagWord (formationFlags (Z:=Z) f))) := by
  rw [classicalConditioned,basisState_reindex,basisState_tensor]
  rfl

theorem quantum_initial_diagonal (d : D → Bool) (f : F → Bool)
    (p q : Basis (ClassicalWires D F Z)) :
    (quantumScheduleInitial f).matrix (p,flagWord d) (q,flagWord d)=
      (Fintype.card (Basis D) : ℂ)⁻¹*(classicalConditioned (Z:=Z) d f).matrix p q := by
  have hc := congrArg (fun ρ : Density (Basis D × Basis (F ⊕ Z)) =>
    ρ.matrix (diaryPart p,restPart p) (diaryPart q,restPart q)) (classical_seed_factor (Z:=Z) d f)
  have hp : (sumBasisEquiv D (F ⊕ Z)).symm (diaryPart p,restPart p)=p := by
    funext w; cases w <;> rfl
  have hq : (sumBasisEquiv D (F ⊕ Z)).symm (diaryPart q,restPart q)=q := by
    funext w; cases w <;> rfl
  dsimp only at hc
  simp only [Density.reindex,Matrix.submatrix_apply,hp,hq] at hc
  rw [quantum_initial_kernel,hc,bell_density_entry]
  simp only [Density.tensor,Matrix.kronecker_apply,basisState,Density.pure,Matrix.vecMulVec]
  by_cases hp : diaryPart p=flagWord d <;> by_cases hq : diaryPart q=flagWord d <;>
    simp [hp,hq,eq_comm,mul_assoc]

variable {n : ℕ} {order : ClassicalWires D F Z ≃ Fin n}

theorem quantum_state_diagonal (S : LegalSchedule order) (t : ℕ) (d : D → Bool) (f : F → Bool)
    (p q : Basis (ClassicalWires D F Z)) :
    (S.state (quantumScheduleInitial f) t).matrix (p,flagWord d) (q,flagWord d)=
      (Fintype.card (Basis D) : ℂ)⁻¹*
        (S.state (classicalScheduleInitial (Z:=Z) d f) t).marginalRight.matrix p q := by
  rw [S.state_physical_marginal,classicalScheduleInitial,density_tensor_marginal]
  unfold LegalSchedule.state
  rw [physical_encode_entry _ (S.cumulative t) (S.cumulative_isClifford t).1]
  simp only [quantum_initial_diagonal,Density.encode,Matrix.mul_apply,
    Matrix.conjTranspose_apply,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

end SixBirdsBH.Recovery
