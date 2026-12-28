import SixBirdsBH.Replica.Gravitational.FullLeadChannel

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.FullLead
open SixBirdsQGGR SixBirdsBH.Replica.Scrambling Filter Set
open scoped Matrix Matrix.Norms.L2Operator Topology InnerProductSpace
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1300000
variable {Λ I R E G : Type} [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    {l : Filter Λ}

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
open ContinuousLinearMap (adjoint)

/-- A partial isometry need not have total initial space. -/
def Partial (J : G →L[ℂ] H) := ∀ x, J (adjoint J (J x)) = J x

theorem partial_bound (J : G →L[ℂ] H) (h : Partial J) : ‖J‖ ≤ 1 := by
  apply J.opNorm_le_bound zero_le_one
  intro x
  let p := adjoint J (J x)
  have he : ‖J x‖^2 = ‖p‖^2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ),← inner_self_eq_norm_sq (𝕜 := ℂ) p]
    have e : ⟪p,p⟫_ℂ = ⟪J x,J x⟫_ℂ :=
      (ContinuousLinearMap.adjoint_inner_left J p (J x)).trans
        (congrArg (fun y => ⟪J x,y⟫_ℂ) (h x))
    rw [e]
  have hw : ‖p‖^2 ≤ ‖p‖ * ‖x‖ := by
    rw [← he,← inner_self_eq_norm_sq (𝕜 := ℂ),← ContinuousLinearMap.adjoint_inner_left]
    exact (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
  rw [one_mul]
  have ep := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp he
  rw [ep]
  nlinarith [norm_nonneg x,norm_nonneg p]

theorem trimmed (i : E →ₗᵢ[ℂ] H) (J : G →L[ℂ] H) (h : Partial J)
    (Q : G ≃ₗᵢ[ℂ] G) :
    ‖(adjoint i.toContinuousLinearMap).comp (J.comp
      Q.symm.toLinearIsometry.toContinuousLinearMap)‖ ≤ 1 := by
  refine ((adjoint i.toContinuousLinearMap).opNorm_comp_le _).trans ?_
  rw [adjoint.norm_map]
  refine mul_le_one₀ i.norm_toContinuousLinearMap_le (norm_nonneg _) ?_
  exact (J.opNorm_comp_le _).trans (mul_le_one₀ (partial_bound J h)
    (norm_nonneg _) Q.symm.toLinearIsometry.norm_toContinuousLinearMap_le)

def retract (i : E →ₗᵢ[ℂ] H) (J : G →L[ℂ] H) (Q : G ≃ₗᵢ[ℂ] G) :=
  (adjoint i.toContinuousLinearMap).comp (J.comp
    Q.symm.toLinearIsometry.toContinuousLinearMap)

theorem pullback (i : E →ₗᵢ[ℂ] H) (J : G →L[ℂ] H) (Q : G ≃ₗᵢ[ℂ] G)
    (x : E) :
    adjoint (retract i J Q) x = Q (adjoint J (i x)) := by
  unfold retract
  rw [ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint]
  have h : adjoint Q.symm.toLinearIsometry.toContinuousLinearMap =
      Q.toLinearIsometry.toContinuousLinearMap := Q.symm.adjoint_eq_symm
  rw [h]
  rfl

#print axioms Partial
#print axioms partial_bound
#print axioms trimmed
#print axioms retract
#print axioms pullback
end SixBirdsBH.Replica.Gravitational.FullLead
