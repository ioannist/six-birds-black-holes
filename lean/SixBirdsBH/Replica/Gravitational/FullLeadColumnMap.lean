import SixBirdsBH.Replica.Gravitational.FullLeadAllSectors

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

open MeasureTheory FourierTransform SchwartzMap
open scoped SchwartzMap Real ComplexConjugate ContDiff

namespace Flow

def assemble (v : Atom → E) : Code Atom →L[ℂ] E :=
  ∑ i, (EuclideanSpace.proj i).smulRight (v i)

omit [CompleteSpace E] in
theorem action (v : Atom → E) (x : Code Atom) :
    assemble v x = ∑ i, x i • v i := by
  rw [assemble,ContinuousLinearMap.sum_apply]
  rfl

theorem on_atom (v : Atom → E) (i : Atom) : assemble v (basisVector i) = v i := by
  rw [action]
  simp [basisVector,EuclideanSpace.single_apply]

theorem orthogonal_sum (v : Atom → E) (h : ∀ i j, i ≠ j → ⟪v i,v j⟫_ℂ = 0)
    (x : Code Atom) : ‖assemble v x‖^2 = ∑ i, ‖x i‖^2*‖v i‖^2 := by
  have he (i : Atom) :
      ⟪x i • v i,assemble v x⟫_ℂ = ⟪x i • v i,x i • v i⟫_ℂ := by
    rw [action,inner_sum,Finset.sum_eq_single i]
    · intro j _ hj
      rw [inner_smul_left,inner_smul_right,h i j (Ne.symm hj),mul_zero,mul_zero]
    · simp
  rw [norm_sq_eq_re_inner (𝕜 := ℂ)]
  nth_rw 1 [action]
  rw [sum_inner,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [he,← norm_sq_eq_re_inner,norm_smul,mul_pow]

theorem assemble_le (v : Atom → E) (h : ∀ i j, i ≠ j → ⟪v i,v j⟫_ℂ = 0)
    (hv : ∀ i, ‖v i‖ ≤ 1) : ‖assemble v‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [orthogonal_sum v h,EuclideanSpace.norm_sq_eq]
  exact Finset.sum_le_sum fun i _ =>
    mul_le_of_le_one_right (sq_nonneg _) ((pow_le_pow_left₀ (norm_nonneg _) (hv i) 2).trans
      (by norm_num))

variable {d : Gap} (p : Flow d E G) (o : p.Sector)

theorem exact_has_norm (T r : ℝ) (x : Code Atom) :
    ‖assemble (p.exactColumn T r) x‖ = ‖x‖ := by
  have hh (i j : Atom) (h : i ≠ j) :
      ⟪p.exactColumn T r i,p.exactColumn T r j⟫_ℂ = 0 := by
    rw [exactColumn,exactColumn,LinearIsometryEquiv.inner_map_map]
    exact p.sep _ _ h _ _
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [orthogonal_sum _ hh,p.exact_norm,one_pow,mul_one,EuclideanSpace.norm_sq_eq]

theorem at_code (h : p.Field) {T : ℝ} (hT : 0 ≤ T) :
    Tendsto (fun r => ‖assemble (p.exactColumn T r)-assemble (p.wanted o T r)‖)
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
  refine finite_limit (fun r => assemble (p.exactColumn T r)-assemble (p.wanted o T r)) ?_
  intro i
  simp only [ContinuousLinearMap.sub_apply,on_atom]
  exact p.whole o h hT i
end Flow

#print axioms Flow.action
#print axioms Flow.on_atom
#print axioms Flow.orthogonal_sum
#print axioms Flow.assemble_le
#print axioms Flow.exact_has_norm
#print axioms Flow.at_code
end SixBirdsBH.Replica.Gravitational.FullLead
