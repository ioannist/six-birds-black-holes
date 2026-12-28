import SixBirdsBH.Replica.Gravitational.FullLeadOverlap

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

def basisVector (i : I) := EuclideanSpace.single i (1 : ℂ)

theorem expandCode (x : Code I) : ∑ i, x i • basisVector i = x := by
  ext j
  change EuclideanSpace.proj j (∑ i, x i • basisVector i) = x j
  rw [map_sum]
  simp [basisVector, EuclideanSpace.single_apply]

def size (A : Code I →L[ℂ] E) := Real.sqrt (∑ i, ‖A (basisVector i)‖ ^ 2)

omit [CompleteSpace E] in
theorem finite_columns (A : Code I →L[ℂ] E) : ‖A‖ ≤ size A := by
  apply A.opNorm_le_bound (Real.sqrt_nonneg _)
  intro x
  conv_lhs => rw [← expandCode x, map_sum]
  simp_rw [map_smul]
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_smul]
  refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans ?_
  rw [← EuclideanSpace.norm_sq_eq,Real.sqrt_sq (norm_nonneg _),mul_comm]

omit [CompleteSpace E] in
theorem finite_limit (A : Λ → Code I →L[ℂ] E)
    (h : ∀ i, Tendsto (fun r => ‖A r (basisVector i)‖) l (𝓝 0)) :
    Tendsto (fun r => ‖A r‖) l (𝓝 0) := by
  have ht := tendsto_finset_sum Finset.univ (fun i _ => (h i).pow 2)
  have he : Tendsto (fun r => size (A r)) l (𝓝 0) := by
    simpa [size,Function.comp_def] using (Real.continuous_sqrt.tendsto _).comp ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he
    (fun r => norm_nonneg _) (fun r => finite_columns _)

theorem full_output (B : Λ → Code I →ₗᵢ[ℂ] E) (U : Code I →ₗᵢ[ℂ] G)
    (J : Λ → G →L[ℂ] E) (hJ : ∀ r, ‖J r‖ ≤ 1)
    (hs : ∀ x, Tendsto (fun r => (ContinuousLinearMap.adjoint (J r)) (B r x)) l (𝓝 (U x))) :
    Tendsto (fun r => ‖(B r).toContinuousLinearMap -
      (J r).comp U.toContinuousLinearMap‖) l (𝓝 0) := by
  apply finite_limit
  intro i
  exact restored (fun r => B r (basisVector i)) (U (basisVector i)) J
    (fun r => ((B r).norm_map _).trans (U.norm_map _).symm) hJ (hs _)

#print axioms basisVector
#print axioms expandCode
#print axioms size
#print axioms finite_columns
#print axioms finite_limit
#print axioms full_output
end SixBirdsBH.Replica.Gravitational.FullLead
