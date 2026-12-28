import SixBirdsBH.Replica.Gravitational.FullLeadCompanion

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

def tested (A B : G →L[ℂ] E) (T : E →L[ℂ] E) : G →L[ℂ] G :=
  (ContinuousLinearMap.adjoint A).comp (T.comp B)

theorem sandwich (A B : G →L[ℂ] E) (T : E →L[ℂ] E) (hT : ‖T‖ ≤ 1) :
    ‖tested A B T‖ ≤ ‖A‖ * ‖B‖ := by
  refine ((ContinuousLinearMap.adjoint A).opNorm_comp_le (T.comp B)).trans ?_
  rw [ContinuousLinearMap.adjoint.norm_map]
  exact mul_le_mul_of_nonneg_left ((T.opNorm_comp_le B).trans
    (mul_le_of_le_one_left (norm_nonneg _) hT)) (norm_nonneg _)

theorem dyad (A B : G →L[ℂ] E) (T : E →L[ℂ] E) (hT : ‖T‖ ≤ 1)
    (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) :
    ‖tested A A T - tested B B T‖ ≤ 2 * ‖A-B‖ := by
  have he : tested A A T - tested B B T =
      tested (A-B) A T + tested B (A-B) T := by
    rw [tested,tested,tested,tested,map_sub,ContinuousLinearMap.sub_comp,
      T.comp_sub,ContinuousLinearMap.comp_sub]
    abel
  rw [he,two_mul]
  exact (norm_add_le _ _).trans (add_le_add
    ((sandwich _ _ T hT).trans (mul_le_of_le_one_right (norm_nonneg _) hA))
    ((sandwich _ _ T hT).trans (mul_le_of_le_one_left (norm_nonneg _) hB)))

def inputTest (A : Code I →L[ℂ] E) (T : Copies R E →L[ℂ] Copies R E) :
    CMatrix (R × I) (R × I) :=
  (Matrix.toEuclideanCLM (n := R × I) (𝕜 := ℂ)).symm (tested (amp R A) (amp R A) T)

/-- Only the input is represented by a finite matrix. T ranges
over all contractions on the entire joint output Hilbert space. -/
theorem twin (A B : Code I →L[ℂ] E) (T : Copies R E →L[ℂ] Copies R E)
    (hT : ‖T‖ ≤ 1) (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) :
    ‖inputTest A T - inputTest B T‖ ≤ 2 * ‖A - B‖ := by
  rw [Matrix.cstar_norm_def,map_sub,inputTest,inputTest,
    StarAlgEquiv.apply_symm_apply,StarAlgEquiv.apply_symm_apply]
  refine (dyad _ _ T hT ((amp_bound R A).trans hA) ((amp_bound R B).trans hB)).trans ?_
  rw [amp_sub]
  exact mul_le_mul_of_nonneg_left (amp_bound R _) (by norm_num)

#print axioms tested
#print axioms sandwich
#print axioms dyad
#print axioms inputTest
#print axioms twin
end SixBirdsBH.Replica.Gravitational.FullLead
