import SixBirdsBH.Replica.Gravitational.FullLeadDyad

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

/-- The trace-dual test of the output dyad, for general matrix
inputs X, without assuming positivity or diagonal form. -/
def readout (A : Code I →L[ℂ] E) (X : CMatrix (R × I) (R × I))
    (T : Copies R E →L[ℂ] Copies R E) : ℝ :=
  (Matrix.trace (inputTest A T * X)).re

def CompleteError (A B : Code I →L[ℂ] E) (ε : ℝ) : Prop :=
  ∀ (R : Type) [Fintype R] [DecidableEq R]
    (X : CMatrix (R × I) (R × I)) (T : Copies R E →L[ℂ] Copies R E),
    ‖T‖ ≤ 1 → |readout A X T - readout B X T| ≤ ε * traceNorm X

theorem upper (A B : Code I →L[ℂ] E) (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1)
    (X : CMatrix (R × I) (R × I)) (T : Copies R E →L[ℂ] Copies R E)
    (hT : ‖T‖ ≤ 1) :
    readout A X T - readout B X T ≤ 2 * ‖A-B‖ * traceNorm X := by
  rw [readout,readout,← Complex.sub_re,← Matrix.trace_sub,← Matrix.sub_mul]
  exact (trace_pair_le_traceNorm _ _).trans
    (mul_le_mul_of_nonneg_right (twin _ _ _ hT hA hB) (traceNorm_nonneg_all X))

theorem complete (A B : Code I →L[ℂ] E) (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) :
    CompleteError A B (2 * ‖A-B‖) := by
  intro R _ _ X T hT
  refine abs_le.mpr ⟨neg_le.mp ?_,upper _ _ hA hB X T hT⟩
  rw [neg_sub,norm_sub_rev]
  exact upper _ _ hB hA X T hT

theorem all_leads (B : Λ → Code I →ₗᵢ[ℂ] E) (U : Code I →ₗᵢ[ℂ] G)
    (J : Λ → G →L[ℂ] E) (hJ : ∀ r, ‖J r‖ ≤ 1)
    (hs : ∀ x, Tendsto (fun r => (ContinuousLinearMap.adjoint (J r)) (B r x)) l (𝓝 (U x)))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r in l, CompleteError (B r).toContinuousLinearMap
      ((J r).comp U.toContinuousLinearMap) ε := by
  have ht := ((full_output B U J hJ hs).const_mul 2)
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with r hr
  have hc : ‖(J r).comp U.toContinuousLinearMap‖ ≤ 1 :=
    ((J r).opNorm_comp_le _).trans (mul_le_one₀ (hJ _) (norm_nonneg _)
      U.norm_toContinuousLinearMap_le)
  intro R _ _ X T hT
  exact (complete _ _ (B r).norm_toContinuousLinearMap_le hc R X T hT).trans
    (mul_le_mul_of_nonneg_right hr.le (traceNorm_nonneg_all X))

#print axioms readout
#print axioms CompleteError
#print axioms upper
#print axioms complete
#print axioms all_leads
end SixBirdsBH.Replica.Gravitational.FullLead
