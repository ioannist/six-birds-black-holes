import SixBirdsBH.Replica.Gravitational.FullLeadBarePicture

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
variable {d : Gap} (p : Flow d E G)
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
open ContinuousLinearMap (adjoint)

variable (o : p.Sector) (a : p.Bare H)

def actual (C : Code I →ₗᵢ[ℂ] Code Atom) (T r : ℝ) :=
  ((p.physical a T r).comp C).toContinuousLinearMap

def predicted (C : Code I →ₗᵢ[ℂ] Code Atom) (T r : ℝ) :=
  ((p.release a T r).comp (assemble (p.wanted o T r))).comp C.toContinuousLinearMap

theorem weakCoupling (h : p.Field) (C : Code I →ₗᵢ[ℂ] Code Atom)
    {T : ℝ} (hT : 0 ≤ T) :
    Tendsto (fun r => ‖p.actual a C T r-p.predicted o a C T r‖)
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ (p.at_code o h hT)
  filter_upwards [self_mem_nhdsWithin] with r hr
  change ‖(p.physical a T r).toContinuousLinearMap.comp C.toContinuousLinearMap - _‖ ≤ _
  rw [← p.identify a T hr,predicted,← ContinuousLinearMap.sub_comp,
    ← ContinuousLinearMap.comp_sub]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  refine (mul_le_of_le_one_right (norm_nonneg _) C.norm_toContinuousLinearMap_le).trans ?_
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (p.release_small a T r))

theorem predicted_small (C : Code I →ₗᵢ[ℂ] Code Atom) {T : ℝ} (hT : 0 ≤ T) (r : ℝ) :
    ‖p.predicted o a C T r‖ ≤ 1 := by
  unfold predicted
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_one₀ ?_ (norm_nonneg _) C.norm_toContinuousLinearMap_le)
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_one₀ (p.release_small a T r) (norm_nonneg _)
      (assemble_le _ (p.separate o T r) (p.wanted_norm o hT r)))

theorem emitted (h : p.Field) (C : Code I →ₗᵢ[ℂ] Code Atom)
    {T ε : ℝ} (hT : 0 ≤ T) (hε : 0 < ε) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), CompleteError (p.actual a C T r) (p.predicted o a C T r) ε := by
  have ht := (p.weakCoupling o a h C hT).const_mul 2
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with r hr
  intro R _ _ X M hM
  have ha : ‖p.actual a C T r‖ ≤ 1 :=
    ((p.physical a T r).comp C).norm_toContinuousLinearMap_le
  exact (complete _ _ ha (p.predicted_small o a C hT r) R X M hM).trans
    (mul_le_mul_of_nonneg_right hr.le (traceNorm_nonneg_all X))

theorem dates (h : p.Field) (C : Code I →ₗᵢ[ℂ] Code Atom)
    (D : Finset ℝ) (hD : ∀ t ∈ D, 0 ≤ t) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ t ∈ D,
      CompleteError (p.actual a C t r) (p.predicted o a C t r) ε :=
  (eventually_all_finset D).mpr fun t ht => p.emitted o a h C (hD t ht) hε
end Flow

#print axioms Flow.weakCoupling
#print axioms Flow.predicted_small
#print axioms Flow.emitted
#print axioms Flow.dates
end SixBirdsBH.Replica.Gravitational.FullLead
