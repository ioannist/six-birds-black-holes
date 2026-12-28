import SixBirdsBH.Replica.Gravitational.FullLeadInsertedIntegral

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
def admitted (d : Gap) (r : ℝ) :=
  (supportAt d r).indicator (fun q => coeff (d.v (nu d r q)))

theorem coeff_cont (d : Gap) : Continuous (fun x => coeff (d.v x)) :=
  continuous_const.mul d.v_cont

theorem uniform (d : Gap) : ∃ K : ℝ, 0 ≤ K ∧ ∀ r q, ‖admitted d r q‖ ≤ K := by
  obtain ⟨K,hK⟩ := (isCompact_Icc (a := d.center high - d.val/4)
    (b := d.center high + d.val/4)).exists_bound_of_continuousOn (coeff_cont d).continuousOn
  refine ⟨max 0 K,le_max_left _ _,fun r q => ?_⟩
  by_cases h : q ∈ supportAt d r
  · rw [admitted,indicator_of_mem h]
    exact (hK (nu d r q) (Ioo_subset_Icc_self h)).trans (le_max_right _ _)
  · rw [admitted,indicator_of_notMem h,norm_zero]
    exact le_max_left _ _

theorem admits (d : Gap) (q : ℝ) :
    Tendsto (fun r => admitted d r q) (𝓝[>] (0:ℝ)) (𝓝 (coeff (d.v d.val))) := by
  refine (((coeff_cont d).tendsto _).comp (home d q)).congr' ?_
  filter_upwards [retains d q] with r hr
  rw [admitted,indicator_of_mem hr]
  rfl

def detection (b : Bool) (T : ℝ) (z : 𝓢(ℝ,ℂ)) (r : ℝ) :=
  ∫ q, ⟪z q,admitted d r q * p.finiteWave b T r q⟫_ℂ

theorem detects (h : p.Field) (b : Bool) (T : ℝ) (z : 𝓢(ℝ,ℂ)) :
    Tendsto (p.detection b T z) (𝓝[>] (0:ℝ)) (𝓝 ⟪z.toLp 2 volume,packet d T⟫_ℂ) := by
  rw [read_packet]
  obtain ⟨K,hK,hb⟩ := uniform d
  let L := ∫ _ in Ioo 0 T, (2:ℝ)
  have hp : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r := self_mem_nhdsWithin
  have hm (r : ℝ) : Measurable (admitted d r) :=
    ((coeff_cont d).comp (by unfold nu; fun_prop : Continuous (nu d r))).measurable.indicator
      (support_meas d r)
  refine tendsto_integral_filter_of_dominated_convergence (fun q => ‖z q‖*(K*L))
    ?_ ?_ (z.integrable.norm.mul_const _) ?_
  · filter_upwards [hp] with r hr
    exact z.integrable.aestronglyMeasurable.inner
      ((hm r).aestronglyMeasurable.mul (p.wave_cont b T hr).aestronglyMeasurable)
  · filter_upwards [hp] with r hr
    exact Eventually.of_forall fun q => (norm_inner_le_norm (𝕜 := ℂ) _ _).trans
      (mul_le_mul_of_nonneg_left (by
        rw [norm_mul]
        exact mul_le_mul (hb r q) (p.wave_bound b T hr q) (norm_nonneg _) hK) (norm_nonneg _))
  · exact Eventually.of_forall fun q =>
      tendsto_const_nhds.inner (𝕜 := ℂ) ((admits d q).mul (p.wave_limit h b T q))
end Flow

#print axioms Flow.coeff_cont
#print axioms Flow.uniform
#print axioms Flow.admits
#print axioms Flow.detects
end SixBirdsBH.Replica.Gravitational.FullLead
