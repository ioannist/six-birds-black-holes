import SixBirdsBH.Replica.Gravitational.FullLeadSignedDensity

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
namespace Gap
variable (d : Gap)

theorem correlation_all : Integrable d.correlation := by
  have hh : IntegrableOn d.correlation (Iic 0) := by
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
    let m : MeasurableEmbedding fun x : ℝ => -x := (Homeomorph.neg ℝ).measurableEmbedding
    rw [m.integrableOn_map_iff]
    simp_rw [Function.comp_def,d.mirror,neg_preimage,neg_Iic,neg_zero]
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    exact (Complex.conjCLE : ℂ →L[ℝ] ℂ).integrable_comp d.correlation_mem
  have he := hh.union d.correlation_mem
  rwa [Iic_union_Ioi,integrableOn_univ] at he

theorem transform_mem : Integrable (𝓕 d.power) := by
  rw [show 𝓕 d.power = fun x => d.correlation (2*π*x) from funext d.transform]
  exact d.correlation_all.comp_mul_left' (by positivity)

def integrand (w t : ℝ) := d.correlation t * phase (-w) t

theorem kernel_mem (w : ℝ) : Integrable (d.integrand w) := by
  have hc : Continuous (d.integrand w) :=
    (half_cont _).mul (by unfold phase; fun_prop)
  refine d.correlation_all.norm.mono' hc.aestronglyMeasurable ?_
  exact Eventually.of_forall fun x => by simp [integrand,phase_norm]

def shift (w : ℝ) := ∫ t in Ioi 0, d.integrand w t

theorem fold (w : ℝ) :
    (∫ t, d.integrand w t) = conj (d.shift w) + d.shift w := by
  have h := d.kernel_mem w
  have flip : (∫ t in Iic 0, d.integrand w t) = conj (d.shift w) := by
    have e := integral_comp_neg_Ioi 0 (d.integrand w)
    rw [neg_zero] at e
    rw [← e,shift,← integral_conj]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp [integrand,d.mirror,phase,← Complex.exp_conj]
  rw [← flip,shift,← setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
    h.integrableOn h.integrableOn,Iic_union_Ioi,Measure.restrict_univ]

end Gap

#print axioms Gap.correlation_all
#print axioms Gap.transform_mem
#print axioms Gap.kernel_mem
#print axioms Gap.shift
#print axioms Gap.fold
end SixBirdsBH.Replica.Gravitational.FullLead
