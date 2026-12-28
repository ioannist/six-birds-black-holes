import SixBirdsBH.Replica.Gravitational.FullLeadHalfLine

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

def massOn (a : 𝓢(ℝ,ℂ)) : ℝ := ∫ x in Ioi 0, ‖a x‖

theorem crude (a : 𝓢(ℝ,ℂ)) (t : ℝ) : ‖half a t‖ ≤ massOn a := by
  unfold half
  apply (norm_integral_le_integral_norm _).trans
  simp only [norm_mul,phase_norm,mul_one,massOn,le_refl]

def tail (a : 𝓢(ℝ,ℂ)) := ‖jet a 0‖ + massOn (jet (jet a))

theorem twice (a : 𝓢(ℝ,ℂ)) (ha : a 0 = 0) (t : ℝ) :
    ‖half a t‖ * t^2 ≤ tail a := by
  have he : half a t * wick t ^ 2 = jet a 0 + half (jet (jet a)) t := by
    rw [sq,← mul_assoc,half_ibp,ha,neg_zero,zero_sub,neg_mul,half_ibp]
    abel
  have hm := congrArg (fun z : ℂ => ‖z‖) he
  simp only [norm_mul,norm_pow,wick,Complex.norm_real,Real.norm_eq_abs,abs_neg,Complex.norm_I,
    mul_one,sq_abs] at hm
  rw [hm]
  exact (norm_add_le _ _).trans (add_le_add le_rfl (crude _ _))

theorem memory (a : 𝓢(ℝ,ℂ)) (ha : a 0 = 0) : IntegrableOn (half a) (Ioi 0) := by
  have h₁ := (half_cont a).integrableOn_Icc (μ := volume) (a := 0) (b := 1)
  have h₂ : IntegrableOn (half a) (Ioi 1) := by
    have hh := integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1)
      (by norm_num : (0:ℝ) < 1)
    refine (hh.const_mul (tail a)).mono' (half_cont a).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : 0 < t := zero_lt_one.trans ht
    rw [Real.rpow_neg ht'.le,Real.rpow_two,← div_eq_mul_inv]
    exact (le_div_iff₀ (by positivity)).mpr (twice a ha _)
  apply (h₁.union h₂).mono_set
  intro t ht
  exact (le_or_gt t 1).imp (fun h => ⟨le_of_lt ht,h⟩) id

#print axioms massOn
#print axioms crude
#print axioms tail
#print axioms twice
#print axioms memory
end SixBirdsBH.Replica.Gravitational.FullLead
