import SixBirdsBH.Replica.Gravitational.FullLeadTone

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

def wick (t : ℝ) : ℂ := ((-t : ℝ) : ℂ) * Complex.I

theorem phase_motion (t x : ℝ) :
    HasDerivAt (phase t) (phase t x * wick t) x := by
  simpa only [phase,wick,mul_one] using
    ((((hasDerivAt_id' x).const_mul (-t)).ofReal_comp).mul_const Complex.I).cexp

abbrev jet (a : 𝓢(ℝ,ℂ)) := derivCLM ℝ ℂ a

def half (a : 𝓢(ℝ,ℂ)) (t : ℝ) := ∫ x in Ioi 0, a x * phase t x

theorem oscillatory (a : 𝓢(ℝ,ℂ)) (t : ℝ) :
    IntegrableOn (fun x => a x * phase t x) (Ioi 0) := by
  have hc : Continuous (fun x => a x * phase t x) :=
    a.continuous.mul (by unfold phase; fun_prop)
  exact (a.integrable.norm.mono' hc.aestronglyMeasurable
    (Eventually.of_forall fun x => by simp [phase_norm])).integrableOn

theorem half_cont (a : 𝓢(ℝ,ℂ)) : Continuous (half a) := by
  apply continuous_of_dominated (bound := fun x => ‖a x‖)
  · exact fun t => (oscillatory a t).aestronglyMeasurable
  · intro t
    exact Eventually.of_forall fun x => by simp [phase_norm]
  · exact a.integrable.norm.integrableOn
  · exact Eventually.of_forall fun x => by unfold phase; fun_prop

theorem phase_boundary (a : 𝓢(ℝ,ℂ)) (t : ℝ) :
    Tendsto (fun x => a x * phase t x) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa only [norm_mul,phase_norm,mul_one,norm_zero] using
    (a.tendsto_cocompact.mono_left atTop_le_cocompact).norm

theorem half_ibp (a : 𝓢(ℝ,ℂ)) (t : ℝ) :
    half a t * wick t = -a 0 - half (jet a) t := by
  have ha (x : ℝ) : HasDerivAt a (jet a x) x := a.hasDerivAt _
  have hb : IntegrableOn (fun x => a x * (phase t x * wick t)) (Ioi 0) := by
    simp_rw [← mul_assoc]
    exact (oscillatory a t).mul_const (wick t)
  have hc : Continuous (fun x => a x * phase t x) :=
    a.continuous.mul (by unfold phase; fun_prop)
  have h0 : Tendsto (fun x => a x * phase t x) (𝓝[>] 0) (𝓝 (a 0)) := by
    simpa [phase] using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have hi := integral_Ioi_mul_deriv_eq_deriv_mul
    (u := (a : ℝ → ℂ)) (u' := (jet a : ℝ → ℂ)) (v := phase t)
    (v' := fun x => phase t x * wick t)
    (fun x _ => ha x) (fun x _ => phase_motion t x) hb (oscillatory (jet a) t)
    h0 (phase_boundary a t)
  simp only [← mul_assoc,integral_mul_const,zero_sub] at hi
  exact hi

#print axioms wick
#print axioms phase_motion
#print axioms jet
#print axioms half
#print axioms oscillatory
#print axioms half_cont
#print axioms phase_boundary
#print axioms half_ibp
end SixBirdsBH.Replica.Gravitational.FullLead
