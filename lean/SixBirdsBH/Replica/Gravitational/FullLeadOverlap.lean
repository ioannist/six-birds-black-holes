import SixBirdsBH.Replica.Scrambling.MatrixTraceNorm
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.CStarAlgebra.Matrix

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

abbrev Code (I : Type) := EuclideanSpace ℂ I

/-- Vacuum restriction at one fixed rescaled time. The codomain
E includes *every* physical output sector. Only the adjoint
comparison is supplied in the extended weak coupling theorem. -/
theorem restored (B : Λ → E) (U : G) (J : Λ → G →L[ℂ] E)
    (hB : ∀ a, ‖B a‖ = ‖U‖) (hJ : ∀ a, ‖J a‖ ≤ 1)
    (h : Tendsto (fun a => (ContinuousLinearMap.adjoint (J a)) (B a)) l (𝓝 U)) :
    Tendsto (fun a => ‖B a - J a U‖) l (𝓝 0) := by
  have he : Tendsto (fun a => (⟪B a, J a U⟫_ℂ).re) l (𝓝 (‖U‖^2)) := by
    have hc := (Complex.continuous_re.tendsto _).comp
      (h.inner (𝕜 := ℂ) (tendsto_const_nhds (x := U)))
    simpa only [Function.comp_def, ContinuousLinearMap.adjoint_inner_left,
      inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
      ← Complex.ofReal_pow,Complex.ofReal_re] using hc
  have hb : Tendsto (fun a => ‖B a - J a U‖ ^ 2) l (𝓝 0) := by
    have hu : Tendsto (fun a => ‖U‖^2 - 2 * (⟪B a, J a U⟫_ℂ).re + ‖U‖^2)
        l (𝓝 0) := by
      convert (tendsto_const_nhds (x := ‖U‖^2) |>.sub
        ((tendsto_const_nhds (x := (2:ℝ))).mul he)).add
        (tendsto_const_nhds (x := ‖U‖^2)) using 2
      ring
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
      (fun a => sq_nonneg _) (fun a => ?_)
    rw [norm_sub_sq (𝕜 := ℂ),hB]
    exact add_le_add le_rfl (pow_le_pow_left₀ (norm_nonneg _)
      (((J a).le_opNorm U).trans (mul_le_of_le_one_left (norm_nonneg _) (hJ a))) _)
  simpa only [Function.comp_def,Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using
    (Real.continuous_sqrt.tendsto _).comp hb

#print axioms Code
#print axioms restored
end SixBirdsBH.Replica.Gravitational.FullLead
