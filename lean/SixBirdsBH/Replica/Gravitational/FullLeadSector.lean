import SixBirdsBH.Replica.Gravitational.FullLeadDetuning
import SixBirdsBH.Replica.Gravitational.FullLeadPartial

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
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
open ContinuousLinearMap (adjoint)

namespace Gap
variable (d : Gap)
def keeps (r : ℝ) (s : List (Atom × ℝ)) := ∀ p ∈ s, p.2 ∈ d.window p.1 r

theorem finite_marks (s : List (Atom × ℝ)) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), d.keeps r s := by
  induction s with
  | nil => exact Eventually.of_forall fun _ _ h => False.elim (List.not_mem_nil h)
  | cons p s ih =>
    filter_upwards [ih,d.included p.1 p.2] with r hr hp
    intro q hq
    rcases List.mem_cons.mp hq with h | h
    · exact h.symm ▸ hp
    · exact hr q h
end Gap

/-- Coordinate realization of the Fock initial projection.
Y is the disjoint union of the symmetric sectors with atomic,
polarization and frequency labels. Every point has finitely
many frequencies. There is no global bound on that length. -/
structure Sectors (G Y : Type) [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [CompleteSpace G] [MeasurableSpace Y] (μ : Measure Y)
    (d : Gap) (J : ℝ → G →L[ℂ] H) where
  marks : Y → List (Atom × ℝ)
  wave : G → Y → ℂ
  sq : ∀ u, Integrable (fun y => ‖wave u y‖^2) μ
  size : ∀ u, ‖u‖^2 = ∫ y, ‖wave u y‖^2 ∂μ
  acts : ∀ r u, ∀ᵐ y ∂μ, 0 < r →
    wave (adjoint (J r) (J r u) - u) y =
      @ite ℂ (d.keeps r (marks y)) (Classical.propDecidable _) 0 (-wave u y)

theorem initial {Y : Type} [MeasurableSpace Y] {μ : Measure Y}
    {d : Gap} {J : ℝ → G →L[ℂ] H} (s : Sectors G Y μ d J) (u : G) :
    Tendsto (fun r => adjoint (J r) (J r u)) (𝓝[>] (0:ℝ)) (𝓝 u) := by
  let v (r : ℝ) := adjoint (J r) (J r u) - u
  have ht : Tendsto (fun r => ∫ y, ‖s.wave (v r) y‖^2 ∂μ) (𝓝[>] (0:ℝ))
      (𝓝 (∫ _ : Y, (0:ℝ) ∂μ)) := by
    apply tendsto_iff_seq_tendsto.mpr
    intro a ha
    simp only [Function.comp_def]
    have hp : ∀ᶠ n in atTop, 0 < a n := ha.eventually self_mem_nhdsWithin
    refine tendsto_integral_filter_of_dominated_convergence (fun y => ‖s.wave u y‖^2)
      (Eventually.of_forall fun n => (s.sq (v (a n))).aestronglyMeasurable)
      ?_ (s.sq u) ?_
    · filter_upwards [hp] with n hn
      filter_upwards [s.acts (a n) u] with y hy
      unfold v
      rw [hy hn]
      split <;> simp
    · have hcont : ∀ᵐ y ∂μ, ∀ᶠ n in atTop, s.wave (v (a n)) y = 0 := by
        filter_upwards [ae_all_iff.mpr (fun n => s.acts (a n) u)] with y h
        filter_upwards [hp,ha.eventually (d.finite_marks (s.marks y))] with n h0 hr
        unfold v
        rw [h n h0,if_pos hr]
      filter_upwards [hcont] with y hy
      exact tendsto_const_nhds.congr' (hy.mono fun r hr => by simp [hr])
  simp only [← s.size,integral_zero] at ht
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [Function.comp_def,Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using
    (Real.continuous_sqrt.tendsto _).comp ht

#print axioms Gap.keeps
#print axioms Gap.finite_marks
#print axioms Sectors
#print axioms initial
end SixBirdsBH.Replica.Gravitational.FullLead
