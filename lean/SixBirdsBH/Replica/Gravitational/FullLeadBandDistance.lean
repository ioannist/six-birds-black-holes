import SixBirdsBH.Replica.Gravitational.FullLeadPhysicalWindow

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

theorem square_int (z : Wave) : Integrable (fun q => ‖z q‖^2) :=
  (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable z)).mp (Lp.memLp z)

theorem square_id (z : Wave) : ‖z‖^2 = ∫ q, ‖z q‖^2 := by
  apply Complex.ofReal_injective
  have hi := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) z
  rw [RCLike.ofReal_eq_complex_ofReal,← Complex.ofReal_pow] at hi
  rw [← hi,L2.inner_def,← integral_complex_ofReal]
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  dsimp only
  rw [inner_self_eq_norm_sq_to_K,RCLike.ofReal_eq_complex_ofReal,Complex.ofReal_pow]

variable (d : Gap) {r : ℝ} (hr : 0 < r)
def lift (z : Wave) : Wave := (image_mem d hr (Lp.memLp z) (Lp.stronglyMeasurable z).measurable).toLp _

theorem atBand (z : Wave) : (lift d hr z : ℝ → ℂ) =ᵐ[volume] image d r z :=
  (image_mem d hr (Lp.memLp z) (Lp.stronglyMeasurable z).measurable).coeFn_toLp

include hr in
theorem is_contraction {u z : Wave} (h : (u : ℝ → ℂ) =ᵐ[volume] image d r z) :
    ‖u‖ ≤ ‖z‖ := by
  have he : ‖u‖^2 = ∫ y, ‖image d r z y‖^2 := by
    rw [square_id]
    exact integral_congr_ae (h.mono fun _ hy => by dsimp only; rw [hy])
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [he,shift_integral d hr,square_id]
  simp_rw [smul_eq_mul,image_power d hr]
  exact integral_mono ((square_int z).indicator (support_meas d r)) (square_int z)
    (fun q => by by_cases hq : q ∈ supportAt d r <;> simp [hq])

theorem lift_small (z : Wave) : ‖lift d hr z‖ ≤ ‖z‖ :=
  is_contraction d hr (atBand d hr z)

theorem lift_dist (z w : Wave) : dist (lift d hr z) (lift d hr w) ≤ dist z w := by
  rw [dist_eq_norm,dist_eq_norm]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  have he : ‖lift d hr z - lift d hr w‖^2 =
      ∫ y, ‖image d r (fun q => z q - w q) y‖^2 := by
    rw [square_id]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (lift d hr z) (lift d hr w),atBand d hr z,
      atBand d hr w] with y hy hz hw
    rw [hy,Pi.sub_apply,hz,hw]
    by_cases h : y ∈ d.band high <;> simp [image,h,smul_sub]
  rw [he,shift_integral d hr,square_id]
  simp_rw [smul_eq_mul,image_power d hr]
  have ha := square_int (z-w)
  have hx : (fun q => ‖z q-w q‖^2) =ᵐ[volume] fun q => ‖(z-w : Wave) q‖^2 := by
    filter_upwards [Lp.coeFn_sub z w] with q hq
    rw [hq]
    rfl
  rw [← integral_congr_ae hx]
  have hi := ha.congr hx.symm
  exact integral_mono (hi.indicator (support_meas d r)) hi
    (fun q => by by_cases hq : q ∈ supportAt d r <;> simp [hq])
end Flow

#print axioms Flow.square_int
#print axioms Flow.square_id
#print axioms Flow.atBand
#print axioms Flow.is_contraction
#print axioms Flow.lift_small
#print axioms Flow.lift_dist
end SixBirdsBH.Replica.Gravitational.FullLead
