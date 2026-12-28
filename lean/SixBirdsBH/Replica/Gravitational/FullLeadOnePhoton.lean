import SixBirdsBH.Replica.Gravitational.FullLeadBandDistance
import SixBirdsBH.Replica.Gravitational.FullLeadWindowTest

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

/-- The exact one-photon sector in the spectator extension, in
unscaled Lebesgue frequency. The spin operator acts at s,
without demodulation, throughout the right-hand side. -/
def raw (b : Bool) (T r y : ℝ) :=
  (-Complex.I / (r:ℂ)) * d.v y *
    ∫ s in Ioo 0 T, phase (-y) (s/r^2) * p.physicalAmp b T r s

structure Sector where
  photon : Bool → Wave →ₗᵢ[ℂ] G
  disjoint : ∀ b c, b ≠ c → ∀ z w, ⟪photon b z,photon c w⟫_ℂ = 0
  empty : ∀ b z, ⟪p.Ω,photon b z⟫_ℂ = 0
  annihilate : ∀ b T, 0 ≤ T → ∀ r > 0, ∀ z : Wave,
    ⟪p.leg none (photon b z),p.V r T 0 (p.vac (some b))⟫_ℂ =
      ∫ y, ⟪z y,p.raw b T r y⟫_ℂ

theorem raw_eq (b : Bool) (T : ℝ) {r : ℝ} (hr : 0 < r) (q : ℝ) :
    p.raw b T r (nu d r q) =
      (-Complex.I / (r:ℂ)) * d.v (nu d r q) * p.finiteWave b T r q := by
  simp_rw [raw,p.resonant b T hr]
  rfl

theorem scalar_scale {r : ℝ} (hr : 0 < r) (z v x : ℂ) :
    width r • ⟪(√(width r))⁻¹ • z, (-Complex.I / (r:ℂ)) * v * x⟫_ℂ =
      ⟪z,coeff v * x⟫_ℂ := by
  have hw := width_pos hr
  have hs : √(width r) = √(2*π)*r := by
    rw [width,Real.sqrt_mul (by positivity),Real.sqrt_sq hr.le]
  rw [Complex.real_smul,Complex.real_smul]
  change ↑(width r) * ⟪(↑((√(width r))⁻¹) : ℂ) • z, _⟫_ℂ = _
  rw [inner_smul_left,Complex.conj_ofReal,← mul_assoc,← Complex.ofReal_mul,
    show width r * (√(width r))⁻¹ = √(width r) by
      rw [← div_eq_mul_inv,div_eq_iff (Real.sqrt_pos.mpr hw).ne',← sq,Real.sq_sqrt hw.le],
    hs,Complex.ofReal_mul]
  simp only [RCLike.inner_apply,coeff]
  have hc : (r:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  field_simp [hc]
  <;> ring

theorem detected (o : p.Sector) (b : Bool) {T r : ℝ} (hT : 0 ≤ T) (hr : 0 < r)
    (z : 𝓢(ℝ,ℂ)) :
    ⟪p.leg none (o.photon b (lift d hr (z.toLp 2 volume))),
      p.V r T 0 (p.vac (some b))⟫_ℂ = p.detection b T z r := by
  rw [o.annihilate b T hT r hr]
  trans ∫ y, ⟪image d r (z.toLp 2 volume) y,p.raw b T r y⟫_ℂ
  · exact integral_congr_ae ((atBand d hr (z.toLp 2 volume)).mono fun y hy => by dsimp only; rw [hy])
  rw [shift_integral d hr,detection]
  refine integral_congr_ae ?_
  filter_upwards [z.coeFn_toLp 2 volume] with q hq
  rw [image_on d hr,p.raw_eq b T hr,admitted,scalar_scale hr]
  by_cases hc : q ∈ supportAt d r
  · rw [indicator_of_mem hc,indicator_of_mem hc,hq]
  · rw [indicator_of_notMem hc,indicator_of_notMem hc,zero_mul,inner_zero_left,inner_zero_right]
end Flow

#print axioms Flow.Sector
#print axioms Flow.raw_eq
#print axioms Flow.scalar_scale
#print axioms Flow.detected
end SixBirdsBH.Replica.Gravitational.FullLead
