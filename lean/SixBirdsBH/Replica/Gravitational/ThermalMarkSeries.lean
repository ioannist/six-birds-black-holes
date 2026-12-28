import SixBirdsBH.Replica.Gravitational.ThermalMarkReadout

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.ThermalMark
open SixBirdsBH.Access.ThermalCoolingHeralded SixBirdsQGGR SixBirdsBH.Replica.Scrambling Filter MeasureTheory Real
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology InnerProductSpace Kronecker ENNReal NNReal
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1300000
open scoped ComplexConjugate
variable {μ t T δ ε : ℝ} {D n : ℕ}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- For sufficiently large μ use the actual good bands. Values below the
first nonempty band are irrelevant to the limit. The kernel projection
is in the physical tracial representation of the same heat corner. -/
structure Series (H F : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] where
  cell : ℝ → Cell H
  pol : ∀ μ, Polar (cell μ).b
  full : ℝ → Grades H
  meter : ∀ μ, Meter (full μ) (rate μ)
  body : ∀ μ, Body (meter μ)
  air : ∀ μ, Field (body μ) F
  same : ∀ μ, Match (pol μ) (meter μ)
  v0 : ∀ μ, (cell μ).b.e ∈ (air μ).vac
  v1 : ∀ μ, (pol μ).W (cell μ).b.e ∈ (air μ).vac
  ker : ℝ → H →ₗ[ℂ] H
  kills : ∀ μ x, ker μ ((cell μ).b.S x) = 0
  cut : ∀ μ x, ‖ker μ x‖ ≤ ‖x‖

namespace Series
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
variable (s : Series H F)

def kernel (μ : ℝ) := ‖s.ker μ (s.cell μ).b.e‖^2

theorem kernel_unit (μ : ℝ) : 0 ≤ s.kernel μ ∧ s.kernel μ ≤ 1 :=
  ⟨sq_nonneg _,by
    have hu := (s.cut μ _).trans (s.cell μ).b.unit.le
    simpa [kernel] using pow_le_pow_left₀ (norm_nonneg _) hu 2⟩

theorem kernel_paid (hf : (Cell.path s.cell).Flat) :
    Tendsto s.kernel atTop (𝓝 0) := by
  have ht : Tendsto (fun μ => ‖s.ker μ (s.cell μ).b.e‖) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε he => ?_
    obtain ⟨N,hN,δ,hd,hδ,hfit⟩ := choices (half_pos he)
    filter_upwards [hf (2*N) δ hd] with μ hx
    let b := (s.cell μ).b
    have hu := s.cut μ (b.e - b.S (b.trial N))
    rw [map_sub,s.kills,sub_zero] at hu
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (norm_nonneg _)]
    exact lt_of_le_of_lt (hu.trans ((b.trial_error hx hδ hN).trans hfit)) (by linarith)
  simpa only [kernel,zero_pow (by decide : 2 ≠ 0)] using ht.pow 2

def off (μ : ℝ) :=
  ‖(s.meter μ).T ((s.pol μ).W (s.cell μ).b.e) - (s.pol μ).W (s.cell μ).b.e‖

theorem initial_paid (h : (Cell.path s.cell).Ready) : Tendsto s.off atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  have he' : 0 < ε/10 := by positivity
  obtain ⟨f,⟨⟨D,R,hR,hf⟩,hg⟩,ha⟩ := h.approximation s.pol he'
  have ht : Tendsto (fun μ => rate μ*D*4*R) atTop (𝓝 0) := by
    simpa using (((rate_zero.mul_const (D:ℝ)).mul_const 4).mul_const R)
  filter_upwards [hf,hg _ he',ha,ht.eventually (gt_mem_nhds he')] with μ hx hy hz hu
  have hr : 0 < rate μ := exp_pos _
  have hv := mul_le_mul_of_nonneg_left hx.2 (show 0 ≤ rate μ*D*4 by positivity)
  have hc := (s.same μ).initial (s.body μ) hx.1
  rw [Real.dist_eq,sub_zero,off,abs_of_nonneg (norm_nonneg _)]
  apply lt_of_le_of_lt hc
  change ‖(s.cell μ).r.Y (f μ) - f μ‖ ≤ ε/10 at hy
  change ‖(s.pol μ).W (s.cell μ).b.e - f μ‖ ≤ ε/10 at hz
  change rate μ * D * 4 * R < ε / 10 at hu
  linarith

def cost (μ : ℝ) := 2*loss μ + s.off μ

theorem cost_paid (h : (Cell.path s.cell).Ready) : Tendsto s.cost atTop (𝓝 0) := by
  simpa [cost] using (loss_zero.const_mul 2).add (s.initial_paid h)

theorem all_fields (hb : ∀ᶠ μ in atTop, (s.body μ).Birth)
    (hq : ∀ᶠ μ in atTop, |(s.air μ).q| ≤ 1) :
    ∀ᶠ μ in atTop, ∀ T ∈ Set.Icc 0 (window μ), ∀ l : Readout (s.meter μ),
      ‖inner ℂ ((s.air μ).U T (s.cell μ).b.e)
        (l.A ((s.air μ).U T ((s.pol μ).W (s.cell μ).b.e)))‖ ≤ s.cost μ := by
  filter_upwards [hb,hq,eventually_ge_atTop (0:ℝ)] with μ h k p
  exact fun T ht l => (s.air μ).radiation (s.same μ) h (s.v0 μ) (s.v1 μ) ht.1 ht.2 rfl p k l
end Series

#print axioms Series.kernel
#print axioms Series.kernel_unit
#print axioms Series.kernel_paid
#print axioms Series.off
#print axioms Series.initial_paid
#print axioms Series.cost
#print axioms Series.cost_paid
#print axioms Series.all_fields
end SixBirdsBH.Replica.Gravitational.ThermalMark
