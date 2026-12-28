import SixBirdsBH.Replica.Gravitational.ThermalMarkMicro

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.ThermalMark
open SixBirdsBH.Access.ThermalCoolingHeralded SixBirdsQGGR SixBirdsBH.Replica.Scrambling Filter MeasureTheory Real
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology InnerProductSpace Kronecker ENNReal NNReal
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1300000
open scoped ComplexConjugate
variable {μ t T δ ε : ℝ} {D n : ℕ}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

open ThermalWindow
variable {x y u h s a b d φ κ β C : ℝ}
variable {i j : ℕ}

/-- Momentum support of retained *pairs*. This filter is used only
to split a positive component from the actual original channel. -/
def central (μ s : ℝ) :=
  3*π*μ ≤ s ∧ |s-4*π*μ| ≤ √μ * √√μ
def keep (μ : ℝ) (i : ℕ) :=
  ∀ s ∈ Set.Icc (point μ (2*i)) (point μ (2*i+2)), central μ s
def center (μ z : ℝ) := 4*π*μ + 2*√μ*z

theorem central_bound (hm : 1 ≤ μ) (hc : central μ s) :
    |s/μ-4*π| ≤ (√√μ)⁻¹ := by
  have hp := one_pos.trans_le hm
  have hh := Real.sqrt_pos.mpr hp
  rw [div_sub' hp.ne',mul_comm μ (4*π),abs_div,abs_of_pos hp,div_le_iff₀ hp]
  apply hc.2.trans
  rw [← div_eq_inv_mul,le_div_iff₀ (by positivity),mul_assoc,← sq,Real.sq_sqrt hh.le,
    ← sq,Real.sq_sqrt hp.le]

theorem fixed_z (z : ℝ) :
    ∀ᶠ μ : ℝ in atTop, 2*√μ ≤ center μ z ∧ ∀ t ∈ Set.Icc (center μ z) (center μ z+1),
        central μ t := by
  have ht := tendsto_sqrt_atTop.comp tendsto_sqrt_atTop
  filter_upwards [eventually_ge_atTop (100:ℝ),ht.eventually (eventually_ge_atTop (2*|z| + 1))]
    with μ hm hz
  change 2*|z| +1 ≤ √√μ at hz
  have hp : 0 < μ := by linarith
  have hs : 1 ≤ √μ := Real.le_sqrt_of_sq_le (by linarith)
  have he : |center μ z-4*π*μ| + 1 ≤ √μ * √√μ := by
    rw [center,add_sub_cancel_left,abs_mul,abs_of_pos (by positivity : 0 < 2*√μ)]
    nlinarith
  have hr : √√μ ≤ √μ := by nlinarith [Real.sq_sqrt (Real.sqrt_nonneg μ)]
  have hw : √μ * √√μ ≤ μ := by nlinarith [Real.sq_sqrt hp.le]
  have hc : 3*π*μ ≤ center μ z := by
    nlinarith [Real.pi_gt_three,neg_le_abs (center μ z-4*π*μ)]
  refine ⟨by nlinarith [Real.pi_gt_three,Real.sq_sqrt hp.le],?_⟩
  rintro t ⟨hl,hu⟩
  exact ⟨hc.trans hl,abs_le.mpr ⟨by linarith [neg_le_abs (center μ z-4*π*μ)],
    by linarith [le_abs_self (center μ z-4*π*μ)]⟩⟩

theorem central_z (z : ℝ) :
    ∀ᶠ μ : ℝ in atTop, central μ (center μ z) ∧ keep μ (slot μ (center μ z)) := by
  filter_upwards [eventually_gt_atTop (0:ℝ),fixed_z z] with μ hm h
  obtain ⟨hl,hr⟩ := pair_contains hm h.1
  refine ⟨h.2 _ ⟨le_rfl,by linarith⟩,?_⟩
  rintro s ⟨hu,hv⟩
  exact h.2 _ ⟨hl.trans hu,hv.trans hr⟩

theorem converges {ι : Type*} {l : Filter ι} {m s : ι → ℝ}
    (hm : Tendsto m l atTop) (hc : ∀ᶠ j in l, central (m j) (s j)) :
    Tendsto (fun j => s j / m j) l (𝓝 (4*π)) := by
  have hv := (tendsto_sqrt_atTop.comp (tendsto_sqrt_atTop.comp hm)).inv_tendsto_atTop
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [hm.eventually (eventually_ge_atTop (1:ℝ)),hc,hv.eventually (gt_mem_nhds he)]
    with j hj hk hl
  rw [Real.dist_eq]
  exact (central_bound hj hk).trans_lt hl

theorem pair_width (hm : 100 ≤ μ) (hc : keep μ i) :
    point μ (2*i+2) - point μ (2*i) ≤ rate μ := by
  have hp : 0 < μ := by linarith
  have hl := (point_order hp).monotone (show 2*i ≤ 2*i+2 by omega)
  apply width hm (hc _ ⟨le_rfl,hl⟩).1 hl
  rw [point_value hp,point_value hp]
  push_cast
  linarith

#print axioms central
#print axioms keep
#print axioms center
#print axioms central_bound
#print axioms fixed_z
#print axioms central_z
#print axioms converges
#print axioms pair_width
end SixBirdsBH.Replica.Gravitational.ThermalMark
