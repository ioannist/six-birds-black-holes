import SixBirdsBH.Replica.Gravitational.ThermalMarkCentral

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
open scoped Classical

/-- Lower step of e^(−βE), relative to the original preparation. -/
def cut (μ s : ℝ) := point μ (slot μ s+1)
def take (μ s : ℝ) := if keep μ (slot μ s) then
    exp (-(cut μ s ^2 - s^2)/(4*μ)) else 0

theorem take_bounds (hm : 0 < μ) (hs : 0 ≤ s) : take μ s ∈ Set.Icc (0:ℝ) 1 := by
  rw [take]; split
  · have hh := (bracket_slot hm hs).2
    exact ⟨(exp_pos _).le,exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (sub_nonneg.mpr (pow_le_pow_left₀ hs hh.le 2))) (by positivity))⟩
  exact ⟨le_rfl,zero_le_one⟩

theorem take_measurable (μ : ℝ) : Measurable (take μ) := by
  have hh : Measurable (slot μ) := (V_cont.measurable.div_const _).nat_floor
  have hc : Measurable (cut μ) :=
    (measurable_of_countable (fun n => point μ (n+1))).comp hh
  have hk : MeasurableSet {s | keep μ (slot μ s)} :=
    hh (Set.to_countable {i | keep μ i}).measurableSet
  unfold take
  exact Measurable.ite hk (by fun_prop) measurable_const

theorem take_tends (z : ℝ) : Tendsto (fun μ => take μ (center μ z)) atTop (𝓝 1) := by
  let s μ := center μ z
  let d μ := cut μ (s μ) - s μ
  have hs : ∀ᶠ μ in atTop, central μ (s μ) := (central_z z).mono fun _ h => h.1
  have h₀ : Tendsto d atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds rate_zero ?_ ?_
    · filter_upwards [eventually_gt_atTop (0:ℝ),fixed_z z] with μ hm hz
      exact sub_nonneg.mpr (bracket_slot hm (le_trans (by positivity) hz.1)).2.le
    filter_upwards [eventually_ge_atTop (100:ℝ),hs] with μ hm hu
    exact top_close hm hu.1
  have ht := converges tendsto_id hs
  have h₁ := h₀.div_atTop tendsto_id
  have hp := (((h₀.neg.mul ((ht.const_mul 2).add h₁)).div_const 4).rexp)
  simp only [neg_zero,zero_mul,zero_div,exp_zero] at hp
  refine hp.congr' ?_
  filter_upwards [central_z z,eventually_gt_atTop (0:ℝ)] with μ hv hm
  rw [take,if_pos hv.2]
  dsimp only [d,s,id]
  congr 1
  field_simp
  ring

theorem source_ratio (μ s : ℝ) (h : keep μ (slot μ s)) :
    exp (-(s^2)/(4*μ)) * take μ s = exp (-(cut μ s ^2)/(4*μ)) := by
  rw [take,if_pos h,← exp_add]
  congr 1
  ring

#print axioms cut
#print axioms take
#print axioms take_bounds
#print axioms take_measurable
#print axioms take_tends
#print axioms source_ratio
end SixBirdsBH.Replica.Gravitational.ThermalMark
