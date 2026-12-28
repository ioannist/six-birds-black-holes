import SixBirdsBH.Replica.Gravitational.ThermalOrdinaryProfile

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.ThermalOrdinary
open SixBirdsBH.Access.ThermalCoolingHeralded SixBirdsQGGR SixBirdsBH.Replica.Scrambling Filter MeasureTheory Real
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology InnerProductSpace Kronecker ENNReal NNReal
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1300000
open scoped ComplexConjugate
open ThermalMark ThermalWindow
variable {x y u h s a b d φ κ β C R q : ℝ}
variable {μ t T δ ε : ℝ} {D n : ℕ}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def price (κ β : ℝ) :=
  (β/π^2 * ((1+(10*π)^2)*2*π*(10*π)) / 6) * 1 * diffCap * 1 / (16/κ^2)^2

theorem price_pos (hk : 0 < κ) (hb : 0 < β) : 0 < price κ β := by
  unfold price diffCap; positivity

theorem scale_bound (hk : 0 < κ) (hb : 0 < β) (hm : 1 ≤ μ)
    (hs : 0 < s) (h : s/μ ≤ 5*π) (hν : 0 ≤ ν) :
    μ^4 * conditional κ β μ s ν ≤ price κ β := by
  have hp := one_pos.trans_le hm
  let t := hit β μ s ν
  have ht : 0 ≤ t := sqrt_nonneg _
  have hx : t ≤ s :=
    (sqrt_le_iff).mpr ⟨hs.le,sub_le_self _ (by positivity)⟩
  have hd : 16/κ^2 ≤ coeff κ μ :=
    (le_div_iff₀ (by positivity)).mpr (norm_lower hk hp)
  have he : exp (heat κ μ s t) ≤ 1 :=
    exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have hr := ratio_bounds hs ht hx
  have hb' : (s+t)/μ ≤ 10*π := by
    rw [div_le_iff₀ hp] at h ⊢
    linarith
  have hu : 1/μ^2 ≤ 1 := (div_le_one (by positivity)).mpr (by nlinarith)
  have hg := diff_bound (sub_nonneg.mpr hx)
  have h₀ : 0 < diff (s-t) := mul_pos (exp_pos _) (G_pos _)
  have h₁ : 0 < diffCap := h₀.trans_le hg
  have h₂ : 0 ≤ ratio s t := hr.1
  have h₃ : ratio s t ≤ 1 := hr.2
  have h₄ : 0 < coeff κ μ := lt_of_lt_of_le (by positivity) hd
  change μ^4 * rate κ β μ s t ≤ _
  rw [factor hk hp (add_pos_of_pos_of_nonneg hs ht),price,poly3]
  gcongr

theorem limit_bound (hk : 0 < κ) (hb : 0 < β) (hν : 0 ≤ ν) :
    profile κ β ν ≤ price κ β := by
  have hc : Tendsto (fun μ : ℝ => (4*π*μ)/μ) atTop (𝓝 (4*π)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with μ hm
    field_simp
  apply le_of_tendsto (gap_limit hk hb tendsto_id hc ν)
  filter_upwards [eventually_ge_atTop (1:ℝ)] with μ hm
  have hp := one_pos.trans_le hm
  exact scale_bound hk hb hm (by positivity)
    (by rw [id_eq,mul_div_cancel_right₀ _ hp.ne'];linarith [pi_pos]) hν

def A (κ β : ℝ) := 2*π*∫ ν in Set.Ioi (0:ℝ), weight ν * profile κ β ν
def candidate (κ β : ℝ) := log 2 / A κ β

theorem weight_pos (hν : 0 < ν) : 0 < weight ν := by unfold weight;positivity

theorem A_pos (hk : 0 < κ) (hb : 0 < β) : 0 < A κ β := by
  have hh := continuous_G
  have hi : IntegrableOn (fun ν => weight ν * profile κ β ν) (Set.Ioi 0) := by
    refine (weight_int.norm.mul_const (price κ β)).mono'
      (by unfold weight profile;fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with ν hν
    rw [norm_mul,Real.norm_eq_abs (profile _ _ _),abs_of_pos (profile_pos hk hb _)]
    exact mul_le_mul_of_nonneg_left (limit_bound hk hb (le_of_lt hν)) (norm_nonneg _)
  refine mul_pos (by positivity) ((integral_pos_iff_support_of_nonneg_ae ?_ hi).mpr ?_)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with ν hν
    exact (mul_pos (weight_pos hν) (profile_pos hk hb _)).le
  apply lt_of_lt_of_le _ (measure_mono (show Set.Ioi (0:ℝ) ⊆
    Function.support (fun ν => weight ν * profile κ β ν) from
      fun ν hν => (mul_pos (weight_pos hν) (profile_pos hk hb _)).ne'))
  rw [Measure.restrict_apply measurableSet_Ioi,Set.inter_self]
  exact isOpen_Ioi.measure_pos _ Set.nonempty_Ioi

theorem candidate_pos (hk : 0 < κ) (hb : 0 < β) : 0 < candidate κ β :=
  div_pos (Real.log_pos (by norm_num)) (A_pos hk hb)

#print axioms price
#print axioms price_pos
#print axioms scale_bound
#print axioms limit_bound
#print axioms A
#print axioms candidate
#print axioms weight_pos
#print axioms A_pos
#print axioms candidate_pos
end SixBirdsBH.Replica.Gravitational.ThermalOrdinary
