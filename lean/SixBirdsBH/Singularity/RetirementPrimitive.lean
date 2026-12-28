import SixBirdsBH.Singularity.RetirementSaturation

noncomputable section
namespace SixBirdsBH.Singularity.Retirement
open scoped Topology
open Filter Set MeasureTheory
set_option maxHeartbeats 1100000

open Real
variable {x y s t u U ε σ L : ℝ}

def φ (s : ℝ) := 1-smoothTransition s
def E (s : ℝ) := ∫ t in (0:ℝ)..s, smoothTransition t

theorem primitive {f : ℝ → ℝ} (h : Continuous f) (a x : ℝ) :
    HasDerivAt (fun y => ∫ z in a..y, f z) (f x) x :=
  intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable _ _)
    h.stronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt

theorem φ_eq (s : ℝ) : φ s =
    expNegInvGlue (1-s) / (expNegInvGlue s + expNegInvGlue (1-s)) := by
  have hn := (smoothTransition.pos_denom s).ne'
  unfold φ smoothTransition
  field_simp
  <;> ring

theorem φ_range (s : ℝ) : φ s ∈ Icc (0:ℝ) 1 :=
  ⟨sub_nonneg.mpr (smoothTransition.le_one s),sub_le_self _ (smoothTransition.nonneg s)⟩
theorem φ_pos (hs : s < 1) : 0 < φ s :=
  sub_pos.mpr (smoothTransition.lt_one_of_lt_one hs)
theorem φ_first (hs : s ≤ 0) : φ s = 1 := by simp [φ,smoothTransition.zero_of_nonpos hs]
theorem φ_last (hs : 1 ≤ s) : φ s = 0 := by simp [φ,smoothTransition.one_of_one_le hs]
theorem φ_cont : Continuous φ := continuous_const.sub smoothTransition.continuous

theorem E_deriv (s : ℝ) : HasDerivAt E (smoothTransition s) s :=
  primitive smoothTransition.continuous _ _

theorem E_before (hs : s ≤ 0) : E s = 0 := by
  have hh : EqOn smoothTransition (fun _ => 0) (uIcc 0 s) := by
    rw [uIcc_of_ge hs]
    exact fun _ hx => smoothTransition.zero_of_nonpos hx.2
  rw [E,intervalIntegral.integral_congr hh]
  simp
theorem E_after (hs : 0 < s) : 0 < E s :=
  intervalIntegral.integral_pos hs smoothTransition.continuous.continuousOn
    (fun z _ => smoothTransition.nonneg z) ⟨s,⟨hs.le,le_rfl⟩,smoothTransition.pos_of_pos hs⟩
theorem E_range (s : ℝ) : 0 ≤ E s := by
  rcases le_or_gt s 0 with h|h
  · exact (E_before h).ge
  exact (E_after h).le

theorem E_late (hs : 1 ≤ s) : E s = E 1 + (s-1) := by
  have hc := smoothTransition.continuous
  have hh : EqOn smoothTransition (fun _ => 1) (uIcc 1 s) := by
    rw [uIcc_of_le hs]
    exact fun _ hx => smoothTransition.one_of_one_le hx.1
  unfold E
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 1) (hc.intervalIntegrable 1 s),intervalIntegral.integral_congr hh]
  simp
theorem E_small (hs : 0 ≤ s) : E s ≤ s := by
  have h := intervalIntegral.integral_mono_on (μ:=volume) hs
    (smoothTransition.continuous.intervalIntegrable _ _)
    (intervalIntegrable_const (c:=(1:ℝ))) (fun x _ => smoothTransition.le_one x)
  simpa [E] using h

#print axioms primitive
#print axioms φ_eq
#print axioms φ_range
#print axioms φ_pos
#print axioms φ_first
#print axioms φ_last
#print axioms φ_cont
#print axioms E_deriv
#print axioms E_before
#print axioms E_after
#print axioms E_range
#print axioms E_late
#print axioms E_small
end SixBirdsBH.Singularity.Retirement
