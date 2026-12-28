import SixBirdsBH.Singularity.FormationDiffuseCutoff

noncomputable section
namespace SixBirdsBH.Singularity.Formation
open scoped NNReal Topology
open Filter Set
set_option maxHeartbeats 1300000

namespace Plant
namespace Source
open MeasureTheory
/-- Any one of the compact normalized time profiles. The end
is allowed to be later for the concentrated stock contribution. -/
structure Pulse (S T : ℝ) where
  rate : ℝ → ℝ
  regular : Continuous rate
  sign : ∀ x, 0 ≤ rate x
  span : Function.support rate ⊆ Ioo S T
  unit : (∫ x in S..T, rate x) = 1

namespace Pulse
variable {S T : ℝ} (p : Pulse S T)
def value (t : ℝ) := ∫ x in S..t, p.rate x

theorem derivative (t : ℝ) : HasDerivAt p.value (p.rate t) t := primitive p.regular _ _
theorem cont : Continuous p.value :=
  continuous_iff_continuousAt.mpr fun x => (p.derivative x).continuousAt

theorem monotone : Monotone p.value := by
  apply monotone_of_deriv_nonneg (fun x => (p.derivative x).differentiableAt)
  intro x
  rw [(p.derivative x).deriv]; exact p.sign _

theorem early {t : ℝ} (ht : t ≤ S) : p.value t = 0 := by
  have he : EqOn p.rate (fun _ => 0) (uIcc S t) := by
    rw [uIcc_of_ge ht]
    intro z hz
    exact by_contra fun hh => (p.span hh).1.not_ge hz.2
  rw [value,intervalIntegral.integral_congr he]
  simp

theorem late {t : ℝ} (ht : T ≤ t) : p.value t = 1 := by
  have he : EqOn p.rate (fun _ => 0) (uIcc T t) := by
    rw [uIcc_of_le ht]
    intro z hz
    exact by_contra fun hh => (p.span hh).2.not_ge hz.1
  have hh := intervalIntegral.integral_add_adjacent_intervals
    (p.regular.intervalIntegrable S T (μ:=volume)) (p.regular.intervalIntegrable T t)
  rw [p.unit,intervalIntegral.integral_congr he] at hh
  simpa [value] using hh.symm

theorem limits (t : ℝ) : p.value t ∈ Icc (0:ℝ) 1 := by
  constructor
  · rcases le_total t S with ht|ht
    · exact (p.early ht).symm.le
    · exact (p.early le_rfl).symm.le.trans (p.monotone ht)
  · rcases le_total t T with ht|ht
    · exact (p.monotone ht).trans (p.late le_rfl).le
    · exact (p.late ht).le

/-- Literal normalized bump on any open subinterval. -/
def compact {c : ℝ} (f : ContDiffBump c)
    (hl : S ≤ c-f.rOut) (hu : c+f.rOut ≤ T) : Pulse S T := by
  have hs : Function.support (f.normed volume) ⊆ Ioo S T := by
    rw [f.support_normed_eq]
    intro x hx
    rw [Metric.mem_ball,Real.dist_eq,abs_lt] at hx
    constructor <;> linarith
  refine ⟨f.normed volume,f.continuous_normed,f.nonneg_normed,hs,?_⟩
  have hh : S ≤ T := by linarith [f.rIn_pos,f.rIn_lt_rOut]
  rw [intervalIntegral.integral_of_le hh,setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun z hz => by_contra fun hh => hz (Ioo_subset_Ioc_self (hs hh))),f.integral_normed]

end Pulse

end Source
end Plant

#print axioms Plant.Source.Pulse.derivative
#print axioms Plant.Source.Pulse.cont
#print axioms Plant.Source.Pulse.monotone
#print axioms Plant.Source.Pulse.early
#print axioms Plant.Source.Pulse.late
#print axioms Plant.Source.Pulse.limits
#print axioms Plant.Source.Pulse.compact
end SixBirdsBH.Singularity.Formation
