import SixBirdsBH.Singularity.RetirementReach
import SixBirdsBH.Singularity.RetirementShield
import SixBirdsBH.Singularity.PreRetirementGeodesicEnergy

noncomputable section
namespace SixBirdsBH.Singularity.Retirement
open scoped Topology
open Filter Set MeasureTheory
set_option maxHeartbeats 1100000

open MatchedHistoryCoframeAndStock
namespace Frozen
open Real
variable (p : Frozen) {r v b τ : ℝ}

def α := 1-2*p.k
theorem α_range : p.α ∈ Ioo (0:ℝ) 1 :=
  ⟨by unfold α; linarith [p.small.2],by unfold α; linarith [p.small.1]⟩

def quad (τ : ℝ) := (p.M+p.ν/2)*τ^2-p.d₁*τ-p.d₀
theorem quad_pos : ∀ᶠ τ in atTop, 0 ≤ p.quad τ := by
  have hh : 0 < p.M+p.ν/2 := add_pos p.pulse (half_pos p.speed)
  filter_upwards [eventually_ge_atTop (1:ℝ),
    eventually_ge_atTop ((|p.d₁|+|p.d₀|)/(p.M+p.ν/2))] with x hx he
  have ht := (div_le_iff₀ hh).mp he
  have hi := mul_le_mul_of_nonneg_right ht (zero_le_one.trans hx)
  have hu := mul_le_mul_of_nonneg_right (le_abs_self p.d₁) (zero_le_one.trans hx)
  have hv := le_mul_of_one_le_right (abs_nonneg p.d₀) hx
  unfold quad
  linarith [le_abs_self p.d₀]

/-- At fixed x=r use the seed radius s=rX on the branch of
the original area map. τ is the advance after switching. -/
def f (r τ : ℝ) :=
  let a := p.M*τ/r^2
  let d := p.quad τ/r^3
  let X := Area.root a d
  weylFixedLabelSlope p.a p.k (r*X) (a/X^2) (d/(X^2*X))

theorem f_pos (hr : 0 < r) (ht : 0 ≤ τ) (hd : 0 ≤ p.quad τ) :
    0 < p.f r τ := by
  let a := p.M*τ/r^2
  let d := p.quad τ/r^3
  let X := Area.root a d
  have ha : 0 ≤ a := div_nonneg (mul_nonneg p.pulse.le ht) (sq_nonneg _)
  have hd' : 0 ≤ d := div_nonneg hd (by positivity)
  have hx : Area.At a d X := Area.solves ha hd'
  have hu := zero_lt_one.trans_le hx.1
  have he : X*(a/X^2+d/(X^2*X)) = X-1 := by
    calc
      _ = a/X + d/X^2 := by field_simp
      _ = _ := by linarith only [hx.2]
  have hv : a/X^2+d/(X^2*X) < 1 := by
    apply lt_of_mul_lt_mul_left _ hu.le
    rw [he,mul_one]; linarith
  exact (weyl_seed_and_fixed_label_slope p.a p.k (r*X) _ _ p.lapse p.small.1
    (mul_pos hr hu) (by positivity) (by positivity) hv).2.2.2.2.2.2

end Frozen

#print axioms Frozen.α_range
#print axioms Frozen.quad_pos
#print axioms Frozen.f_pos
end SixBirdsBH.Singularity.Retirement
