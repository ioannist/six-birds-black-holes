import SixBirdsBH.Singularity.RetirementPrimitive
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

noncomputable section
namespace SixBirdsBH.Singularity.Retirement
open scoped Topology
open Filter Set MeasureTheory
set_option maxHeartbeats 1100000

open Real
variable {u : ℝ}

structure Clock where
  rel : ℝ
  ε : ℝ
  U : ℝ
  L : ℝ
  σ : ℝ
  loss : 0 < ε
  start : 0 < U
  scale : 0 < L
  power : 0 < σ

namespace Clock
variable (p : Clock)
open Real

def u₀ := p.rel+1
def u₁ := p.rel+2
def u₂ := p.rel+3
def s (u : ℝ) := (u-p.u₁)/p.L
def base (u : ℝ) := 1+E (p.s u)
def q (u : ℝ) := p.base u ^ (-p.σ)

theorem one (u : ℝ) : 1 ≤ p.base u := le_add_of_nonneg_right (E_range _)
theorem pos (u : ℝ) : 0 < p.base u := zero_lt_one.trans_le (p.one u)
theorem q_pos (u : ℝ) : 0 < p.q u := rpow_pos_of_pos (p.pos u) _
theorem q_le (u : ℝ) : p.q u ≤ 1 :=
  rpow_le_one_of_one_le_of_nonpos (p.one u) (neg_nonpos.mpr p.power.le)

theorem hold (h : u ≤ p.u₁) : p.q u = 1 := by
  have hh : p.s u ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) p.scale.le
  simp [q,base,E_before hh]

theorem active (h : p.u₁ < u) : p.q u < 1 := by
  have hh : 0 < p.s u := div_pos (sub_pos.mpr h) p.scale
  exact rpow_lt_one_of_one_lt_of_neg (lt_add_of_pos_right _ (E_after hh)) (neg_lt_zero.mpr p.power)

def dq (u : ℝ) := -(p.σ * smoothTransition (p.s u) * p.q u / (p.L*p.base u))
theorem base_rate (u : ℝ) : HasDerivAt p.base (smoothTransition (p.s u)/p.L) u := by
  have hh : HasDerivAt p.s (1/p.L) u :=
    ((hasDerivAt_id' u).sub_const p.u₁).div_const _
  simpa only [mul_one_div] using (((E_deriv (p.s u)).comp u hh).const_add (1:ℝ))
theorem q_rate (u : ℝ) : HasDerivAt p.q (p.dq u) u := by
  refine ((p.base_rate u).rpow_const (p:=-p.σ) (Or.inl (p.pos u).ne')).congr_deriv ?_
  rw [dq,q,rpow_sub_one (p.pos u).ne']
  have hh := p.scale
  have hb := p.pos u
  field_simp
  <;> ring

theorem falling (u : ℝ) : p.dq u ≤ 0 := by
  unfold dq
  have h := p.power
  have ht := smoothTransition.nonneg (p.s u)
  have he := p.q_pos u
  have hl := p.scale
  have hb := p.pos u
  exact neg_nonpos.mpr (by positivity)
theorem decreases (h : p.u₁ < u) : p.dq u < 0 := by
  exact neg_lt_zero.mpr (div_pos (mul_pos
    (mul_pos p.power (smoothTransition.pos_of_pos (show 0 < p.s u from
      div_pos (sub_pos.mpr h) p.scale))) (p.q_pos u)) (mul_pos p.scale (p.pos u)))

theorem rate_bound (u : ℝ) : |p.dq u| ≤ p.σ * p.q u / p.L := by
  rw [abs_of_nonpos (p.falling u),dq,neg_neg]
  refine div_le_div₀ (mul_pos p.power (p.q_pos u)).le ?_ p.scale
    (le_mul_of_one_le_right p.scale.le (p.one u))
  exact mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right p.power.le (smoothTransition.le_one _)) (p.q_pos u).le

end Clock

#print axioms Clock.one
#print axioms Clock.pos
#print axioms Clock.q_pos
#print axioms Clock.q_le
#print axioms Clock.hold
#print axioms Clock.active
#print axioms Clock.base_rate
#print axioms Clock.q_rate
#print axioms Clock.falling
#print axioms Clock.decreases
#print axioms Clock.rate_bound
end SixBirdsBH.Singularity.Retirement
