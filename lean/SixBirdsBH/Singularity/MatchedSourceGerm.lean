import SixBirdsBH.Singularity.MatchedSourceWeylCalendarReturn
import SixBirdsBH.Singularity.MatchedSourceWeylSeed
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

noncomputable section
namespace SixBirdsBH.Singularity.MatchedSource
open scoped Matrix BigOperators Topology
open MatchedHistory MatchedHistoryCoframeAndStock Filter Set
set_option maxHeartbeats 1300000

namespace Weyl

/-- v₀+ℓ ε is still before the pulse. 2ε is in the positive
acceleration range of the original germ. -/
structure Calendar where
  v₀ : ℝ
  v₁ : ℝ
  ℓ : ℝ
  D : ℝ
  ε : ℝ
  H : ℝ → ℝ
  hl : 0 < ℓ
  hd : 0 < D
  he : 0 < ε
  small : 2*ε ≤ 1/8
  wide : v₀ + ℓ*ε ≤ v₁
  cont : Continuous H
  sign : ∀ z, 0 ≤ H z
  before : ∀ z, z ≤ v₀ + ℓ*ε → H z = 0

namespace Calendar
open Polynomial
variable (p : Calendar)
def t := phase p.v₀ p.ℓ
def flat (v : ℝ) := -p.D * expNegInvGlue (p.t v)
def edge := p.v₀+p.ℓ*p.ε
def mid := p.v₀+p.ℓ*p.ε/2
def clock := Icc p.v₀ p.v₁

theorem times : p.v₀ < p.mid ∧ p.mid < p.edge ∧ p.edge ≤ p.v₁ := by
  unfold mid edge
  have hh := mul_pos p.hl p.he
  exact ⟨by linarith,by linarith,p.wide⟩

theorem order (v : ℝ) : p.t v ≤ p.ε ↔ v ≤ p.edge := by
  rw [t,phase,div_le_iff₀ p.hl,edge]
  constructor <;> intro h <;> linarith

theorem origin (v : ℝ) : p.t v ≤ 0 ↔ v ≤ p.v₀ := by
  rw [t,phase,div_le_iff₀ p.hl,zero_mul,sub_nonpos]

theorem dt (v : ℝ) : HasDerivAt p.t (1/p.ℓ) v :=
  ((hasDerivAt_id' v).sub_const p.v₀).div_const _

def jet (q : ℝ[X]) (v : ℝ) := q.eval (p.t v)⁻¹ * expNegInvGlue (p.t v)
def nextJet (q : ℝ[X]) := X^2*(q-derivative q)

theorem step (q : ℝ[X]) (v : ℝ) :
    HasDerivAt (p.jet q) (p.jet (nextJet q) v * (1/p.ℓ)) v :=
  (expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul q (p.t v)).comp v (p.dt v)

theorem regular (q : ℝ[X]) : Continuous (p.jet q) :=
  continuous_iff_continuousAt.mpr fun v => (p.step q v).continuousAt

def first (v : ℝ) := -p.D * (p.jet (nextJet 1) v * (1/p.ℓ))
def second (v : ℝ) := -p.D * (p.jet (nextJet (nextJet 1)) v * (1/p.ℓ) * (1/p.ℓ))

theorem dflat (v : ℝ) : HasDerivAt p.flat (p.first v) v := by
  have h := (p.step 1 v).const_mul (-p.D)
  have he : p.flat = fun z => -p.D * p.jet 1 z := by funext z; simp [jet,flat]
  rw [he]
  exact h

theorem dfirst (v : ℝ) : HasDerivAt p.first (p.second v) v :=
  ((p.step (nextJet 1) v).mul_const (1/p.ℓ)).const_mul (-p.D)

theorem fixed {v : ℝ} (h : v ≤ p.v₀) :
    p.flat v = 0 ∧ p.first v = 0 ∧ p.second v = 0 := by
  simp [flat,first,second,jet,expNegInvGlue.zero_of_nonpos ((p.origin v).mpr h)]

theorem opened {v : ℝ} (h : p.v₀ < v) : p.flat v = ramp p.D (p.t v) := by
  rw [flat,expNegInvGlue,if_neg (mt (p.origin v).mp h.not_ge)]
  rfl

end Calendar
end Weyl

#print axioms Weyl.Calendar.times
#print axioms Weyl.Calendar.order
#print axioms Weyl.Calendar.origin
#print axioms Weyl.Calendar.dt
#print axioms Weyl.Calendar.step
#print axioms Weyl.Calendar.regular
#print axioms Weyl.Calendar.dflat
#print axioms Weyl.Calendar.dfirst
#print axioms Weyl.Calendar.fixed
#print axioms Weyl.Calendar.opened
end SixBirdsBH.Singularity.MatchedSource
