import SixBirdsBH.Replica.Gravitational.FullLeadAtomicLegs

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

/-- The exact Schrödinger derivative in the lower time
argument, on the three fixed bare vacuum columns only. -/
def born (r v : ℝ) (j : Atom) (b : Bool) :=
  p.spin r v b (p.leg j (p.create b (v/r^2)))

def tangent (r t v : ℝ) (j : Atom) :=
  (Complex.I / (r:ℂ)) • p.V r t v (p.born r v j true + p.born r v j false)

def Schrödinger : Prop := ∀ r > 0, ∀ t v j,
  HasDerivAt (fun z => p.V r t z (p.vac j)) (p.tangent r t v j) v

def speed (d : Gap) := 4 * √(d.correlation 0).re

theorem speed_bound {r : ℝ} (hr : 0 < r) (t v : ℝ) (j : Atom) :
    ‖p.tangent r t v j‖ ≤ speed d / r := by
  have hb (b : Bool) : ‖p.born r v j b‖ ≤ 2*√(d.correlation 0).re := by
    refine (p.spin_bound _ _ _ _).trans ?_
    rw [LinearIsometry.norm_map,p.creation_norm]
  rw [tangent,norm_smul,LinearIsometryEquiv.norm_map,norm_div,Complex.norm_I,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
  refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
    (add_le_add (hb true) (hb false))) (by positivity : 0 ≤ (1:ℝ) / r)).trans ?_
  unfold speed
  exact le_of_eq (by ring)

/-- There is no operator-norm continuity assumption on V. -/
theorem short (h : p.Schrödinger) {r : ℝ} (hr : 0 < r)
    {t v : ℝ} (hv : v ≤ t) (j : Atom) (x : E) :
    ‖p.bra j (p.V r t v x) - p.bra j x‖ ≤ (speed d / r * (t-v))*‖x‖ := by
  have hh := norm_image_sub_le_of_norm_deriv_le_segment'
    (a := v) (b := t) (f := fun z => p.V r t z (p.vac j))
    (f' := fun z => p.tangent r t z j)
    (fun z _ => (h r hr t z j).hasDerivWithinAt)
    (fun z _ => p.speed_bound hr t z j) t (right_mem_Icc.mpr hv)
  dsimp only at hh
  rw [p.start] at hh
  unfold bra
  conv_lhs =>
    arg 1
    rhs
    rw [← (p.V r t v).inner_map_map (p.vac j) x]
  rw [← inner_sub_left]
  refine (norm_inner_le_norm _ _).trans ?_
  rw [LinearIsometryEquiv.norm_map]
  exact mul_le_mul_of_nonneg_right hh (norm_nonneg _)
end Flow

#print axioms Flow.Schrödinger
#print axioms Flow.speed_bound
#print axioms Flow.short
end SixBirdsBH.Replica.Gravitational.FullLead
