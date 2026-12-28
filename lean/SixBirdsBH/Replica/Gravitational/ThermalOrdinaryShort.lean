import SixBirdsBH.Replica.Gravitational.ThermalOrdinaryRow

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

theorem step {f v : ℝ → H} {a b c : ℝ} (h : a ≤ b)
    (hd : ∀ s, HasDerivAt f (v s) s) (hv : ∀ s ∈ Set.Ico a b, ‖v s‖ ≤ c) :
    ‖f b - f a‖ ≤ c * (b-a) :=
  norm_image_sub_le_of_norm_deriv_le_segment' (fun s _ => (hd s).hasDerivWithinAt)
    hv b (Set.right_mem_Icc.mpr h)

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

namespace Row
variable (w : Row H F q)


theorem short (T : ℝ) (x : H) (h : s ≤ t) :
    ‖w.U T t (w.V x) - w.U T s (w.V x)‖ ≤ q * ‖x‖ * (t-s) := by
  let v (s : ℝ) := (Complex.I*q) • w.U T s (w.C s (w.b s x))
  have hd : ∀ s, HasDerivAt (fun u => w.U T u (w.V x)) (v s) s := by
    intro s
    simpa only [map_zero,add_zero] using w.tangent T s (fun _ => x) 0 (hasDerivAt_const _ _)
  apply step h hd
  intro u _
  have hp := w.pos
  simp only [v,norm_smul,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos hp,LinearIsometryEquiv.norm_map,w.unit]
  exact mul_le_mul_of_nonneg_left (w.bound _ _) hp.le

def kept (T s : ℝ) (x : H) (r : ℝ) :=
  w.P (w.U T (s+r) (w.B (s+r) (w.U (s+r) s (w.V (w.b s x)))))
def free (s : ℝ) (x : H) (r : ℝ) := w.b (s+r) (w.b s x)

theorem kept_norm (T s : ℝ) (x : H) (r : ℝ) : ‖w.kept T s x r‖ ≤ ‖x‖ := by
  refine (w.partialNorm _).trans ?_
  rw [LinearIsometryEquiv.norm_map]
  apply (w.bounded _ _).trans
  rw [LinearIsometryEquiv.norm_map,LinearIsometry.norm_map]
  exact w.bound _ _

theorem free_norm (s : ℝ) (x : H) (r : ℝ) : ‖w.free s x r‖ ≤ ‖x‖ :=
  (w.bound _ _).trans (w.bound _ _)

theorem compare (T s : ℝ) (x : H) (hx : ‖x‖ ≤ 1) (hr : 0 ≤ t) :
    ‖w.kept T s x t - w.M T s (w.free s x t)‖ ≤ 2*q*t := by
  have hp := w.pos
  have h : s ≤ s+t := le_add_of_nonneg_right hr
  have hm := w.short T (w.free s x t) h
  have hs := w.short (s+t) (w.b s x) h
  rw [w.same,add_sub_cancel_left, norm_sub_rev] at hs
  rw [add_sub_cancel_left] at hm
  have h₁ : ‖w.kept T s x t - w.M T (s+t) (w.free s x t)‖ ≤ q*t := by
    rw [kept,M_eq,free,←w.leg (s+t),←map_sub]
    refine (w.partialNorm _).trans ?_
    rw [←map_sub,LinearIsometryEquiv.norm_map,←map_sub]
    exact (w.bounded _ _).trans (hs.trans (by
      have := (w.bound s x).trans hx
      nlinarith [mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hp.le this) hr]))
  have h₂ : ‖w.M T (s+t) (w.free s x t) - w.M T s (w.free s x t)‖ ≤ q*t := by
    rw [M_eq,M_eq,←map_sub]
    exact (w.partialNorm _).trans (hm.trans (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right hp.le ((w.free_norm _ _ _).trans hx)) hr))
  exact (norm_sub_le_norm_sub_add_norm_sub _ (w.M T (s+t) (w.free s x t)) _).trans
    (by linarith)

end Row

#print axioms step
#print axioms Row.short
#print axioms Row.kept
#print axioms Row.free
#print axioms Row.kept_norm
#print axioms Row.free_norm
#print axioms Row.compare
end SixBirdsBH.Replica.Gravitational.ThermalOrdinary
