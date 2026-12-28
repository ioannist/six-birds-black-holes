import SixBirdsBH.Replica.Gravitational.ThermalMarkMatch
import SixBirdsBH.Replica.Gravitational.ThermalMarkClock

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.ThermalMark
open SixBirdsBH.Access.ThermalCoolingHeralded SixBirdsQGGR SixBirdsBH.Replica.Scrambling Filter MeasureTheory Real
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology InnerProductSpace Kronecker ENNReal NNReal
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1300000
open scoped ComplexConjugate
variable {μ t T δ ε : ℝ} {D n : ℕ}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Any contraction on the *whole* field, including a compression of an
effect on the field and an untouched reference between two slices. -/
structure Readout {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {α : ℝ} {g : Grades H} (m : Meter g α) where
  A : H →ₗ[ℂ] H
  cost : ∀ x, ‖A x‖ ≤ ‖x‖
  acts : ∀ x, m.T (A x) = A (m.T x)

variable {α : ℝ} {g : Grades H} {x y : H} {m : Meter g α} {b : Body m}
variable {c : Cell H} {a : Polar c.b}

theorem Readout.whole (l : Readout m) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ‖inner ℂ x (l.A y)‖ ≤ ‖m.T x‖ + ‖m.T y - y‖ := by
  have he : inner ℂ x (l.A y) =
      inner ℂ (m.T x) (l.A y) - inner ℂ x (l.A (m.T y - y)) := by
    rw [m.sym,l.acts,map_sub,inner_sub_right]; abel
  rw [he]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · exact (norm_inner_le_norm _ _).trans
      (mul_le_of_le_one_right (norm_nonneg _) ((l.cost y).trans hy.le))
  · exact (norm_inner_le_norm _ _).trans (by rw [hx,one_mul]; exact l.cost _)

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
namespace Field
variable (w : Field b F)

theorem radiation (d : Match a m) (h : b.Birth) (hv : c.b.e ∈ w.vac)
    (hy : a.W c.b.e ∈ w.vac) (ht : 0 ≤ T) (hu : T ≤ window μ) (hr : α = rate μ)
    (hm : 0 ≤ μ) (hq : |w.q| ≤ 1) (l : Readout m) :
    ‖inner ℂ (w.U T c.b.e) (l.A (w.U T (a.W c.b.e)))‖ ≤
      2 * loss μ + ‖m.T (a.W c.b.e) - a.W c.b.e‖ := by
  have h0 := w.uniform h hv ht hu hr hm hq
  rw [d.vacuum,map_zero,sub_zero,c.b.unit,mul_one] at h0
  have h1 := w.uniform h hy ht hu hr hm hq
  rw [a.iso,c.b.unit,mul_one] at h1
  apply (l.whole (by rw [LinearIsometryEquiv.norm_map,c.b.unit])
    (by rw [LinearIsometryEquiv.norm_map,a.iso,c.b.unit])).trans
  have he := norm_sub_le_norm_sub_add_norm_sub (m.T (w.U T (a.W c.b.e)))
    (w.U T (m.T (a.W c.b.e))) (w.U T (a.W c.b.e))
  rw [← map_sub,LinearIsometryEquiv.norm_map] at he
  linarith
end Field

#print axioms Readout.whole
#print axioms Field.radiation
end SixBirdsBH.Replica.Gravitational.ThermalMark
