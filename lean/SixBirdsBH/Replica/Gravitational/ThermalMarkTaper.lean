import SixBirdsBH.Replica.Gravitational.ThermalMarkResolvent

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.ThermalMark
open SixBirdsBH.Access.ThermalCoolingHeralded SixBirdsQGGR SixBirdsBH.Replica.Scrambling Filter MeasureTheory Real
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology InnerProductSpace Kronecker ENNReal NNReal
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1300000
open scoped ComplexConjugate
variable {μ t T δ ε : ℝ} {D n : ℕ}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

variable {α : ℝ}

def damp (α : ℝ) (i : ℕ) := 1/(1+α*i)

theorem damp_pos (h : 0 < α) (i : ℕ) : 0 < damp α i := by unfold damp; positivity
theorem damp_one (h : 0 < α) (i : ℕ) : damp α i ≤ 1 := by
  rw [damp,div_le_iff₀ (by positivity)]
  nlinarith [mul_nonneg h.le (Nat.cast_nonneg (α := ℝ) i)]

theorem damp_loss (h : 0 < α) (i : ℕ) : |damp α i - 1| ≤ α*i := by
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (damp_one h i)),damp]
  have hi : 0 < 1+α*i := by positivity
  field_simp
  nlinarith [sq_nonneg (α*i)]

theorem damp_jump (h : 0 < α) (i : ℕ) : |damp α (i+1)-damp α i| ≤ α := by
  have he : damp α (i+1) - damp α i = -α * damp α i * damp α (i+1) := by
    unfold damp
    push_cast
    field_simp
    ring
  rw [he,abs_mul,abs_mul,abs_neg,abs_of_pos h,abs_of_pos (damp_pos h i),
    abs_of_pos (damp_pos h (i+1))]
  exact (mul_le_of_le_one_right (mul_pos h (damp_pos h i)).le (damp_one h _)).trans
    (mul_le_of_le_one_right h.le (damp_one h _))

theorem damp_grade (h : 0 < α) (i : ℕ) :
    damp α (i+1) * (2 * ((i+1:ℕ) * α^2)) ≤ 2*α := by
  rw [damp,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith

/-- On the full Hilbert space, T = Y/(1+αN) is a body test.
It has no spectral cut, and never measures a field mode. -/
structure Meter {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (g : Grades H) (α : ℝ) where
  pos : 0 < α
  test : Resolve g
  T : H →ₗ[ℂ] H
  grade : ∀ {i x}, x ∈ g.row i → T x = damp α i • test.Y x
  sym : ∀ x y, inner ℂ (T x) y = inner ℂ x (T y)

namespace Meter
variable {α : ℝ} {g : Grades H} {x : H} (m : Meter g α)

theorem close (hx : x ∈ g.cap D) :
    ‖m.T x - m.test.Y x‖ ≤ (α*D*4)*‖x‖ := by
  have h := m.pos
  refine g.bound (m.T - m.test.Y) hx ?_ (by positivity)
  intro i hi u hu
  rw [LinearMap.sub_apply,m.grade hu]
  refine ⟨Submodule.sub_mem _ (Submodule.smul_of_tower_mem _ _ (m.test.reduce hu))
    (m.test.reduce hu),?_⟩
  rw [show damp α i • m.test.Y u - m.test.Y u = (damp α i-1) • m.test.Y u by rw [sub_smul,one_smul],norm_smul,Real.norm_eq_abs]
  calc
    _ ≤ α*D*(4*‖u‖) :=
      mul_le_mul ((damp_loss h i).trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hi) h.le))
        (m.test.norm_Y hu) (norm_nonneg _) (by positivity)
    _ = _ := by ring

end Meter

#print axioms damp
#print axioms damp_pos
#print axioms damp_one
#print axioms damp_loss
#print axioms damp_jump
#print axioms damp_grade
#print axioms Meter.close
end SixBirdsBH.Replica.Gravitational.ThermalMark
