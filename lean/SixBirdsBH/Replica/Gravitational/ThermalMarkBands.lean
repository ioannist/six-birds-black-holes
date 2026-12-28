import SixBirdsBH.Replica.Gravitational.ThermalMarkGrades

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.ThermalMark
open SixBirdsBH.Access.ThermalCoolingHeralded SixBirdsQGGR SixBirdsBH.Replica.Scrambling Filter MeasureTheory Real
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology InnerProductSpace Kronecker ENNReal NNReal
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1300000
open scoped ComplexConjugate
variable {μ t T δ ε : ℝ} {D n : ℕ}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Left-filtered original paired cells. The two orientations of the
normalized heat corner form a single self-adjoint Jacobi operator.
The energy filters commute with matter number. -/
structure Bands (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    extends Grades H where
  e : H
  unit : ‖e‖ = 1
  start : e ∈ row 0
  L : H →ₗ[ℂ] H
  R : H →ₗ[ℂ] H
  rise : ∀ {i} {x : H}, x ∈ row i → L x ∈ row (i+1)
  fall : ∀ {i} {x : H}, x ∈ row (i+1) → R x ∈ row i
  floor : ∀ {x : H}, x ∈ row 0 → R x = 0
  adj : ∀ x y, inner ℂ (L x) y = inner ℂ x (R y)

namespace Bands
variable (b : Bands H) {x y : H}

def S := b.L + b.R
def diff := b.R.comp b.L - LinearMap.id
def Flat (D : ℕ) (δ : ℝ) :=
  ∀ i ≤ D, ∀ u ∈ b.row i, ‖b.diff u‖ ≤ δ * ‖u‖

theorem err (hx : x ∈ b.cap D) (h : b.Flat D δ) (hp : 0 ≤ δ) :
    ‖b.R (b.L x) - x‖ ≤ δ * ‖x‖ :=
  b.toGrades.bound b.diff hx
    (fun i hi y hy => ⟨(b.row i).sub_mem (b.fall (b.rise hy)) hy,h i hi y hy⟩) hp

theorem forward (hx : x ∈ b.cap D) (h : b.Flat D δ) (hp : 0 ≤ δ) :
    ‖b.L x‖ ≤ (1+δ) * ‖x‖ := by
  have hh : ‖b.L x‖^2 ≤ ‖x‖ * ‖b.R (b.L x)‖ := by
    have := norm_inner_le_norm (𝕜 := ℂ) x (b.R (b.L x))
    rwa [← b.adj,inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,
      abs_of_nonneg (norm_nonneg _)] at this
  have he := (norm_le_norm_sub_add (b.R (b.L x)) x).trans
    (add_le_add_left (b.err hx h hp) _)
  refine le_of_sq_le_sq (hh.trans ?_) (by positivity)
  have he' : ‖b.R (b.L x)‖ ≤ (1+δ)*‖x‖ := by linarith
  calc
    _ ≤ ((1+δ) * ‖x‖) * ((1+δ) * ‖x‖) :=
      mul_le_mul (by nlinarith [norm_nonneg x]) he' (norm_nonneg _) (by positivity)
    _ = _ := (sq _).symm

theorem raised (hx : x ∈ b.cap D) : b.L x ∈ b.cap (D+1) := by
  obtain ⟨f,hf,rfl⟩ := b.toGrades.split hx
  rw [map_sum]
  exact Submodule.sum_mem _ (fun i hi => b.toGrades.inside (Finset.mem_range.mp hi) (b.rise (hf i)))

theorem lowered (hx : x ∈ b.cap D) : b.R x ∈ b.cap D := by
  obtain ⟨f,hf,rfl⟩ := b.toGrades.split hx
  rw [map_sum]
  apply Submodule.sum_mem
  rintro (_|i) hi
  · rw [b.floor (hf 0)]; exact Submodule.zero_mem _
  exact b.toGrades.inside (by have := Finset.mem_range.mp hi; omega) (b.fall (hf (i+1)))

theorem shifted (hx : x ∈ b.cap D) : b.S x ∈ b.cap (D+1) :=
  Submodule.add_mem _ (b.raised hx) (b.toGrades.more (Nat.le_succ _) (b.lowered hx))

theorem bounded (hx : x ∈ b.cap D) (h : b.Flat D 1) : ‖b.S x‖ ≤ 4 * ‖x‖ := by
  have hi := b.forward hx h zero_le_one
  have hr : ‖b.R x‖ ≤ (1+1)*‖x‖ := by
    by_cases hn : b.R x = 0
    · rw [hn,norm_zero]; positivity
    apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hn)
    have ho := norm_inner_le_norm (𝕜 := ℂ) (b.L (b.R x)) x
    rw [b.adj,inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,
      abs_of_nonneg (norm_nonneg _)] at ho
    have hu := mul_le_mul_of_nonneg_right (b.forward (b.lowered hx) h zero_le_one) (norm_nonneg x)
    nlinarith
  exact (norm_add_le (b.L x) (b.R x)).trans (by linarith)
end Bands

#print axioms Bands.S
#print axioms Bands.diff
#print axioms Bands.Flat
#print axioms Bands.err
#print axioms Bands.forward
#print axioms Bands.raised
#print axioms Bands.lowered
#print axioms Bands.shifted
#print axioms Bands.bounded
end SixBirdsBH.Replica.Gravitational.ThermalMark
