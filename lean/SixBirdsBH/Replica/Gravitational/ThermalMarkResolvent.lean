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

/-- The sum Q of the indicated particle projections need not be a
projection. The bounded inverse of 1+Q preserves each physical grade.
Only the two algebraic identities on grades are used. -/
structure Resolve {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (g : Grades H) where
  Q : ℕ → H →ₗ[ℂ] H
  R : H →ₗ[ℂ] H
  sym : ∀ x y, inner ℂ (R x) y = inner ℂ x (R y)
  stay : ∀ {i x}, x ∈ g.row i → R x ∈ g.row i
  pre : ∀ {i x}, x ∈ g.row i → Q i x ∈ g.row i
  pos : ∀ {i x}, x ∈ g.row i → 0 ≤ (inner ℂ x (Q i x)).re
  left : ∀ {i x}, x ∈ g.row i → R (x + Q i x) = x
  right : ∀ {i x}, x ∈ g.row i → R x + Q i (R x) = x

namespace Resolve
variable {g : Grades H} {x y : H} (r : Resolve g)

def Y : H →ₗ[ℂ] H := (2:ℂ) • (LinearMap.id - r.R)

theorem reduce (hx : x ∈ g.row n) : r.Y x ∈ g.row n :=
  Submodule.smul_mem _ _ (Submodule.sub_mem _ hx (r.stay hx))

theorem keep (hx : x ∈ g.cap D) : r.Y x ∈ g.cap D := by
  obtain ⟨f,hf,rfl⟩ := g.split hx
  rw [map_sum]
  exact Submodule.sum_mem _ (fun i hi =>
    g.inside (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) (r.reduce (hf i)))

theorem symmetric (x y : H) : inner ℂ (r.Y x) y = inner ℂ x (r.Y y) := by
  simp only [Y,LinearMap.smul_apply,LinearMap.sub_apply,LinearMap.id_apply,
    inner_smul_left,inner_smul_right,inner_sub_left,inner_sub_right,r.sym,map_ofNat]

theorem contraction (hx : x ∈ g.row n) : ‖r.R x‖ ≤ ‖x‖ := by
  by_cases hn : r.R x = 0
  · rw [hn,norm_zero]; exact norm_nonneg _
  have hv := (Complex.re_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) (r.R x) x)
  have he : inner ℂ (r.R x) x = inner ℂ (r.R x) (r.R x) +
      inner ℂ (r.R x) (r.Q n (r.R x)) := by rw [← inner_add_right, r.right hx]
  rw [he,Complex.add_re,inner_self_eq_norm_sq_to_K] at hv
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hn)
  simp only [RCLike.ofReal_eq_complex_ofReal,← Complex.ofReal_pow,Complex.ofReal_re] at hv
  nlinarith [r.pos (r.stay hx)]

theorem norm_Y (hx : x ∈ g.row n) : ‖r.Y x‖ ≤ 4 * ‖x‖ := by
  change ‖(2:ℂ) • (x-r.R x)‖ ≤ _
  rw [norm_smul,Complex.norm_ofNat]
  linarith [norm_sub_le x (r.R x),r.contraction hx]

theorem zero (hx : x ∈ g.row n) (hz : r.Q n x = 0) : r.Y x = 0 := by
  have hh := r.left hx
  rw [hz,add_zero] at hh
  change (2:ℂ) • (x-r.R x) = 0
  simp [hh]

theorem one (hx : x ∈ g.row n) (hz : r.Q n x = x) : r.Y x = x := by
  have hh := r.left hx
  rw [hz,map_add] at hh
  change (2:ℂ) • (x-r.R x) = x
  rw [two_smul,sub_add_sub_comm,hh]; abel

theorem commute {A : H →ₗ[ℂ] H} (hx : x ∈ g.row n) (hp : 0 ≤ δ)
    (ha : ∀ u ∈ g.row n, A u ∈ g.row (n+1))
    (hq : ∀ u ∈ g.row n, ‖r.Q (n+1) (A u) - A (r.Q n u)‖ ≤ δ*‖u‖) :
    ‖r.Y (A x) - A (r.Y x)‖ ≤ 2*δ*‖x‖ := by
  have hh := r.stay hx
  let e := r.Q (n+1) (A (r.R x)) - A (r.Q n (r.R x))
  have he : e ∈ g.row (n+1) :=
    Submodule.sub_mem _ (r.pre (ha _ hh)) (ha _ (r.pre hh))
  have hid : r.R e = A (r.R x) - r.R (A x) := by
    have hu := r.left (ha _ hh)
    have hv := congrArg (fun z => r.R (A z)) (r.right hx)
    simp only [map_add] at hu hv
    dsimp only [e]
    rw [map_sub]
    conv_rhs => rw [← hu,← hv]
    abel
  have heq : r.Y (A x) - A (r.Y x) = (2:ℂ) • r.R e := by
    rw [hid]
    simp only [Y,LinearMap.smul_apply,LinearMap.sub_apply,LinearMap.id_apply,map_smul,
      map_sub,← smul_sub]
    congr 1; abel
  rw [heq,norm_smul,Complex.norm_ofNat,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((r.contraction he).trans ((hq _ hh).trans
    (mul_le_mul_of_nonneg_left (r.contraction hx) hp))) (by norm_num)
end Resolve

#print axioms Resolve.Y
#print axioms Resolve.reduce
#print axioms Resolve.keep
#print axioms Resolve.symmetric
#print axioms Resolve.contraction
#print axioms Resolve.norm_Y
#print axioms Resolve.zero
#print axioms Resolve.one
#print axioms Resolve.commute
end SixBirdsBH.Replica.Gravitational.ThermalMark
