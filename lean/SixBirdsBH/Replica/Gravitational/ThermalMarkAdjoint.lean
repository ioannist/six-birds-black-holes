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

namespace Grades
variable (g : Grades H) {x : H}

/-- An orthogonal direct sum costs a supremum, also on the top grade. -/
theorem up (A : H →ₗ[ℂ] H) (hx : x ∈ g.cap D)
    (h : ∀ i ≤ D, ∀ u ∈ g.row i, A u ∈ g.row (i+1) ∧ ‖A u‖ ≤ δ * ‖u‖)
    (hp : 0 ≤ δ) : ‖A x‖ ≤ δ * ‖x‖ := by
  obtain ⟨f,hf,rfl⟩ := g.split hx
  let v (i : ℕ) := if i ≤ D then A (f i) else 0
  have hv : ∀ i, v i ∈ g.row (i+1) := by
    intro i
    dsimp [v]; split
    · exact (h i ‹_› _ (hf i)).1
    exact Submodule.zero_mem _
  have eq : A (∑ i ∈ Finset.range (D+1), f i) = ∑ i ∈ Finset.range (D+1), v i := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun i hi => (if_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))).symm
  rw [eq]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [squares v (fun i j ne => g.perp (fun h => ne (Nat.succ.inj h)) (hv i) (hv j)), mul_pow,
    squares f (fun i j ne => g.perp ne (hf i) (hf j)), Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have hi' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [show v i = A (f i) from if_pos hi',← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (h i hi' _ (hf i)).2 2

end Grades

def bracket (A L : H →ₗ[ℂ] H) := A.comp L - L.comp A

theorem flip {A L R : H →ₗ[ℂ] H}
    (hs : ∀ x y, inner ℂ (A x) y = inner ℂ x (A y))
    (ha : ∀ x y, inner ℂ (L x) y = inner ℂ x (R y)) (x y : H) :
    inner ℂ (bracket A L x) y = -inner ℂ x (bracket A R y) := by
  simp only [bracket,LinearMap.sub_apply,LinearMap.comp_apply,inner_sub_left,inner_sub_right,
    hs,ha]
  abel

theorem reverse_estimate {A L R : H →ₗ[ℂ] H} {x : H}
    (hs : ∀ x y, inner ℂ (A x) y = inner ℂ x (A y))
    (ha : ∀ x y, inner ℂ (L x) y = inner ℂ x (R y))
    (hd : 0 ≤ δ) (hu : ‖bracket A L (bracket A R x)‖ ≤ δ*‖bracket A R x‖) :
    ‖bracket A R x‖ ≤ δ*‖x‖ := by
  have hn := norm_inner_le_norm (𝕜 := ℂ) (bracket A L (bracket A R x)) x
  rw [flip hs ha, norm_neg, inner_self_eq_norm_sq_to_K,
    norm_pow,RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg _)] at hn
  by_cases hv : bracket A R x = 0
  · rw [hv,norm_zero]; positivity
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hv)
  nlinarith [mul_le_mul_of_nonneg_right hu (norm_nonneg x)]

theorem full_bracket {A L R : H →ₗ[ℂ] H} {x : H}
    (hs : ∀ x y, inner ℂ (A x) y = inner ℂ x (A y))
    (ha : ∀ x y, inner ℂ (L x) y = inner ℂ x (R y)) (hd : 0 ≤ δ)
    (hu : ‖bracket A L x‖ ≤ δ*‖x‖)
    (hv : ‖bracket A L (bracket A R x)‖ ≤ δ*‖bracket A R x‖) :
    ‖bracket A (L+R) x‖ ≤ 2*δ*‖x‖ := by
  have hh : bracket A (L+R) x = bracket A L x + bracket A R x := by
    simp only [bracket,LinearMap.sub_apply,LinearMap.comp_apply,LinearMap.add_apply,map_add]
    abel
  rw [hh]
  exact (norm_add_le _ _).trans (by linarith [reverse_estimate hs ha hd hv])

#print axioms Grades.up
#print axioms bracket
#print axioms flip
#print axioms reverse_estimate
#print axioms full_bracket
end SixBirdsBH.Replica.Gravitational.ThermalMark
