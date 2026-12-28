import SixBirdsBH.Replica.Gravitational.HardFilterUniform

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.HardFilter
open SixBirdsBH.Access.ThermalCoolingHeralded SixBirdsQGGR SixBirdsBH.Replica.Scrambling Filter
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology InnerProductSpace Kronecker
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1300000
variable {k R K : ℕ}

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
open ContinuousLinearMap

/-- On the full body and bare bath at the prescribed coupling.
Cuntz columns are understood to act identically on the bath. -/
structure Code (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] where
  ξ : H
  hh : ‖ξ‖ = 1
  M : StarSubalgebra ℂ (H →L[ℂ] H)
  C : Fin 2 → H →L[ℂ] H
  acts : ∀ i, C i ∈ M
  orth : ∀ i j, star (C i) * C j = if i = j then 1 else 0
namespace Code
variable (c : Code H)
def col (i : Fin 2) := c.C i c.ξ
def reset (i : Fin 2) := c.C 0 * star (c.C i)
theorem inside (i : Fin 2) : c.reset i ∈ c.M :=
  c.M.mul_mem (c.acts 0) (c.M.star_mem' (c.acts i))

theorem erase (i j : Fin 2) : c.reset i (c.col j) = if i = j then c.col 0 else 0 := by
  change ((c.C 0 * star (c.C i)) * c.C j) c.ξ = _
  rw [mul_assoc,c.orth]
  split <;> simp [col]

theorem normalized (j : Fin 2) : ‖c.col j‖ = 1 := by
  have he : ⟪c.col j,c.col j⟫_ℂ = ⟪c.ξ,c.ξ⟫_ℂ := by
    unfold col
    rw [← adjoint_inner_right]
    change ⟪c.ξ,(star (c.C j) * c.C j) c.ξ⟫_ℂ = _
    rw [c.orth,if_pos rfl]
    rfl
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ),he,← norm_eq_sqrt_re_inner,c.hh]
end Code

#print axioms Code
#print axioms Code.col
#print axioms Code.reset
#print axioms Code.inside
#print axioms Code.erase
#print axioms Code.normalized
end SixBirdsBH.Replica.Gravitational.HardFilter
