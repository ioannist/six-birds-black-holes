import SixBirdsBH.Closure.Smoothness.RetimedVisits
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.NarrowStation
set_option maxHeartbeats 1100000
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
variable (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (skew : ∀ x y, B x y = -B y x)
variable {x y v w t z : E} {r : ℝ} {S : Submodule ℝ E}

open Filter
open scoped Topology

/-- A nonzero field test away from the oscillator is supplied by (1433).
Y is the conjugate of X. Take both physical probes at the same actual
intermediate slice, with the displayed field observable pulled back. -/
theorem probes {Y X z y : E} (hy : B Y y = 0)
    (hx : B z X = 0) (hc : B z y ≠ 0) {a : ℝ} (ha : a ≠ 0)
    (hYX : B Y X = -1)
    (char : E → ℂ) (hreg : ∀ t : E, Tendsto (fun u : ℝ => char (u • t))
      (𝓝[>] 0) (𝓝 (1:ℂ))) :
    ∃ b r : ℝ, b ≠ 0 ∧ 0 < r ∧
      let g := r • (y - (a*B z y) • X)
      let f := b • Y
      let rest := -(b*a) • z
      B (f+rest) g = 0 ∧ char g ≠ 0 ∧
      B f g = Real.pi ∧ (∀ k : ℤ, B f g ≠ 2 * Real.pi * k) := by
  let t := y - (a*B z y) • X
  obtain ⟨r, hr, hchar⟩ := (eventually_mem_nhdsWithin.and
    ((hreg t).eventually (isOpen_ne.mem_nhds (by norm_num : (1:ℂ) ≠ 0)))).exists
  change 0 < r at hr
  let b := Real.pi / (r*a*B z y)
  have hb : b ≠ 0 := div_ne_zero Real.pi_pos.ne'
    (mul_ne_zero (mul_ne_zero hr.ne' ha) hc)
  have hfg : B (b • Y) (r • t) = Real.pi := by
    simp only [t,map_smul,map_sub,LinearMap.smul_apply,hy,hYX,smul_eq_mul]
    unfold b
    field_simp
    <;> ring
  refine ⟨b,r,hb,hr,?_,hchar,hfg,?_⟩
  · simp only [map_add,map_smul,map_sub,LinearMap.smul_apply,LinearMap.add_apply,
      hy,hYX,hx,smul_eq_mul]
    ring
  · change ∀ k : ℤ, B (b • Y) (r • t) ≠ 2 * Real.pi * k
    intro k hk
    have hz : (1:ℝ) = 2*k := mul_left_cancel₀ Real.pi_pos.ne'
      (show Real.pi * 1 = Real.pi * (2*k) by rw [hfg] at hk; linarith)
    have h : (1:ℤ) = 2*k := by exact_mod_cast hz
    omega

#print axioms probes
end SixBirdsBH.Closure.Smoothness.NarrowStation
