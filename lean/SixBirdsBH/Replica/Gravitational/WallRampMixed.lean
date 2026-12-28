import SixBirdsBH.Replica.Gravitational.WallRampSmooth

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.WallInverse
open Filter MeasureTheory MeasureTheory.Measure Set Real
open scoped ENNReal Topology Interval
set_option maxHeartbeats 650000

open BohrThermalEmissionContinuumReturn BohrBeyEquilibrium
variable {lam : ℝ} {f g : ℝ → ℝ}

open BohrSpectralQuantiles
variable {D : ℕ} {a b C K : ℝ} (hl : 0 < lam) (hd : 0 < D)

variable {X : Fin D → ℝ}

variable {V v : ℝ → ℝ}

open BohrBeyRigidity

variable (bey : BeyTheorem24)

variable {r M L : ℝ} {ψ : ℝ → ℝ}

variable {x x' y y' : ℝ} {F G : ℝ → ℝ → ℝ} {A B : ℝ}

theorem Family.uniform_on {n : ℕ} (h : Family n F) (b : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x, |x| ≤ b → ∀ y, |y| ≤ b → |F x y| ≤ K := by
  obtain ⟨K,hK⟩ := ((isCompact_Icc (a := -b) (b := b)).prod
    (isCompact_Icc (a := -b) (b := b))).exists_bound_of_continuousOn h.cont.continuousOn
  exact ⟨max K 0,le_max_right _ _,fun x hx y hy =>
    (hK (x,y) ⟨abs_le.mp hx,abs_le.mp hy⟩).trans (le_max_left _ _)⟩

theorem Family.lip_on {n : ℕ} (h : Family (n+1) F) (b : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x, |x| ≤ b → Lip b K (F x) := by
  obtain ⟨K,hk,hp⟩ := h.slope.uniform_on b
  exact ⟨K,hk,fun x hx => lip_diff (fun y => (h.diff x y).hasDerivAt) (hp x hx)⟩

theorem Smooth.mixed (h : Smooth F) (b : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x, |x| ≤ b → ∀ x', |x'| ≤ b →
      ∀ y, |y| ≤ b → ∀ y', |y'| ≤ b →
      |zig F x x' y y'| ≤ K*|x-x'| * |y-y'| := by
  have he : ContDiff ℝ (1:ℕ) (Function.uncurry (dx F)) :=
    dx_smooth (n := 1) (by simpa using h)
  have hg : Family 1 (dx F) :=
    section_smooth (F := flipK (dx F)) (n := 1)
      (he.comp (show ContDiff ℝ (1:ℕ) (fun z : ℝ × ℝ => (z.2,z.1)) by fun_prop))
  obtain ⟨K,hk,hp⟩ := hg.lip_on b
  refine ⟨K,hk,fun x hx x' hx' y hy y' hy' => ?_⟩
  have ht := lip_diff (f := fun z => F z y - F z y')
    (fun z => (h.family.x_diff z y).sub (h.family.x_diff z y'))
    (fun z hz => hp z hz y hy y' hy') x hx x' hx'
  rw [show zig F x x' y y' = (F x y - F x y') - (F x' y - F x' y') by unfold zig;ring]
  exact ht.trans_eq (by ring)

#print axioms Family.uniform_on
#print axioms Family.lip_on
#print axioms Smooth.mixed
end SixBirdsBH.Replica.Gravitational.WallInverse
