import SixBirdsBH.Replica.Gravitational.WallRampProjected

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

theorem along_x (h : ContDiff ℝ 1 (Function.uncurry F)) (x y : ℝ) :
    HasDerivAt (fun z => F z y)
      (fderiv ℝ (Function.uncurry F) (x,y) (1,0)) x :=
  HasFDerivAt.comp_hasDerivAt (l := Function.uncurry F)
    (l' := fderiv ℝ (Function.uncurry F) (x,y)) x
    (h.differentiable one_ne_zero (x,y)).hasFDerivAt
    ((hasDerivAt_id' x).prodMk (hasDerivAt_const x y))

theorem dx_smooth {n : ℕ} (h : ContDiff ℝ (n+1 : ℕ) (Function.uncurry F)) :
    ContDiff ℝ n (Function.uncurry (dx F)) := by
  have he : ContDiff ℝ 1 (Function.uncurry F) := h.of_le (by exact_mod_cast n.succ_pos)
  rw [show Function.uncurry (dx F) =
    (fun z : ℝ × ℝ => fderiv ℝ (Function.uncurry F) z (1,0)) from
    funext fun z => (along_x he z.1 z.2).deriv]
  rw [Nat.cast_succ] at h
  exact (h.fderiv_right le_rfl).clm_apply contDiff_const

theorem section_smooth {n : ℕ} (h : ContDiff ℝ n (Function.uncurry F)) :
    Family n (flipK F) := by
  induction n generalizing F with
  | zero => exact flip_cont h.continuous
  | succ n ih =>
    have he : ContDiff ℝ 1 (Function.uncurry F) := h.of_le (by exact_mod_cast n.succ_pos)
    exact ⟨flip_cont h.continuous,fun y x => (along_x he x y).differentiableAt,ih (dx_smooth h)⟩

abbrev Smooth (F : ℝ → ℝ → ℝ) := ContDiff ℝ 2 (Function.uncurry F)

theorem Smooth.family (h : Smooth F) : Family 2 (flipK F) :=
  section_smooth (n := 2) (by simpa using h)

theorem Smooth.flip (h : Smooth F) : Smooth (flipK F) :=
  h.comp (show ContDiff ℝ 2 (fun z : ℝ × ℝ => (z.2,z.1)) by fun_prop)

#print axioms along_x
#print axioms dx_smooth
#print axioms section_smooth
#print axioms Smooth
#print axioms Smooth.family
#print axioms Smooth.flip
end SixBirdsBH.Replica.Gravitational.WallInverse
