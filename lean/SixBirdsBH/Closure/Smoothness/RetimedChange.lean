import SixBirdsBH.Closure.Smoothness.RetimedPressure
import Mathlib.Analysis.Calculus.ContDiff.Deriv

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.NarrowStation
set_option maxHeartbeats 1100000
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
variable (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (skew : ∀ x y, B x y = -B y x)
variable {x y v w t z : E} {r : ℝ} {S : Submodule ℝ E}

open SixBirdsBH.Singularity.Retirement Filter Set Real
open scoped Topology
namespace Shield

variable {R : ℝ}
def slab (R : ℝ) := Icc R (2*R) ×ˢ Icc (0:ℝ) 1

structure Profile (R : ℝ) where
  m : ℝ → ℝ
  n : ℝ → ℝ
  l : ℝ → ℝ
  f : ℝ → ℝ
  g : ℝ → ℝ
  dm : ∀ r ∈ Icc R (2*R), HasDerivAt m (n r) r
  dn : ∀ r ∈ Icc R (2*R), HasDerivAt n (l r) r
  df : ∀ r ∈ Icc R (2*R), HasDerivAt f (g r) r
  cl : ContinuousOn l (Icc R (2*R))
  cg : ContinuousOn g (Icc R (2*R))

theorem zsmooth (R : ℝ) : ContDiff ℝ 2 (ζ R) :=
  smoothTransition.contDiff.comp ((contDiff_id.div_const R).sub contDiff_const)

namespace Profile
variable (p : Profile R)
def original (x : ℝ × ℝ) := angular x.1 (p.m x.1) (p.n x.1) (p.l x.1) (p.f x.1) (p.g x.1)
def actual (d : ℝ) (x : ℝ × ℝ) :=
  shifted x.1 (p.m x.1) (p.n x.1) (p.l x.1) (p.f x.1) (p.g x.1)
    (ζ R x.1) (deriv (ζ R) x.1) (deriv (deriv (ζ R)) x.1) x.2 d

theorem affine_law (x : ℝ × ℝ) (d : ℝ) :
    p.actual d x = p.original x+d*(p.actual 1 x-p.original x) :=
  affine _ _ _ _ _ _ _ _ _ _ _

theorem cont (hr : 0 < R) (d : ℝ) : ContinuousOn (p.actual d) (slab R) := by
  have first : MapsTo Prod.fst (slab R) (Icc R (2*R)) := fun _ h => h.1
  have f₁ : ContinuousOn (fun x : ℝ × ℝ => x.1) (slab R) := continuous_fst.continuousOn
  have hm : ContinuousOn p.m (Icc R (2*R)) :=
    fun r h => (p.dm r h).continuousAt.continuousWithinAt
  have hn : ContinuousOn p.n (Icc R (2*R)) :=
    fun r h => (p.dn r h).continuousAt.continuousWithinAt
  have hf : ContinuousOn p.f (Icc R (2*R)) :=
    fun r h => (p.df r h).continuousAt.continuousWithinAt
  have pull (a : ℝ → ℝ) (h : ContinuousOn a (Icc R (2*R))) :
      ContinuousOn (fun x => a x.1) (slab R) := h.comp f₁ first
  have h₁ := pull _ hm
  have h₂ := pull _ hn
  have h₃ := pull _ p.cl
  have h₄ := pull _ hf
  have h₅ := pull _ p.cg
  have hz : Continuous (ζ R) := (zsmooth R).continuous
  have hw : ContDiff ℝ 1 (deriv (ζ R)) := (zsmooth R).deriv'
  have hv : ContDiff ℝ 0 (deriv (deriv (ζ R))) := hw.deriv'
  have w := hw.continuous
  have v := hv.continuous
  have hpos : ∀ x ∈ slab R, x.1 ≠ 0 := fun _ h => (hr.trans_le h.1.1).ne'
  unfold actual shifted angular radial twice mass mix
  fun_prop (disch := first | exact hpos | exact fun x h => pow_ne_zero _ (hpos x h))

end Profile

end Shield

#print axioms Shield.zsmooth
#print axioms Shield.Profile.affine_law
#print axioms Shield.Profile.cont
end SixBirdsBH.Closure.Smoothness.NarrowStation
