import SixBirdsBH.Replica.Gravitational.WallArcChamber

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.WallInverse
open Filter MeasureTheory MeasureTheory.Measure Set Real
open scoped ENNReal Topology Interval
set_option maxHeartbeats 650000

variable {v V : ℝ → ℝ} {D : ℕ} {l r t : ℝ}

theorem Field.domain (h : Field l r v) (hp : Positive l r v t) :
    move v t '' bohrOrderedSpectrum D l r = bohrOrderedSpectrum D l r := by
  ext y
  constructor
  · rintro ⟨x, ⟨hx,hw⟩,rfl⟩
    exact ⟨fun i j hij => h.monotone hp (hw i) (hw j) (hx hij),
      fun i => h.inside hp (hw i)⟩
  · rintro ⟨hy,hw⟩
    choose x hx he using fun i => h.onto (t := t) (hw i)
    refine ⟨x,⟨?_,hx⟩,funext he⟩
    intro i j hij
    apply ((h.monotone hp).lt_iff_lt (hx i) (hx j)).mp
    rw [he,he]
    exact hy hij

theorem Field.injection (h : Field l r v) (hp : Positive l r v t) :
    InjOn (move v t) (bohrOrderedSpectrum D l r) := by
  intro x hx y hy he
  exact funext fun i => (h.monotone hp).injOn (hx.2 i) (hy.2 i) (congrFun he i)

def jacobian (v : ℝ → ℝ) (t : ℝ) (x : Fin D → ℝ) :
    (Fin D → ℝ) →L[ℝ] (Fin D → ℝ) :=
  ContinuousLinearMap.pi fun i => (factor v t (x i) (x i)) •
    (ContinuousLinearMap.proj i : (Fin D → ℝ) →L[ℝ] ℝ)

theorem jacobian_det (v : ℝ → ℝ) (t : ℝ) (x : Fin D → ℝ) :
    (jacobian v t x).det = ∏ i, factor v t (x i) (x i) := by
  let L (i : Fin D) : ℝ →ₗ[ℝ] ℝ := factor v t (x i) (x i) • LinearMap.id
  change LinearMap.det (LinearMap.pi fun i => (L i).comp (LinearMap.proj i)) = _
  rw [LinearMap.det_pi]
  simp [L,LinearMap.det_smul]

theorem derivative (hv : ContDiff ℝ 1 v) (t : ℝ) (x : Fin D → ℝ) :
    HasFDerivAt (move v t) (jacobian v t x) x := by
  refine hasFDerivAt_pi.mpr fun i => ?_
  have hi := hasFDerivAt_apply (𝕜 := ℝ) i x
  have hh := ((hv.differentiable one_ne_zero (x i)).hasDerivAt.comp_hasFDerivAt x hi)
  have he := hi.add (hh.const_smul t)
  rw [factor,chord_diag]
  convert he using 1
  ext y
  simp [add_mul,mul_assoc]

#print axioms Field.domain
#print axioms Field.injection
#print axioms jacobian
#print axioms jacobian_det
#print axioms derivative
end SixBirdsBH.Replica.Gravitational.WallInverse
