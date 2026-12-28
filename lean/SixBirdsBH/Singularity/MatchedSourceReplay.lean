import SixBirdsBH.Singularity.MatchedSourceSpline

noncomputable section
namespace SixBirdsBH.Singularity.MatchedSource
open scoped Matrix BigOperators Topology
open MatchedHistory MatchedHistoryCoframeAndStock Filter Set
set_option maxHeartbeats 1300000

namespace Replay
variable {a b c y : ℝ} {u u₁ u₂ v v₁ v₂ : ℝ → ℝ}
def wave (v u : ℝ → ℝ) (x : ℝ) := v x * cubic (u x)
def one (v v₁ u u₁ : ℝ → ℝ) (x : ℝ) :=
  v₁ x * cubic (u x) + v x * (slope (u x) * u₁ x)
def two (v v₁ v₂ u u₁ u₂ : ℝ → ℝ) (x : ℝ) :=
  v₂ x * cubic (u x) + 2*v₁ x * slope (u x)*u₁ x +
    v x * (curve (u x)*u₁ x^2 + slope (u x)*u₂ x)

theorem point (hv : HasDerivAt v (v₁ y) y) (hu : HasDerivAt u (u₁ y) y) :
    HasDerivAt (wave v u) (one v v₁ u u₁ y) y :=
  hv.mul ((cubic_deriv (u y)).comp y hu)

theorem momentum (hv : HasDerivAt v (v₁ y) y) (hu : HasDerivAt u (u₁ y) y)
    (hv' : HasDerivAt v₁ (v₂ y) y) (hu' : HasDerivAt u₁ (u₂ y) y) :
    HasDerivAt (one v v₁ u u₁) (two v v₁ v₂ u u₁ u₂ y) y := by
  convert (hv'.mul ((cubic_deriv (u y)).comp y hu)).add
    (hv.mul (((slope_deriv (u y)).comp y hu).mul hu')) using 1
  unfold two
  simp only [Function.comp_apply,Pi.mul_apply]
  ring

theorem ends (hy : u y = -1 ∨ u y = 1) :
    wave v u y = 0 ∧ one v v₁ u u₁ y = 0 ∧ two v v₁ v₂ u u₁ u₂ y = 0 := by
  rcases hy with hu|hu <;>
    norm_num [wave,one,two,hu,cubic,slope,curve,knots,posPower,max_def]

theorem determinant (u v u₁ v₁ : ℝ → ℝ) (y : ℝ) :
    wave v u y * -(one (fun x => u x*v x) (fun x => u₁ x*v x+u x*v₁ x) u u₁ y) +
    wave (fun x => u x*v x) u y * one v v₁ u u₁ y =
      -(u₁ y) * (wave v u y)^2 := by
  unfold wave one
  ring

/-- Differentiate the raw chart identity U_n(p_*(T-Y)) = T-Y
on the actual band, retaining the scale and the orientation. -/
theorem inverse {P U : ℝ → ℝ} {d r ℓ T : ℝ}
    (hu : HasDerivAt U d (P y)) (hp : HasDerivAt P r y)
    (h : (U ∘ P) =ᶠ[𝓝 y] fun x => T-x)
    (hd : 997/1000 < d) (he : d < 1004/1000) (hl : 0 < ℓ) :
    HasDerivAt (fun x => (P x-c)/ℓ) (-1/(ℓ*d)) y ∧
    1000/(1004*ℓ) < 1/(ℓ*d) ∧ 1/(ℓ*d) < 1000/(997*ℓ) := by
  have hd0 : 0 < d := by linarith
  have hh : d*r = -1 := ((hu.comp y hp).congr_of_eventuallyEq h.symm).unique
    ((hasDerivAt_id' y).const_sub T)
  refine ⟨?_,?_,?_⟩
  · rw [show -1/(ℓ*d) = r/ℓ by field_simp; linarith]
    exact (hp.sub_const _).div_const _
  · rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_lt_mul_of_pos_left he hl]
  · rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_lt_mul_of_pos_left hd hl]

end Replay

#print axioms Replay.point
#print axioms Replay.momentum
#print axioms Replay.ends
#print axioms Replay.determinant
#print axioms Replay.inverse
end SixBirdsBH.Singularity.MatchedSource
