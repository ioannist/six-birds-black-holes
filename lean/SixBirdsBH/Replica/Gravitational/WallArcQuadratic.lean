import SixBirdsBH.Replica.Gravitational.WallArcLipschitz

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.WallInverse
open Filter MeasureTheory MeasureTheory.Measure Set Real
open scoped ENNReal Topology Interval
set_option maxHeartbeats 650000

variable {a x y t : ℝ} {f f' g : ℝ → ℝ}

variable {b K : ℝ}

def weightedDerivative (f : ℝ → ℝ) :=
  mean (fun t => 1-t) (deriv (deriv f))

theorem chord_diff (hf : ContDiff ℝ 2 f) (x u : ℝ) :
    HasDerivAt (chord f x) (weightedDerivative f u x) u := by
  have he : ContDiff ℝ 1 (deriv f) := (show ContDiff ℝ (1+1) f by simpa using hf).deriv'
  have hg := mean_diff (p := fun _ => 1) continuous_const he u x
  rw [show chord f x = fun z => chord f z x by
    funext z;exact chord_symm (first hf) _ _]
  simpa only [mean,chord,weightedDerivative,one_mul] using hg

theorem square_chord (hf : ContDiff ℝ 2 f) (hk : 0 ≤ K) (hp : Lip b K (deriv (deriv f))) :
    square b K (chord f) := by
  have he : ContDiff ℝ 1 (deriv f) := (show ContDiff ℝ (1+1) f by simpa using hf).deriv'
  intro x hx y hy
  refine lip_diff (f' := fun u => weightedDerivative f u x - weightedDerivative f u y)
    (fun u => (chord_diff hf x u).sub (chord_diff hf y u)) ?_
  intro u hu
  exact mean_lip (p := fun t => 1-t) (by fun_prop)
    (fun t ht => by rw [abs_of_nonneg (sub_nonneg.mpr ht.2)];exact sub_le_self _ ht.1.le)
    (he.continuous_deriv le_rfl) hk hp u hu x hx y hy

theorem chord_price (hf : ContDiff ℝ 3 f) (b : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ square b K (chord f) := by
  have h₁ : ContDiff ℝ (1+1+1) f := by simpa using hf
  obtain ⟨K,hk,hp⟩ := lip_of_smooth b h₁.deriv'.deriv'
  exact ⟨K,hk,square_chord (hf.of_le (by norm_num)) hk hp⟩

#print axioms weightedDerivative
#print axioms chord_diff
#print axioms square_chord
#print axioms chord_price
end SixBirdsBH.Replica.Gravitational.WallInverse
