import SixBirdsBH.Replica.Gravitational.SoftClockOriginalCoordinates
import SixBirdsBH.Replica.Gravitational.SoftClockPairSpace

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.SoftClock
open Matrix Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix BigOperators Matrix.Norms.L2Operator
set_option maxHeartbeats 250000

abbrev Pair (D : ℕ) := Fin D × Fin D
variable {l a : ℝ} {D : ℕ}

def features (h : 0 < l) (ha : 0 < a) (t : ListOf D) (i : Pair D) :=
  pairVector h ha (oldZ l a t i.1) (oldZ l a t i.2)

theorem feature_variance (h : 0 < l) (ha : 0 < a) (t : ListOf D) (i : Pair D) :
    ‖features h ha t i‖ ^ 2 ≤ pairVariance l a :=
  pair_sq h ha _ _

theorem gram_meas (h : 0 < l) (ha : 0 < a) (i j : Pair D) :
    Measurable fun t : ListOf D => inner ℝ (features h ha t i) (features h ha t j) := by
  letI : SFinite (channelLaw l a) := by unfold channelLaw; infer_instance
  have hz : Measurable (oldZ (D := D) l a) := by
    unfold oldZ
    exact clipped_meas (b₀ := a) h (wallLaw l D) id measurable_id
  have hm (r : Fin D) : Measurable fun t : ListOf D => oldZ l a t r := by
    exact measurable_pi_iff.mp hz r
  have hh (r : Pair D) : Measurable (fun p : ListOf D × Channel =>
      feature l a (oldZ l a p.1 r.1) (oldZ l a p.1 r.2) p.2) :=
    feature_meas (u := fun t => oldZ l a t r.1) (v := fun t => oldZ l a t r.2)
      h ha (hm r.1) (hm r.2)
  have he := ((hh i).mul (hh j)).stronglyMeasurable.integral_prod_right'
    (ν := channelLaw l a)
  simp only [features,pair_inner]
  have hgoal := he.measurable
  dsimp only at hgoal
  exact hgoal

#print axioms feature_variance
#print axioms gram_meas
end SixBirdsBH.Replica.Gravitational.SoftClock
