import SixBirdsBH.Replica.Gravitational.WallDriftReturn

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


variable {b₀ : ℝ} (hb₀ : 0 < b₀) (m : ℕ)

variable {P Q : ℕ → ℝ} {R T : ℝ}

open Metric
variable {B L : ℝ} (hB : 0 < B) (hL : 0 ≤ L) {e : ℕ → ℝ}


variable {S U : Type} [MetricSpace S] [MeasurableSpace S] [BorelSpace S]
  [MetricSpace U] [MeasurableSpace U] [BorelSpace U]


def diskArea (r : ℝ) := 2*π*(cosh r - 1)

theorem diskArea_pos (h : 0 < R) : 0 < diskArea R :=
  mul_pos (by positivity) (sub_pos.mpr (one_lt_cosh.mpr h.ne'))

/-- Intrinsic data used of the complete hyperbolic surface. The two
metrics and areas are those of the quotient and its universal cover.
A lift nearest a given observer can be chosen separately for each
marked primitive geodesic. No count or determinant bound is a field. -/
structure Funnel (S U : Type) [MetricSpace S] [MeasurableSpace S]
    [MetricSpace U] [MeasurableSpace U] (B L : ℝ) (e : ℕ → ℝ) where
  surface : Measure S
  plane : Measure U
  plane_ball : ∀ p : U, ∀ r : ℝ, 0 < r → plane (ball p r) = ENNReal.ofReal (diskArea r)
  collar : Set S
  region : MeasurableSet collar
  collar_area : surface collar = ENNReal.ofReal (2*π + L*sinh (B/8))
  point : ℕ → S
  tube : ∀ i, ball (point i) (B/8) ⊆ collar
  embedded : (∀ i, B ≤ e i) → ∀ i,
    surface (ball (point i) (B/8)) = ENNReal.ofReal (diskArea (B/8))
  base : S → U
  axis : S → ℕ → U
  nearest : ∀ p i, dist (base p) (axis p i) = dist p (point i)
  deck : Set (U ≃ᵢ U)
  move : S → ℕ → U ≃ᵢ U
  lift_deck : ∀ p i, move p i ∈ deck
  translation : ∀ p i, dist (axis p i) (move p i (axis p i)) = e i
  distinct : ∀ p, Function.Injective (move p)
  primitive : ∀ g ∈ deck, ∀ h ∈ deck, g ≠ h → ∀ y, ∃ i, e i ≤ dist (g y) (h y)

namespace Funnel

variable (q : Funnel S U B L e)
def orbit (p : S) (i : ℕ) := q.move p i (q.base p)

theorem travel (p : S) (i : ℕ) :
    dist (q.orbit p i) (q.base p) ≤ e i + 2*dist p (q.point i) := by
  rw [dist_comm,orbit]
  refine (dist_triangle (q.base p) (q.axis p i) _).trans
    ((add_le_add le_rfl (dist_triangle _ (q.move p i (q.axis p i)) _)).trans ?_)
  rw [q.translation,(q.move p i).isometry.dist_eq,dist_comm (q.axis p i),q.nearest]
  linarith

theorem separate (he : ∀ i, B ≤ e i) (p : S) {i j : ℕ} (h : i ≠ j) :
    B ≤ dist (q.orbit p i) (q.orbit p j) := by
  obtain ⟨k,hk⟩ := q.primitive _ (q.lift_deck p i) _ (q.lift_deck p j)
    (fun h' => h (q.distinct p h')) (q.base p)
  exact (he k).trans hk
end Funnel

#print axioms diskArea
#print axioms diskArea_pos
#print axioms Funnel
#print axioms Funnel.orbit
#print axioms Funnel.travel
#print axioms Funnel.separate
end SixBirdsBH.Replica.Gravitational.WallInverse
