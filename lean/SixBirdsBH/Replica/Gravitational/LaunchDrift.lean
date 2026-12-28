import SixBirdsBH.Replica.Gravitational.LaunchPrices

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.Launch
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Access
open SixBirdsBH.Replica.Gravitational.LogicalEmission NativePurityCone
open SixBirdsBH.Limits.NativeWordSource SixBirdsBH.Limits.NativeMomentNorms
open Filter Set
open scoped Matrix Kronecker Topology
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1300000
variable {N : ℕ} {ε : ℝ}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Comparison with an actual unitary orbit. The inhomogeneous
part consists of *two* omitted edges, not a population law.
The old age is measured since its own reference activation. -/
theorem drift {T a c g : ℝ} (hT : 0 ≤ T) (ha : 0 < a) (hc : 0 ≤ c)
    (Y old new : ℝ → E)
    (h : ∀ t ∈ Icc 0 T, HasDerivAt Y (old t + new t) t)
    (ho : ∀ t ∈ Ico 0 T, ‖old t‖ ≤ c/(a+t)^2)
    (hn : ∀ t ∈ Ico 0 T, ‖new t‖ ≤ g) :
    ‖Y T - Y 0‖ ≤ c/a + g*T := by
  let B (t : ℝ) := c/a - c/(a+t) + g*t
  have hd (t) (ht : t ∈ Icc 0 T) : HasDerivAt B (c/(a+t)^2 + g) t := by
    have hu : 0 < a+t := add_pos_of_pos_of_nonneg ha ht.1
    have r := ((hasDerivAt_const t (c:=c/a)).sub
      ((hasDerivAt_const t (c:=c)).div ((hasDerivAt_id' t).const_add a) hu.ne')).add
      ((hasDerivAt_id' t).const_mul g)
    convert r using 1
    ring
  have he := image_norm_le_of_norm_deriv_right_le_deriv_boundary'
    (a:=0) (b:=T) (f:=fun t => Y t - Y 0) (f':=fun t => old t + new t)
    (B:=B) (B':=fun t => c/(a+t)^2+g)
    (fun t ht => ((h t ht).sub_const _).continuousAt.continuousWithinAt)
    (fun t ht => ((h t (Ico_subset_Icc_self ht)).sub_const _).hasDerivWithinAt)
    (by simp [B])
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (fun t ht => (norm_add_le _ _).trans (add_le_add (ho t ht) (hn t ht)))
    (x:=T) ⟨hT,le_rfl⟩
  exact he.trans (add_le_add_left (sub_le_self _ (by positivity)) _)

namespace Design
variable (d : Design N ε)

/-- The three local prices come from the endpoint error and
the two actual edge rows of the isolated comparison in the
interaction picture. The local drift starts from the true ideal
state, not from an assumed reset of the physical run. -/
theorem segment (i : ℕ) {u : ℝ} (hu : d.Permitted i u)
    (Y old new : ℝ → E) (ξ : E)
    (h : ∀ t ∈ Icc 0 u, HasDerivAt Y (old t + new t) t)
    (ho : ∀ t ∈ Ico 0 u, ‖old t‖ ≤ d.bill i / (d.age i+t)^2)
    (hn : ∀ t ∈ Ico 0 u, ‖new t‖ ≤ d.forward i)
    (he : ‖ξ - Y u‖ ≤ d.emit i u) :
    ‖ξ - Y 0‖ ≤ 3*d.share := by
  have ht := d.aged i
  have hc := drift (by linarith [hu.1,d.length i] : 0 ≤ u) ht.1 ht.2.1 Y old new h ho hn
  calc ‖ξ - Y 0‖
    _ ≤ ‖ξ - Y u‖ + ‖Y u - Y 0‖ := by simpa only [dist_eq_norm] using dist_triangle ξ (Y u) (Y 0)
    _ ≤ 3*d.share := by linarith [d.three i hu]
end Design

#print axioms drift
#print axioms Design.segment
end SixBirdsBH.Replica.Gravitational.Launch
