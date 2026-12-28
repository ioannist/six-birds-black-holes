import SixBirdsBH.Singularity.RetirementCone

noncomputable section
namespace SixBirdsBH.Singularity.Retirement
open scoped Topology
open Filter Set MeasureTheory
set_option maxHeartbeats 1100000

namespace Wide
open Real
variable {p : Frozen} {b r a u : ℝ} {w : Clock} (h : Wide p b)
variable {K : ℝ}
variable (hw : w.Fits) (hp : Priced p b) (ha : 0 ≤ a) (hk : a < p.k) (hs : MaxSlope K)

/-- Track data in the regular chart. At a centre crossing the
radial sign can be taken from either side. The two velocity
terms give the full Euclidean squared velocity in that chart. -/
structure Track (p : Frozen) (b a : ℝ) (w : Clock) (s t : ℝ) where
  U : ℝ → ℝ
  R : ℝ → ℝ
  e : ℝ → ℝ
  T : ℝ → ℝ
  v : ℝ → ℝ
  g : ℝ → ℝ
  E : ℝ → ℝ
  radius : ∀ x ∈ Icc s t, 0 ≤ R x
  future : ∀ x ∈ Icc s t, 0 < e x
  angular : ∀ x ∈ Icc s t, 0 ≤ g x
  causal : ∀ x ∈ Icc s t, v x ^ 2 / C p b a w (U x) (R x) + g x ≤ e x ^ 2
  time : ∀ x ∈ Icc s t, T x = e x/N p b a w (R x) (U x)-D p b a w (R x) (U x)*v x
  clock : ∀ x ∈ Icc s t, HasDerivAt U (T x - switch b (R x)*v x) x
  pair : ∀ x ∈ Icc s t, E x = N p b a w (R x) (U x)*e x
  euler : ∀ x ∈ Icc s t,
    let z := Z p b a w (R x) (U x) (v x) (e x)
    HasDerivAt E ((e x)^2*((1-switch b (R x)*z)*deriv (logN p b a w (R x)) (U x) +
        (1/2)*z*(z-switch b (R x))*deriv (logC p b a w (R x)) (U x))) x

def maxE (p : Frozen) (b a : ℝ) (w : Clock) (K E₀ U₀ : ℝ) :=
  E₀ * exp (budget p b a K*(w.q U₀+w.lam U₀))

include h hw hp ha hk hs
theorem velocity {s t : ℝ} (hst : s ≤ t) (γ : Track p b a w s t) :
    let E₁ := maxE p b a w K (γ.E s) (γ.U s)
    γ.U s ≤ γ.U t ∧ γ.E t ≤ E₁ ∧
    γ.v t ^ 2+γ.g t ≤ (E₁/floorN p b)^2 ∧
    |γ.T t| ≤ ((floorN p b)⁻¹ + ceilD p b)*(E₁/floorN p b) := by
  intro E₁
  have hc (x : ℝ) (hx : x ∈ Icc s t) := h.cone hw a
    (γ.radius x hx) (γ.future x hx) (γ.angular x hx) (γ.causal x hx) (γ.time x hx)
  obtain ⟨hu,he⟩ := h.energy hw hp ha hk hs hst (U:=γ.U)
    (z:=fun x => Z p b a w (γ.R x) (γ.U x) (γ.v x) (γ.e x))
    γ.radius γ.future (fun x hx => (hc x hx).1) γ.pair γ.euler
    (fun x hx => (γ.clock x hx).congr_deriv (hc x hx).2)
  have ht : t ∈ Icc s t := ⟨hst,le_rfl⟩
  have hh := h.lapse_bounds hw a (γ.radius t ht) (γ.U t)
  have hn := floor_positive p b
  have hv := late_geodesic_coordinate_velocity_bound hn hh.1
    (h.compact_range hw a (γ.radius t ht) (γ.U t)) hh.2 (γ.future t ht)
    (γ.pair t ht) (γ.time t ht) (γ.angular t ht) (γ.causal t ht)
  have hp₁ : 0 < γ.E t := by
    rw [γ.pair t ht]
    exact mul_pos (hn.trans_le hh.1) (γ.future t ht)
  have hd : γ.E t/floorN p b ≤ E₁/floorN p b := div_le_div_of_nonneg_right he hn.le
  exact ⟨hu,he,hv.1.trans (pow_le_pow_left₀ (div_pos hp₁ hn).le hd 2),
    hv.2.trans (mul_le_mul_of_nonneg_left hd
      (add_pos (inv_pos.mpr hn) (shift_positive p b)).le)⟩
end Wide

#print axioms Wide.velocity
end SixBirdsBH.Singularity.Retirement
