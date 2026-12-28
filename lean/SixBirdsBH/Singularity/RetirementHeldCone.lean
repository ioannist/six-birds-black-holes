import SixBirdsBH.Singularity.RetirementHeldPrice

noncomputable section
namespace SixBirdsBH.Singularity.Retirement
open scoped Topology
open Filter Set MeasureTheory
set_option maxHeartbeats 1100000

namespace Held
open Real Wide
variable {p : Frozen} {b r a u K : ℝ} {w : Clock} (h : Wide p b)
variable (hw : w.Fits) (hp : Priced p b) (ha : 0 ≤ a) (hk : a < p.k) (hs : MaxSlope K)
variable {j : Core} {P : ℝ} (hj : j.Regular b) (hb : j.Bound b P)

def Z (j : Core) (p : Frozen) (b a : ℝ) (w : Clock) (r u v e : ℝ) :=
  v/(√(rad j p b a w u r)*e)

include h hw hb
theorem cone {e v T g : ℝ} (a d : ℝ) (hu : Ready w P u) (hr : 0 ≤ r)
    (he : 0 < e) (hg : 0 ≤ g)
    (hc : v^2/rad j p b a w u r + g ≤ e^2)
    (ht : T = e/lapse j p b a w r u - shift j p b a w d r u*v) :
    Z j p b a w r u v e ∈ Icc (-1:ℝ) 1 ∧
    T-switch d r*v = e*(1-switch d r*Z j p b a w r u v e)/lapse j p b a w r u := by
  have hh : 0 < rad j p b a w u r := lt_of_lt_of_le (by norm_num) (uniform h hw hb a hu hr).2.1
  have hl : 0 < light j p b a w u r := (positive _ _ _).1.trans_le (uniform h hw hb a hu hr).1
  have hs := Real.sqrt_pos_of_pos hh
  have hsq := Real.sq_sqrt hh.le
  constructor
  · have hx := (div_le_iff₀ hh).mp (show v^2/rad j p b a w u r ≤ e^2 by linarith)
    apply abs_le.mp
    rw [Z,abs_div,abs_of_pos (mul_pos hs he),div_le_one (mul_pos hs he)]
    apply (sq_le_sq₀ (abs_nonneg _) (mul_pos hs he).le).mp
    rw [sq_abs,mul_pow,hsq,mul_comm]
    exact hx
  rw [ht,lapse,shift,Z]
  field_simp
  <;> ring_nf
  <;> simp only [hsq]
  <;> ring


/-- Track data in the regular chart. At a centre crossing the
radial sign can be taken from either side. The two velocity
terms give the full Euclidean squared velocity in that chart. -/
structure Travel (j : Core) (p : Frozen) (b a : ℝ) (w : Clock) (d s t : ℝ) where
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
  causal : ∀ x ∈ Icc s t, v x ^ 2 / rad j p b a w (U x) (R x) + g x ≤ e x ^ 2
  time : ∀ x ∈ Icc s t, T x = e x/lapse j p b a w (R x) (U x)-shift j p b a w d (R x) (U x)*v x
  clock : ∀ x ∈ Icc s t, HasDerivAt U (T x - switch d (R x)*v x) x
  pair : ∀ x ∈ Icc s t, E x = lapse j p b a w (R x) (U x)*e x
  euler : ∀ x ∈ Icc s t,
    let z := Z j p b a w (R x) (U x) (v x) (e x)
    HasDerivAt E ((e x)^2*((1-switch d (R x)*z)*deriv (ln j p b a w (R x)) (U x) +
        (1/2)*z*(z-switch d (R x))*deriv (lc j p b a w (R x)) (U x))) x


end Held

#print axioms Held.cone
end SixBirdsBH.Singularity.Retirement
