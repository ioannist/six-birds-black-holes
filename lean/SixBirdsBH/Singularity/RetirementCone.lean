import SixBirdsBH.Singularity.RetirementEuler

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

def Z (p : Frozen) (b a : ℝ) (w : Clock) (r u v e : ℝ) :=
  v/(√(C p b a w u r)*e)

include h hw
theorem cone {e v T g : ℝ} (a : ℝ) (hr : 0 ≤ r)
    (he : 0 < e) (hg : 0 ≤ g)
    (hc : v^2/C p b a w u r + g ≤ e^2)
    (ht : T = e/N p b a w r u - D p b a w r u*v) :
    Z p b a w r u v e ∈ Icc (-1:ℝ) 1 ∧
    T-switch b r*v = e*(1-switch b r*Z p b a w r u v e)/N p b a w r u := by
  have hh : 0 < C p b a w u r := (h.compact_range hw a hr u).1
  have hb : 0 < B p b a w u r := Real.exp_pos _
  have hs := Real.sqrt_pos_of_pos hh
  have hsq := Real.sq_sqrt hh.le
  constructor
  · have hx := (div_le_iff₀ hh).mp (show v^2/C p b a w u r ≤ e^2 by linarith)
    apply abs_le.mp
    rw [Z,abs_div,abs_of_pos (mul_pos hs he),div_le_one (mul_pos hs he)]
    apply (sq_le_sq₀ (abs_nonneg _) (mul_pos hs he).le).mp
    rw [sq_abs,mul_pow,hsq,mul_comm]
    exact hx
  rw [ht,N,D,Z]
  field_simp
  <;> ring_nf
  <;> simp only [hsq]
  <;> ring
end Wide

#print axioms Wide.cone
end SixBirdsBH.Singularity.Retirement
