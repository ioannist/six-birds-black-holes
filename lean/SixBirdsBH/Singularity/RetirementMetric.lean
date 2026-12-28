import SixBirdsBH.Singularity.RetirementCompact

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

def N (p : Frozen) (b a : ℝ) (w : Clock) (r u : ℝ) :=
  B p b a w u r * √(C p b a w u r)
def D (p : Frozen) (b a : ℝ) (w : Clock) (r u : ℝ) :=
  switch b r * ((B p b a w u r * C p b a w u r)⁻¹-1)
def logN (p : Frozen) (b a : ℝ) (w : Clock) (r u : ℝ) := log (N p b a w r u)
def floorN (p : Frozen) (b : ℝ) := floorB p b/2
def ceilD (p : Frozen) (b : ℝ) := (3/4*floorB p b)⁻¹+1

theorem floor_positive (p : Frozen) (b : ℝ) : 0 < floorN p b :=
  half_pos (exp_pos _)
theorem shift_positive (p : Frozen) (b : ℝ) : 0 < ceilD p b :=
  add_pos (inv_pos.mpr (mul_pos (by norm_num) (exp_pos _))) zero_lt_one

include h hw
theorem lapse_bounds (a : ℝ) (hr : 0 ≤ r) (u : ℝ) :
    floorN p b ≤ N p b a w r u ∧ |D p b a w r u| ≤ ceilD p b := by
  obtain ⟨hl,hc,he⟩ := h.basic a hw u hr
  have hb : 0 < floorB p b := exp_pos _
  have hn := mul_pos (by norm_num : (0:ℝ) < 3/4) hb
  have hs : 1/2 ≤ √(C p b a w u r) :=
    (le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  refine ⟨?_,?_⟩
  · rw [floorN,div_eq_mul_one_div]
    exact mul_le_mul hl hs (by norm_num) (hb.trans_le hl).le
  rw [D,abs_mul,abs_of_nonneg (range b r).1]
  refine (mul_le_of_le_one_left (abs_nonneg _) (range b r).2).trans ((abs_sub _ _).trans ?_)
  rw [abs_of_pos (inv_pos.mpr (hn.trans_le he)),abs_one]
  exact add_le_add_left (inv_anti₀ hn he) _

theorem logN_split (a : ℝ) (hr : 0 ≤ r) :
    logN p b a w r = fun u => logB p b a w r u + logC p b a w r u/2 := by
  funext u
  have ht := (h.compact_range hw a hr u).1
  have hb : 0 < B p b a w u r := Real.exp_pos _
  unfold compact at ht
  rw [logN,N,log_mul hb.ne' (sqrt_pos_of_pos ht).ne',Real.log_sqrt ht.le]
  rfl
end Wide

#print axioms Wide.floor_positive
#print axioms Wide.shift_positive
#print axioms Wide.lapse_bounds
#print axioms Wide.logN_split
end SixBirdsBH.Singularity.Retirement
