import SixBirdsBH.Singularity.NativeWedgeDrift
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! A common cutoff for the high arm. Its length is only half the
logarithmic scale. No bound independent of scale on the polylogarithmic
factor multiplying the stress is needed. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace SixBirdsBH.Singularity.HighCap
set_option maxHeartbeats 1300000


def price (C n x : ℝ) := C * (|Real.log x| ^ n * Real.sqrt x)

theorem vanishes (C n : ℝ) : Tendsto (price C n) (𝓝[>] 0) (𝓝 0) := by
  have h := (isLittleO_abs_log_rpow_rpow_nhdsGT_zero n
    (by norm_num : -(1/2:ℝ) < 0)).tendsto_div_nhds_zero
  have he := h.const_mul C
  rw [mul_zero] at he
  refine he.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hp : 0 < (x : ℝ) := hx
  change C * (|Real.log x| ^ n / x ^ (-(1/2:ℝ))) = _
  rw [Real.rpow_neg hp.le,div_inv_eq_mul,← Real.sqrt_eq_rpow]
  rfl

def bound (B s : ℝ) := (2*B + 1)/s

/-- All tests are in the same variable. I is a lower duration
constant, K the affine lower constant, c the forcing lower constant. -/
def Ready (B s c I K η x : ℝ) : Prop :=
  0 < x ∧ 0 ≤ η ∧ η ≤ 1/4 ∧ Real.sqrt x ≤ I ∧
  η + η * bound B s ≤ c/32 ∧
  (2*B+c)*Real.sqrt x ≤ (c/16)*I ∧
  η ≤ (c/8)/2 ∧ 2*η*B ≤ (c/8)*K/4

theorem uniform {B s c I K C : ℝ} (n : ℝ) (hc : 0 < c) (hi : 0 < I)
    (hk : 0 < K) (hC : 0 ≤ C) :
    ∀ᶠ x in 𝓝[>] (0:ℝ), Ready B s c I K (price C n x) x := by
  have h := vanishes C n
  have ht : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by
    simpa using (Real.continuous_sqrt.continuousWithinAt
      (x := (0:ℝ)) (s := Ioi 0)).tendsto
  have ha := h.add (h.mul_const (bound B s))
  have hb := ht.const_mul (2*B+c)
  have hd := (h.const_mul 2).mul_const B
  simp only [zero_mul,add_zero,mul_zero] at ha hb hd
  filter_upwards [self_mem_nhdsWithin,
    h.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4)), ht.eventually (gt_mem_nhds hi),
    ha.eventually (gt_mem_nhds (by positivity : 0 < c/32)),
    hb.eventually (gt_mem_nhds (by positivity : 0 < (c/16)*I)),
    h.eventually (gt_mem_nhds (by positivity : 0 < (c/8)/2)),
    hd.eventually (gt_mem_nhds (by positivity : 0 < (c/8)*K/4))]
    with x hx h1 h2 h3 h4 h5 h6
  exact ⟨hx,by unfold price; positivity,le_of_lt h1,le_of_lt h2,le_of_lt h3,
    le_of_lt h4,le_of_lt h5,le_of_lt h6⟩

theorem negative {B s c I K η x T ε v : ℝ}
    (hc : 0 < c) (h : Ready B s c I K η x)
    (he : 0 ≤ ε) (he' : ε ≤ η) (ht : ε*T ≤ η) (hd : 4*(I/Real.sqrt x) ≤ Real.exp T)
    (hv : v ≤ -(c / (2 + (1+ε))) + (η + η * bound B s) / (1-ε) +
      (2*B + c / (2 + (1+ε)) / 2) / ((Real.exp ((1-ε) * T) - 1) / (1-ε))) :
    v ≤ -(c/8) := by
  rcases h with ⟨hx,_,heta,hs,hr,hb',_,_⟩
  have hp := Real.sqrt_pos.2 hx
  have hu : 1 ≤ I / Real.sqrt x := (one_le_div hp).2 hs
  have hl := NativeWedge.scale he (he'.trans heta) (by linarith : ε*T ≤ 1/2) hu hd
  have ha : c/4 ≤ c / (2 + (1+ε)) := (le_div_iff₀ (by linarith : 0 < 2+(1+ε))).2
    (by nlinarith [mul_le_mul_of_nonneg_left (he'.trans heta) hc.le])
  have ha' : c / (2 + (1+ε)) / 2 ≤ c := by
    rw [div_div,div_le_iff₀ (by positivity)]
    nlinarith
  have hg : (η + η * bound B s) / (1-ε) ≤ c/16 := by
    rw [div_le_iff₀ (by linarith : 0 < 1-ε)]
    nlinarith [mul_le_mul_of_nonneg_left (he'.trans heta) hc.le]
  have hw : (2*B + c / (2 + (1+ε)) / 2) / ((Real.exp ((1-ε) * T) - 1) / (1-ε)) ≤ c/16 := by
    apply (div_le_iff₀ (lt_of_lt_of_le zero_lt_one (hu.trans hl))).mpr
    apply le_trans (b := (c/16)*(I / Real.sqrt x)) _ (mul_le_mul_of_nonneg_left hl (by positivity))
    rw [← mul_div_assoc,le_div_iff₀ hp]
    exact (mul_le_mul_of_nonneg_right (by linarith : 2*B+c/(2+(1+ε))/2 ≤ 2*B+c) hp.le).trans hb'
  linarith

#print axioms vanishes
#print axioms uniform
#print axioms negative
end SixBirdsBH.Singularity.HighCap
