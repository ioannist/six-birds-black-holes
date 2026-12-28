import SixBirdsBH.Limits.Hiddenness.CriticalMagnitude
import Mathlib.Analysis.SpecificLimits.Normed

/-! All-N scalar rates for the original clock-tagged hiddenness allowance.
The smoothing is rational with exponent Nat.div N 4. These scalar results
do not supply a source moment, purity tail, or design/mixing hypothesis. -/
noncomputable section
open Filter
open scoped Topology

namespace SixBirdsBH.Limits.Hiddenness.CriticalRates
open CriticalMagnitude

def eta (N : ℕ) : ℝ := (1/2 : ℝ)^(N/4)
def alphabetSize (j N : ℕ) : ℕ := (N+1)*(N*j+1)
def failureBill (B : ℝ) (N : ℕ) : ℝ :=
  2*((N : ℝ)+1)*B / ((2 : ℝ)^N*eta N)
def entropyBill (j N : ℕ) : ℝ := entropyAllowance (alphabetSize j N) (eta N)
def entropyEnvelope (j N : ℕ) : ℝ :=
  eta N*(2+Real.log (j : ℝ)+12*(((N/4 : ℕ) : ℝ)+1))

theorem quarter_bounds (N : ℕ) : 4*(N/4)≤N ∧ N<4*(N/4)+4 := by omega

theorem eta_pos (N : ℕ) : 0<eta N := by unfold eta; positivity

theorem eta_le_one (N : ℕ) : eta N≤1 := by
  exact pow_le_one₀ (by norm_num) (by norm_num)

theorem eta_le_half (N : ℕ) (hN : 4≤N) : eta N≤1/2 := by
  have hq : 1≤N/4 := by omega
  simpa only [eta,pow_one] using
    pow_le_pow_of_le_one (by norm_num : (0 : ℝ)≤1/2) (by norm_num : (1/2 : ℝ)≤1) hq

theorem quarter_tendsto : Tendsto (fun N : ℕ=>N/4) atTop atTop :=
  Nat.tendsto_div_const_atTop (by norm_num)

theorem eta_limit : Tendsto eta atTop (𝓝 0) :=
  (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ)≤1/2) (by norm_num : (1/2 : ℝ)<1)).comp quarter_tendsto

theorem alphabetSize_pos (j N : ℕ) : 0<alphabetSize j N := by
  unfold alphabetSize
  positivity

theorem failureBill_nonneg (B : ℝ) (hB : 0≤B) (N : ℕ) : 0≤failureBill B N := by
  unfold failureBill
  positivity [eta_pos N]

/-- Four-bit quotient blocks give the denominator 8^q for EVERY N,
including the three nonzero remainder classes. -/
theorem denominator_lower (N : ℕ) : (8 : ℝ)^(N/4)≤(2 : ℝ)^N*eta N := by
  have hp := pow_le_pow_right₀ (by norm_num : (1 : ℝ)≤2) (quarter_bounds N).1
  have he : (2 : ℝ)^(4*(N/4))*eta N=(8 : ℝ)^(N/4) := by
    unfold eta
    rw [pow_mul,← mul_pow]
    norm_num
  rw [← he]
  exact mul_le_mul_of_nonneg_right hp (eta_pos N).le

theorem failureBill_geometric (B : ℝ) (hB : 0≤B) (N : ℕ) :
    failureBill B N≤8*B*(((N/4 : ℕ) : ℝ)+1)*(1/8 : ℝ)^(N/4) := by
  have hN : (N : ℝ)+1≤4*(((N/4 : ℕ) : ℝ)+1) := by
    exact_mod_cast (show N+1≤4*(N/4+1) by omega)
  have hnum : 2*((N : ℝ)+1)*B≤8*B*(((N/4 : ℕ) : ℝ)+1) := by
    nlinarith
  calc
    failureBill B N≤2*((N : ℝ)+1)*B/(8 : ℝ)^(N/4) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (denominator_lower N)
    _≤(8*B*(((N/4 : ℕ) : ℝ)+1))/(8 : ℝ)^(N/4) :=
      div_le_div_of_nonneg_right hnum (by positivity)
    _=8*B*(((N/4 : ℕ) : ℝ)+1)*(1/8 : ℝ)^(N/4) := by
      simp only [div_eq_mul_inv,one_div,one_mul,inv_pow]

/-- log of the actual FULL clock-tagged finite alphabet, not only the
entropy coordinate and not an asymptotic replacement M. -/
theorem log_alphabet_le (j : ℕ) (hj : 1≤j) (N : ℕ) :
    Real.log (alphabetSize j N : ℝ)≤Real.log (j : ℝ)+2*(N : ℝ) := by
  have hjR : (1 : ℝ)≤j := by exact_mod_cast hj
  have hN : Real.log ((N : ℝ)+1)≤(N : ℝ) := by
    have h:=Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ)<(N : ℝ)+1)
    linarith
  have hprod : (N : ℝ)*(j : ℝ)+1≤(j : ℝ)*((N : ℝ)+1) := by nlinarith
  have hlast := Real.log_le_log (by positivity : (0 : ℝ)<(N : ℝ)*(j : ℝ)+1) hprod
  rw [Real.log_mul (by linarith : (j : ℝ)≠0) (by positivity : (N : ℝ)+1≠0)] at hlast
  unfold alphabetSize
  push_cast
  rw [Real.log_mul (by positivity : (N : ℝ)+1≠0)
    (by positivity : (N : ℝ)*(j : ℝ)+1≠0)]
  linarith

theorem log_eta (N : ℕ) : Real.log (eta N)=-((N/4 : ℕ) : ℝ)*Real.log 2 := by
  unfold eta
  rw [Real.log_pow,Real.log_div one_ne_zero (by norm_num : (2 : ℝ)≠0),Real.log_one]
  ring

theorem entropyBill_eq (j N : ℕ) :
    entropyBill j N=eta N*(2+Real.log (alphabetSize j N : ℝ)+
      ((N/4 : ℕ) : ℝ)*Real.log 2) := by
  unfold entropyBill entropyAllowance
  rw [Real.log_div (by exact_mod_cast Nat.ne_of_gt (alphabetSize_pos j N))
    (ne_of_gt (eta_pos N)),log_eta]
  ring

theorem entropyBill_nonneg (j N : ℕ) : 0≤entropyBill j N := by
  have hM : (1 : ℝ)≤(alphabetSize j N : ℝ) := by
    exact_mod_cast (show 1≤alphabetSize j N from alphabetSize_pos j N)
  have hratio : (1 : ℝ)≤(alphabetSize j N : ℝ)/eta N := by
    apply (le_div_iff₀ (eta_pos N)).mpr
    simpa only [one_mul] using (eta_le_one N).trans hM
  have hlog:=Real.log_nonneg hratio
  unfold entropyBill entropyAllowance
  positivity [eta_pos N]

theorem entropyBill_geometric (j : ℕ) (hj : 1≤j) (N : ℕ) :
    entropyBill j N≤eta N*(2+Real.log (j : ℝ)+12*(((N/4 : ℕ) : ℝ)+1)) := by
  have hN : (N : ℝ)≤4*(((N/4 : ℕ) : ℝ)+1) := by
    exact_mod_cast (show N≤4*(N/4+1) by omega)
  have hl2 : Real.log (2 : ℝ)≤1 := by
    have h:=Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ)<2)
    linarith
  have hq : (0 : ℝ)≤((N/4 : ℕ) : ℝ) := by positivity
  have hqlog := mul_le_mul_of_nonneg_left hl2 hq
  rw [entropyBill_eq]
  apply mul_le_mul_of_nonneg_left _ (eta_pos N).le
  have hm:=log_alphabet_le j hj N
  nlinarith

private theorem linear_geometric_limit (r : ℝ) (hr : 0≤r) (hr1 : r<1) :
    Tendsto (fun q : ℕ=>((q : ℝ)+1)*r^q) atTop (𝓝 0) := by
  have h := (tendsto_self_mul_const_pow_of_lt_one hr hr1).add
    (tendsto_pow_atTop_nhds_zero_of_lt_one hr hr1)
  simpa only [add_mul,one_mul,add_zero] using h

theorem failureEnvelope_limit (B : ℝ) :
    Tendsto (fun N : ℕ=>8*B*(((N/4 : ℕ) : ℝ)+1)*(1/8 : ℝ)^(N/4)) atTop (𝓝 0) := by
  have h := ((linear_geometric_limit (1/8) (by norm_num) (by norm_num)).const_mul
    (8*B)).comp quarter_tendsto
  simpa only [mul_assoc,mul_zero] using h

theorem entropyEnvelope_limit (j : ℕ) : Tendsto (entropyEnvelope j) atTop (𝓝 0) := by
  have hp : Tendsto (fun q : ℕ=>(1/2 : ℝ)^q) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hl:=linear_geometric_limit (1/2) (by norm_num) (by norm_num)
  have hs:=(hp.const_mul (2+Real.log (j : ℝ))).add (hl.const_mul 12)
  simp only [mul_zero,add_zero] at hs
  have hb : Tendsto (fun q : ℕ=>(1/2 : ℝ)^q*
      (2+Real.log (j : ℝ)+12*((q : ℝ)+1))) atTop (𝓝 0) := by
    convert hs using 1
    funext q
    ring
  exact hb.comp quarter_tendsto

theorem failureBill_limit (B : ℝ) (hB : 0≤B) :
    Tendsto (failureBill B) atTop (𝓝 0) := by
  exact squeeze_zero' (Eventually.of_forall (failureBill_nonneg B hB))
    (Eventually.of_forall (failureBill_geometric B hB)) (failureEnvelope_limit B)

theorem entropyBill_limit (j : ℕ) (hj : 1≤j) :
    Tendsto (entropyBill j) atTop (𝓝 0) := by
  exact squeeze_zero' (Eventually.of_forall (entropyBill_nonneg j))
    (Eventually.of_forall (entropyBill_geometric j hj)) (entropyEnvelope_limit j)

#print axioms quarter_bounds
#print axioms eta_pos
#print axioms eta_le_one
#print axioms eta_le_half
#print axioms quarter_tendsto
#print axioms eta_limit
#print axioms alphabetSize_pos
#print axioms failureBill_nonneg
#print axioms denominator_lower
#print axioms failureBill_geometric
#print axioms log_alphabet_le
#print axioms log_eta
#print axioms entropyBill_eq
#print axioms entropyBill_nonneg
#print axioms entropyBill_geometric
#print axioms failureEnvelope_limit
#print axioms entropyEnvelope_limit
#print axioms failureBill_limit
#print axioms entropyBill_limit

end SixBirdsBH.Limits.Hiddenness.CriticalRates
