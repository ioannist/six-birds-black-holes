import SixBirdsBH.Limits.Hiddenness.HaarPurityConcentration
import Mathlib.Data.Nat.Log
/-! Width, concentration and the full two-catalogue union for the native iid
source. N is the number of wires, ell the number of purifying reference wires. -/
noncomputable section
namespace SixBirdsBH.Limits.Hiddenness.CatalogueWindowBudget
open NativeBinReturn NativeWindowReturn HaarPurityConcentration SixBirdsBH.Evaporation

/-- At every far cut, including either endpoint and either reference size,
the square of the smaller Schmidt dimension pays the factor 4^w. -/
theorem far_dimension {N ell w : ℕ} (c : EvaporationClock N) (hf : FarCut N ell w c) :
    ((2:ℝ)^tropicalCeiling N ell c.val)^2 * 4^w ≤ (2:ℝ)^N * 2^ell := by
  have ht : c.val ≤ N := by have := c.isLt; omega
  have he : tropicalCeiling N ell c.val * 2 + 2*w ≤ N+ell := by
    unfold tropicalCeiling; rcases hf with h|h <;> omega
  have bd := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) he
  simpa only [pow_add, pow_mul, show (2:ℝ)^2=4 by norm_num] using bd

/-- Integer ceiling of log base 2 supplies N² in the fourth power base. -/
theorem window_scale (N c : ℕ) : (N:ℝ)^2 * 4^c ≤ (4:ℝ)^(Nat.clog 2 N + c) := by
  have h : (N:ℝ) ≤ (2:ℝ)^Nat.clog 2 N := by exact_mod_cast Nat.le_pow_clog (by decide : 1<2) N
  rw [pow_add]
  gcongr
  calc
    _ ≤ ((2:ℝ)^Nat.clog 2 N)^2 := pow_le_pow_left₀ (by positivity) h 2
    _ = _ := by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num

def delta (j : ℕ) : ℝ := (2:ℝ)^(1/(4*(j:ℝ))) - 1
def C₁ : ℝ := 2/(9*Real.pi^3)

def offset (r : ℝ) (j : ℕ) := ⌈Real.logb 4 (max 1 (max (64*r/(C₁*(delta j)^2)) (4/delta j)))⌉₊

theorem offset_budget (r : ℝ) (j : ℕ) :
    64*r/(C₁*(delta j)^2) ≤ (4:ℝ)^offset r j ∧ 4/delta j ≤ (4:ℝ)^offset r j := by
  let A := max 1 (max (64*r/(C₁*(delta j)^2)) (4/delta j))
  have hA : 0 < A := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have he := Real.rpow_le_rpow_of_exponent_le (by norm_num : 1 ≤ (4:ℝ))
    (Nat.le_ceil (Real.logb 4 A))
  rw [Real.rpow_logb (by norm_num) (by norm_num) hA, Real.rpow_natCast] at he
  exact ⟨(le_trans (le_max_left _ _) (le_max_right _ _)).trans he,
    (le_trans (le_max_right _ _) (le_max_right _ _)).trans he⟩

theorem delta_bounds (j : ℕ) (hj : 0 < j) : 0 < delta j ∧ delta j ≤ binDelta j := by
  have hp : (0:ℝ) < j := by exact_mod_cast hj
  constructor
  · exact sub_pos.mpr (Real.one_lt_rpow (by norm_num) (by positivity))
  · apply sub_le_sub_right
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    unfold binMargin
    gcongr
    linarith

/-- The order-2N Haar contribution after dividing by the deviation radius
to its full power. This uses the same window and constant as the written proof. -/
theorem far_haar_markov {N ell j : ℕ} (hN : 0 < N) (hj : 0 < j) (rMax : ℝ)
    (hr : (2:ℝ)^ell ≤ rMax) (c : EvaporationClock N)
    (hf : FarCut N ell (Nat.clog 2 N + offset rMax j) c) :
    let d := (2:ℝ)^tropicalCeiling N ell c.val
    let D := (2:ℝ)^N
    4*(16*N/(C₁*D))^N / (delta j/(2*d))^(2*N) ≤ 4*(1/(N:ℝ))^N := by
  dsimp only
  let d := (2:ℝ)^tropicalCeiling N ell c.val
  let D := (2:ℝ)^N
  let δ := delta j
  let B := (4:ℝ)^(Nat.clog 2 N + offset rMax j)
  have hδ : 0 < δ := (delta_bounds j hj).1
  have hC : 0 < C₁ := by unfold C₁; positivity
  have hD : 0 < D := by dsimp [D]; positivity
  have hd : 0 < d := by dsimp [d]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have hNR : (0:ℝ) < N := by exact_mod_cast hN
  have h1 : d^2 * B ≤ D*rMax := (far_dimension c hf).trans (mul_le_mul_of_nonneg_left hr hD.le)
  have h2 : (N:ℝ)^2*(64*rMax/(C₁*δ^2)) ≤ B :=
    (mul_le_mul_of_nonneg_left (offset_budget rMax j).1 (sq_nonneg _)).trans (window_scale _ _)
  have hrp : 0 < rMax := lt_of_lt_of_le (by positivity) hr
  have h3 := mul_le_mul h1 h2 (by positivity : 0 ≤ (N:ℝ)^2*(64*rMax/(C₁*δ^2))) (by positivity : 0 ≤ D*rMax)
  have small : (16*N/(C₁*D))/(δ/(2*d))^2 ≤ 1/(N:ℝ) := by
    field_simp [hC.ne',hδ.ne',hd.ne',hD.ne',hNR.ne'] at h3 ⊢
    apply le_of_not_gt
    intro hn
    nlinarith [mul_pos (sub_pos.mpr hn) (mul_pos hB hrp)]
  change 4*(16*N/(C₁*D))^N / (δ/(2*d))^(2*N) ≤ _
  rw [pow_mul, mul_div_assoc, ← div_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) small N) (by norm_num)

/-- The actual mean lies on the correct side of the stronger quarter-bin
threshold. The bound also covers the critical case a=br without division by
either excess from the cut centre. -/
theorem mean_within_margin {a b r δ : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hr : 1 ≤ r)
    (hD : 1 < a*b) (hsmall : (min a (b*r))^2/(a*b*r) ≤ δ/2) :
    NativeMomentPurity.invariantPurity a b r + δ/(2*min a (b*r)) ≤
      (1+δ)/min a (b*r) := by
  let d := min a (b*r)
  have ha0 : 0 < a := lt_of_lt_of_le zero_lt_one ha
  have hb0 : 0 < b := lt_of_lt_of_le zero_lt_one hb
  have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have hd : 0 < d := lt_min ha0 (mul_pos hb0 hr0)
  have hm := (NativeMomentPurity.invariantPurity_excess_bounds a b r ha hb hr hD).2
  have hex : d*(1/a+1/(b*r)) = 1+d^2/(a*b*r) := by
    rcases le_total a (b*r) with hh|hh
    · dsimp [d]; rw [min_eq_left hh]; field_simp <;> ring
    · dsimp [d]; rw [min_eq_right hh]; field_simp <;> ring
  change _ + δ/(2*d) ≤ (1+δ)/d
  apply (le_div_iff₀ hd).mpr
  rw [add_mul, show δ/(2*d)*d=δ/2 by field_simp]
  have h := mul_le_mul_of_nonneg_left (show NativeMomentPurity.invariantPurity a b r ≤
      1/a+1/(b*r) by linarith) hd.le
  rw [hex] at h
  change d^2/(a*b*r) ≤ δ/2 at hsmall
  linarith [mul_comm d (NativeMomentPurity.invariantPurity a b r)]

/-- Direct substitution of the physical cut and the diary rank. -/
theorem far_mean_threshold {N ell j : ℕ} (hN : 0 < N) (hj : 0 < j) (rMax : ℝ)
    (c : EvaporationClock N) (hf : FarCut N ell (Nat.clog 2 N + offset rMax j) c) :
    let a := (2:ℝ)^c.val
    let b := (2:ℝ)^(N-c.val)
    let r := (2:ℝ)^ell
    let d := (2:ℝ)^tropicalCeiling N ell c.val
    NativeMomentPurity.invariantPurity a b r + delta j/(2*d) ≤ (1+delta j)/d := by
  have ht : c.val ≤ N := by have := c.isLt; omega
  let a := (2:ℝ)^c.val
  let b := (2:ℝ)^(N-c.val)
  let r := (2:ℝ)^ell
  let d := (2:ℝ)^tropicalCeiling N ell c.val
  let B := (4:ℝ)^(Nat.clog 2 N + offset rMax j)
  have hb : a*b = (2:ℝ)^N := by dsimp [a,b]; rw [← pow_add]; congr 1; omega
  have hd : d = min a (b*r) := by
    dsimp [a,b,d,r,tropicalCeiling]
    rw [← pow_add]
    rcases le_total c.val (N-c.val+ell) with he|he
    · rw [min_eq_left he, min_eq_left (pow_le_pow_right₀ (by norm_num) he)]
    · rw [min_eq_right he, min_eq_right (pow_le_pow_right₀ (by norm_num) he)]
  have hδ := (delta_bounds j hj).1
  have hB : 4/delta j ≤ B := (offset_budget rMax j).2.trans
    (pow_le_pow_right₀ (by norm_num) (Nat.le_add_left _ _))
  have hs : d^2 * B ≤ a*b*r := by rw [hb]; exact far_dimension c hf
  have hab : 0 < a*b*r := by dsimp [a,b,r]; positivity
  change NativeMomentPurity.invariantPurity a b r + delta j/(2*d) ≤ (1+delta j)/d
  rw [hd]
  apply mean_within_margin (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num))
    (one_le_pow₀ (by norm_num)) (by rw [hb]; exact one_lt_pow₀ (by norm_num) hN.ne')
  rw [← hd, div_le_iff₀ hab]
  have hb' := (div_le_iff₀ hδ).mp hB
  have hh := mul_le_mul_of_nonneg_left hb' (sq_nonneg d)
  have ht' := mul_le_mul_of_nonneg_right hs hδ.le
  nlinarith [sq_nonneg d]

/-- Divide both error terms by the same radius to pay the requested
classical or quantum per-cell inequality at the original design length. -/
theorem far_cell {N ell j L : ℕ} (hN : 0 < N) (hj : 0 < j) (rMax : ℝ)
    (hr : (2:ℝ)^ell ≤ rMax) (c : EvaporationClock N)
    (hf : FarCut N ell (Nat.clog 2 N + offset rMax j) c)
    {γ M : ℝ} (hγ : 0 < γ)
    (hm : M ≤ 2*(N.factorial:ℝ)*(192/(2:ℝ)^N)^N)
    (hL : let D := (2:ℝ)^N
          let η := (1 / (2:ℝ)^(4*N)) * (delta j / (4*D^2))^(2*N)
          ⌈(4 * ((N * (N+2) : ℕ) : ℝ)^2 / γ) * Real.log (1/η)⌉₊ ≤ L) :
    let D := (2:ℝ)^N
    let d := (2:ℝ)^tropicalCeiling N ell c.val
    M + (2*D)^(2*N)*Real.exp (-γ*L/(4*((N*(N+2):ℕ):ℝ)^2)) ≤
      (4*(1/(N:ℝ))^N+1/(2:ℝ)^(4*N))*(delta j/(2*d))^(2*N) := by
  let D := (2:ℝ)^N
  let d := (2:ℝ)^tropicalCeiling N ell c.val
  let δ := delta j
  let E := Real.exp (-γ*L/(4*((N*(N+2):ℕ):ℝ)^2))
  have hd : 0 < d := by dsimp [d]; positivity
  have hD : 0 < D := by dsimp [D]; positivity
  have hδ : 0 < δ := (delta_bounds j hj).1
  have hpos : 0 < (δ/(2*d))^(2*N) := by positivity
  have hH := (div_le_iff₀ hpos).mp (far_haar_markov hN hj rMax hr c hf)
  have hM := (hm.trans (native_haar_budget hD N)).trans hH
  have hdim : d ≤ D := by
    apply pow_le_pow_right₀ (by norm_num)
    have hc := c.isLt
    unfold tropicalCeiling; omega
  have hdev : E*(4*D*d/δ)^(2*N) ≤ 1/(2:ℝ)^(4*N) :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (by apply div_le_div_of_nonneg_right _ hδ.le; nlinarith [mul_le_mul_of_nonneg_left hdim hD.le] : 4*D*d/δ ≤ 4*D^2/δ) _) (Real.exp_pos _).le).trans
      (design_error_per_cell hN hγ hδ hL)
  have he : (2*D)^(2*N)*E ≤ (1/(2:ℝ)^(4*N))*(δ/(2*d))^(2*N) := by
    apply (div_le_iff₀ hpos).mp
    convert hdev using 1
    rw [mul_comm _ E, mul_div_assoc, ← div_pow]
    congr 2
    field_simp <;> ring
  change M+(2*D)^(2*N)*E ≤ _
  rw [add_mul]
  exact add_le_add hM he

/-- Charging (N+1) cuts and both catalogues at their maximal size produces
the stated F_N with no independence assumption on clocks or preparations. -/
theorem full_union (N : ℕ) :
    (N+1:ℝ)*(2*2^N)*(4*(1/(N:ℝ))^N + 1/(2:ℝ)^(4*N)) =
    8*(N+1)*(2/(N:ℝ))^N + 2*(N+1)/(2:ℝ)^(3*N) := by
  have he : 4*N = N+3*N := by omega
  rw [he, pow_add, show (2/(N:ℝ))^N = (2:ℝ)^N * (1/(N:ℝ))^N by rw [← mul_pow]; congr 1; ring]
  field_simp
  ring

#print axioms far_dimension
#print axioms window_scale
#print axioms offset_budget
#print axioms delta_bounds
#print axioms far_haar_markov
#print axioms mean_within_margin
#print axioms far_mean_threshold
#print axioms far_cell
#print axioms full_union
end SixBirdsBH.Limits.Hiddenness.CatalogueWindowBudget
