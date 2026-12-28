import SixBirdsBH.Limits.OrderingProductLimit
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Normed

/-! Analytic evaluation of the parity-resolved ordering series.

All series below are absolutely summable. The Euler-type functional equation
is earned coefficientwise from the actual cProd recurrence. Its two initial
values are earned by iteration and the proved positive product limits C/B,
using dominated convergence for the series at a shrinking argument. This file
does not assert a physical finite-cut limit or a joint-event domination law.
-/
noncomputable section
open scoped BigOperators Topology
open Filter
namespace SixBirdsBH.Limits.OrderingParitySeries
open SixBirdsBH.Limits.OrderingProductLimit
attribute [local instance] Classical.propDecidable

def term (z : ℝ) (r : ℕ) : ℝ := z^r/cProd r
def series (z : ℝ) : ℝ := ∑' r : ℕ,term z r

private theorem term_zero (z : ℝ) : term z 0 = 1 := by simp [term,cProd_zero]

private theorem term_norm_bound (z : ℝ) (r : ℕ) :
    ‖term z r‖ ≤ C⁻¹*|z|^r := by
  have hi : 1/cProd r ≤ 1/C := one_div_le_one_div_of_le C_pos (C_le_cProd r)
  calc
    ‖term z r‖ = |z|^r*(1/cProd r) := by
      simp only [term,Real.norm_eq_abs,abs_div,abs_pow,abs_of_pos (cProd_pos r)]
      ring
    _ ≤ |z|^r*(1/C) := mul_le_mul_of_nonneg_left hi (pow_nonneg (abs_nonneg z) r)
    _ = _ := by ring

theorem series_summable {z : ℝ} (hz : |z| < 1) : Summable (term z) := by
  have hg : Summable (fun r : ℕ => |z|^r) :=
    summable_geometric_of_abs_lt_one (by simpa only [abs_abs] using hz)
  exact (hg.mul_left C⁻¹).of_norm_bounded (term_norm_bound z)

theorem series_zero : series 0 = 1 := by
  have h := (series_summable (z:=0) (by norm_num)).tsum_eq_zero_add
  simpa [series,term] using h

private theorem term_difference_succ (z : ℝ) (r : ℕ) :
    term z (r+1)-term (z/2) (r+1) = z*term z r := by
  have hc : cProd r ≠ 0 := ne_of_gt (cProd_pos r)
  have hf : 1-((2 : ℝ)⁻¹)^(r+1) ≠ 0 := by
    intro h
    have hp := cProd_pos (r+1)
    rw [cProd_succ,h,mul_zero] at hp
    linarith
  unfold term
  calc
    _ = (z^(r+1)-(z/2)^(r+1))/(cProd r*(1-((2 : ℝ)⁻¹)^(r+1))) := by
      simp only [cProd_succ,sub_div]
    _ = (z*z^r*(1-((2 : ℝ)⁻¹)^(r+1)))/(cProd r*(1-((2 : ℝ)⁻¹)^(r+1))) := by
      congr 1
      simp only [show z/2=z*(2 : ℝ)⁻¹ by ring,mul_pow,pow_succ]
      ring
    _ = _ := by rw [mul_div_mul_right _ _ hf]; ring

/-- Earned q-series equation, not an Euler-product assumption. -/
theorem series_halve {z : ℝ} (hz : |z| < 1) :
    series (z/2) = (1-z)*series z := by
  have hh : |z/2| < 1 := by rw [abs_div,abs_of_pos (by norm_num : (0 : ℝ)<2)]; linarith
  have h := series_summable hz
  have hhalf := series_summable hh
  have hd : series z-series (z/2) = z*series z := by
    calc
      _ = ∑' (r : ℕ), (term z r-term (z/2) r) := (h.tsum_sub hhalf).symm
      _ = (term z 0-term (z/2) 0)+
          (∑' (r : ℕ), (term z (r+1)-term (z/2) (r+1))) := (h.sub hhalf).tsum_eq_zero_add
      _ = z*series z := by
        simp only [term_zero,sub_self,zero_add,term_difference_succ]
        rw [tsum_mul_left]
        rfl
  linarith

private theorem scaled_abs_le (z : ℝ) (k : ℕ) :
    |z*((2 : ℝ)⁻¹)^k| ≤ |z| := by
  have hp : 0 ≤ ((2 : ℝ)⁻¹)^k := by positivity
  have h1 : ((2 : ℝ)⁻¹)^k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  rw [abs_mul,abs_of_nonneg hp]
  exact mul_le_of_le_one_right (abs_nonneg z) h1

private theorem series_scaled_limit (z : ℝ) (hz : |z| ≤ (2 : ℝ)⁻¹) :
    Tendsto (fun k : ℕ => series (z*((2 : ℝ)⁻¹)^k)) atTop (𝓝 1) := by
  have hq : Tendsto (fun k : ℕ => ((2 : ℝ)⁻¹)^k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hw : Tendsto (fun k : ℕ => z*((2 : ℝ)⁻¹)^k) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul hq
  have hgeom : Summable (fun r : ℕ => C⁻¹*((2 : ℝ)⁻¹)^r) :=
    (summable_geometric_of_abs_lt_one (by norm_num : |(2 : ℝ)⁻¹|<1)).mul_left C⁻¹
  have ht := tendsto_tsum_of_dominated_convergence hgeom
    (fun r : ℕ => (hw.pow r).div_const (cProd r))
    (Eventually.of_forall (fun k r => by
      calc
        ‖term (z*((2 : ℝ)⁻¹)^k) r‖ ≤ C⁻¹*|z*((2 : ℝ)⁻¹)^k|^r := term_norm_bound _ _
        _ ≤ C⁻¹*((2 : ℝ)⁻¹)^r := by
          have hb := (scaled_abs_le z k).trans hz
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (abs_nonneg _) hb r) (inv_nonneg.mpr C_pos.le)))
  change Tendsto (fun k : ℕ => series (z*((2 : ℝ)⁻¹)^k)) atTop (𝓝 (series 0)) at ht
  simpa only [series_zero] using ht

private theorem positive_iteration (k : ℕ) :
    series (((2 : ℝ)⁻¹)^(k+1)) = cProd k*series ((2 : ℝ)⁻¹) := by
  induction k with
  | zero => simp only [Nat.zero_add,pow_one,cProd_zero,one_mul]
  | succ k ih =>
    have hz : |((2 : ℝ)⁻¹)^(k+1)| < 1 := by
      rw [abs_of_pos (by positivity)]
      exact pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
    have ha : ((2 : ℝ)⁻¹)^(k+2) = (((2 : ℝ)⁻¹)^(k+1))/2 := by rw [pow_succ]; ring
    rw [show k+1+1=k+2 by omega,ha,series_halve hz,ih,cProd_succ]
    ring

private theorem negative_iteration (k : ℕ) :
    series (-((2 : ℝ)⁻¹)^(k+1)) = bProd k*series (-(2 : ℝ)⁻¹) := by
  induction k with
  | zero => simp only [Nat.zero_add,pow_one,bProd_zero,one_mul]
  | succ k ih =>
    have hz : |-((2 : ℝ)⁻¹)^(k+1)| < 1 := by
      rw [abs_neg,abs_of_pos (by positivity)]
      exact pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
    have ha : -((2 : ℝ)⁻¹)^(k+2) = (-((2 : ℝ)⁻¹)^(k+1))/2 := by rw [pow_succ]; ring
    rw [show k+1+1=k+2 by omega,ha,series_halve hz,ih,bProd_succ]
    ring

theorem series_half : series ((2 : ℝ)⁻¹) = C⁻¹ := by
  have h0 := series_scaled_limit ((2 : ℝ)⁻¹) (by norm_num)
  have hp : Tendsto (fun k : ℕ => series (((2 : ℝ)⁻¹)^(k+1))) atTop (𝓝 1) := by
    simpa only [pow_succ,mul_comm] using h0
  have hc : Tendsto (fun k : ℕ => series (((2 : ℝ)⁻¹)^(k+1))) atTop
      (𝓝 (C*series ((2 : ℝ)⁻¹))) := by
    simpa only [positive_iteration] using cProd_tendsto.mul_const (series ((2 : ℝ)⁻¹))
  have he := tendsto_nhds_unique hc hp
  rw [show C⁻¹=1/C from (one_div C).symm]
  apply (eq_div_iff (ne_of_gt C_pos)).mpr
  simpa only [mul_comm] using he

theorem series_neg_half : series (-(2 : ℝ)⁻¹) = B⁻¹ := by
  have h0 := series_scaled_limit (-(2 : ℝ)⁻¹) (by norm_num)
  have hp : Tendsto (fun k : ℕ => series (-((2 : ℝ)⁻¹)^(k+1))) atTop (𝓝 1) := by
    apply h0.congr'
    filter_upwards [] with k
    congr 1
    simp only [pow_succ]
    ring
  have hb : Tendsto (fun k : ℕ => series (-((2 : ℝ)⁻¹)^(k+1))) atTop
      (𝓝 (B*series (-(2 : ℝ)⁻¹))) := by
    simpa only [negative_iteration] using bProd_tendsto.mul_const (series (-(2 : ℝ)⁻¹))
  have he := tendsto_nhds_unique hb hp
  rw [show B⁻¹=1/B from (one_div B).symm]
  apply (eq_div_iff (ne_of_gt B_pos)).mpr
  simpa only [mul_comm] using he

private theorem dyadic_values :
    series (1/4)=(1/2)*C⁻¹ ∧ series (1/8)=(3/8)*C⁻¹ ∧
    series (1/16)=(21/64)*C⁻¹ ∧
    series (-(1/4))=(3/2)*B⁻¹ ∧ series (-(1/8))=(15/8)*B⁻¹ ∧
    series (-(1/16))=(135/64)*B⁻¹ := by
  have hh : series (1/2)=C⁻¹ := by simpa only [one_div] using series_half
  have hnh : series (-(1/2))=B⁻¹ := by simpa only [one_div] using series_neg_half
  have h4 : series (1/4)=(1/2)*C⁻¹ := by
    convert series_halve (z:=(1/2 : ℝ)) (by norm_num) using 1 <;> norm_num [hh]
  have h8 : series (1/8)=(3/8)*C⁻¹ := by
    calc
      _ = (1-(1/4))*series (1/4) := by convert series_halve (z:=(1/4 : ℝ)) (by norm_num) using 1 <;> norm_num
      _ = _ := by rw [h4]; ring
  have h16 : series (1/16)=(21/64)*C⁻¹ := by
    calc
      _ = (1-(1/8))*series (1/8) := by convert series_halve (z:=(1/8 : ℝ)) (by norm_num) using 1 <;> norm_num
      _ = _ := by rw [h8]; ring
  have hn4 : series (-(1/4))=(3/2)*B⁻¹ := by
    convert series_halve (z:=-(1/2 : ℝ)) (by norm_num) using 1 <;> norm_num [hnh]
  have hn8 : series (-(1/8))=(15/8)*B⁻¹ := by
    calc
      _ = (1-(-(1/4)))*series (-(1/4)) := by convert series_halve (z:=(-(1/4) : ℝ)) (by norm_num) using 1 <;> norm_num
      _ = _ := by rw [hn4]; ring
  have hn16 : series (-(1/16))=(135/64)*B⁻¹ := by
    calc
      _ = (1-(-(1/8)))*series (-(1/8)) := by convert series_halve (z:=(-(1/8) : ℝ)) (by norm_num) using 1 <;> norm_num
      _ = _ := by rw [hn8]; ring
  exact ⟨h4,h8,h16,hn4,hn8,hn16⟩

def paritySlice (delta : ℕ) (z : ℝ) : ℝ :=
  ∑' r : ℕ,if r%2=delta then term z r else 0

private theorem parity_summable (delta : ℕ) {z : ℝ} (hz : |z|<1) :
    Summable (fun r : ℕ => if r%2=delta then term z r else 0) := by
  apply (series_summable hz).norm.of_norm_bounded
  intro r
  split_ifs <;> simp

private theorem parity_term (delta r : ℕ) (hd : delta≤1) (z : ℝ) :
    (if r%2=delta then term z r else 0) =
      (term z r+(-1 : ℝ)^delta*term (-z) r)/2 := by
  have hr : r%2=0 ∨ r%2=1 := by omega
  have hdelta : delta=0 ∨ delta=1 := by omega
  have hs : (-1 : ℝ)^r = (-1 : ℝ)^(r%2) := neg_one_pow_eq_pow_mod_two r
  rcases hdelta with rfl | rfl
  all_goals rcases hr with hr | hr
  all_goals unfold term
  all_goals rw [show -z=(-1 : ℝ)*z by ring,mul_pow,hs]
  all_goals simp only [hr,pow_zero,pow_one,if_true,if_false,Nat.zero_ne_one,Nat.one_ne_zero]
  all_goals ring

/-- Exact even/odd projection of an absolutely convergent series. -/
theorem parity_projection (delta : ℕ) (hd : delta≤1) {z : ℝ} (hz : |z|<1) :
    paritySlice delta z = (series z+(-1 : ℝ)^delta*series (-z))/2 := by
  have hn : |-z|<1 := by simpa only [abs_neg] using hz
  unfold paritySlice
  simp_rw [parity_term delta _ hd]
  rw [tsum_div_const,(series_summable hz).tsum_add
    ((series_summable hn).mul_left ((-1 : ℝ)^delta)),tsum_mul_left]
  rfl

def parityDifference (delta : ℕ) (x y : ℝ) : ℝ :=
  ∑' r : ℕ,if r%2=delta then (x^r-y^r)/cProd r else 0

theorem parityDifference_summable (delta : ℕ) {x y : ℝ} (hx : |x|<1) (hy : |y|<1) :
    Summable (fun r : ℕ => if r%2=delta then (x^r-y^r)/cProd r else 0) := by
  convert (parity_summable delta hx).sub (parity_summable delta hy) using 1
  funext r
  split_ifs <;> simp [term,sub_div]

private theorem parityDifference_eq (delta : ℕ) {x y : ℝ} (hx : |x|<1) (hy : |y|<1) :
    parityDifference delta x y = paritySlice delta x-paritySlice delta y := by
  rw [parityDifference,paritySlice,paritySlice,← (parity_summable delta hx).tsum_sub
    (parity_summable delta hy)]
  apply tsum_congr
  intro r
  split_ifs <;> simp [term,sub_div]

/-- The literal parity-restricted d=2/d=3 series, before any physical limit
claim. Coefficients 5/2 and 2 are retained exactly. -/
def strictSeries (delta : ℕ) : ℝ :=
  C*((5/2)*parityDifference delta (1/4) (1/8)+
    2*parityDifference (1-delta) (1/8) (1/16))

theorem strictSeries_closed (delta : ℕ) (hd : delta≤1) :
    strictSeries delta = (13-(-1 : ℝ)^delta*15*C/B)/64 := by
  obtain ⟨h4,h8,h16,hn4,hn8,hn16⟩ := dyadic_values
  unfold strictSeries
  rw [parityDifference_eq delta (by norm_num) (by norm_num),
    parityDifference_eq (1-delta) (by norm_num) (by norm_num),
    parity_projection delta hd (by norm_num),parity_projection delta hd (by norm_num),
    parity_projection (1-delta) (by omega) (by norm_num),
    parity_projection (1-delta) (by omega) (by norm_num),h4,h8,h16,hn4,hn8,hn16]
  have hc : C≠0 := ne_of_gt C_pos
  have hb : B≠0 := ne_of_gt B_pos
  have hdelta : delta=0 ∨ delta=1 := by omega
  rcases hdelta with rfl | rfl
  all_goals norm_num
  all_goals field_simp [hc,hb]
  all_goals ring

theorem strictSeries_odd_gt_even : strictSeries 0 < strictSeries 1 := by
  rw [strictSeries_closed 0 (by omega),strictSeries_closed 1 (by omega)]
  norm_num
  have h : 0<15*C/B := div_pos (mul_pos (by norm_num) C_pos) B_pos
  simp only [neg_div]
  linarith

#print axioms series_summable
#print axioms series_zero
#print axioms series_halve
#print axioms series_half
#print axioms series_neg_half
#print axioms parity_projection
#print axioms parityDifference_summable
#print axioms strictSeries_closed
#print axioms strictSeries_odd_gt_even

end SixBirdsBH.Limits.OrderingParitySeries
