import SixBirdsBH.Limits.OrderingCutDistribution
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-! Positive infinite products, the exact normalized one-cut formula, and its
fixed-parity limit. The observable here is the previously earned `cutMass`;
there is no independent-cut or joint-history assumption. -/
noncomputable section
open scoped BigOperators Topology
open Filter
namespace SixBirdsBH.Limits.OrderingProductLimit
open SixBirdsBH.Limits.OrderingCutDistribution
open SixBirdsBH.Limits.OrderingLocalCounts

private def minusProd (q : ℝ) (n : ℕ) : ℝ :=
  ∏ i ∈ Finset.range n, (1 - q⁻¹ ^ (i+1))

def cProd (n : ℕ) : ℝ := minusProd 2 n
def aProd (n : ℕ) : ℝ := minusProd 4 n
def bProd (n : ℕ) : ℝ :=
  ∏ i ∈ Finset.range n, (1 + (2 : ℝ)⁻¹ ^ (i+1))

@[simp] theorem cProd_zero : cProd 0 = 1 := by simp [cProd, minusProd]
@[simp] theorem aProd_zero : aProd 0 = 1 := by simp [aProd, minusProd]
@[simp] theorem bProd_zero : bProd 0 = 1 := by simp [bProd]

theorem cProd_succ (n : ℕ) :
    cProd (n+1) = cProd n * (1-(2 : ℝ)⁻¹^(n+1)) :=
  Finset.prod_range_succ _ n

theorem aProd_succ (n : ℕ) :
    aProd (n+1) = aProd n * (1-(4 : ℝ)⁻¹^(n+1)) :=
  Finset.prod_range_succ _ n

theorem bProd_succ (n : ℕ) :
    bProd (n+1) = bProd n * (1+(2 : ℝ)⁻¹^(n+1)) :=
  Finset.prod_range_succ _ n

def C : ℝ := Real.exp (∑' i : ℕ, Real.log (1 - (2 : ℝ)⁻¹ ^ (i+1)))
def A : ℝ := Real.exp (∑' i : ℕ, Real.log (1 - (4 : ℝ)⁻¹ ^ (i+1)))
def B : ℝ := Real.exp (∑' i : ℕ, Real.log (1 + (2 : ℝ)⁻¹ ^ (i+1)))

theorem C_pos : 0 < C := Real.exp_pos _
theorem A_pos : 0 < A := Real.exp_pos _
theorem B_pos : 0 < B := Real.exp_pos _

private theorem inverse_range {q : ℝ} (hq : 1 < q) :
    0 < q⁻¹ ∧ q⁻¹ < 1 := by
  constructor
  · exact inv_pos.mpr (by linarith)
  · exact (inv_lt_one₀ (by linarith : 0 < q)).mpr hq

private theorem minus_factor_pos {q : ℝ} (hq : 1 < q) (i : ℕ) :
    0 < 1 - q⁻¹ ^ (i+1) := by
  exact sub_pos.mpr (pow_lt_one₀ (inverse_range hq).1.le
    (inverse_range hq).2 (by omega))

private theorem inverse_powers_summable {q : ℝ} (hq : 1 < q) :
    Summable (fun i : ℕ => q⁻¹ ^ (i+1)) := by
  have h := (summable_geometric_of_lt_one (inverse_range hq).1.le
    (inverse_range hq).2).mul_left q⁻¹
  simpa only [pow_succ, mul_comm] using h

private theorem minus_logs_summable {q : ℝ} (hq : 1 < q) :
    Summable (fun i : ℕ => Real.log (1 - q⁻¹ ^ (i+1))) := by
  simpa only [sub_eq_add_neg] using
    Real.summable_log_one_add_of_summable (inverse_powers_summable hq).neg

theorem C_hasProd : HasProd (fun i : ℕ => 1 - (2 : ℝ)⁻¹ ^ (i+1)) C :=
  Real.hasProd_of_hasSum_log (minus_factor_pos (by norm_num))
    (minus_logs_summable (by norm_num : (1 : ℝ) < 2)).hasSum

theorem A_hasProd : HasProd (fun i : ℕ => 1 - (4 : ℝ)⁻¹ ^ (i+1)) A :=
  Real.hasProd_of_hasSum_log (minus_factor_pos (by norm_num))
    (minus_logs_summable (by norm_num : (1 : ℝ) < 4)).hasSum

theorem B_hasProd : HasProd (fun i : ℕ => 1 + (2 : ℝ)⁻¹ ^ (i+1)) B := by
  apply Real.hasProd_of_hasSum_log
  · intro i
    positivity
  · exact (Real.summable_log_one_add_of_summable
      (inverse_powers_summable (by norm_num : (1 : ℝ) < 2))).hasSum

theorem cProd_tendsto : Tendsto cProd atTop (𝓝 C) := C_hasProd.tendsto_prod_nat
theorem aProd_tendsto : Tendsto aProd atTop (𝓝 A) := A_hasProd.tendsto_prod_nat
theorem bProd_tendsto : Tendsto bProd atTop (𝓝 B) := B_hasProd.tendsto_prod_nat

private theorem minusProd_pos {q : ℝ} (hq : 1 < q) (n : ℕ) :
    0 < minusProd q n := by
  exact Finset.prod_pos (fun i _ => minus_factor_pos hq i)

private theorem minusProd_le_one {q : ℝ} (hq : 1 < q) (n : ℕ) :
    minusProd q n ≤ 1 := by
  apply Finset.prod_le_one
  · intro i _
    exact (minus_factor_pos hq i).le
  · intro i _
    have : 0 ≤ q⁻¹ ^ (i+1) := pow_nonneg (inverse_range hq).1.le _
    linarith

theorem cProd_pos (n : ℕ) : 0 < cProd n := minusProd_pos (by norm_num) n
theorem aProd_pos (n : ℕ) : 0 < aProd n := minusProd_pos (by norm_num) n
theorem bProd_pos (n : ℕ) : 0 < bProd n := by
  apply Finset.prod_pos
  intro i _
  positivity

theorem cProd_le_one (n : ℕ) : cProd n ≤ 1 := minusProd_le_one (by norm_num) n
theorem aProd_le_one (n : ℕ) : aProd n ≤ 1 := minusProd_le_one (by norm_num) n
theorem one_le_bProd (n : ℕ) : 1 ≤ bProd n := by
  induction n with
  | zero => simp [bProd]
  | succ n ih =>
    rw [bProd, Finset.prod_range_succ]
    change 1 ≤ bProd n * (1 + (2 : ℝ)⁻¹^(n+1))
    have hp : 0 ≤ (2 : ℝ)⁻¹^(n+1) := by positivity
    have hmul := mul_nonneg (bProd_pos n).le hp
    nlinarith

private theorem minusProd_antitone {q : ℝ} (hq : 1 < q) :
    Antitone (minusProd q) := by
  apply antitone_nat_of_succ_le
  intro n
  rw [minusProd, Finset.prod_range_succ]
  have hn := (minusProd_pos hq n).le
  have hp : 0 ≤ q⁻¹ ^ (n+1) := pow_nonneg (inverse_range hq).1.le _
  change minusProd q n * (1 - q⁻¹ ^ (n+1)) ≤ minusProd q n
  nlinarith

theorem C_le_cProd (n : ℕ) : C ≤ cProd n := by
  apply le_of_tendsto cProd_tendsto
  exact (eventually_ge_atTop n).mono (fun k hk => minusProd_antitone (by norm_num) hk)

theorem A_le_aProd (n : ℕ) : A ≤ aProd n := by
  apply le_of_tendsto aProd_tendsto
  exact (eventually_ge_atTop n).mono (fun k hk => minusProd_antitone (by norm_num) hk)

theorem C_le_one : C ≤ 1 := le_of_tendsto' cProd_tendsto cProd_le_one
theorem A_le_one : A ≤ 1 := le_of_tendsto' aProd_tendsto aProd_le_one
theorem one_le_B : 1 ≤ B := ge_of_tendsto' bProd_tendsto one_le_bProd

theorem aProd_eq_cProd_mul_bProd (n : ℕ) : aProd n = cProd n * bProd n := by
  unfold aProd cProd minusProd bProd
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  have hp : (4 : ℝ)⁻¹ ^ (i+1) = ((2 : ℝ)⁻¹ ^ (i+1))^2 := by
    rw [show (4 : ℝ)⁻¹ = ((2 : ℝ)⁻¹)^2 by norm_num]
    simp only [← pow_mul]
    congr 1
    omega
  rw [hp]
  ring

theorem A_eq_C_mul_B : A = C * B := by
  exact tendsto_nhds_unique aProd_tendsto
    ((cProd_tendsto.mul bProd_tendsto).congr' (Eventually.of_forall
      (fun n => (aProd_eq_cProd_mul_bProd n).symm)))

private def tri (n : ℕ) : ℕ := ∑ i ∈ Finset.range n, (i+1)

private theorem tri_succ (n : ℕ) : tri (n+1) = tri n + (n+1) :=
  Finset.sum_range_succ _ n

private theorem two_tri (n : ℕ) : 2 * tri n = n * (n+1) := by
  induction n with
  | zero => simp [tri]
  | succ n ih => rw [tri_succ]; nlinarith

private theorem qFactorial_normalized (q n : ℕ) (hq : 1 < q) :
    qFactorial q n = (q : ℝ) ^ tri n * minusProd q n := by
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  induction n with
  | zero => simp [qFactorial, tri, minusProd]
  | succ n ih =>
    rw [qFactorial, Finset.prod_range_succ]
    change qFactorial q n * ((q : ℝ)^(n+1)-1) = _
    have hm : minusProd (q : ℝ) (n+1) =
        minusProd (q : ℝ) n * (1-(q : ℝ)⁻¹^(n+1)) := Finset.prod_range_succ _ n
    rw [ih, tri_succ, hm]
    simp only [pow_add, inv_pow]
    field_simp [hq0]
    <;> ring

private theorem lagrangianCount_normalized (n : ℕ) :
    (lagrangianCount n : ℝ) = (2 : ℝ)^tri n * bProd n := by
  induction n with
  | zero => simp [lagrangianCount, tri, bProd]
  | succ n ih =>
    have hs : (lagrangianCount (n+1) : ℝ) =
        (lagrangianCount n : ℝ) * ((2 : ℝ)^(n+1)+1) := by
      simp [lagrangianCount, Finset.prod_range_succ]
    rw [hs, ih, tri_succ, bProd_succ]
    simp only [pow_add, inv_pow]
    field_simp
    <;> ring

private theorem exponent_balance (r d e : ℕ) :
    e^2 + 2*tri (r+e) + 2*tri (d+e) + r*d =
      2*tri e + tri r + tri d + tri (r+d+2*e) := by
  have h1 := two_tri (r+e)
  have h2 := two_tri (d+e)
  have h3 := two_tri e
  have h4 := two_tri r
  have h5 := two_tri d
  have h6 := two_tri (r+d+2*e)
  nlinarith

/-- The original finite marginal, with all exponential powers cancelled.
No asymptotic law or normalization constant is supplied as a hypothesis. -/
theorem localMass_product (r d e : ℕ) :
    localMass (r+d+2*e) r d e =
      (2 : ℝ)⁻¹^(r*d) * aProd (r+e) * aProd (d+e) /
        (aProd e * cProd r * cProd d * bProd (r+d+2*e)) := by
  have hp : (2 : ℝ)^(e^2) * 4^tri (r+e) * 4^tri (d+e) * 2^(r*d) =
      4^tri e * 2^tri r * 2^tri d * 2^tri (r+d+2*e) := by
    simp only [show (4 : ℝ) = 2^2 by norm_num, ← pow_mul, ← pow_add]
    exact congrArg (fun k : ℕ => (2 : ℝ)^k) (exponent_balance r d e)
  have hs : ((2 : ℝ)^(e^2) * 4^tri (r+e) * 4^tri (d+e)) /
      (4^tri e * 2^tri r * 2^tri d * 2^tri (r+d+2*e)) =
        (2 : ℝ)⁻¹^(r*d) := by
    rw [inv_pow]
    rw [← one_div]
    apply (div_eq_div_iff (by positivity) (by positivity)).mpr
    simpa only [one_mul] using hp
  rw [localMass, qFactorial_normalized 4 _ (by decide),
    qFactorial_normalized 4 _ (by decide), qFactorial_normalized 4 _ (by decide),
    qFactorial_normalized 2 _ (by decide), qFactorial_normalized 2 _ (by decide),
    lagrangianCount_normalized]
  change (2 : ℝ)^(e^2) * (4^tri (r+e)*aProd (r+e)) *
      (4^tri (d+e)*aProd (d+e)) /
    ((4^tri e*aProd e)*(2^tri r*cProd r)*(2^tri d*cProd d)*
      (2^tri (r+d+2*e)*bProd (r+d+2*e))) = _
  calc
    _ = (((2 : ℝ)^(e^2)*4^tri (r+e)*4^tri (d+e)) /
        (4^tri e*2^tri r*2^tri d*2^tri (r+d+2*e))) *
        (aProd (r+e)*aProd (d+e)/(aProd e*cProd r*cProd d*bProd (r+d+2*e))) := by
      field_simp [ne_of_gt (aProd_pos e), ne_of_gt (cProd_pos r),
        ne_of_gt (cProd_pos d), ne_of_gt (bProd_pos (r+d+2*e))]
      <;> ring
    _ = _ := by rw [hs]; ring

theorem cutMass_local_coordinates (r d e : ℕ) :
    cutMass (r+d+2*e) (r+e) d = localMass (r+d+2*e) r d e := by
  have hf : feasible (r+d+2*e) (r+e) d := by unfold feasible; omega
  rw [cutMass, if_pos hf]
  congr 2 <;> omega

theorem cutMass_product (r d e : ℕ) :
    cutMass (r+d+2*e) (r+e) d =
      (2 : ℝ)⁻¹^(r*d) * aProd (r+e) * aProd (d+e) /
        (aProd e*cProd r*cProd d*bProd (r+d+2*e)) := by
  rw [cutMass_local_coordinates, localMass_product]

/-- A single summable domination constant works at every finite size. -/
theorem local_cutMass_le_geometric (r d e : ℕ) :
    cutMass (r+d+2*e) (r+e) d ≤ (2 : ℝ)⁻¹^(r*d)/(A*C^2) := by
  rw [cutMass_product]
  have hn : 0 ≤ (2 : ℝ)⁻¹^(r*d) := by positivity
  have hp : aProd (r+e)*aProd (d+e) ≤ 1 :=
    mul_le_one₀ (aProd_le_one _) (aProd_pos _).le (aProd_le_one _)
  have hden : A*C^2 ≤ aProd e*cProd r*cProd d*bProd (r+d+2*e) := by
    have hA : 0 ≤ A := A_pos.le
    have hC : 0 ≤ C := C_pos.le
    have ha : 0 ≤ aProd e := (aProd_pos e).le
    have hc : 0 ≤ cProd r := (cProd_pos r).le
    have hd : 0 ≤ cProd d := (cProd_pos d).le
    calc
      A*C^2 = A*C*C*1 := by ring
      _ ≤ aProd e*cProd r*cProd d*bProd (r+d+2*e) := by
        gcongr <;> first
          | exact A_le_aProd e
          | exact C_le_cProd r
          | exact C_le_cProd d
          | exact one_le_bProd _
          | positivity
  have hd : 0 < A*C^2 := mul_pos A_pos (sq_pos_of_pos C_pos)
  have hactual : 0 < aProd e*cProd r*cProd d*bProd (r+d+2*e) :=
    mul_pos (mul_pos (mul_pos (aProd_pos e) (cProd_pos r)) (cProd_pos d)) (bProd_pos _)
  apply (div_le_div_iff₀ hactual hd).mpr
  calc
    _ ≤ ((2 : ℝ)⁻¹^(r*d))*(A*C^2) := by
      have := mul_le_mul_of_nonneg_left hp (mul_nonneg hn hd.le)
      nlinarith
    _ ≤ _ := mul_le_mul_of_nonneg_left hden hn

theorem cutMass_le_geometric (N c d : ℕ) :
    cutMass N c d ≤ (2 : ℝ)⁻¹^((c-(N-c-d))*d)/(A*C^2) := by
  by_cases hf : feasible N c d
  · let r := c-(N-c-d)
    let e := N-c-d
    have hN : N=r+d+2*e := by dsimp [r,e]; unfold feasible at hf; omega
    have hc : c=r+e := by dsimp [r,e]; unfold feasible at hf; omega
    change cutMass N c d ≤ (2 : ℝ)⁻¹^(r*d)/(A*C^2)
    rw [hN, hc]
    exact local_cutMass_le_geometric r d e
  · rw [cutMass, if_neg hf]
    positivity [A_pos, C_pos]

/-- Fixed local dimensions and diverging shared dimension. -/
theorem local_cutMass_limit (r d : ℕ) :
    Tendsto (fun e : ℕ => cutMass (r+d+2*e) (r+e) d) atTop
      (𝓝 (C*(2 : ℝ)⁻¹^(r*d)/(cProd r*cProd d))) := by
  have hr : Tendsto (fun e : ℕ => r+e) atTop atTop :=
    tendsto_atTop_mono (fun e => by change e ≤ r+e; omega) tendsto_id
  have hd : Tendsto (fun e : ℕ => d+e) atTop atTop :=
    tendsto_atTop_mono (fun e => by change e ≤ d+e; omega) tendsto_id
  have hN : Tendsto (fun e : ℕ => r+d+2*e) atTop atTop :=
    tendsto_atTop_mono (fun e => by change e ≤ r+d+2*e; omega) tendsto_id
  have hconst : Tendsto (fun _ : ℕ => (2 : ℝ)⁻¹^(r*d)) atTop (𝓝 ((2 : ℝ)⁻¹^(r*d))) :=
    tendsto_const_nhds
  have hden : A*cProd r*cProd d*B ≠ 0 := ne_of_gt
    (mul_pos (mul_pos (mul_pos A_pos (cProd_pos r)) (cProd_pos d)) B_pos)
  have hl := (((hconst.mul (aProd_tendsto.comp hr)).mul
      (aProd_tendsto.comp hd)).div
    (((aProd_tendsto.mul_const (cProd r)).mul_const (cProd d)).mul
      (bProd_tendsto.comp hN)) hden)
  have heq : (2 : ℝ)⁻¹^(r*d)*A*A/(A*cProd r*cProd d*B) =
      C*(2 : ℝ)⁻¹^(r*d)/(cProd r*cProd d) := by
    rw [A_eq_C_mul_B]
    field_simp [ne_of_gt C_pos, ne_of_gt B_pos, ne_of_gt (cProd_pos r),
      ne_of_gt (cProd_pos d)]
    <;> ring
  rw [heq] at hl
  exact hl.congr' (Eventually.of_forall (fun e => (cutMass_product r d e).symm))

/-- Integer-centered cuts avoid silently truncating a negative fixed shift.
Only eventually nonnegative cuts enter the limit. -/
def centeredCut (M : ℕ) (s : ℤ) : ℕ := ((M : ℤ)+s).toNat

private def centeredShared (M δ d : ℕ) (s : ℤ) : ℕ :=
  ((M : ℤ)+(δ : ℤ)-s-(d : ℤ)).toNat

private theorem neg_natAbs_le (s : ℤ) : -(s.natAbs : ℤ) ≤ s := by
  have h : -s ≤ ((-s).natAbs : ℤ) := Int.le_natAbs
  rw [Int.natAbs_neg] at h
  omega

private theorem centeredShared_tendsto (δ d : ℕ) (s : ℤ) :
    Tendsto (fun M : ℕ => centeredShared M δ d s) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop (b+s.natAbs+d)] with M hM
  have hs : s ≤ (s.natAbs : ℤ) := Int.le_natAbs
  dsimp [centeredShared]
  omega

private theorem centered_coordinates_eventually (δ d r : ℕ) (s : ℤ)
    (hr : (r : ℤ)=2*s-(δ : ℤ)+(d : ℤ)) :
    ∀ᶠ M : ℕ in atTop,
      2*M+δ = r+d+2*centeredShared M δ d s ∧
      centeredCut M s = r+centeredShared M δ d s := by
  filter_upwards [eventually_ge_atTop (s.natAbs+d+δ)] with M hM
  have hs1 : s ≤ (s.natAbs : ℤ) := Int.le_natAbs
  have hs2 : -(s.natAbs : ℤ) ≤ s := neg_natAbs_le s
  have hcut : 0 ≤ (M : ℤ)+s := by omega
  have hshared : 0 ≤ (M : ℤ)+(δ : ℤ)-s-(d : ℤ) := by omega
  have hcutcast := Int.toNat_of_nonneg hcut
  have hsharedcast := Int.toNat_of_nonneg hshared
  dsimp [centeredCut, centeredShared]
  constructor <;> omega

/-- The parity-centered marginal limit, directly for the finite `cutMass`.
The natural r is required to be the actual feasible integer local dimension. -/
theorem centered_cutMass_limit (δ : ℕ) (hδ : δ ≤ 1) (s : ℤ) (d r : ℕ)
    (hr : (r : ℤ)=2*s-(δ : ℤ)+(d : ℤ)) :
    Tendsto (fun M : ℕ => cutMass (2*M+δ) (centeredCut M s) d) atTop
      (𝓝 (C*(2 : ℝ)⁻¹^(r*d)/(cProd r*cProd d))) := by
  have hl := (local_cutMass_limit r d).comp (centeredShared_tendsto δ d s)
  apply hl.congr'
  filter_upwards [centered_coordinates_eventually δ d r s hr] with M hM
  rw [hM.1, hM.2]
  rfl

/-- The same normalization constant dominates every feasible centered cut;
there is no size-dependent factor to hide a failure of domination. -/
theorem centered_cutMass_le_geometric (δ : ℕ) (s : ℤ) (d r M : ℕ)
    (hr : (r : ℤ)=2*s-(δ : ℤ)+(d : ℤ))
    (hcut : 0 ≤ (M : ℤ)+s) :
    cutMass (2*M+δ) (centeredCut M s) d ≤
      (2 : ℝ)⁻¹^(r*d)/(A*C^2) := by
  by_cases hf : feasible (2*M+δ) (centeredCut M s) d
  · have hr' : centeredCut M s - (2*M+δ-centeredCut M s-d) = r := by
      have hcast := Int.toNat_of_nonneg hcut
      unfold feasible at hf
      unfold centeredCut at hf ⊢
      omega
    simpa only [hr'] using cutMass_le_geometric (2*M+δ) (centeredCut M s) d
  · rw [cutMass, if_neg hf]
    positivity [A_pos, C_pos]

/-- Negative integer local dimension is genuinely infeasible, rather than a
Nat-subtraction alias of the r=0 limiting atom. -/
theorem centered_cutMass_limit_of_negative (δ : ℕ) (s : ℤ) (d : ℕ)
    (hr : 2*s-(δ : ℤ)+(d : ℤ) < 0) :
    Tendsto (fun M : ℕ => cutMass (2*M+δ) (centeredCut M s) d) atTop (𝓝 0) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop s.natAbs] with M hM
  have hs : -(s.natAbs : ℤ) ≤ s := neg_natAbs_le s
  have hcut : 0 ≤ (M : ℤ)+s := by omega
  have hcast := Int.toNat_of_nonneg hcut
  have hf : ¬ feasible (2*M+δ) (centeredCut M s) d := by
    unfold feasible centeredCut
    omega
  simp only [cutMass, if_neg hf]


#print axioms cProd_zero
#print axioms aProd_zero
#print axioms bProd_zero
#print axioms cProd_succ
#print axioms aProd_succ
#print axioms bProd_succ
#print axioms C_pos
#print axioms A_pos
#print axioms B_pos
#print axioms C_hasProd
#print axioms A_hasProd
#print axioms B_hasProd
#print axioms cProd_tendsto
#print axioms aProd_tendsto
#print axioms bProd_tendsto
#print axioms cProd_pos
#print axioms aProd_pos
#print axioms bProd_pos
#print axioms cProd_le_one
#print axioms aProd_le_one
#print axioms one_le_bProd
#print axioms C_le_cProd
#print axioms A_le_aProd
#print axioms C_le_one
#print axioms A_le_one
#print axioms one_le_B
#print axioms aProd_eq_cProd_mul_bProd
#print axioms A_eq_C_mul_B
#print axioms localMass_product
#print axioms cutMass_local_coordinates
#print axioms cutMass_product
#print axioms local_cutMass_le_geometric
#print axioms cutMass_le_geometric
#print axioms local_cutMass_limit
#print axioms centered_cutMass_limit
#print axioms centered_cutMass_le_geometric
#print axioms centered_cutMass_limit_of_negative

end SixBirdsBH.Limits.OrderingProductLimit
