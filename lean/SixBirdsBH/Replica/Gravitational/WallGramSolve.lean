import SixBirdsBH.Replica.Gravitational.WallGramDual
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.WallInverse
open Filter MeasureTheory MeasureTheory.Measure Set Real Polynomial Polynomial.Chebyshev
open scoped ENNReal Topology Interval
set_option maxHeartbeats 650000

open BohrThermalEmissionContinuumReturn BohrBeyEquilibrium

def nativeGramMat {lam : ℝ} (hl : 0 < lam) (j : ℕ) : Matrix (SymPair j) (SymPair j) ℝ :=
  nativeGram hl j

theorem nativeGram_mulVec_injective {lam : ℝ} (hl : 0 < lam) (j : ℕ) :
    Function.Injective (nativeGramMat hl j).mulVec := by
  obtain ⟨K₀, hK₀, hcoerc⟩ := gram_coercivity hl
  intro s₁ s₂ h
  have hdiff : (nativeGramMat hl j).mulVec (s₁ - s₂) = 0 := by
    rw [Matrix.mulVec_sub, h]
    exact sub_self _
  have hE : ∑ α, ∑ β, (s₁ - s₂) α * nativeGram hl j α β * (s₁ - s₂) β = 0 := by
    have hrew : ∑ α, ∑ β, (s₁ - s₂) α * nativeGram hl j α β * (s₁ - s₂) β =
        ∑ α, (s₁ - s₂) α * ((nativeGramMat hl j).mulVec (s₁ - s₂) α) := by
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun β _ => by
        unfold nativeGramMat
        ring
    rw [hrew, hdiff]
    simp
  ext α
  have hle := (hcoerc j (s₁ - s₂) α).2
  rw [hE, Real.sqrt_zero, mul_zero] at hle
  have hzero : (s₁ - s₂) α = 0 := abs_nonpos_iff.mp hle
  exact sub_eq_zero.mp hzero

theorem nativeGram_isUnit_det {lam : ℝ} (hl : 0 < lam) (j : ℕ) :
    IsUnit (nativeGramMat hl j).det := by
  have hinj : Function.Injective (Matrix.toLin' (nativeGramMat hl j)) :=
    nativeGram_mulVec_injective hl j
  have hne : (nativeGramMat hl j).det ≠ 0 := by
    intro h0
    obtain ⟨v, hv0, hvker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    exact hv0 (nativeGram_mulVec_injective hl j (by simpa [Matrix.mulVec_zero] using hvker))
  exact isUnit_iff_ne_zero.mpr hne

def gramSolve {lam : ℝ} (hl : 0 < lam) (j : ℕ) (d : SymPair j → ℝ) : SymPair j → ℝ :=
  (nativeGramMat hl j)⁻¹.mulVec d

def gramPoly {lam : ℝ} (hl : 0 < lam) (j : ℕ) (d : SymPair j → ℝ) (x y : ℝ) : ℝ :=
  symPoly lam (gramSolve hl j d) x y

theorem gramSolve_spec {lam : ℝ} (hl : 0 < lam) (j : ℕ) (d : SymPair j → ℝ) :
    (nativeGramMat hl j).mulVec (gramSolve hl j d) = d := by
  unfold gramSolve
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (nativeGram_isUnit_det hl j), Matrix.one_mulVec]

theorem gramSolve_unique {lam : ℝ} (hl : 0 < lam) (j : ℕ) {d s : SymPair j → ℝ}
    (hs : (nativeGramMat hl j).mulVec s = d) : s = gramSolve hl j d :=
  nativeGram_mulVec_injective hl j (hs.trans (gramSolve_spec hl j d).symm)

theorem gramPoly_moment {lam : ℝ} (hl : 0 < lam) (j : ℕ) (d : SymPair j → ℝ) (α : SymPair j) :
    ∫ x, ∫ y, bohrMehlerKernel lam x y * symFeature lam α x y * gramPoly hl j d x y
      ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ) = d α := by
  have hle : bohrRawRadius lam ≤ window lam := ((band_inside hl).trans (window_large hl)).le
  have hpatch_eq : ∀ x, |x| ≤ bohrRawRadius lam → ∀ y, |y| ≤ bohrRawRadius lam →
      bohrMehlerKernel lam x y = patchK lam (window lam) x y := fun x hx y hy =>
    (patch_matches hl (hx.trans hle) (hy.trans hle)).symm
  let s := gramSolve hl j d
  have hspec := congrFun (gramSolve_spec hl j d) α
  have hcont_term (β : SymPair j) :
      Continuous (fun p : ℝ × ℝ =>
        patchK lam (window lam) p.1 p.2 * symFeature lam α p.1 p.2 * symFeature lam β p.1 p.2) :=
    ((patchK_cont_uncurry hl).mul (symFeature_cont lam α)).mul (symFeature_cont lam β)
  have hcont_inner (β : SymPair j) :
      Continuous (fun x => ∫ y,
        patchK lam (window lam) x y * symFeature lam α x y * symFeature lam β x y
        ∂(qLaw hl : Measure ℝ)) := by
    refine continuous_iff_continuousAt.mpr fun x₀ => ?_
    refine continuousAt_of_dominated (bound := fun y =>
        let R := max (|x₀| + 1) (bohrRawRadius lam)
        sSup ((fun p : ℝ × ℝ => ‖patchK lam (window lam) p.1 p.2 *
          symFeature lam α p.1 p.2 * symFeature lam β p.1 p.2‖) ''
          (Icc (-R) R ×ˢ Icc (-R) R))) ?_ ?_ ?_ ?_
    · exact Filter.Eventually.of_forall fun x =>
        ((hcont_term β).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    · refine Metric.eventually_nhds_iff.mpr ⟨1, zero_lt_one, fun x hx => ?_⟩
      filter_upwards [q_band hl] with y hy
      let R := max (|x₀| + 1) (bohrRawRadius lam)
      have hcompR : IsCompact (Icc (-R) R ×ˢ Icc (-R) R) := isCompact_Icc.prod isCompact_Icc
      have hxR : x ∈ Icc (-R) R := by
        rw [Real.dist_eq] at hx
        exact abs_le.mp ((by have := abs_sub_abs_le_abs_sub x x₀; linarith : |x| ≤ |x₀| + 1).trans
          (le_max_left _ _))
      have hyR : y ∈ Icc (-R) R := abs_le.mp ((abs_le.mpr hy).trans (le_max_right _ _))
      exact le_csSup (hcompR.image (hcont_term β).norm).bddAbove ⟨(x, y), ⟨hxR, hyR⟩, rfl⟩
    · exact integrable_const _
    · exact ae_of_all _ fun y => ((hcont_term β).comp (continuous_id.prodMk continuous_const)).continuousAt
  rw [← hspec, Matrix.mulVec, dotProduct]
  have hgram_eq (β : SymPair j) :
      nativeGramMat hl j α β * s β =
      ∫ x, ∫ y, patchK lam (window lam) x y * symFeature lam α x y * (s β * symFeature lam β x y)
        ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ) := by
    unfold nativeGramMat nativeGram
    rw [mul_comm, ← integral_const_mul]
    refine integral_congr_ae ((q_band hl).mono fun x hx => ?_)
    dsimp only
    rw [← integral_const_mul]
    refine integral_congr_ae ((q_band hl).mono fun y hy => ?_)
    dsimp only
    rw [hpatch_eq x (abs_le.mpr hx) y (abs_le.mpr hy)]
    ring
  have hint_x (β : SymPair j) :
      Integrable (fun x => ∫ y,
        patchK lam (window lam) x y * symFeature lam α x y * (s β * symFeature lam β x y)
        ∂(qLaw hl : Measure ℝ)) (qLaw hl : Measure ℝ) := by
    have heq : (fun x => ∫ y,
        patchK lam (window lam) x y * symFeature lam α x y * (s β * symFeature lam β x y)
        ∂(qLaw hl : Measure ℝ)) =
        fun x => s β * ∫ y,
          patchK lam (window lam) x y * symFeature lam α x y * symFeature lam β x y
          ∂(qLaw hl : Measure ℝ) := by
      funext x
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun y => by ring)
    rw [heq]
    exact (native_continuous_integrable hl (hcont_inner β)).const_mul _
  have hint_y (β : SymPair j) (x : ℝ) :
      Integrable (fun y =>
        patchK lam (window lam) x y * symFeature lam α x y * (s β * symFeature lam β x y))
        (qLaw hl : Measure ℝ) :=
    native_continuous_integrable hl (by
      have hk : Continuous (fun y => patchK lam (window lam) x y) := patchK_cont_right hl x
      have ha1 : Continuous (fun y => symFeature lam α x y) :=
        (symFeature_cont lam α).comp (continuous_const.prodMk continuous_id)
      have ha2 : Continuous (fun y => symFeature lam β x y) :=
        (symFeature_cont lam β).comp (continuous_const.prodMk continuous_id)
      exact (hk.mul ha1).mul (continuous_const.mul ha2))
  have hsum : ∑ β : SymPair j, nativeGramMat hl j α β * s β =
      ∫ x, ∫ y, patchK lam (window lam) x y * symFeature lam α x y * gramPoly hl j d x y
        ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ) := by
    simp_rw [hgram_eq]
    rw [← integral_finset_sum _ fun β _ => hint_x β]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    rw [← integral_finset_sum _ fun β _ => hint_y β x]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    dsimp only
    unfold gramPoly symPoly
    rw [Finset.mul_sum]
  change _ = ∑ β : SymPair j, nativeGramMat hl j α β * s β
  rw [hsum]
  refine integral_congr_ae ((q_band hl).mono fun x hx => integral_congr_ae ((q_band hl).mono fun y hy => ?_))
  dsimp only
  rw [hpatch_eq x (abs_le.mpr hx) y (abs_le.mpr hy)]

theorem gramSolve_sup_bound {lam : ℝ} (hl : 0 < lam) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ (j : ℕ) (d : SymPair j → ℝ) (M : ℝ),
      0 ≤ M → (∀ α, |d α| ≤ M) → ∀ α, |gramSolve hl j d α| ≤ C₁ * ((j + 1 : ℕ) : ℝ) ^ 6 * M := by
  obtain ⟨K₀, hK₀, hcoerc⟩ := gram_coercivity hl
  refine ⟨K₀ ^ 2, by positivity, fun j d M hM hd α => ?_⟩
  let s := gramSolve hl j d
  let E := ∑ β, ∑ γ, s β * nativeGram hl j β γ * s γ
  have hEnn : 0 ≤ E := (hcoerc j s α).1
  have hEeq : E = ∑ β, s β * d β := by
    have hspec := gramSolve_spec hl j d
    unfold E
    refine Finset.sum_congr rfl fun β _ => ?_
    have hβ := congrFun hspec β
    rw [Matrix.mulVec, dotProduct] at hβ
    rw [← hβ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun γ _ => by
      unfold nativeGramMat
      dsimp only [s]
      ring
  let S := Finset.univ.sup' ⟨α, Finset.mem_univ α⟩ (fun β : SymPair j => |s β|)
  have hS_ge (β : SymPair j) : |s β| ≤ S := Finset.le_sup' (fun β : SymPair j => |s β|) (Finset.mem_univ β)
  have hS_nn : 0 ≤ S := (abs_nonneg _).trans (hS_ge α)
  have hE_le : E ≤ ((j + 1 : ℕ) : ℝ) ^ 2 * S * M := by
    rw [hEeq]
    calc ∑ β : SymPair j, s β * d β
        ≤ ∑ β : SymPair j, |s β * d β| := Finset.sum_le_sum fun β _ => le_abs_self _
      _ ≤ ∑ _β : SymPair j, S * M := Finset.sum_le_sum fun β _ => by
          rw [abs_mul]
          exact mul_le_mul (hS_ge β) (hd β) (abs_nonneg _) hS_nn
      _ = (Fintype.card (SymPair j) : ℝ) * (S * M) := by simp
      _ ≤ ((j + 1 : ℕ) : ℝ) ^ 2 * (S * M) :=
          mul_le_mul_of_nonneg_right (card_symPair_le j) (mul_nonneg hS_nn hM)
      _ = ((j + 1 : ℕ) : ℝ) ^ 2 * S * M := by ring
  have hS_le : S ≤ K₀ * ((j + 1 : ℕ) : ℝ) ^ 2 * √E := by
    exact Finset.sup'_le _ _ fun β _ => (hcoerc j s β).2
  have hS_sq : S ^ 2 ≤ K₀ ^ 2 * ((j + 1 : ℕ) : ℝ) ^ 6 * M * S := by
    calc S ^ 2 ≤ (K₀ * ((j + 1 : ℕ) : ℝ) ^ 2 * √E) ^ 2 :=
          pow_le_pow_left₀ hS_nn hS_le 2
      _ = K₀ ^ 2 * ((j + 1 : ℕ) : ℝ) ^ 4 * E := by
          rw [mul_pow, mul_pow, Real.sq_sqrt hEnn]; ring
      _ ≤ K₀ ^ 2 * ((j + 1 : ℕ) : ℝ) ^ 4 * (((j + 1 : ℕ) : ℝ) ^ 2 * S * M) :=
          mul_le_mul_of_nonneg_left hE_le (by positivity)
      _ = K₀ ^ 2 * ((j + 1 : ℕ) : ℝ) ^ 6 * M * S := by ring
  have hS_final : S ≤ K₀ ^ 2 * ((j + 1 : ℕ) : ℝ) ^ 6 * M := by
    rcases eq_or_lt_of_le hS_nn with h0 | hpos
    · rw [← h0]; positivity
    · nlinarith [hS_sq, hpos]
  exact (hS_ge α).trans hS_final

theorem chebT_chamber_bound (m : ℕ) {R t : ℝ} (hR : 0 ≤ R) (ht : |t| ≤ R) :
    |chebT m t| ≤ (1 + 2 * R) ^ m := by
  induction m using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [chebT, T_zero]
    | 1 =>
      simp only [chebT, Nat.cast_one, T_one, eval_X, pow_one]
      linarith
    | k + 2 =>
      have hrec : chebT (k + 2) t = 2 * t * chebT (k + 1) t - chebT k t := by
        unfold chebT
        have h := T_add_two ℝ (k : ℤ)
        have hcast : ((k + 2 : ℕ) : ℤ) = (k : ℤ) + 2 := by omega
        have hcast1 : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by omega
        rw [hcast, hcast1, h]
        simp [eval_sub, eval_mul, eval_ofNat, eval_X]
      rw [hrec]
      have hk1 := ih (k + 1) (by omega)
      have hk0 := ih k (by omega)
      have hbase : 0 ≤ 1 + 2 * R := by linarith
      calc |2 * t * chebT (k + 1) t - chebT k t|
          ≤ |2 * t * chebT (k + 1) t| + |chebT k t| := abs_sub _ _
        _ = 2 * |t| * |chebT (k + 1) t| + |chebT k t| := by
            rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        _ ≤ 2 * R * (1 + 2 * R) ^ (k + 1) + (1 + 2 * R) ^ k :=
            add_le_add (mul_le_mul (by linarith) hk1 (abs_nonneg _) (by positivity)) hk0
        _ = (1 + 2 * R) ^ k * (2 * R * (1 + 2 * R) + 1) := by ring
        _ ≤ (1 + 2 * R) ^ k * (1 + 2 * R) ^ 2 := by
            refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hbase k)
            nlinarith [sq_nonneg R]
        _ = (1 + 2 * R) ^ (k + 2) := by ring

theorem gramPoly_measurable {lam : ℝ} (hl : 0 < lam) (d : ∀ j, SymPair j → ℝ) (j : ℕ) :
    Measurable (Function.uncurry (gramPoly hl j (d j))) :=
  (symPoly_cont lam (gramSolve hl j (d j))).measurable

theorem gramPoly_pairGrowth {lam : ℝ} (hl : 0 < lam) (d : ∀ j, SymPair j → ℝ)
    {C : ℝ} (hC : 0 ≤ C) (hd : ∀ j α, |d j α| ≤ C * ((j + 1 : ℕ) : ℝ) ^ 2) :
    PairGrowth (chamber lam) (fun j => gramPoly hl j (d j)) := by
  obtain ⟨C₁, hC₁, hsolve⟩ := gramSolve_sup_bound hl
  let a := bohrRawRadius lam
  have ha := radius_pos hl
  let R := chamber lam / a
  have hR : 0 ≤ R := div_nonneg (chamber_positive hl).le ha.le
  have h1R : 1 ≤ 1 + 2 * R := by linarith
  have hlog : 0 ≤ Real.log (1 + 2 * R) := Real.log_nonneg h1R
  let K := C₁ * C + 10 + 2 * Real.log (1 + 2 * R)
  have hK : 0 ≤ K := by unfold K; positivity
  refine ⟨K, hK, fun j x hx y hy => ?_⟩
  let N : ℝ := ((j + 1 : ℕ) : ℝ)
  have hN1 : (1 : ℝ) ≤ N := by unfold N; exact_mod_cast Nat.succ_pos j
  have hNpos : 0 < N := zero_lt_one.trans_le hN1
  have hx' : |x / a| ≤ R := by
    rw [abs_div, abs_of_pos ha]
    exact div_le_div_of_nonneg_right hx ha.le
  have hy' : |y / a| ≤ R := by
    rw [abs_div, abs_of_pos ha]
    exact div_le_div_of_nonneg_right hy ha.le
  have hfeat (α : SymPair j) : |symFeature lam α x y| ≤ (1 + 2 * R) ^ (2 * j) := by
    unfold symFeature
    have h1 := chebT_chamber_bound α.1.1.val hR hx'
    have h2 := chebT_chamber_bound α.1.2.val hR hy'
    have h3 := chebT_chamber_bound α.1.2.val hR hx'
    have h4 := chebT_chamber_bound α.1.1.val hR hy'
    have hle1 : α.1.1.val + α.1.2.val ≤ 2 * j := by
      have := Nat.lt_succ_iff.mp α.1.1.isLt
      have := Nat.lt_succ_iff.mp α.1.2.isLt
      omega
    have hp1 : |chebT α.1.1.val (x / a) * chebT α.1.2.val (y / a)| ≤ (1 + 2 * R) ^ (2 * j) := by
      rw [abs_mul]
      calc |chebT α.1.1.val (x / a)| * |chebT α.1.2.val (y / a)|
          ≤ (1 + 2 * R) ^ α.1.1.val * (1 + 2 * R) ^ α.1.2.val :=
            mul_le_mul h1 h2 (abs_nonneg _) (pow_nonneg (by linarith) _)
        _ = (1 + 2 * R) ^ (α.1.1.val + α.1.2.val) := (pow_add _ _ _).symm
        _ ≤ (1 + 2 * R) ^ (2 * j) := pow_le_pow_right₀ h1R hle1
    have hp2 : |chebT α.1.2.val (x / a) * chebT α.1.1.val (y / a)| ≤ (1 + 2 * R) ^ (2 * j) := by
      rw [abs_mul]
      calc |chebT α.1.2.val (x / a)| * |chebT α.1.1.val (y / a)|
          ≤ (1 + 2 * R) ^ α.1.2.val * (1 + 2 * R) ^ α.1.1.val :=
            mul_le_mul h3 h4 (abs_nonneg _) (pow_nonneg (by linarith) _)
        _ = (1 + 2 * R) ^ (α.1.2.val + α.1.1.val) := (pow_add _ _ _).symm
        _ ≤ (1 + 2 * R) ^ (2 * j) := pow_le_pow_right₀ h1R (by omega)
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr ((abs_add_le _ _).trans (by linarith))
  have hpoly : |gramPoly hl j (d j) x y| ≤ (C₁ * C) * N ^ 10 * (1 + 2 * R) ^ (2 * j) := by
    unfold gramPoly symPoly
    calc |∑ α : SymPair j, gramSolve hl j (d j) α * symFeature lam α x y|
        ≤ ∑ α : SymPair j, |gramSolve hl j (d j) α * symFeature lam α x y| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _α : SymPair j, (C₁ * N ^ 6 * (C * N ^ 2)) * (1 + 2 * R) ^ (2 * j) := by
          refine Finset.sum_le_sum fun α _ => ?_
          rw [abs_mul]
          exact mul_le_mul
            (hsolve j (d j) (C * N ^ 2) (by positivity) (hd j) α)
            (hfeat α) (abs_nonneg _) (by positivity)
      _ = (Fintype.card (SymPair j) : ℝ) * ((C₁ * N ^ 6 * (C * N ^ 2)) * (1 + 2 * R) ^ (2 * j)) := by
          simp
      _ ≤ N ^ 2 * ((C₁ * N ^ 6 * (C * N ^ 2)) * (1 + 2 * R) ^ (2 * j)) :=
          mul_le_mul_of_nonneg_right (card_symPair_le j) (by positivity)
      _ = (C₁ * C) * N ^ 10 * (1 + 2 * R) ^ (2 * j) := by ring
  have h1 : C₁ * C ≤ exp (C₁ * C * N) := by
    calc C₁ * C ≤ C₁ * C * N := le_mul_of_one_le_right (by positivity) hN1
      _ ≤ exp (C₁ * C * N) := (add_one_le_exp _).trans' (by linarith)
  have h2 : N ^ 10 ≤ exp (10 * N) := by
    have hNexp : N ≤ exp N := (add_one_le_exp N).trans' (by linarith)
    calc N ^ 10 ≤ (exp N) ^ 10 := pow_le_pow_left₀ hNpos.le hNexp 10
      _ = exp (10 * N) := by rw [← exp_nat_mul]; push_cast; ring_nf
  have h3 : (1 + 2 * R) ^ (2 * j) ≤ exp (2 * Real.log (1 + 2 * R) * N) := by
    have hleN : (2 * j : ℕ) ≤ 2 * (j + 1) := by omega
    calc (1 + 2 * R) ^ (2 * j)
        ≤ (1 + 2 * R) ^ (2 * (j + 1)) := pow_le_pow_right₀ h1R hleN
      _ = (exp (Real.log (1 + 2 * R))) ^ (2 * (j + 1)) := by
          rw [Real.exp_log (zero_lt_one.trans_le h1R)]
      _ = exp (2 * Real.log (1 + 2 * R) * N) := by
          rw [← exp_nat_mul]; unfold N; push_cast; ring_nf
  calc |gramPoly hl j (d j) x y|
      ≤ (C₁ * C) * N ^ 10 * (1 + 2 * R) ^ (2 * j) := hpoly
    _ ≤ exp (C₁ * C * N) * exp (10 * N) * exp (2 * Real.log (1 + 2 * R) * N) :=
        mul_le_mul (mul_le_mul h1 h2 (by positivity) (exp_pos _).le) h3 (by positivity) (by positivity)
    _ = exp (K * ((j : ℝ) + 1)) := by
        rw [← exp_add, ← exp_add]
        congr 1
        unfold K N
        push_cast
        ring

#print axioms nativeGram_mulVec_injective
#print axioms nativeGram_isUnit_det
#print axioms gramSolve
#print axioms gramPoly
#print axioms gramSolve_spec
#print axioms gramSolve_unique
#print axioms gramPoly_moment
#print axioms gramSolve_sup_bound
#print axioms chebT_chamber_bound
#print axioms gramPoly_measurable
#print axioms gramPoly_pairGrowth
end SixBirdsBH.Replica.Gravitational.WallInverse
