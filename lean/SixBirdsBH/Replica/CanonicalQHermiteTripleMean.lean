import SixBirdsBH.Replica.CanonicalQHermiteRecurrence
import SixBirdsBH.Replica.CanonicalQTripleCoefficients

/-! Integrated products on the literal q-Hermite probability carrier. -/
noncomputable section
open Finset MeasureTheory AddCircle
open scoped BigOperators

namespace SixBirdsBH.Replica

def canonicalQNormalizedHermite {T : ℝ} (lam : ℝ) (i : ℤ) (θ : AddCircle T) : ℂ :=
  canonicalQInversePrefix lam i * canonicalCircleQHermite lam i.toNat θ

private theorem normalized_hermite_neg {T : ℝ} (lam : ℝ) (i : ℤ) (hi : i < 0) (θ : AddCircle T) :
    canonicalQNormalizedHermite lam i θ = 0 := by
  simp [canonicalQNormalizedHermite,canonicalQInversePrefix,not_le.mpr hi]

private theorem normalized_hermite_zero {T : ℝ} (lam : ℝ) (θ : AddCircle T) :
    canonicalQNormalizedHermite lam 0 θ = 1 := by
  simp [canonicalQNormalizedHermite,canonicalQInversePrefix,canonicalQPochhammerPrefix,
    canonical_q_hermite_circle_zero]

private theorem normalized_hermite_step {T : ℝ} (lam : ℝ) (hlam : 0 < lam) (i : ℤ) (θ : AddCircle T) :
    canonicalCircleQPosition θ * canonicalQNormalizedHermite lam i θ =
      (1-(canonicalHeatQ lam : ℂ)^(i+1))*canonicalQNormalizedHermite lam (i+1) θ +
        canonicalQNormalizedHermite lam (i-1) θ := by
  let a := (canonicalHeatQ lam : ℂ)
  let X := canonicalCircleQPosition θ
  let F := canonicalQInversePrefix lam
  let H (n : ℕ) := canonicalCircleQHermite lam n θ
  let N (j : ℤ) := canonicalQNormalizedHermite lam j θ
  have hN (n : ℕ) : N n = F n * H n := by simp [N,F,H,canonicalQNormalizedHermite]
  have hF (j : ℤ) : (1-a^j)*F j = F (j-1) := canonical_q_inverse_prefix_step lam hlam j
  by_cases hi : 0 ≤ i
  · lift i to ℕ using hi with n
    cases n with
    | zero =>
      change X*N 0 = (1-a^(0+1 : ℤ))*N (0+1)+N (0-1)
      have hN0 : N 0 = 1 := normalized_hermite_zero lam θ
      rw [zero_add,zero_sub,hN0]
      have hNeg : N (-1) = 0 := normalized_hermite_neg lam (-1) (by norm_num) θ
      have h₁ : H 1 = X := canonical_q_hermite_circle_one lam hlam θ
      have hOne : N 1 = F 1 * H 1 := hN 1
      have hf₀ : F 0 = 1 := by simp [F,canonicalQInversePrefix,canonicalQPochhammerPrefix]
      rw [hNeg,hOne,h₁,mul_one,add_zero,← mul_assoc,hF]
      norm_num [hf₀]
    | succ n =>
      change X*N (↑(n+1) : ℤ) = (1-a^((↑(n+1) : ℤ)+1))*N ((↑(n+1) : ℤ)+1)+N ((↑(n+1) : ℤ)-1)
      have hplus : (↑(n+1) : ℤ)+1 = (↑(n+2) : ℤ) := by omega
      have hminus : (↑(n+1) : ℤ)-1 = (n : ℤ) := by omega
      rw [hplus,hminus,hN,hN,hN]
      have hbase : X*H (n+1) = H (n+2)+(1-a^(n+1))*H n :=
        canonical_q_hermite_circle_recurrence lam hlam θ n
      have h₁ : (1-a^(↑(n+2) : ℤ))*F (↑(n+2)) = F (↑(n+1)) := by
        simpa only [← hplus,Int.add_sub_cancel] using hF (↑(n+2))
      have h₂ : (1-a^(n+1))*F (↑(n+1)) = F (n : ℤ) := by
        simpa only [hminus,zpow_natCast] using hF (↑(n+1))
      rw [mul_left_comm X, hbase, mul_add, ← mul_assoc (F (↑(n+1))) (1-a^(n+1)),
        mul_comm (F (↑(n+1))) (1-a^(n+1)),h₂,← mul_assoc,h₁]
  · have hn := normalized_hermite_neg lam i (by omega) θ
    have hn' := normalized_hermite_neg lam (i-1) (by omega) θ
    rw [hn,hn',mul_zero,add_zero]
    by_cases h : i = -1
    · simp [h]
    · rw [normalized_hermite_neg lam (i+1) (by omega),mul_zero]

theorem canonical_q_normalized_hermite_continuous {T : ℝ} (lam : ℝ) (i : ℤ) :
    Continuous (canonicalQNormalizedHermite (T := T) lam i) := by
  unfold canonicalQNormalizedHermite canonicalCircleQHermite
  apply continuous_const.mul
  exact continuous_finset_sum _ (fun _ _ => continuous_const.mul (fourier _).continuous)

theorem canonical_q_normalized_hermite_norm {T : ℝ} (lam : ℝ) (hlam : 0 < lam)
    (n : ℕ) (θ : AddCircle T) :
    ‖canonicalQNormalizedHermite lam (n : ℤ) θ‖ ≤
      ((n : ℝ)+1)*((canonicalHeatPochhammer lam)^3)⁻¹ := by
  let B := canonicalHeatPochhammer lam
  let q := canonicalHeatQ lam
  let P := canonicalQPochhammerPrefix q n
  have hB : 0 < B := (canonical_heat_pochhammer_range lam hlam).1
  have hP : B ≤ P := (canonical_q_pochhammer_prefix_bounds lam hlam n).1
  have hH : ‖canonicalCircleQHermite lam n θ‖ ≤ ((n : ℝ)+1)*((B^2)⁻¹) := by
    unfold canonicalCircleQHermite
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ j ∈ range (n+1), (B^2)⁻¹ := by
        apply sum_le_sum
        intro j _
        have h := canonical_q_choose_bounds lam hlam n j
        rw [norm_mul, show ‖fourier ((n : ℤ)-2*j) θ‖ = 1 from Circle.norm_coe _,
          mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg h.1]
        exact h.2
      _ = _ := by simp [nsmul_eq_mul]
  have hF : ‖canonicalQInversePrefix lam (n : ℤ)‖ ≤ B⁻¹ := by
    change ‖if 0 ≤ (n : ℤ) then (P : ℂ)⁻¹ else 0‖ ≤ B⁻¹
    simp only [Int.natCast_nonneg,if_true,norm_inv,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (hB.trans_le hP)]
    exact inv_anti₀ hB hP
  unfold canonicalQNormalizedHermite
  rw [norm_mul,Int.toNat_natCast]
  refine (mul_le_mul hF hH (norm_nonneg _) (inv_nonneg.mpr hB.le)).trans_eq ?_
  change B⁻¹*(((n : ℝ)+1)*(B^2)⁻¹) = ((n : ℝ)+1)*(B^3)⁻¹
  field_simp [hB.ne']

def canonicalQHermiteTripleMean {T : ℝ} [Fact (0 < T)] (lam : ℝ) (i j k : ℤ) : ℂ :=
  ∫ θ : AddCircle T, canonicalQCircleWeight lam θ * canonicalQNormalizedHermite lam i θ *
    canonicalQNormalizedHermite lam j θ * canonicalQNormalizedHermite lam k θ ∂haarAddCircle

theorem canonical_q_hermite_triple_mean {T : ℝ} [Fact (0 < T)] (lam : ℝ) (hlam : 0 < lam) (i j k : ℤ) :
    canonicalQHermiteTripleMean (T := T) lam i j k = canonicalQTripleCoefficient lam i j k := by
  let M := canonicalQHermiteTripleMean (T := T) lam
  let W := canonicalQCircleWeight (T := T) lam
  let N := canonicalQNormalizedHermite (T := T) lam
  let X := canonicalCircleQPosition (T := T)
  let q := (canonicalHeatQ lam : ℂ)
  have hInt (i j k : ℤ) : Integrable (fun θ : AddCircle T => W θ*N i θ*N j θ*N k θ) haarAddCircle :=
    ((((canonical_q_circle_weight_continuous lam hlam).mul (canonical_q_normalized_hermite_continuous lam i)).mul
      (canonical_q_normalized_hermite_continuous lam j)).mul (canonical_q_normalized_hermite_continuous lam k)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hSym₀ (i j k : ℤ) : M i j k = M j i k := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun θ => by ring
  have hSym (i j k : ℤ) : M i j k = M i k j := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun θ => by ring
  have hAxis (i : ℤ) : M i 0 0 = if i=0 then 1 else 0 := by
    unfold M canonicalQHermiteTripleMean
    simp only [normalized_hermite_zero,mul_one]
    unfold canonicalQNormalizedHermite
    simp_rw [mul_left_comm (canonicalQCircleWeight lam _)]
    rw [integral_const_mul,canonical_q_hermite_circle_mean lam hlam i.toNat]
    by_cases hi : 0 ≤ i
    · have h : i.toNat = 0 ↔ i = 0 := by omega
      by_cases he : i=0 <;> simp [h,he,canonicalQInversePrefix,canonicalQPochhammerPrefix]
    · simp [canonicalQInversePrefix,hi,show i ≠ 0 by omega]
  have hAction (i j k : ℤ) : (1-q^(i+1))*M (i+1) j k+M (i-1) j k =
      ∫ θ, W θ*(X θ*N i θ)*N j θ*N k θ ∂(haarAddCircle (T := T)) := by
    unfold M canonicalQHermiteTripleMean
    rw [← integral_const_mul,← integral_add ((hInt _ _ _).const_mul _) (hInt _ _ _)]
    apply integral_congr_ae
    filter_upwards [] with θ
    change (1-q^(i+1))*(W θ*N (i+1) θ*N j θ*N k θ)+W θ*N (i-1) θ*N j θ*N k θ = _
    rw [normalized_hermite_step lam hlam i]
    ring
  apply canonical_q_triple_coefficient_unique lam hlam M _ hSym hAxis _ i j k
  · intro l m n h
    rcases h with hl | hm | hn
    · simp [M,canonicalQHermiteTripleMean,normalized_hermite_neg lam l hl]
    · simp [M,canonicalQHermiteTripleMean,normalized_hermite_neg lam m hm]
    · simp [M,canonicalQHermiteTripleMean,normalized_hermite_neg lam n hn]
  · intro i j k
    change (1-q^(i+1))*M (i+1) j k+M (i-1) j k = (1-q^(j+1))*M i (j+1) k+M i (j-1) k
    rw [hAction i j k,hSym₀ i (j+1) k,hSym₀ i (j-1) k,hAction j i k]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun θ => by ring

#print axioms canonical_q_hermite_triple_mean

end SixBirdsBH.Replica
