import SixBirdsBH.Replica.CanonicalQMehlerSeries
import SixBirdsBH.Replica.CanonicalQHermiteTripleMean

/-! The finite-q Mehler kernel acts diagonally on the continuous
q-Hermite polynomials of the same normalized measure. -/
noncomputable section
open Finset MeasureTheory AddCircle
open scoped BigOperators

namespace SixBirdsBH.Replica

def canonicalQCircleGenerator {T : ℝ} (lam : ℝ) (u : ℂ) (x : AddCircle T) : ℂ :=
  (canonicalComplexQPochhammer (canonicalHeatQ lam) (u*fourier (-1) x))⁻¹ *
    (canonicalComplexQPochhammer (canonicalHeatQ lam) (u*fourier 1 x))⁻¹

private theorem normalized_q_hermite_series_term {T : ℝ} (lam : ℝ) (u : ℂ) (n : ℕ) (x : AddCircle T) :
    u^n*canonicalQNormalizedHermite lam (n : ℤ) x =
      canonicalQSeriesTerm lam u n*canonicalCircleQHermite lam n x := by
  simp [canonicalQNormalizedHermite,canonicalQInversePrefix,canonicalQSeriesTerm,div_eq_mul_inv,mul_assoc]

private theorem normalized_q_hermite_generator {T : ℝ} (lam : ℝ) (hlam : 0 < lam)
    (u : ℂ) (hu : ‖u‖ < 1) (x : AddCircle T) :
    HasSum (fun n : ℕ => u^n*canonicalQNormalizedHermite lam (n : ℤ) x) (canonicalQCircleGenerator lam u x) := by
  simpa only [normalized_q_hermite_series_term,canonicalQCircleGenerator] using
    canonical_q_hermite_generating lam hlam u hu x

private theorem complex_tsum_product {f g : ℕ → ℂ}
    (hf : Summable (fun n => ‖f n‖)) (hg : Summable (fun n => ‖g n‖)) :
    (∑' n : ℕ, f n)*(∑' n : ℕ, g n) = ∑' p : ℕ × ℕ, f p.1*g p.2 :=
  hf.of_norm.tsum_mul_tsum hg.of_norm (summable_mul_of_summable_norm hf hg)

set_option maxHeartbeats 600000 in
private theorem q_hermite_weighted_integral {T : ℝ} [Fact (0 < T)] (lam : ℝ) (hlam : 0 < lam)
    (u v : ℂ) (hu : ‖u‖ < 1) (hv : ‖v‖ < 1) (k : ℕ) :
    (∫ x : AddCircle T, canonicalQCircleWeight lam x*canonicalQNormalizedHermite lam (k : ℤ) x *
      canonicalQCircleGenerator lam u x * canonicalQCircleGenerator lam v x ∂haarAddCircle) =
      canonicalQReciprocal lam (u*v) *
        ∑ b ∈ range (k+1), canonicalQSeriesTerm lam u b*canonicalQSeriesTerm lam v (k-b) := by
  let W := canonicalQCircleWeight (T := T) lam
  let N := canonicalQNormalizedHermite (T := T) lam
  let B := canonicalHeatPochhammer lam
  let L (n : ℕ) := ((n : ℝ)+1)*(B^3)⁻¹
  let f (z : ℂ) (n : ℕ) (x : AddCircle T) := z^n*N (n : ℤ) x
  let Lz (z : ℂ) (n : ℕ) := ‖z‖^n*L n
  have hB : 0 < B := (canonical_heat_pochhammer_range lam hlam).1
  have hL₀ (n : ℕ) : 0 ≤ L n := by unfold L; positivity
  have hLz₀ (z : ℂ) (n : ℕ) : 0 ≤ Lz z n := mul_nonneg (pow_nonneg (norm_nonneg _) _) (hL₀ _)
  have hf (z : ℂ) (n : ℕ) (x : AddCircle T) : ‖f z n x‖ ≤ Lz z n := by
    unfold f Lz
    rw [norm_mul,norm_pow]
    exact mul_le_mul_of_nonneg_left (canonical_q_normalized_hermite_norm lam hlam n x)
      (pow_nonneg (norm_nonneg _) _)
  have hLz (z : ℂ) (hz : ‖z‖ < 1) : Summable (Lz z) := by
    have hn := summable_pow_mul_geometric_of_norm_lt_one 1 (r := ‖z‖) (by
      simpa only [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg z)] using hz)
    have hg := summable_geometric_of_lt_one (norm_nonneg z) hz
    have h := (hn.add hg).mul_right ((B^3)⁻¹)
    convert h using 1
    ext n
    simp only [Lz,L,pow_one]
    ring
  have hs (z : ℂ) (hz : ‖z‖ < 1) (x : AddCircle T) : Summable (fun n => ‖f z n x‖) :=
    (hLz z hz).of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => hf z n x)
  obtain ⟨C,hC⟩ := (canonical_q_circle_weight_continuous (T := T) lam hlam).bounded_above_of_compact_support
    (HasCompactSupport.of_compactSpace _)
  have hC₀ : 0 ≤ C := (norm_nonneg _).trans (hC (0 : AddCircle T))
  let g (p : ℕ × ℕ) (x : AddCircle T) := W x*N (k : ℤ) x*(f u p.1 x*f v p.2 x)
  have hg (p : ℕ × ℕ) : Integrable (g p) haarAddCircle := by
    have hN (n : ℤ) := canonical_q_normalized_hermite_continuous (T := T) lam n
    have hF (z : ℂ) (n : ℕ) : Continuous (f z n) := continuous_const.mul (hN n)
    exact (((canonical_q_circle_weight_continuous lam hlam).mul (hN k)).mul
      ((hF u p.1).mul (hF v p.2))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hgn (p : ℕ × ℕ) (x : AddCircle T) : ‖g p x‖ ≤ (C*L k)*(Lz u p.1*Lz v p.2) := by
    simp only [g,norm_mul]
    apply mul_le_mul
    · exact mul_le_mul (hC x) (canonical_q_normalized_hermite_norm lam hlam k x) (norm_nonneg _) hC₀
    · exact mul_le_mul (hf u p.1 x) (hf v p.2 x) (norm_nonneg _) (hLz₀ _ _)
    · positivity
    · exact mul_nonneg hC₀ (hL₀ _)
  have hgs : Summable (fun p => ∫ x, ‖g p x‖ ∂(haarAddCircle : Measure (AddCircle T))) := by
    have hb := ((hLz u hu).mul_of_nonneg (hLz v hv) (hLz₀ u) (hLz₀ v)).mul_left (C*L k)
    apply hb.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _))
    intro p
    simpa using integral_mono (hg p).norm (integrable_const _) (hgn p)
  have hpoint (x : AddCircle T) : W x*N (k : ℤ) x * canonicalQCircleGenerator lam u x * canonicalQCircleGenerator lam v x =
      ∑' p, g p x := by
    have hprod := complex_tsum_product (f := fun i => f u i x) (g := fun j => f v j x)
      (hs u hu x) (hs v hv x)
    have hU : (∑' i : ℕ, f u i x) = canonicalQCircleGenerator lam u x :=
      (normalized_q_hermite_generator lam hlam u hu x).tsum_eq
    have hV : (∑' i : ℕ, f v i x) = canonicalQCircleGenerator lam v x :=
      (normalized_q_hermite_generator lam hlam v hv x).tsum_eq
    rw [hU,hV] at hprod
    rw [mul_assoc, hprod]
    simp only [g,tsum_mul_left]
  have hread (p : ℕ × ℕ) : (∫ x, g p x ∂haarAddCircle) =
      u^p.1*v^p.2*canonicalQTripleCoefficient lam (p.1 : ℤ) (p.2 : ℤ) k := by
    rw [← canonical_q_hermite_triple_mean (T := T) lam hlam (p.1 : ℤ) (p.2 : ℤ) k]
    unfold canonicalQHermiteTripleMean
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x => by dsimp [g,f,N,W]; ring
  change (∫ x, W x*N (k : ℤ) x * canonicalQCircleGenerator lam u x * canonicalQCircleGenerator lam v x ∂haarAddCircle) = _
  simp_rw [hpoint]
  rw [← integral_tsum_of_summable_integral_norm hg hgs]
  simp_rw [hread]
  apply canonical_q_triple_coefficient_sum lam hlam u v _ k
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg u) hv.le).trans_lt hu

def canonicalQCircleMehler {T : ℝ} (lam r : ℝ) (x y : AddCircle T) : ℂ :=
  canonicalComplexQPochhammer (canonicalHeatQ lam) ((r : ℂ)^2) *
    canonicalQCircleGenerator lam ((r : ℂ)*fourier (-1) x) y * canonicalQCircleGenerator lam ((r : ℂ)*fourier 1 x) y

theorem canonical_q_circle_mehler_eigen {T : ℝ} [Fact (0 < T)] (lam r : ℝ)
    (hlam : 0 < lam) (hr₀ : 0 ≤ r) (hr₁ : r < 1) (x : AddCircle T) (k : ℕ) :
    (∫ y : AddCircle T, canonicalQCircleWeight lam y * canonicalQNormalizedHermite lam (k : ℤ) y *
      canonicalQCircleMehler lam r x y ∂haarAddCircle) =
      (r : ℂ)^k * canonicalQNormalizedHermite lam (k : ℤ) x := by
  let u := (r : ℂ)*fourier (-1) x
  let v := (r : ℂ)*fourier 1 x
  let P := canonicalComplexQPochhammer (canonicalHeatQ lam) ((r : ℂ)^2)
  have hnorm (n : ℤ) : ‖(r : ℂ)*fourier n x‖ < 1 := by
    rw [norm_mul, show ‖fourier n x‖ = 1 from Circle.norm_coe _,
      mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr₀]
    exact hr₁
  have huv : u*v=(r : ℂ)^2 := by
    unfold u v
    rw [mul_mul_mul_comm,pow_two,← fourier_add,show (-1 : ℤ)+1=0 by norm_num,fourier_zero,mul_one]
  have hsum := canonical_q_hermite_product_coeff lam hlam (r : ℂ) x k
  have hprod : P*canonicalQReciprocal lam ((r : ℂ)^2)=1 :=
    canonical_q_reciprocal_product lam hlam _ (by
      rw [norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr₀]
      exact pow_lt_one₀ hr₀ hr₁ (by decide))
  have hx (y : AddCircle T) : canonicalQCircleWeight lam y*canonicalQNormalizedHermite lam (k : ℤ) y *
      canonicalQCircleMehler lam r x y =
      P*(canonicalQCircleWeight lam y*canonicalQNormalizedHermite lam (k : ℤ) y *
        canonicalQCircleGenerator lam u y*canonicalQCircleGenerator lam v y) := by
    unfold canonicalQCircleMehler P u v
    ring
  simp_rw [hx]
  rw [integral_const_mul,q_hermite_weighted_integral lam hlam u v (hnorm (-1)) (hnorm 1) k,
    huv,← mul_assoc,hprod,one_mul]
  change (∑ b ∈ range (k+1), canonicalQSeriesTerm lam ((r : ℂ)*fourier (-1) x) b *
    canonicalQSeriesTerm lam ((r : ℂ)*fourier 1 x) (k-b)) = _
  rw [hsum,normalized_q_hermite_series_term]

#print axioms canonical_q_circle_mehler_eigen

end SixBirdsBH.Replica
