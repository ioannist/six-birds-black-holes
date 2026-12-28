import SixBirdsBH.Replica.CanonicalQHermiteMean
import SixBirdsBH.Replica.CanonicalQReciprocal

/-! The exact continuous q-Hermite generating series for the same
finite-q probability density. -/
noncomputable section
open Finset Filter
open scoped BigOperators Topology

namespace SixBirdsBH.Replica

theorem canonical_q_hermite_product_coeff {T : ℝ} (lam : ℝ) (hlam : 0 < lam)
    (z : ℂ) (θ : AddCircle T) (n : ℕ) :
    (∑ j ∈ range (n+1), canonicalQSeriesTerm lam (z*fourier (-1) θ) j *
      canonicalQSeriesTerm lam (z*fourier 1 θ) (n-j)) =
      canonicalQSeriesTerm lam z n * canonicalCircleQHermite lam n θ := by
  let q := canonicalHeatQ lam
  have hq₀ : 0 ≤ q := (Real.exp_pos _).le
  have hq₁ : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hP (k : ℕ) : (canonicalQPochhammerPrefix q k : ℂ) ≠ 0 := by
    exact_mod_cast (canonical_q_pochhammer_prefix_pos hq₀ hq₁ k).ne'
  rw [canonicalCircleQHermite,mul_sum]
  apply sum_congr rfl
  intro j hj
  have hj' : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
  have hp (m : ℤ) (k : ℕ) : (fourier m θ)^k = fourier ((k : ℤ)*m) θ := by
    simpa only [zpow_natCast] using canonical_fourier_zpow_at m k θ
  have hchar : (fourier (-1) θ)^j*(fourier 1 θ)^(n-j) = fourier ((n : ℤ)-2*j) θ := by
    rw [hp,hp,← fourier_add]
    congr 2
    rw [Int.ofNat_sub hj']
    ring
  have hnorm (a b c d e f : ℂ) : a*b/c*(d*e/f) = (a*d)*(b*e)/(c*f) := by ring
  have hf : (canonicalQChoose q n j : ℂ) = (canonicalQPochhammerPrefix q n : ℂ) /
      ((canonicalQPochhammerPrefix q j : ℂ)*(canonicalQPochhammerPrefix q (n-j) : ℂ)) := by
    rw [canonicalQChoose,if_pos hj']
    push_cast
    rfl
  unfold canonicalQSeriesTerm
  change (z*fourier (-1) θ)^j/(canonicalQPochhammerPrefix q j : ℂ)*
      ((z*fourier 1 θ)^(n-j)/(canonicalQPochhammerPrefix q (n-j) : ℂ)) =
    (z^n/(canonicalQPochhammerPrefix q n : ℂ))*((canonicalQChoose q n j : ℂ)*fourier ((n : ℤ)-2*j) θ)
  rw [mul_pow,mul_pow,hnorm,hchar,← pow_add,Nat.add_sub_of_le hj',hf]
  field_simp [hP]

/-- The finite-q q-Hermite generating function, with actual convergence
of its series on the entire open disk. -/
theorem canonical_q_hermite_generating {T : ℝ} (lam : ℝ) (hlam : 0 < lam) (z : ℂ) (hz : ‖z‖ < 1)
    (θ : AddCircle T) :
    HasSum (fun n : ℕ => canonicalQSeriesTerm lam z n * canonicalCircleQHermite lam n θ)
      ((canonicalComplexQPochhammer (canonicalHeatQ lam) (z*fourier (-1) θ))⁻¹ *
        (canonicalComplexQPochhammer (canonicalHeatQ lam) (z*fourier 1 θ))⁻¹) := by
  let zNeg := z*fourier (-1) θ
  let zPos := z*fourier 1 θ
  have hz₀ (j : ℤ) : ‖z*fourier j θ‖ < 1 := by
    rw [norm_mul,show ‖fourier j θ‖ = 1 from Circle.norm_coe _,mul_one]
    exact hz
  have hsNeg := (canonical_q_reciprocal_summable lam hlam zNeg (hz₀ (-1))).norm
  have hsPos := (canonical_q_reciprocal_summable lam hlam zPos (hz₀ 1)).norm
  have h := hasSum_sum_range_mul_of_summable_norm hsNeg hsPos
  change HasSum _ (canonicalQReciprocal lam zNeg*canonicalQReciprocal lam zPos) at h
  rw [canonical_q_reciprocal_eq_inv lam hlam zNeg (hz₀ (-1)),
    canonical_q_reciprocal_eq_inv lam hlam zPos (hz₀ 1)] at h
  simpa only [zNeg,zPos,canonical_q_hermite_product_coeff lam hlam z θ] using h

#print axioms canonical_q_hermite_generating

end SixBirdsBH.Replica
