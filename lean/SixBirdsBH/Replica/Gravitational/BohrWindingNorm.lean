import SixBirdsBH.Replica.Gravitational.BohrLatentModePrice
import SixBirdsBH.Replica.Gravitational.BohrPairSourceNorm
import Mathlib.Analysis.SpecificLimits.Normed

/-! Absolute winding-series bounds for the same clipped scalar modes and
the physical Schur multiplier with its two-energy price. -/
noncomputable section
open Matrix
open scoped Matrix Matrix.Norms.L2Operator

namespace SixBirdsBH.Replica.Gravitational

/-- The envelope of the winding correction is summable at the original
polynomial and geometric rates. Index `n` refers to positive mode `n+1`. -/
theorem bohr_winding_mode_price_summable (L P : ℕ → ℝ) (hL : ∀ n, 0 ≤ L n)
    (hP : ∀ n, 0 ≤ P n) (p d η lam : ℝ) (hd : 0 ≤ d)
    (hlam : 0 < lam) (hη : η < 3*lam/2)
    (hLbound : ∀ n, L n ≤ 1+d*(n+1 : ℝ)^2*Real.exp (η*(n+1 : ℝ)))
    (hPbound : ∀ n, P n ≤ p*(n+1 : ℝ)*Real.exp (-(3*lam/2)*(n+1 : ℝ))) :
    Summable (fun n : ℕ => (n+1 : ℝ)^2*L n*P n) := by
  let r := Real.exp (-(3*lam/2))
  let s := Real.exp (η-3*lam/2)
  have hr : ‖r‖ < 1 := by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_lt_one_iff]
    linarith
  have hs : ‖s‖ < 1 := by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_lt_one_iff]
    linarith
  have hs₀ : Summable (fun n : ℕ => (n+1 : ℝ)^3*r^(n+1)) := by
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
      ((summable_nat_add_iff 1).2 (summable_pow_mul_geometric_of_norm_lt_one 3 hr))
  have hs₁ : Summable (fun n : ℕ => (n+1 : ℝ)^5*s^(n+1)) := by
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
      ((summable_nat_add_iff 1).2 (summable_pow_mul_geometric_of_norm_lt_one 5 hs))
  refine ((hs₀.mul_left p).add (hs₁.mul_left (p*d))).of_nonneg_of_le
    (fun n => mul_nonneg (mul_nonneg (sq_nonneg _) (hL n)) (hP n)) ?_
  intro n
  have h := mul_le_mul (hLbound n) (hPbound n) (hP n) (by positivity)
  rw [mul_assoc ((n+1 : ℝ)^2)]
  refine (mul_le_mul_of_nonneg_left h (sq_nonneg (n+1 : ℝ))).trans_eq ?_
  dsimp [r, s]
  simp_rw [← Real.exp_nat_mul, Nat.cast_add, Nat.cast_one]
  rw [show (n+1 : ℝ)*(η-3*lam/2) = η*(n+1 : ℝ)+(-(3*lam/2)*(n+1 : ℝ)) by ring,
    Real.exp_add, mul_comm (n+1 : ℝ) (-(3*lam/2))]
  ring

/-- One source's winding matrix, with multiplier evaluated at its own
energies and all scalar modes clipped before any thermal readout. -/
def bohrWindingSchur {D : ℕ} (R : Fin D → Fin D → ℝ)
    (C : Matrix (Fin D) (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ :=
  fun i j => Complex.ofReal (R i j)*C i j

def bohrWindingIncrement {D : ℕ} (X L : ℕ → ℝ) (R : ℕ → Fin D → Fin D → ℝ)
    (C : Matrix (Fin D) (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ :=
  ∑' n : ℕ, Complex.ofReal (bohrScalarModeClip ((D : ℝ)^(1/8 : ℝ)*(n+1 : ℝ)^2*L n) (X n)/D) •
    bohrWindingSchur (R n) C

/-- The winding increment charges the same base source and the actual
clipped modes. Its exact factor tends to zero as `D^(-7/8)`. -/
theorem bohr_winding_matrix_norm {D : ℕ} (hD : 0 < D) (X L P : ℕ → ℝ)
    (R : ℕ → Fin D → Fin D → ℝ) (C : Matrix (Fin D) (Fin D) ℂ)
    (hL : ∀ n, 0 ≤ L n)
    (hR : ∀ n, ‖bohrWindingSchur (R n) C‖ ≤ P n * ‖C‖)
    (hs : Summable (fun n : ℕ => (n+1 : ℝ)^2*L n*P n)) :
    ‖bohrWindingIncrement X L R C‖ ≤ bohrLatentScale D * ‖C‖ * (∑' n : ℕ, (n+1 : ℝ)^2*L n*P n) := by
  let term (n : ℕ) : Matrix (Fin D) (Fin D) ℂ :=
    Complex.ofReal (bohrScalarModeClip ((D : ℝ)^(1/8 : ℝ)*(n+1 : ℝ)^2*L n) (X n)/D) •
      bohrWindingSchur (R n) C
  let b := bohrLatentScale D * ‖C‖
  have hbound (n : ℕ) : ‖term n‖ ≤ b*((n+1 : ℝ)^2*L n*P n) := by
    let c := (D : ℝ) ^ (1/8 : ℝ) * (n+1 : ℝ)^2*L n
    have hc : 0 ≤ c := by dsimp [c]; have := hL n; positivity
    have hclip : |bohrScalarModeClip c (X n)| ≤ c := by
      rw [bohrScalarModeClip, abs_le]
      exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
    have hD' : (0 : ℝ) < D := by exact_mod_cast hD
    let M := bohrWindingSchur (R n) C
    have hMR : ‖M‖ ≤ P n * ‖C‖ := hR n
    change ‖Complex.ofReal (bohrScalarModeClip c (X n)/D) • M‖ ≤ _
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_nonneg hD'.le]
    exact (mul_le_mul (div_le_div_of_nonneg_right hclip hD'.le) hMR (norm_nonneg M)
      (div_nonneg hc hD'.le)).trans_eq (by dsimp [b, c, bohrLatentScale]; ring)
  have hbs : Summable (fun n : ℕ => b*((n+1 : ℝ)^2*L n*P n)) := hs.mul_left b
  have hts : Summable (fun n => ‖term n‖) := hbs.of_nonneg_of_le (fun _ => norm_nonneg _) hbound
  change ‖∑' n : ℕ, term n‖ ≤ b * _
  rw [← tsum_mul_left]
  exact (norm_tsum_le_tsum_norm hts).trans (hts.tsum_le_tsum hbound hbs)

#print axioms bohr_winding_mode_price_summable
#print axioms bohr_winding_matrix_norm

end SixBirdsBH.Replica.Gravitational
