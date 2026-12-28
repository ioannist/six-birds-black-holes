import SixBirdsBH.Replica.CanonicalQBankScan
import SixBirdsBH.Replica.CanonicalTwoInsertionPairings
import SixBirdsBH.Replica.CanonicalQBankSpectral

/-! Single-field moments on the original synchronized trace and the
resulting finite-regulator geometric growth bound. -/
noncomputable section
open MeasureTheory AddCircle
open scoped BigOperators

namespace SixBirdsBH.Replica

theorem synchronized_trace_single_colour_moment {c : ℕ} (Q : Fin c → Fin c → ℝ)
    (A : Fin c) (n : ℕ) :
    synchronizedTrace Q ((FreeAlgebra.ι ℝ A)^n) = canonicalQBankTail (Q A A) n 0 := by
  let l := List.replicate n A
  have hl : synchronizedPolynomialWord l = (FreeAlgebra.ι ℝ A : SynchronizedAlgebra c)^n := by
    simp [l,synchronizedPolynomialWord]
  rw [← hl,synchronized_trace_word,synchronized_mixed_moment_opening_sum,
    replica_opening_sum_eq_scan _ _ _ (replica_finRange_pairwise_lt _),
    replica_scan_moment_eq_colour_rec Q _ [] _ (by simp) (replica_finRange_pairwise_lt _) (by simp)]
  have hcol : (List.finRange l.length).map l.get = List.replicate n A := by
    have hget (j : Fin l.length) : l.get j = A := by simp [l,List.get_eq_getElem]
    calc
      _ = (List.finRange l.length).map (fun _ => A) := List.map_congr_left (fun j _ => hget j)
      _ = _ := by simp [l]
  rw [hcol]
  exact canonical_q_scan_pure_tail Q A n 0

private theorem canonical_q_bank_tail_succ {R : Type*} [Semiring R] (q : R) (n h : ℕ) :
    canonicalQBankTail q (n+1) h = canonicalQBankStep q (canonicalQBankTail q n) h := by
  unfold canonicalQBankTail
  rw [Function.iterate_succ_apply']

theorem canonical_q_bank_tail_map {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S)
    (q : R) (n h : ℕ) : f (canonicalQBankTail q n h) = canonicalQBankTail (f q) n h := by
  induction n generalizing h with
  | zero =>
    by_cases h₀ : h=0 <;> simp [canonicalQBankTail,h₀]
  | succ n ih =>
    rw [canonical_q_bank_tail_succ,canonical_q_bank_tail_succ]
    simp [canonicalQBankStep,map_sum,ih]

theorem synchronized_trace_single_colour_growth {c : ℕ} (Q : Fin c → Fin c → ℝ)
    (A : Fin c) (lam : ℝ) (hlam : 0 < lam) (hdiag : Q A A = canonicalHeatQ lam) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ,
      |synchronizedTrace Q ((FreeAlgebra.ι ℝ A)^n)| ≤ B*(2/Real.sqrt (1-canonicalHeatQ lam))^n := by
  letI : Fact (0 < (2*Real.pi : ℝ)) := ⟨by positivity⟩
  let X := AddCircle (2*Real.pi)
  let W := canonicalQCircleWeight (T := 2*Real.pi) lam
  let u := canonicalQBankCoordinate (T := 2*Real.pi) lam
  let R := 2/Real.sqrt (1-canonicalHeatQ lam)
  let μ : Measure X := haarAddCircle
  let B := ∫ θ : X, ‖W θ‖ ∂μ
  have hB : 0 ≤ B := integral_nonneg (fun _ => norm_nonneg _)
  have hWI : Integrable W μ := (canonical_q_circle_weight_continuous lam hlam).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  refine ⟨B,hB,?_⟩
  intro n
  have hT := canonical_q_bank_tail_spectral (T := 2*Real.pi) lam hlam n 0
  have h : (synchronizedTrace Q ((FreeAlgebra.ι ℝ A)^n) : ℂ) = ∫ θ : X, W θ*(u θ)^n ∂μ := by
    rw [synchronized_trace_single_colour_moment,hdiag]
    have hh := canonical_q_bank_tail_map Complex.ofRealHom (canonicalHeatQ lam) n 0
    rw [← Complex.ofRealHom_eq_coe,hh]
    simpa only [Complex.ofRealHom_eq_coe,canonical_q_scaled_hermite_zero,mul_one,W,u,μ] using hT.symm
  rw [← Real.norm_eq_abs,← Complex.norm_real,h]
  calc
    _ ≤ ∫ θ : X, ‖W θ*(u θ)^n‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ θ : X, ‖W θ‖*R^n ∂μ := by
      have hcont : Continuous (fun θ : X => W θ*(u θ)^n) :=
        (canonical_q_circle_weight_continuous lam hlam).mul ((canonical_q_bank_coordinate_continuous lam).pow n)
      have hI : Integrable (fun θ : X => W θ*(u θ)^n) μ :=
        hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      apply integral_mono hI.norm (hWI.norm.mul_const _)
      intro θ
      change ‖W θ*(u θ)^n‖ ≤ ‖W θ‖*R^n
      rw [norm_mul,norm_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
        (canonical_q_bank_coordinate_norm lam hlam θ) n) (norm_nonneg _)
    _ = _ := by rw [integral_mul_const]

#print axioms synchronized_trace_single_colour_moment
#print axioms canonical_q_bank_tail_map
#print axioms synchronized_trace_single_colour_growth

end SixBirdsBH.Replica
