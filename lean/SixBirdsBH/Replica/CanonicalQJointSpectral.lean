import SixBirdsBH.Replica.CanonicalQBankMehlerReturn
import SixBirdsBH.Replica.CanonicalQBankSourceReturn
import SixBirdsBH.Replica.SynchronizedMarginalMoment

/-! Spectral readout of the original synchronized moment at a shared
two-insertion cut. Each bank receives its own two spectral variables. -/
noncomputable section
open MeasureTheory AddCircle

namespace SixBirdsBH.Replica

def canonicalQBankSpectralMoment {T : ℝ} [Fact (0 < T)] (lam r : ℝ) (left right : ℕ) : ℂ :=
  ∫ p : AddCircle T × AddCircle T, canonicalQCircleWeight lam p.1*canonicalQCircleWeight lam p.2 *
    (canonicalQBankCoordinate lam p.1)^left * (canonicalQBankCoordinate lam p.2)^right *
    canonicalQCircleMehler lam r p.1 p.2 ∂((haarAddCircle : Measure (AddCircle T)).prod haarAddCircle)

private theorem canonical_q_bank_two_point_map {R S : Type*} [Semiring R] [Semiring S]
    (f : R →+* S) (q r : R) (left right : ℕ) :
    f (canonicalQBankTwoPoint q r left right) = canonicalQBankTwoPoint (f q) (f r) left right := by
  have h (n k : ℕ) :
      f (((canonicalQBankStep q)^[n] (fun h => r^h * canonicalQBankTail q right h)) k) =
        ((canonicalQBankStep (f q))^[n] (fun h => (f r)^h * canonicalQBankTail (f q) right h)) k := by
    induction n generalizing k with
    | zero => simp [canonical_q_bank_tail_map]
    | succ n ih =>
      simp only [Function.iterate_succ_apply',canonicalQBankStep,map_add,map_mul,map_pow,map_sum,ih]
  exact h left 0

/-- For every ordered word with two interaction slots, the actual joint
moment is the product of the calibrated Mehler moments for the two banks. -/
theorem canonical_two_insertion_source_spectral {T : ℝ} [Fact (0 < T)] {k : ℕ}
    (lam d : ℝ) (hlam : 0 < lam) (hd : 0 < d) (C : Fin k → Fin 3)
    (y z : Fin k) (left right : List (Fin k))
    (hpositions : List.finRange k = y :: (left ++ z :: right)) (hy : C y = 2) (hz : C z = 2)
    (hLeft : ∀ a ∈ left, C a ≠ 2) (hRight : ∀ a ∈ right, C a ≠ 2) :
    (synchronizedMixedMoment (canonicalHeatCrossing lam d) C : ℂ) =
      canonicalQBankSpectralMoment (T := T) lam ((canonicalHeatQ lam)^d)
        (replicaColourPositions C left 0).length (replicaColourPositions C right 0).length *
      canonicalQBankSpectralMoment (T := T) lam ((canonicalHeatQ lam)^d)
        (replicaColourPositions C left 1).length (replicaColourPositions C right 1).length := by
  let q := canonicalHeatQ lam
  let r := q^d
  have hq : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hr₀ : 0 ≤ r := Real.rpow_nonneg (Real.exp_pos _).le _
  have hr₁ : r < 1 := Real.rpow_lt_one (Real.exp_pos _).le hq hd
  have hspec (l m : ℕ) : Complex.ofRealHom (canonicalQBankTwoPoint q r l m) =
      canonicalQBankSpectralMoment (T := T) lam r l m := by
    rw [canonical_q_bank_two_point_map]
    exact canonical_q_bank_two_point_spectral lam r hlam hr₀ hr₁ l m
  rw [canonical_two_insertion_source_transfer lam d C y z left right hpositions hy hz hLeft hRight,
    ← Complex.ofRealHom_eq_coe,map_mul,hspec,hspec]

#print axioms canonical_two_insertion_source_spectral

end SixBirdsBH.Replica
