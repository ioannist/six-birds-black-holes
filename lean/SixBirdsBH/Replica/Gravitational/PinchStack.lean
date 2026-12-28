import SixBirdsBH.Replica.Gravitational.PinchPass
import SixBirdsBH.Replica.SynchronizedMarginalMoment

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.Pinch
open Filter MeasureTheory
open scoped BigOperators Topology
set_option maxHeartbeats 620000


variable {c n k m d : ℕ} {l q r : ℝ} {a b t : Fin c} {Q : Fin c → Fin c → ℝ}
open Polynomial

abbrev Sym (a : Fin c) : SynchronizedAlgebra c := FreeAlgebra.ι ℝ a
abbrev eval (a : Fin c) : ℝ[X] →ₐ[ℝ] SynchronizedAlgebra c := Polynomial.aeval (Sym a)
abbrev tr (Q : Fin c → Fin c → ℝ) := synchronizedTrace Q
abbrev letters (w : List (Fin c)) := synchronizedPolynomialWord w

theorem join (w z : List (Fin c)) : letters (w++z) = letters w * letters z := by
  simp [letters,synchronizedPolynomialWord]

theorem read (Q : Fin c → Fin c → ℝ) (w : List (Fin c)) :
    tr Q (letters w) = replicaWickColourRec Q [] w := by
  rw [tr,letters,synchronized_trace_word,synchronized_mixed_moment_opening_sum,
    replica_opening_sum_eq_scan _ _ _ (replica_finRange_pairwise_lt _),
    replica_scan_moment_eq_colour_rec Q _ [] _ (by simp) (replica_finRange_pairwise_lt _) (by simp)]
  simp

/-- The scan with h copies of A pending is represented by a polynomial,
independently of every remaining colour and of the length of the suffix. -/
theorem stack (Q : Fin c → Fin c → ℝ) (a : Fin c) (h : ℕ) :
    ∃ p : ℝ[X], ∀ w : List (Fin c), scan Q a w h = tr Q (eval a p * letters w) := by
  induction h using Nat.strong_induction_on with
  | h h ih =>
    cases h with
    | zero =>
      refine ⟨1,fun w => ?_⟩
      rw [map_one,one_mul,read];rfl
    | succ h =>
      obtain ⟨p,hp⟩ := ih h (by omega)
      obtain ⟨r,hr⟩ := ih (h-1) (by omega)
      refine ⟨p * X - bracket (Q a a) h • r,fun w => ?_⟩
      have hh := single Q a w h
      rw [hp,hr] at hh
      have hu : letters (a::w) = Sym a * letters w := rfl
      rw [hu,← mul_assoc] at hh
      rw [map_sub,map_mul (eval a),map_smul (eval a),sub_mul,smul_mul_assoc,map_sub,map_smul,
          Polynomial.aeval_X,smul_eq_mul,hh,add_sub_cancel_right]

#print axioms join
#print axioms read
#print axioms stack
end SixBirdsBH.Replica.Gravitational.Pinch
