import SixBirdsBH.Replica.Gravitational.PinchFoldPair
import SixBirdsBH.Replica.CanonicalQJointSpectral

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.Pinch
open Filter MeasureTheory
open scoped BigOperators Topology
set_option maxHeartbeats 620000


open Set AddCircle BohrThermalEmissionContinuumReturn
open SourceLimit hiding X
local instance : Fact (0 < (2*Real.pi : ℝ)) := ⟨by positivity⟩
variable {l : ℝ} (h : 0 < l)

open Polynomial
variable {u v f g p y : ℝ[X]} {n m : ℕ}

theorem bank_cast {R S : Type*} [Semiring R] [Semiring S]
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

theorem scan_pair (q : ℝ) (n m : ℕ) :
    form q (Sym B) (X^n) (X^m) = canonicalQBankTwoPoint q (q^2) n m := by
  let w := B :: List.replicate n A ++ B :: List.replicate m A
  have he : letters w = Sym B * (Sym A)^n * Sym B * (Sym A)^m := by
    simp [w,letters,synchronizedPolynomialWord,Sym,mul_assoc]
  have ha : dye q A A = q := by simp [dye,deg,A]
  have hb : dye q B A = q^2 := by norm_num [dye,deg,A,B]
  simp only [form,link,map_pow,Polynomial.aeval_X,FreeAlgebra.star_ι]
  rw [← he,state,read,canonical_q_scan_two_insertions _ _ _ (by decide : A ≠ B),ha,hb]

abbrev T (l : ℝ) (W : Cell l × Cell l → ℝ) : Tests :=
  fun u v => ∫ p, W p * u.eval p.1.val * v.eval p.2.val ∂pairLaw l

#print axioms bank_cast
#print axioms scan_pair
end SixBirdsBH.Replica.Gravitational.Pinch
