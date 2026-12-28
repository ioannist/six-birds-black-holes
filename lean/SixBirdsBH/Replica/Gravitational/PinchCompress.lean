import SixBirdsBH.Replica.Gravitational.PinchStack

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.Pinch
open Filter MeasureTheory
open scoped BigOperators Topology
set_option maxHeartbeats 620000


variable {c n k m d : ℕ} {l q r : ℝ} {a b t : Fin c} {Q : Fin c → Fin c → ℝ}
open Polynomial

theorem compressed (Q : Fin c → Fin c → ℝ) (a t : Fin c) (k h : ℕ) :
    ∃ p : ℝ[X], ∀ w : List (Fin c),
    ((canonicalQBankStep (Q a a))^[k] (fun n => (Q t a)^n * scan Q a w n)) h =
      tr Q (eval a p * letters w) := by
  induction k generalizing h with
  | zero =>
    obtain ⟨p,hp⟩ := stack Q a h
    refine ⟨(Q t a)^h • p,fun w => ?_⟩
    rw [Function.iterate_zero_apply,map_smul,smul_mul_assoc,map_smul,smul_eq_mul,hp]
  | succ k ih =>
    obtain ⟨p,hp⟩ := ih (h+1)
    obtain ⟨r,hr⟩ := ih (h-1)
    refine ⟨p + bracket (Q a a) h • r,fun w => ?_⟩
    rw [Function.iterate_succ_apply',canonicalQBankStep,hp,hr,map_add,map_smul,add_mul,
      smul_mul_assoc,map_add,map_smul,smul_eq_mul]
    rfl

theorem remove_power (Q : Fin c → Fin c → ℝ) (hne : a ≠ t) (k : ℕ) :
    ∃ p : ℝ[X], ∀ w : List (Fin c), t ∉ w →
      tr Q (Sym t * (Sym a)^k * Sym t * letters w) = tr Q (eval a p * letters w) := by
  obtain ⟨p,hp⟩ := compressed Q a t k 0
  refine ⟨p,fun w hw => ?_⟩
  have he : Sym t * Sym a ^ k * Sym t * letters w =
      letters (t :: (List.replicate k a ++ t :: w)) := by
    simp [letters,synchronizedPolynomialWord,Sym,mul_assoc]
  rw [he,read,replicaWickColourRec]
  simp only [List.length_nil,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  exact (cross Q a t hne w hw k 0).trans (hp w)

#print axioms compressed
#print axioms remove_power
end SixBirdsBH.Replica.Gravitational.Pinch
