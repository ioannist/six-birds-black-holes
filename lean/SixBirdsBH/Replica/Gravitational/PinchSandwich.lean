import SixBirdsBH.Replica.Gravitational.PinchPlain

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.Pinch
open Filter MeasureTheory
open scoped BigOperators Topology
set_option maxHeartbeats 620000


variable {c n k m d : ℕ} {l q r : ℝ} {a b t : Fin c} {Q : Fin c → Fin c → ℝ}
open Polynomial

/-- Conditional reduction, including all correlations with the other colour. -/
def Pair (Q : Fin c → Fin c → ℝ) (a t : Fin c) (p y : ℝ[X]) :=
  ∀ x ∈ plain t, tr Q (Sym t * eval a p * Sym t * x) = tr Q (eval a y * x)

theorem sandwich (Q : Fin c → Fin c → ℝ) (hn : a ≠ t) (p : ℝ[X]) :
    ∃ y : ℝ[X], Pair Q a t p y := by
  induction p using poly with
  | power i =>
    obtain ⟨f,hf⟩ := remove_power Q hn i
    refine ⟨f,fun x hx => ?_⟩
    rw [map_pow (eval a),Polynomial.aeval_X]
    refine outside (P := fun z => tr Q (Sym t * (Sym a)^i * Sym t * z) =
      tr Q (eval a f * z)) hx hf (by simp) ?_ ?_
    · intro x y hp hq
      simp only [mul_add,map_add,hp,hq]
    · intro u y hp
      simp only [mul_smul_comm,map_smul,hp]
  | plus f g hf hg =>
    obtain ⟨u,hu⟩ := hf
    obtain ⟨v,hv⟩ := hg
    refine ⟨u+v,fun x hx => ?_⟩
    simp only [map_add,mul_add,add_mul,hu x hx,hv x hx]
  | scale r f hf =>
    obtain ⟨u,hu⟩ := hf
    refine ⟨r • u,fun x hx => ?_⟩
    simp only [map_smul,mul_smul_comm,smul_mul_assoc,hu x hx]

#print axioms Pair
#print axioms sandwich
end SixBirdsBH.Replica.Gravitational.Pinch
