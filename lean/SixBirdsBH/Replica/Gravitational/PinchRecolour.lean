import SixBirdsBH.Replica.Gravitational.PinchMarks

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.Pinch
open Filter MeasureTheory
open scoped BigOperators Topology
set_option maxHeartbeats 620000


variable {c n k m d : ℕ} {l q r : ℝ} {a b t : Fin c} {Q : Fin c → Fin c → ℝ}
open Polynomial

abbrev recolour {c d : ℕ} (f : Fin c → Fin d) : SynchronizedAlgebra c →ₐ[ℝ] SynchronizedAlgebra d :=
  FreeAlgebra.lift ℝ (fun i => Sym (f i))

theorem basis_induction {P : SynchronizedAlgebra c → Prop} (x : SynchronizedAlgebra c)
    (basis : ∀ w : List (Fin c), P (letters w))
    (plus : ∀ f g, P f → P g → P (f + g))
    (scale : ∀ (u : ℝ) f, P f → P (u • f)) : P x := by
  let e : SynchronizedAlgebra c ≃ₐ[ℝ] MonoidAlgebra ℝ (FreeMonoid (Fin c)) := FreeAlgebra.equivMonoidAlgebraFreeMonoid
  rw [← e.symm_apply_apply x]
  induction e x using Finsupp.induction_linear with
  | zero => simpa using scale 0 _ (basis [])
  | add p q hp hq => rw [map_add]; exact plus _ _ hp hq
  | single w r =>
    have he : e.symm (MonoidAlgebra.single w r) = r • letters (FreeMonoid.toList w) := by
      change MonoidAlgebra.lift ℝ (SynchronizedAlgebra c) _
        (FreeMonoid.lift (FreeAlgebra.ι ℝ)) (MonoidAlgebra.single w r) = _
      rw [MonoidAlgebra.lift_single]
      have hw : w = FreeMonoid.ofList (FreeMonoid.toList w) := by simp
      conv_lhs => rw [hw,FreeMonoid.lift_ofList]
      rfl
    rw [show (Finsupp.single w r : MonoidAlgebra ℝ (FreeMonoid (Fin c))) =
      MonoidAlgebra.single w r from rfl,he]
    exact scale _ _ (basis _)

theorem recolour_sym (f : Fin c → Fin d) (i : Fin c) : recolour f (Sym i) = Sym (f i) := by
  simp [Sym,recolour]

theorem recolour_word (f : Fin c → Fin d) (w : List (Fin c)) :
    recolour f (letters w) = letters (w.map f) := by
  simp [letters,synchronizedPolynomialWord,recolour,Sym,List.map_map,Function.comp_def,map_list_prod]

theorem colour_law {Q' : Fin d → Fin d → ℝ} (f : Fin c → Fin d)
    (hf : Function.Injective f) (h : ∀ i j, Q' (f i) (f j) = Q i j)
    (x : SynchronizedAlgebra c) : tr Q' (recolour f x) = tr Q x := by
  induction x using basis_induction with
  | plus x y hx hy => simp only [map_add,hx,hy]
  | scale u x hx => simp only [map_smul,hx]
  | basis w =>
    rw [recolour_word,footprint,tr,synchronized_trace_word]
    simp only [synchronizedMixedMoment,synchronized_pair_matches_iff,
      Function.comp_apply,hf.eq_iff,synchronizedPairColour,h]

#print axioms basis_induction
#print axioms recolour_sym
#print axioms recolour_word
#print axioms colour_law
end SixBirdsBH.Replica.Gravitational.Pinch
