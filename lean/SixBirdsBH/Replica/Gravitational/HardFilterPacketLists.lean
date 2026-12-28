import SixBirdsBH.Replica.Gravitational.HardFilterUniform

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.HardFilter
open SixBirdsBH.Access.ThermalCoolingHeralded SixBirdsQGGR SixBirdsBH.Replica.Scrambling Filter
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology InnerProductSpace Kronecker
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1300000
variable {k R K : ℕ}

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
variable (a : U → H → H) {m n : ℕ}

def word (f : Fin n → U) : Word n → H → H
  | [], x => x
  | b::w, x => a (f b) (word f w x)

def evalPoly (f : Fin n → U) : Poly n → H → H
  | [], _ => 0
  | (z,w)::p, x => z • word a f w x + evalPoly f p x

def embed (e : Fin n → Fin m) (P : Poly n) : Poly m := P.map fun u => (u.1,u.2.map e)

omit [CompleteSpace H] [NormedAddCommGroup U] [InnerProductSpace ℂ U] in
theorem relabel (f : Fin n → U) (g : Fin m → U) (e : Fin n → Fin m)
    (h : ∀ j, g (e j) = f j) (P : Poly n) (x : H) :
    evalPoly a g (embed e P) x = evalPoly a f P x := by
  have hw (w : Word n) : word a g (w.map e) x = word a f w x := by
    induction w with
    | nil => rfl
    | cons b w ih => simp only [List.map_cons,word,h,ih]
  induction P with
  | nil => rfl
  | cons hd t ih =>
    rcases hd with ⟨z,w⟩
    rw [show embed e ((z,w)::t) = (z,w.map e)::embed e t by rfl,evalPoly,evalPoly,ih,hw]

omit [CompleteSpace H] [NormedAddCommGroup U] [InnerProductSpace ℂ U] in
theorem unite (r : Fin 2 → ℕ) (f : ∀ i, Fin (r i) → U) (P : ∀ i, Poly (r i)) :
    ∃ (n : ℕ) (g : Fin n → U) (Q : Fin 2 → Poly n), ∀ i x,
    evalPoly a g (Q i) x = evalPoly a (f i) (P i) x := by
  let e := Fintype.equivFin (Σ i, Fin (r i))
  let fg : (Σ i, Fin (r i)) → U := fun t => f t.1 t.2
  let g := fg ∘ e.symm
  refine ⟨_,g,fun i => embed (fun j => e ⟨i,j⟩) (P i), fun i x => ?_⟩
  exact relabel a (f i) g _ (fun j => by change fg (e.symm (e ⟨i,j⟩)) = _; rw [e.symm_apply_apply]) _ _

#print axioms word
#print axioms evalPoly
#print axioms embed
#print axioms relabel
#print axioms unite
end SixBirdsBH.Replica.Gravitational.HardFilter
