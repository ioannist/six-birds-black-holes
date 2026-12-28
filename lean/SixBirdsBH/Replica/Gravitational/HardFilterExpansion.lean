import SixBirdsBH.Replica.Gravitational.HardFilterBasis

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.HardFilter
open SixBirdsBH.Access.ThermalCoolingHeralded SixBirdsQGGR SixBirdsBH.Replica.Scrambling Filter
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology InnerProductSpace Kronecker
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1300000
variable {k R K : ℕ}

variable {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G]

theorem concat (p q : Poly k) (X : Occ k → G) :
    applied (p ++ q) X = applied p X + applied q X := by
  induction p with
  | nil => simp [applied]
  | cons h t ih =>
    rcases h with ⟨c,w⟩
    rw [List.cons_append,applied,applied,ih,add_assoc]

theorem scale (p : Poly k) (c : ℂ) (X : Occ k → G) :
    applied (p.map fun t => (c*t.1,t.2)) X = c • applied p X := by
  induction p with
  | nil => simp [applied]
  | cons h t ih =>
    rcases h with ⟨a,w⟩
    simp only [List.map_cons,applied,ih,smul_add,mul_smul]

theorem prepend (p : Poly k) (b : Fin k) (X : Occ k → G) :
    applied (p.map fun t => (t.1,b::t.2)) X = lower b (applied p X) := by
  induction p with
  | nil => ext; simp [applied,lower]
  | cons h t ih =>
    rcases h with ⟨a,w⟩
    funext m
    simp only [List.map_cons,applied,ih,Pi.add_apply,Pi.smul_apply,applyWord,lower,smul_add]
    rw [smul_comm (a:ℂ)]

abbrev Act (k : ℕ) (G : Type) := (Occ k → G) → (Occ k → G)
def Realized (f : Act k G) : Prop := ∃ p : Poly k, ∀ X, applied p X = f X

theorem Realized.scale_by {f : Act k G} (h : Realized f) (c : ℂ) :
    Realized (c • f) := by
  obtain ⟨p,hp⟩ := h
  exact ⟨_, fun X => (scale p c X).trans (congrArg (c • ·) (hp X))⟩

theorem Realized.sum {f g : Act k G} (h : Realized f) (e : Realized g) :
    Realized (f + g) := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := e
  exact ⟨p++q,fun X => (concat p q X).trans (congrArg₂ (·+·) (hp X) (hq X))⟩

theorem Realized.on_mode {f : Act k G} (h : Realized f) (b : Fin k) :
    Realized (fun X => lower b (f X)) := by
  obtain ⟨p,hp⟩ := h
  exact ⟨_, fun X => (prepend p b X).trans (congrArg (lower b) (hp X))⟩

#print axioms concat
#print axioms scale
#print axioms prepend
#print axioms Realized.scale_by
#print axioms Realized.sum
#print axioms Realized.on_mode
end SixBirdsBH.Replica.Gravitational.HardFilter
