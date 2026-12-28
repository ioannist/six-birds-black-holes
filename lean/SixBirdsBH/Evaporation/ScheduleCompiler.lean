import SixBirdsBH.Evaporation.GateTransport
import SixBirdsBH.Evaporation.ScheduleDynamics

noncomputable section
open scoped Matrix Kronecker

namespace SixBirdsBH.Evaporation
open SixBirdsQGGR
variable {P : Type*} {n : ℕ} [Fintype P] [DecidableEq P]

def CliffordGate.support : CliffordGate P → Finset P
  | .single _ q => {q}
  | .cx c t _ => {c,t}

namespace LegalSchedule
variable {order : P ≃ Fin n}

def compiledStep (S : LegalSchedule order) (t : Fin n) : List (CliffordGate P) :=
  (S.word t).map (CliffordGate.map ⟨Subtype.val,Subtype.val_injective⟩)

theorem compiledStep_matrix (S : LegalSchedule order) (t : Fin n) :
    cliffordCircuitMatrix (S.compiledStep t) = S.stepPhysical t := by
  have hg (g : CliffordGate (Hole order t.val)) :
      g.map ⟨Subtype.val,Subtype.val_injective⟩ =
        (g.map (Function.Embedding.inr : Hole order t.val ↪ Radiation order t.val ⊕ Hole order t.val)).map
          (physicalCut order t.val).symm.toEmbedding := by
    cases g <;> rfl
  unfold compiledStep
  have hw : (S.word t).map (CliffordGate.map ⟨Subtype.val,Subtype.val_injective⟩) =
      ((S.word t).map (CliffordGate.map (Function.Embedding.inr :
        Hole order t.val ↪ Radiation order t.val ⊕ Hole order t.val))).map
          (CliffordGate.map (physicalCut order t.val).symm.toEmbedding) := by
    rw [List.map_map]
    congr 1
    funext g
    exact hg g
  rw [hw,cliffordWord_map_equiv,cliffordWord_map_inr]
  rfl

/-- Flattened named-wire primitives, still listed in execution order. -/
def compiled (S : LegalSchedule order) : ℕ → List (CliffordGate P)
  | 0 => []
  | t+1 => if h : t<n then S.compiled t ++ S.compiledStep ⟨t,h⟩ else S.compiled t

theorem compiled_matrix (S : LegalSchedule order) (t : ℕ) :
    cliffordCircuitMatrix (S.compiled t) = S.cumulative t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [compiled,cumulative]
    split
    · rw [cliffordCircuit_append,compiledStep_matrix,ih]
    · exact ih

theorem compiled_absorbing (S : LegalSchedule order) (t : ℕ) (ht : n ≤ t) :
    S.compiled t = S.compiled n := by
  induction t, ht using Nat.le_induction with
  | base => rfl
  | succ t ht ih => simpa [compiled,show ¬t<n by omega] using ih

/-- Every emitted primitive really addresses an active hole coordinate. -/
theorem compiledStep_legal (S : LegalSchedule order) (t : Fin n)
    (g : CliffordGate P) (hg : g ∈ S.compiledStep t) :
    ∀ p ∈ g.support, t.val ≤ (order p).val := by
  obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hg
  cases g with
  | single g q => simpa [CliffordGate.map,CliffordGate.support] using q.property
  | cx c q h =>
    intro p hp
    simp only [CliffordGate.map,CliffordGate.support,Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact c.property
    · exact q.property

end LegalSchedule
end SixBirdsBH.Evaporation
