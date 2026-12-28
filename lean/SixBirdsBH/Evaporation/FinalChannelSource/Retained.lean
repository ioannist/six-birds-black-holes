import SixBirdsBH.Evaporation.ScheduleFuture
import SixBirdsBH.Recovery.CoherentRadiation

noncomputable section
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Evaporation.FinalChannelSource
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
variable {P E : Type*} [Fintype P] [DecidableEq P] [Fintype E] [DecidableEq E]
  {n : ℕ} {order : P ≃ Fin n}

/-- Restrict an ACTUALLY supported physical gate; no factorization assumption. -/
def restrictGate (t : ℕ) (g : CliffordGate P)
    (hg : ∀p∈g.support,t≤(order p).val) : CliffordGate (Hole order t) :=
  match g with
  | .single a q => .single a ⟨q,hg q (by simp [CliffordGate.support])⟩
  | .cx c q h => .cx ⟨c,hg c (by simp [CliffordGate.support])⟩
      ⟨q,hg q (by simp [CliffordGate.support])⟩ (by intro he; exact h (congrArg Subtype.val he))

theorem restrictGate_map (t : ℕ) (g : CliffordGate P)
    (hg : ∀p∈g.support,t≤(order p).val) :
    (restrictGate t g hg).map ⟨Subtype.val,Subtype.val_injective⟩=g := by
  cases g <;> rfl

def futureHoleWord (S : LegalSchedule order) (t r : ℕ) : List (CliffordGate (Hole order t)) :=
  (S.remaining t r).attach.map (fun g=>restrictGate t g.val (S.remaining_gate_legal t r g.val g.property))

theorem futureHoleWord_lift (S : LegalSchedule order) (t r : ℕ) :
    (futureHoleWord S t r).map (CliffordGate.map ⟨Subtype.val,Subtype.val_injective⟩)=S.remaining t r := by
  simp only [futureHoleWord,List.map_map,Function.comp_def,restrictGate_map]
  exact List.attach_map_subtype_val _

theorem holeWord_cut (t : ℕ) (word : List (CliffordGate (Hole order t))) :
    relocate (cutBasisEquiv (physicalCut order t))
      (cliffordCircuitMatrix (word.map (CliffordGate.map ⟨Subtype.val,Subtype.val_injective⟩)))=
        (1 : CMatrix (Basis (Radiation order t)) _) ⊗ₖ cliffordCircuitMatrix word := by
  have hg (g : CliffordGate (Hole order t)) :
      g.map ⟨Subtype.val,Subtype.val_injective⟩ =
        (g.map (Function.Embedding.inr : Hole order t ↪ Radiation order t ⊕ Hole order t)).map
          (physicalCut order t).symm.toEmbedding := by cases g <;> rfl
  have hw : word.map (CliffordGate.map ⟨Subtype.val,Subtype.val_injective⟩)=
      (word.map (CliffordGate.map (Function.Embedding.inr :
        Hole order t ↪ Radiation order t ⊕ Hole order t))).map
          (CliffordGate.map (physicalCut order t).symm.toEmbedding) := by
    rw [List.map_map]; congr 1; funext g; exact hg g
  rw [hw,cliffordWord_map_equiv,cliffordWord_map_inr]
  unfold cutBasisEquiv
  rw [← relocate_trans]
  rw [show wireBasisEquiv (physicalCut order t).symm =
    (wireBasisEquiv (physicalCut order t)).symm from rfl,relocate_inverse]
  exact relocate_inverse _ _

theorem future_cut_matrix (S : LegalSchedule order) (t r : ℕ) :
    relocate (cutBasisEquiv (physicalCut order t)) (cliffordCircuitMatrix (S.remaining t r))=
      (1 : CMatrix (Basis (Radiation order t)) _) ⊗ₖ cliffordCircuitMatrix (futureHoleWord S t r) := by
  rw [← futureHoleWord_lift S t r]
  exact holeWord_cut t _

/-- Retain the ENTIRE inaccessible environment beside early radiation. -/
def retainedChart (order : P ≃ Fin n) (t : ℕ) :
    (Basis P × Basis E) ≃ ((Basis E × Basis (Radiation order t)) × Basis (Hole order t)) :=
  (LegalSchedule.chart order t).trans (jointRadiationChart _ _ _)

def retainedAt (t : ℕ) (ρ : Density (Basis P × Basis E)) :
    Density (Basis E × Basis (Radiation order t)) :=
  (ρ.reindex (retainedChart order t)).marginalRight

theorem future_retained_matrix (S : LegalSchedule order) (t r : ℕ) :
    relocate (retainedChart (E:=E) order t)
      (cliffordCircuitMatrix (S.remaining t r) ⊗ₖ (1 : CMatrix (Basis E) _))=
      (1 : CMatrix (Basis E × Basis (Radiation order t)) _) ⊗ₖ
        cliffordCircuitMatrix (futureHoleWord S t r) := by
  unfold retainedChart
  rw [← relocate_trans]
  have hc : relocate (LegalSchedule.chart (E:=E) order t)
      (cliffordCircuitMatrix (S.remaining t r) ⊗ₖ (1 : CMatrix (Basis E) _))=
      (1 : CMatrix (Basis (Radiation order t)) _) ⊗ₖ
        (cliffordCircuitMatrix (futureHoleWord S t r) ⊗ₖ (1 : CMatrix (Basis E) _)) := by
    ext ⟨a,⟨b,e⟩⟩ ⟨c,⟨d,f⟩⟩
    have h := congrArg (fun M=>M (a,b) (c,d)) (future_cut_matrix S t r)
    change cliffordCircuitMatrix (S.remaining t r)
      ((cutBasisEquiv (physicalCut order t)).symm (a,b))
      ((cutBasisEquiv (physicalCut order t)).symm (c,d)) * (1 : CMatrix (Basis E) _) e f = _
    change cliffordCircuitMatrix (S.remaining t r)
      ((cutBasisEquiv (physicalCut order t)).symm (a,b))
      ((cutBasisEquiv (physicalCut order t)).symm (c,d))=_ at h
    rw [h]
    simp only [Matrix.kronecker_apply,mul_assoc]
  rw [hc,jointRadiation_unitary]

theorem future_retained (S : LegalSchedule order) (ρ : Density (Basis P × Basis E)) (t r : ℕ) :
    retainedAt (order:=order) t (S.state ρ (t+r))=retainedAt (order:=order) t (S.state ρ t) := by
  rw [S.state_remaining ρ t r]
  unfold retainedAt
  rw [density_reindex_encode]
  apply density_ext
  change partialTraceRight (_*_ * _)=_
  rw [future_retained_matrix,partialTraceRight_local_isometry _ _
    (cliffordCircuit_isClifford _).1]
  simp only [Matrix.one_mul,Matrix.conjTranspose_one,Matrix.mul_one]
  rfl

theorem all_clock_final_return (S : LegalSchedule order) (ρ : Density (Basis P × Basis E)) :
    ∀t,t≤n → retainedAt (order:=order) t (S.state ρ t)=retainedAt (order:=order) t (S.state ρ n) := by
  intro t ht
  have h := future_retained S ρ t (n-t)
  rw [Nat.add_sub_of_le ht] at h
  exact h.symm

#print axioms restrictGate_map
#print axioms futureHoleWord_lift
#print axioms holeWord_cut
#print axioms future_cut_matrix
#print axioms future_retained_matrix
#print axioms future_retained
#print axioms all_clock_final_return
end SixBirdsBH.Evaporation.FinalChannelSource
