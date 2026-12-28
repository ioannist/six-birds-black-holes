import SixBirdsBH.Architecture.SelectiveTomography.Joint
import SixBirdsBH.Architecture.SelectiveTomography.Bill

noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder
namespace SixBirdsBH.Architecture.SelectiveTomography
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Decoding
open SixBirdsBH.Instruments SixBirdsBH.Access SixBirdsBH.Architecture
open SixBirdsBH.Architecture.NativeTomography
set_option maxHeartbeats 2200000
variable {P E : Type*} {n : ℕ} [Fintype P] [DecidableEq P] [Fintype E] [DecidableEq E]
  {order : P ≃ Fin n}

/-- This premise is membership in the declared current exterior, not a source
or success predicate. It makes every current Hole wire disjoint from A. -/
def holeComplementEmbedding (t : ℕ) (A : Finset P)
    (hA : ∀ q∈A,(order q).val<t) : Hole order t ↪ Unselected A where
  toFun q := ⟨q.val,by
    intro hm
    have hr:=hA q.val hm
    have hh:=q.property
    omega⟩
  inj' := by intro q r h;exact Subtype.ext (congrArg (fun u : Unselected A => u.val) h)

def infallingSubset (t : ℕ) (A : Finset P)
    (hA : ∀ q∈A,(order q).val<t) (B : Finset (Hole order t)) : Finset (Unselected A) :=
  B.map (holeComplementEmbedding t A hA)

theorem infalling_subset_location (t : ℕ) (A : Finset P)
    (hA : ∀ q∈A,(order q).val<t) (B : Finset (Hole order t))
    (q : Unselected A) (hq : q∈infallingSubset t A hA B) :
    t≤(order q.val).val ∧ q.val∉A := by
  obtain ⟨b,hb,he⟩:=Finset.mem_map.mp hq
  subst q
  exact ⟨b.property,(holeComplementEmbedding t A hA b).property⟩

theorem infalling_subset_exact (t : ℕ) (A : Finset P)
    (hA : ∀ q∈A,(order q).val<t) (B : Finset (Hole order t))
    (q : Hole order t) :
    holeComplementEmbedding t A hA q∈infallingSubset t A hA B ↔ q∈B := by
  exact Finset.mem_map' _

/-- A concrete admitted infaller: actual native rotations and partial-Z
round on B, not an arbitrary complement channel labeled as infalling. -/
def infallingProgram (t : ℕ) (A : Finset P)
    (hA : ∀ q∈A,(order q).val<t) (B : Finset (Hole order t))
    (sB : Selected (infallingSubset t A hA B) → Fin 4) :=
  multiProgram (selectiveWord (infallingSubset t A hA B) sB)

theorem infalling_rotation_location (t : ℕ) (A : Finset P)
    (hA : ∀ q∈A,(order q).val<t) (B : Finset (Hole order t))
    (sB : Selected (infallingSubset t A hA B) → Fin 4) (q : Unselected A)
    (hq : q∈yWires (extendSetting (infallingSubset t A hA B) sB) ∨
      q∈hWires (extendSetting (infallingSubset t A hA B) sB)) :
    t≤(order q.val).val ∧ q.val∉A := by
  apply infalling_subset_location t A hA B q
  rcases hq with hy|hh
  · exact extended_y_subset _ _ hy
  · exact extended_h_subset _ _ hh

theorem infalling_local_bill (t : ℕ) (A : Finset P)
    (hA : ∀ q∈A,(order q).val<t) (B : Finset (Hole order t))
    (sB : Selected (infallingSubset t A hA B) → Fin 4) :
    multiGateDepth (selectiveWord (infallingSubset t A hA B) sB)≤2 ∧
      multiMeasurementRounds (selectiveWord (infallingSubset t A hA B) sB)≤1 ∧
      multiDepth (selectiveWord (infallingSubset t A hA B) sB)≤3 ∧
      multiTCount (selectiveWord (infallingSubset t A hA B) sB)=0 := by
  have hb:=selective_word_bill (infallingSubset t A hA B) sB
  exact ⟨hb.1,hb.2.1,hb.2.2.1,hb.2.2.2.2⟩

/-- Every actual exterior/infalling history, on arbitrary original correlated
source, including full Ref/E_F: no native history or source success is assumed. -/
theorem original_infalling_reference_return (S : LegalSchedule order)
    (ρ₀ : Density (Basis P × Basis E)) (t : ℕ) (A : Finset P)
    (hA : ∀ q∈A,(order q).val<t) (s : Selected A → Fin 4)
    (B : Finset (Hole order t)) (sB : Selected (infallingSubset t A hA B) → Fin 4)
    (h : MultiHistory (selectiveWord A s))
    (g : MultiHistory (selectiveWord (infallingSubset t A hA B) sB)) :
    relocate (referenceSelectionChart (R:=Basis E) A)
      (((selectiveJoint A s (infallingProgram t A hA B sB)).withReference (Basis E)).branch (h,g)
        ((S.state ρ₀ t).reindex (Equiv.prodComm _ _)).matrix)=
      krausMap (fun _ : Unit => ((1 : CMatrix (Basis E) _) ⊗ₖ
        (infallingProgram t A hA B sB).op g ()) ⊗ₖ
        (multiProgram (nativeWord s)).op (localHistory A s h) ())
        (relocate (referenceSelectionChart A)
          ((S.state ρ₀ t).reindex (Equiv.prodComm _ _)).matrix) :=
  original_joint_reference_branch S ρ₀ t A s (infallingProgram t A hA B sB) h g

/-- Marginal over every infalling record recovers the actual first law. -/
theorem infalling_first_marginal (t : ℕ) (A : Finset P)
    (hA : ∀ q∈A,(order q).val<t) (s : Selected A → Fin 4)
    (B : Finset (Hole order t)) (sB : Selected (infallingSubset t A hA B) → Fin 4)
    (ρ : Density (Basis P)) (h : MultiHistory (selectiveWord A s)) :
    (∑ g,(selectiveJoint A s (infallingProgram t A hA B sB)).probability (h,g) ρ)=
      (multiProgram (selectiveWord A s)).probability h ρ :=
  selective_joint_first_marginal A s _ ρ h

#print axioms infalling_subset_location
#print axioms infalling_subset_exact
#print axioms infalling_rotation_location
#print axioms infalling_local_bill
#print axioms original_infalling_reference_return
#print axioms infalling_first_marginal
end SixBirdsBH.Architecture.SelectiveTomography
