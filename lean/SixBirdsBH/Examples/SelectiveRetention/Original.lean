import SixBirdsBH.Examples.SelectiveRetention.Dephase
import SixBirdsBH.Evaporation.GeometricFrontier.Original5

noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder
namespace SixBirdsBH.Examples.SelectiveRetention
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Decoding
open SixBirdsBH.Instruments SixBirdsBH.Access SixBirdsBH.Architecture
open SixBirdsBH.Architecture.NativeTomography SixBirdsBH.Architecture.LocalAcquisition
open SixBirdsBH.Architecture.SelectiveTomography SixBirdsBH.Evaporation.GeometricFrontier
set_option maxHeartbeats 3000000

abbrev Rad := Radiation originalOrder5 2
abbrev Env := OriginalD5 ⊕ OriginalF5
abbrev Ext := Basis (Hole originalOrder5 2) × Basis Env

def identitySchedule : LegalSchedule originalOrder5 where word _ := []

theorem identity_cumulative (t : ℕ) : identitySchedule.cumulative t=1 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [LegalSchedule.cumulative]
    split
    · rw [ih]
      simp [LegalSchedule.stepPhysical,identitySchedule,cliffordCircuitMatrix,tensorOnSum,
        Matrix.one_kronecker_one,relocate_one]
    · exact ih

theorem identity_state (ρ : Density (Basis OriginalP5 × Basis Env)) (t : ℕ) :
    identitySchedule.state ρ t=ρ := by
  apply density_ext
  simp [LegalSchedule.state,identity_cumulative,Density.encode,Matrix.one_kronecker_one]

def diaryWire : Rad := ⟨.inl 0,by change (0:ℕ)<2;omega⟩
def formationWire : Rad := ⟨.inr (.inl 0),by change (1:ℕ)<2;omega⟩
def formationSelection : Finset Rad := {formationWire}

theorem diary_ne_formation : diaryWire≠formationWire := by
  intro h
  have hh:=congrArg (fun q : Rad => q.val) h
  cases hh

theorem radiation_two_cases (q : Rad) : q=diaryWire ∨ q=formationWire := by
  have hq:=q.property
  have h : (originalOrder5 q.val).val=0 ∨ (originalOrder5 q.val).val=1 := by omega
  rcases h with h|h
  · left;apply Subtype.ext;apply originalOrder5.injective;apply Fin.ext;exact h
  · right;apply Subtype.ext;apply originalOrder5.injective;apply Fin.ext;exact h

def radWord (d f : Qubit) : Basis Rad := fun q => if q=diaryWire then d else f
def refWord (d f : Qubit) : Basis Env := Sum.elim (fun _ => d) (fun _ => f)
def physicalWord (d f : Qubit) : Basis OriginalP5 :=
  Sum.elim (fun _ => d) (Sum.elim (fun _ => f) (fun _ => 0))
def extWord (d f : Qubit) : Ext := (zeroWord _,refWord d f)
def retainedWord (d : Qubit) : Basis (Unselected formationSelection) := fun _ => d

def formationBasis : Basis (Selected formationSelection) ≃ Qubit where
  toFun a := a ⟨formationWire,by simp [formationSelection]⟩
  invFun f := fun _ => f
  left_inv a := by
    funext q
    apply congrArg a
    apply Subtype.ext
    exact (Finset.mem_singleton.mp q.property).symm
  right_inv _ := rfl

theorem selected_chart_word (d : Qubit) (a : Basis (Selected formationSelection)) :
    (outputChart formationSelection).symm (a,retainedWord d)=radWord d (formationBasis a) := by
  funext q
  rcases radiation_two_cases q with rfl|rfl
  · simp [outputChart,formationSelection,diary_ne_formation,retainedWord,radWord]
  · simp [outputChart,formationSelection,formationBasis,radWord,Ne.symm diary_ne_formation]

theorem original_chart_word (d f : Qubit) (e : Basis Env) :
    (LegalSchedule.chart originalOrder5 2).symm (radWord d f,(zeroWord _,e))=(physicalWord d f,e) := by
  apply Prod.ext
  · funext q
    rcases q with d'|(f'|z')
    · fin_cases d'
      simp [originalOrder5_roles.1,originalOrder5_roles.2.1,originalOrder5_roles.2.2.1,originalOrder5_roles.2.2.2.1,originalOrder5_roles.2.2.2.2,LegalSchedule.chart,cutBasisEquiv,wireBasisEquiv,sumBasisEquiv,physicalCut,
        radWord,physicalWord,diaryWire,formationWire]
    · fin_cases f'
      simp [originalOrder5_roles.1,originalOrder5_roles.2.1,originalOrder5_roles.2.2.1,originalOrder5_roles.2.2.2.1,originalOrder5_roles.2.2.2.2,LegalSchedule.chart,cutBasisEquiv,wireBasisEquiv,sumBasisEquiv,physicalCut,
        radWord,physicalWord,diaryWire,formationWire]
    · fin_cases z' <;>
      simp [originalOrder5_roles.1,originalOrder5_roles.2.1,originalOrder5_roles.2.2.1,originalOrder5_roles.2.2.2.1,originalOrder5_roles.2.2.2.2,LegalSchedule.chart,cutBasisEquiv,wireBasisEquiv,sumBasisEquiv,physicalCut,
        radWord,physicalWord,diaryWire,formationWire,zeroWord]
  · rfl

def originalInput : Density (Ext × Basis Rad) :=
  originalTaggedInput identitySchedule (coherentInitial (D:=OriginalD5) (F:=OriginalF5) (Z:=OriginalZ5)) 2

/-- Source-derived joint entry, retaining both diary/reference coherence and
formation/E_F matching. No state or probability table is supplied. -/
theorem original_input_entry (d e a b c g : Qubit) :
    originalInput.matrix (extWord d b,radWord d a) (extWord e g,radWord e c)=
      if a=b ∧ c=g then (1/4:ℂ) else 0 := by
  change (identitySchedule.atCut (coherentInitial (D:=OriginalD5) (F:=OriginalF5) (Z:=OriginalZ5)) 2).matrix
    (radWord d a,extWord d b) (radWord e c,extWord e g)=_
  change (identitySchedule.state _ 2).matrix
    ((LegalSchedule.chart originalOrder5 2).symm (radWord d a,extWord d b))
    ((LegalSchedule.chart originalOrder5 2).symm (radWord e c,extWord e g))=_
  rw [identity_state]
  simp only [extWord,original_chart_word]
  rw [coherent_initial_entry5]
  simp [physicalWord,refWord,diaryPart,bell_density_entry,Fintype.card_fun,funext_iff,
    basisState,Density.pure,Matrix.vecMulVec,zeroWord]
  <;> split_ifs <;> norm_num

#print axioms identity_cumulative
#print axioms identity_state
#print axioms radiation_two_cases
#print axioms selected_chart_word
#print axioms original_chart_word
#print axioms original_input_entry
end SixBirdsBH.Examples.SelectiveRetention
