import SixBirdsBH.Access.PhaseReadout
import SixBirdsBH.Access.JointXXXReadout
import SixBirdsBH.Architecture.ExteriorSaturation
import SixBirdsBH.Architecture.NativeTomography.Return

noncomputable section
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Architecture.ExteriorRecordSplit
open SixBirdsQGGR SixBirdsBH.Access SixBirdsBH.Evaporation
open SixBirdsBH.Recovery SixBirdsBH.Architecture SixBirdsBH.Decoding SixBirdsBH.Instruments
set_option maxHeartbeats 2400000

abbrev W := Radiation phaseOrder 3

def terminalSource (d : Bool) : Density (Basis W) :=
  (phaseSchedule.atCut (phaseInitial d) 3).marginalRight

def terminalChart : Basis W ≃ ThreeQubits :=
  (wireBasisEquiv (terminalRadiation phaseOrder)).trans phasePhysicalChart

def radiationA : W := (terminalRadiation phaseOrder).symm phaseA
def radiationB : W := (terminalRadiation phaseOrder).symm phaseB
def radiationC : W := (terminalRadiation phaseOrder).symm phaseC

theorem wire_cases (w : W) : w=radiationA ∨ w=radiationB ∨ w=radiationC := by
  rcases w with ⟨w,hw⟩
  rcases w with u | p
  · cases u; exact Or.inl rfl
  · rcases p with p | b
    · exact Fin.elim0 p
    · cases b
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)

theorem terminal_chart_apply (b : Basis W) : terminalChart b=(b radiationA,b radiationB,b radiationC) := rfl

theorem terminal_source_return (d : Bool) :
    (terminalSource d).reindex terminalChart=phaseTriple d := by
  unfold terminalChart
  rw [← density_reindex_trans]
  change phaseTerminalRadiation d=phaseTriple d
  exact phase_terminal_return d

theorem source_entry (d : Bool) (a b : Basis W) :
    (terminalSource d).matrix a b=
      (phaseTriple d).matrix (terminalChart a) (terminalChart b) := by
  have h:=congrArg (fun ρ : Density ThreeQubits => ρ.matrix (terminalChart a) (terminalChart b))
    (terminal_source_return d)
  simpa only [Density.reindex,Matrix.submatrix_apply,Equiv.symm_apply_apply] using h

theorem triple_entry (d : Bool) (a b c e f g : Qubit) :
    (phaseTriple d).matrix (a,b,c) (e,f,g)=
      (if a=b ∧ e=f then (if d && decide (a≠e) then -(1/2 : ℂ) else 1/2) else 0)*
      (if c=0 ∧ g=0 then 1 else 0) := by
  change (phaseBell d).matrix (a,b) (e,f)*(basisState (0 : Qubit)).matrix c g=_
  rw [phase_bell_entry]
  by_cases hc : c=0 <;> by_cases hg : g=0 <;>
    simp [basisState,Density.pure,Matrix.vecMulVec,hc,hg]

theorem terminal_source_physical (d : Bool) :
    (terminalSource d).reindex (wireBasisEquiv (terminalRadiation phaseOrder))=
      (classicalConditioned (Z:=Bool) (fun _ : Unit => d) (fun _ : Fin 0 => false)).encode
        (phaseSchedule.cumulative 3) (phaseSchedule.cumulative_isClifford 3).1 := by
  have h:=terminal_radiation_density phaseOrder (phaseSchedule.state (phaseInitial d) 3)
  change (terminalSource d).reindex (wireBasisEquiv (terminalRadiation phaseOrder))=_ at h
  rw [h,LegalSchedule.state_physical_marginal]
  rw [phaseInitial,SixBirdsBH.Prediction.classicalScheduleInitial,density_tensor_marginal]

theorem source_charpoly (d : Bool) :
    (terminalSource d).matrix.charpoly=
      Polynomial.X^(Fintype.card (Basis PhaseWires))-
        Polynomial.X^(Fintype.card (Basis PhaseWires)-1) := by
  let e : Basis W ≃ Basis PhaseWires := wireBasisEquiv (terminalRadiation phaseOrder)
  have he := Matrix.charpoly_reindex e (terminalSource d).matrix
  change ((terminalSource d).reindex e).matrix.charpoly=(terminalSource d).matrix.charpoly at he
  calc
    _=((terminalSource d).reindex e).matrix.charpoly := he.symm
    _=((classicalConditioned (Z:=Bool) (fun _ : Unit => d) (fun _ : Fin 0 => false)).encode
        (phaseSchedule.cumulative 3) (phaseSchedule.cumulative_isClifford 3).1).matrix.charpoly :=
      congrArg (fun ρ => ρ.matrix.charpoly) (terminal_source_physical d)
    _=(classicalConditioned (Z:=Bool) (fun _ : Unit => d) (fun _ : Fin 0 => false)).matrix.charpoly :=
      density_encoding_charpoly _ _ _
    _=_ := basis_state_charpoly _

theorem source_spectrum_equal :
    (terminalSource false).matrix.charpoly=(terminalSource true).matrix.charpoly := by
  rw [source_charpoly,source_charpoly]

#print axioms wire_cases
#print axioms terminal_chart_apply
#print axioms terminal_source_return
#print axioms source_entry
#print axioms triple_entry
#print axioms terminal_source_physical
#print axioms source_charpoly
#print axioms source_spectrum_equal
end SixBirdsBH.Architecture.ExteriorRecordSplit
