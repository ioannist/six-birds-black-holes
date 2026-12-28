import SixBirdsBH.Access.PhaseSource

noncomputable section
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Access
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Decoding

theorem phase_radiation_cases (p : Radiation phaseOrder 2) : p.val=phaseB ∨ p.val=phaseC := by
  rcases p with ⟨p,hp⟩
  rcases p with u | p
  · cases u
    norm_num [phaseOrder] at hp
  · rcases p with p | b
    · exact Fin.elim0 p
    · cases b
      · exact Or.inl rfl
      · exact Or.inr rfl

theorem phase_hole_cases (p : Hole phaseOrder 2) : p.val=phaseA := by
  rcases p with ⟨p,hp⟩
  rcases p with u | p
  · cases u; rfl
  · rcases p with p | b
    · exact Fin.elim0 p
    · cases b <;> norm_num [phaseOrder] at hp

def phaseRadiationBasis : Basis (Radiation phaseOrder 2) ≃ (Qubit × Qubit) where
  toFun r := (r ⟨phaseB,by decide⟩,r ⟨phaseC,by decide⟩)
  invFun p q := if q.val=phaseB then p.1 else p.2
  left_inv r := by
    funext q
    rcases phase_radiation_cases q with h | h
    · have he : q=⟨phaseB,by decide⟩ := Subtype.ext h
      rw [he]; rfl
    · have he : q=⟨phaseC,by decide⟩ := Subtype.ext h
      rw [he]; rfl
  right_inv p := by rfl

def phaseHoleBasis : Basis (Hole phaseOrder 2) ≃ Qubit where
  toFun h := h ⟨phaseA,by decide⟩
  invFun b _ := b
  left_inv h := by
    funext q
    have he : q=⟨phaseA,by decide⟩ := Subtype.ext (phase_hole_cases q)
    rw [he]
  right_inv _ := rfl

def phaseComplementBasis : (Basis (Hole phaseOrder 2) × Basis (Fin 0)) ≃ Qubit where
  toFun p := phaseHoleBasis p.1
  invFun b := (phaseHoleBasis.symm b,zeroWord (Fin 0))
  left_inv p := by
    apply Prod.ext
    · exact phaseHoleBasis.left_inv p.1
    · exact Subsingleton.elim _ _
  right_inv b := phaseHoleBasis.right_inv b

def phaseCutChart :
    (Basis (Radiation phaseOrder 2) × (Basis (Hole phaseOrder 2) × Basis (Fin 0))) ≃ ThreeQubits :=
  (Equiv.prodCongr phaseRadiationBasis phaseComplementBasis).trans (Equiv.prodComm _ _)

def phaseEmptyEnvChart : (Basis PhaseWires × Basis (Fin 0)) ≃ Basis PhaseWires where
  toFun := Prod.fst
  invFun b := (b,zeroWord (Fin 0))
  left_inv p := Prod.ext rfl (Subsingleton.elim _ _)
  right_inv _ := rfl

theorem phase_cut_diagram :
    (LegalSchedule.chart (E:=Fin 0) phaseOrder 2).trans phaseCutChart=
      phaseEmptyEnvChart.trans phasePhysicalChart := by
  apply Equiv.ext
  intro p
  rfl

theorem empty_env_reindex (ρ : Density (Basis PhaseWires × Basis (Fin 0))) :
    ρ.reindex phaseEmptyEnvChart=ρ.marginalRight := by
  apply density_ext
  ext a b
  change ρ.matrix (a,zeroWord (Fin 0)) (b,zeroWord (Fin 0))=
    ∑ e : Basis (Fin 0),ρ.matrix (a,e) (b,e)
  simp only [Fintype.sum_unique]
  exact congrArg₂ (fun e f => ρ.matrix (a,e) (b,f)) (Subsingleton.elim _ _) (Subsingleton.elim _ _)

theorem phase_actual_cut_return (d : Bool) :
    (phaseSchedule.atCut (phaseInitial d) 2).reindex phaseCutChart=phaseTriple d := by
  unfold LegalSchedule.atCut
  rw [density_reindex_trans,phase_cut_diagram,← density_reindex_trans,empty_env_reindex]
  exact phase_original_source_return d 2 (by omega)

def phaseRadiation (d : Bool) : Density (Qubit × Qubit) :=
  ((phaseSchedule.atCut (phaseInitial d) 2).marginalRight).reindex phaseRadiationBasis

theorem phase_radiation_return (d : Bool) : phaseRadiation d=exteriorView (phaseTriple d) := by
  rw [← phase_actual_cut_return d]
  unfold exteriorView phaseCutChart
  rw [← density_reindex_trans]
  have hs := density_reindex_symm
    ((phaseSchedule.atCut (phaseInitial d) 2).reindex (Equiv.prodCongr phaseRadiationBasis phaseComplementBasis))
    (Equiv.prodComm (Qubit × Qubit) Qubit)
  have hm := congrArg Density.marginalRight hs
  simp only [Equiv.prodComm_symm] at hm
  rw [hm]
  exact (density_marginal_reindex_prod _ phaseRadiationBasis phaseComplementBasis).symm

theorem original_phase_same_radiation : phaseRadiation false=phaseRadiation true := by
  rw [phase_radiation_return,phase_radiation_return,phase_exterior_equal,phase_exterior_equal]

def phaseTerminalRadiation (d : Bool) : Density ThreeQubits :=
  (terminalClassicalRadiation phaseSchedule (fun _ => d) (fun _ => false)).reindex phasePhysicalChart

theorem phase_terminal_return (d : Bool) : phaseTerminalRadiation d=phaseTriple d := by
  unfold phaseTerminalRadiation terminalClassicalRadiation LegalSchedule.atCut
  rw [terminal_radiation_density]
  exact phase_original_source_return d 3 (by omega)

theorem original_phase_future_split : phaseTerminalRadiation false≠phaseTerminalRadiation true := by
  rw [phase_terminal_return,phase_terminal_return]
  exact phase_full_split

/-- Current complete exterior density does not determine later radiation
when a previously inaccessible physical wire is emitted. -/
theorem no_current_to_future_radiation :
    ¬∃ f : Density (Qubit × Qubit) → Density ThreeQubits,∀ d,
      f (phaseRadiation d)=phaseTerminalRadiation d := by
  rintro ⟨f,hf⟩
  apply original_phase_future_split
  rw [← hf false,← hf true,original_phase_same_radiation]

end SixBirdsBH.Access
