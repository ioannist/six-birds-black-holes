import SixBirdsBH.Access.EncodedPartnerDecoder

noncomputable section
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Access
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Decoding SixBirdsBH.Instruments

theorem encoded_radiation_cases (p : Radiation bellPartnerOrder 2) : p.val=phaseB ∨ p.val=phaseC := by
  rcases p with ⟨p,hp⟩
  rcases p with u | f | b
  · cases u
    norm_num [bellPartnerOrder] at hp
  · exact Fin.elim0 f
  · cases b
    · exact Or.inl rfl
    · exact Or.inr rfl

theorem encoded_hole_cases (p : Hole bellPartnerOrder 2) : p.val=phaseA := by
  rcases p with ⟨p,hp⟩
  rcases p with u | f | b
  · cases u; rfl
  · exact Fin.elim0 f
  · cases b <;> norm_num [bellPartnerOrder] at hp

def encodedRadiationBasis : Basis (Radiation bellPartnerOrder 2) ≃ (Qubit × Qubit) where
  toFun r := (r ⟨phaseB,by decide⟩,r ⟨phaseC,by decide⟩)
  invFun p q := if q.val=phaseB then p.1 else p.2
  left_inv r := by
    funext q
    rcases encoded_radiation_cases q with h | h
    · have he : q=⟨phaseB,by decide⟩ := Subtype.ext h
      rw [he]; rfl
    · have he : q=⟨phaseC,by decide⟩ := Subtype.ext h
      rw [he]; rfl
  right_inv _ := rfl

def encodedComplementBasis : (Basis (Hole bellPartnerOrder 2) × Basis (Fin 0)) ≃ Qubit where
  toFun p := p.1 ⟨phaseA,by decide⟩
  invFun b := (fun _ => b,zeroWord (Fin 0))
  left_inv p := by
    apply Prod.ext
    · funext q
      have he : q=⟨phaseA,by decide⟩ := Subtype.ext (encoded_hole_cases q)
      rw [he]
    · exact Subsingleton.elim _ _
  right_inv _ := rfl

def encodedCutChart := (Equiv.prodCongr encodedRadiationBasis encodedComplementBasis).trans (Equiv.prodComm _ _)

theorem encoded_cut_diagram : (LegalSchedule.chart (E:=Fin 0) bellPartnerOrder 2).trans encodedCutChart=
    phaseEmptyEnvChart.trans phasePhysicalChart := by
  apply Equiv.ext
  intro p
  rfl

theorem encoded_actual_cut_return :
    (encodedPartnerSchedule.atCut (phaseInitial false) 2).reindex encodedCutChart=encodedPartnerPrepared := by
  unfold LegalSchedule.atCut
  rw [density_reindex_trans,encoded_cut_diagram,← density_reindex_trans,empty_env_reindex]
  exact encoded_partner_original_source 2 (by omega)

def encodedCurrentRadiation := (encodedPartnerSchedule.atCut (phaseInitial false) 2).marginalRight

theorem encoded_current_radiation_return :
    encodedCurrentRadiation.reindex encodedRadiationBasis=encodedBell phasePartnerUnitary phase_partner_isometry := by
  rw [← encoded_partner_local_return,← encoded_actual_cut_return]
  unfold localMarginal encodedCutChart encodedCurrentRadiation
  rw [← density_reindex_trans]
  have hs := density_reindex_symm
    ((encodedPartnerSchedule.atCut (phaseInitial false) 2).reindex (Equiv.prodCongr encodedRadiationBasis encodedComplementBasis))
    (Equiv.prodComm (Qubit × Qubit) Qubit)
  have hm := congrArg Density.marginalRight hs
  simp only [Equiv.prodComm_symm] at hm
  rw [hm]
  exact (density_marginal_reindex_prod _ encodedRadiationBasis encodedComplementBasis).symm

/-- One actual terminal-Z code on the original radiation wires reads B,
with zero gate layers, no ancillas, one readout round and free processing. -/
theorem encoded_exterior_zero_gate_code (cap : ℕ) :
    ∃ c : MultiCode (Radiation bellPartnerOrder 2) Qubit cap 1,∀ ρ,
      codeReadout c ρ=terminalZReadout ⟨phaseB,by decide⟩ []
        (fun h => h ⟨phaseB,by decide⟩) ρ := by
  exact terminal_z_code_coverage (W:=Radiation bellPartnerOrder 2) ⟨phaseB,by decide⟩ [] 0 cap (by decide) (fun h => h ⟨phaseB,by decide⟩)

theorem encoded_exterior_zero_gate_cost :
    multiGateDepth (terminalZProgram (⟨phaseB,by decide⟩ : Radiation bellPartnerOrder 2) [])=0 ∧
      multiMeasurementRounds (terminalZProgram (⟨phaseB,by decide⟩ : Radiation bellPartnerOrder 2) [])=1 ∧
        multiDepth (terminalZProgram (⟨phaseB,by decide⟩ : Radiation bellPartnerOrder 2) [])=1 :=
  terminal_z_cost _ []

theorem encoded_current_early_decoder :
    (encodedCurrentRadiation.reindex encodedRadiationBasis).encode ((1 : CMatrix Qubit Qubit) ⊗ₖ phasePartnerUnitaryᴴ)
      (local_product_isometry 1 _ (by simp [IsEncoding]) (adjoint_encoding _ phase_partner_isometry))=bellDensity Qubit := by
  rw [encoded_current_radiation_return]
  exact encoded_bell_decoder_return _ _

end SixBirdsBH.Access
