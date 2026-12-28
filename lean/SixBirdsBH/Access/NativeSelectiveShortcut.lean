import SixBirdsBH.Access.NativeRecordedShortcut
import SixBirdsBH.Decoding.SelectiveZ
import SixBirdsBH.Recovery.ChannelOperator

noncomputable section
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Access
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Decoding SixBirdsBH.Instruments

abbrev nativeSelectiveBWire : Radiation bellPartnerOrder 2 := ⟨phaseB, by decide⟩
abbrev nativeSelectiveCWire : Radiation bellPartnerOrder 2 := ⟨phaseC, by decide⟩

theorem encoded_radiation_univ_pair :
    (Finset.univ : Finset (Radiation bellPartnerOrder 2)) =
      {nativeSelectiveBWire, nativeSelectiveCWire} := by
  ext p
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  rcases encoded_radiation_cases p with h | h
  · exact Or.inl (Subtype.ext h)
  · exact Or.inr (Subtype.ext h)

/-- The actual selective instruction leaves C idle. Its operator, after the
physical radiation chart, is precisely the B projector tensor the C identity. -/
theorem native_selective_instruction_operator (t : Qubit) :
    relocate encodedRadiationBasis
      ((singleZInstruction nativeSelectiveBWire).instrument.op
        ((singleZOutcome nativeSelectiveBWire).symm t) ()) = outgoingRecord.effect t := by
  ext ⟨b,c⟩ ⟨b',c'⟩
  change (∏ q : Radiation bellPartnerOrder 2,
    (localMeasurement ((singleZRound nativeSelectiveBWire).val q)).op
      (((singleZOutcome nativeSelectiveBWire).symm t) q) ()
      (encodedRadiationBasis.symm (b,c) q) (encodedRadiationBasis.symm (b',c') q)) = _
  rw [encoded_radiation_univ_pair]
  have hbc : nativeSelectiveBWire ≠ nativeSelectiveCWire := by decide
  rw [Finset.prod_pair hbc]
  simp [singleZOutcome, singleZInstruction, singleZRound, nativeSelectiveBWire,
    nativeSelectiveCWire, localMeasurement, MeasurementAxis.instrument, MeasurementAxis.povm,
    luders, encodedRadiationBasis, outgoingRecord, leftPOVM, phaseB, phaseC]

def nativeSelectiveProgram := singleZProgram nativeSelectiveBWire
def nativeSelectiveHistory := singleZHistory nativeSelectiveBWire

theorem native_selective_program_operator (h : MultiHistory nativeSelectiveProgram) :
    relocate encodedRadiationBasis ((multiProgram nativeSelectiveProgram).op h ()) =
      outgoingRecord.effect (nativeSelectiveHistory h) := by
  change relocate encodedRadiationBasis
    (1 * (singleZInstruction nativeSelectiveBWire).instrument.op h.1 ()) = _
  rw [Matrix.one_mul]
  have he := native_selective_instruction_operator (singleZOutcome nativeSelectiveBWire h.1)
  simpa [nativeSelectiveHistory, singleZHistory, finalOutcome, gateInstructions] using he

theorem native_selective_branch (h : MultiHistory nativeSelectiveProgram)
    (P : CMatrix (Basis (Radiation bellPartnerOrder 2)) (Basis (Radiation bellPartnerOrder 2))) :
    relocate encodedRadiationBasis ((multiProgram nativeSelectiveProgram).branch h P) =
      (luders outgoingRecord outgoing_record_projective).branch (nativeSelectiveHistory h)
        (relocate encodedRadiationBasis P) := by
  simp only [Instrument.branch, krausMap, Fintype.sum_unique, relocate_mul,
    relocate_adjoint]
  change relocate encodedRadiationBasis ((multiProgram nativeSelectiveProgram).op h ()) *
    relocate encodedRadiationBasis P *
      (relocate encodedRadiationBasis ((multiProgram nativeSelectiveProgram).op h ()))ᴴ =
    outgoingRecord.effect (nativeSelectiveHistory h) * relocate encodedRadiationBasis P *
      (outgoingRecord.effect (nativeSelectiveHistory h))ᴴ
  rw [native_selective_program_operator]

/-- Both the complete classical history and the entire post-measurement
radiation density are returned. This holds for every input density. -/
theorem native_selective_recorded_return
    (ρ : Density (Basis (Radiation bellPartnerOrder 2))) :
    ((multiProgram nativeSelectiveProgram).recorded.apply ρ).reindex
        (Equiv.prodCongr nativeSelectiveHistory encodedRadiationBasis) =
      (luders outgoingRecord outgoing_record_projective).recorded.apply
        (ρ.reindex encodedRadiationBasis) := by
  apply density_ext
  ext ⟨t,r⟩ ⟨s,q⟩
  simp only [Density.reindex, Matrix.submatrix_apply, Equiv.prodCongr_symm,
    Equiv.prodCongr_apply, Prod.map_apply]
  rw [Instrument.recorded_entry, Instrument.recorded_entry]
  simp only [nativeSelectiveHistory.symm.injective.eq_iff]
  split_ifs
  · exact congrArg (fun P => P r q)
      (native_selective_branch (nativeSelectiveHistory.symm t) ρ.matrix)
  · rfl

/-- On the actual native source, the selective program reproduces the full
recorded early-target measurement, including its quantum poststate. -/
theorem native_selective_early_target_recorded :
    (luders (earlyTarget phasePartnerUnitary phase_partner_isometry)
      (early_target_projective phasePartnerUnitary phase_partner_isometry)).recorded.apply
        (encodedCurrentRadiation.reindex encodedRadiationBasis) =
      ((multiProgram nativeSelectiveProgram).recorded.apply encodedCurrentRadiation).reindex
        (Equiv.prodCongr nativeSelectiveHistory encodedRadiationBasis) := by
  rw [native_selective_recorded_return]
  exact native_radiation_recorded_shortcut

theorem native_selective_resources :
    multiGateDepth nativeSelectiveProgram = 0 ∧
      multiMeasurementRounds nativeSelectiveProgram = 1 ∧
      multiDepth nativeSelectiveProgram = 1 ∧
      multiGateCount nativeSelectiveProgram = 0 ∧
      multiTCount nativeSelectiveProgram = 0 := single_z_cost _

def nativeSelectiveCode (cap : ℕ) :
    MultiCode (Radiation bellPartnerOrder 2) Qubit cap 1 :=
  ⟨⟨0, by omega⟩,
    ⟨nativeSelectiveProgram, (mem_multiBoundedWords _ _).mpr (by rfl)⟩,
    Finset.univ, nativeSelectiveHistory⟩

/-- The admitted code adds no ancillas and retains both original radiation
wires, together with the complete (single-bit) measurement history. -/
theorem native_selective_code_structure (cap : ℕ) :
    (nativeSelectiveCode cap).1.val = 0 ∧
      HEq (nativeSelectiveCode cap).2.1.val nativeSelectiveProgram ∧
      HEq (nativeSelectiveCode cap).2.2.1
        (Finset.univ : Finset (Radiation bellPartnerOrder 2)) ∧
      HEq (nativeSelectiveCode cap).2.2.2 (fun h => nativeSelectiveHistory h) :=
  ⟨rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩

theorem native_selective_code_readout (cap : ℕ)
    (ρ : Density (Basis (Radiation bellPartnerOrder 2))) :
    codeReadout (nativeSelectiveCode cap) ρ =
      multiReadout nativeSelectiveProgram nativeSelectiveHistory ρ :=
  zero_ancilla_readout _ _ _ ρ

theorem native_selective_code_coverage (cap : ℕ) :
    ∃ c : MultiCode (Radiation bellPartnerOrder 2) Qubit cap 1,
      c.1.val = 0 ∧ ∀ ρ,
        codeReadout c ρ = multiReadout nativeSelectiveProgram nativeSelectiveHistory ρ :=
  ⟨nativeSelectiveCode cap, rfl, native_selective_code_readout cap⟩

/-- Selecting every output wire changes only its subtype labels. -/
def univOutputBasis {W : Type*} [Fintype W] [DecidableEq W] :
    Basis (Selected (Finset.univ : Finset W)) ≃ Basis W where
  toFun b p := b ⟨p, Finset.mem_univ p⟩
  invFun b p := b p.val
  left_inv b := by funext p; rfl
  right_inv b := rfl

theorem univ_output_map {W : Type*} [Fintype W] [DecidableEq W]
    (P : CMatrix (Basis W) (Basis W)) :
    relocate univOutputBasis
      (krausMap (outputFamily (Finset.univ : Finset W)).op P) = P := by
  letI : IsEmpty (Unselected (Finset.univ : Finset W)) :=
    ⟨fun p => p.property (Finset.mem_univ p.val)⟩
  rw [outputFamily, traceFamily_map]
  ext a b
  change (∑ t : Basis (Unselected (Finset.univ : Finset W)),
    P ((outputChart Finset.univ).symm (univOutputBasis.symm a,t))
      ((outputChart Finset.univ).symm (univOutputBasis.symm b,t))) = P a b
  rw [Fintype.sum_unique]
  congr 1 <;> funext p <;> simp [outputChart, univOutputBasis]

def nativeSelectiveRealizedHistory :
    ((Unit × MultiHistory nativeSelectiveProgram) × Unit) ≃ Qubit where
  toFun h := nativeSelectiveHistory h.1.2
  invFun t := (((), nativeSelectiveHistory.symm t), ())
  left_inv h := by
    rcases h with ⟨⟨⟨⟩,h⟩,⟨⟩⟩
    simp
  right_inv t := by simp

instance nativeSelectiveRealizedHistoryDecidable :
    DecidableEq ((Unit × MultiHistory nativeSelectiveProgram) × Unit) := Classical.decEq _

instance nativeSelectiveRealizedPrivateFintype :
    Fintype ((Unit × Unit) ×
      Basis (Unselected (Finset.univ : Finset (Radiation bellPartnerOrder 2)))) := inferInstance

instance nativeSelectiveRealizedRecordFintype :
    Fintype (((Unit × MultiHistory nativeSelectiveProgram) × Unit) ×
      ((Unit × Unit) × Basis (Unselected (Finset.univ : Finset (Radiation bellPartnerOrder 2))))) :=
  inferInstance

def nativeSelectiveOutputBasis :
    Basis (Selected (Finset.univ : Finset (Radiation bellPartnerOrder 2))) ≃
      (Qubit × Qubit) := univOutputBasis.trans encodedRadiationBasis

def nativeSelectiveRealizedProgram :
    Instrument (Basis (Radiation bellPartnerOrder 2))
      (Basis (Selected (Finset.univ : Finset (Radiation bellPartnerOrder 2))))
      ((Unit × MultiHistory nativeSelectiveProgram) × Unit)
      ((Unit × Unit) × Basis (Unselected (Finset.univ : Finset (Radiation bellPartnerOrder 2)))) :=
  realizedProgram 0 nativeSelectiveProgram (Finset.univ : Finset (Radiation bellPartnerOrder 2))

theorem native_selective_realized_branch (h : MultiHistory nativeSelectiveProgram)
    (P : CMatrix (Basis (Radiation bellPartnerOrder 2)) (Basis (Radiation bellPartnerOrder 2))) :
    relocate nativeSelectiveOutputBasis
      (nativeSelectiveRealizedProgram.branch (((),h),()) P) =
      (luders outgoingRecord outgoing_record_projective).branch (nativeSelectiveHistory h)
        (relocate encodedRadiationBasis P) := by
  classical
  unfold nativeSelectiveRealizedProgram realizedProgram
  rw [Instrument.comp_branch
    ((Instrument.ofChannel (ancillaPrepare (W:=Radiation bellPartnerOrder 2) 0)).comp
      (multiProgram nativeSelectiveProgram))
    (Instrument.ofChannel (outputFamily (Finset.univ : Finset (Radiation bellPartnerOrder 2))))
    ((),h) () P,
    Instrument.comp_branch
      (Instrument.ofChannel (ancillaPrepare (W:=Radiation bellPartnerOrder 2) 0))
      (multiProgram nativeSelectiveProgram) () h P]
  have hp : (Instrument.ofChannel (ancillaPrepare (W:=Radiation bellPartnerOrder 2) 0)).branch () P = P := by
    simp [Instrument.ofChannel, Instrument.branch, krausMap, ancillaPrepare, isometryFamily]
  rw [hp]
  change relocate encodedRadiationBasis
    (relocate univOutputBasis (krausMap (outputFamily Finset.univ).op
      ((multiProgram nativeSelectiveProgram).branch h P))) = _
  rw [univ_output_map]
  exact native_selective_branch h P

/-- This is the actual zero-ancilla program with its all-output selection
channel. Dummy channel outcomes and output subtype labels are returned by
explicit equivalences; the equality holds for every input density. -/
theorem native_selective_realized_recorded_return
    (ρ : Density (Basis (Radiation bellPartnerOrder 2))) :
    (nativeSelectiveRealizedProgram.recorded.apply ρ).reindex
        (Equiv.prodCongr nativeSelectiveRealizedHistory nativeSelectiveOutputBasis) =
      (luders outgoingRecord outgoing_record_projective).recorded.apply
        (ρ.reindex encodedRadiationBasis) := by
  apply density_ext
  ext ⟨t,r⟩ ⟨s,q⟩
  simp only [Density.reindex, Matrix.submatrix_apply, Equiv.prodCongr_symm,
    Equiv.prodCongr_apply, Prod.map_apply]
  rw [Instrument.recorded_entry, Instrument.recorded_entry]
  simp only [nativeSelectiveRealizedHistory.symm.injective.eq_iff]
  split_ifs
  · exact congrArg (fun P => P r q)
      (native_selective_realized_branch (nativeSelectiveHistory.symm t) ρ.matrix)
  · rfl

theorem native_selective_realized_early_target_recorded :
    (luders (earlyTarget phasePartnerUnitary phase_partner_isometry)
      (early_target_projective phasePartnerUnitary phase_partner_isometry)).recorded.apply
        (encodedCurrentRadiation.reindex encodedRadiationBasis) =
      (nativeSelectiveRealizedProgram.recorded.apply encodedCurrentRadiation).reindex
        (Equiv.prodCongr nativeSelectiveRealizedHistory nativeSelectiveOutputBasis) := by
  rw [native_selective_realized_recorded_return]
  exact native_radiation_recorded_shortcut

theorem native_selective_reference_operator (R : Type*) [Fintype R] [DecidableEq R]
    (h : MultiHistory nativeSelectiveProgram) :
    relocate (Equiv.prodCongr (Equiv.refl R) encodedRadiationBasis)
      (((multiProgram nativeSelectiveProgram).withReference R).op h ()) =
        (liftedOutgoingRecord (A:=R)).effect (nativeSelectiveHistory h) := by
  ext ⟨r,a⟩ ⟨s,b⟩
  have ho := congrArg (fun P => P a b) (native_selective_program_operator h)
  change (1 : CMatrix R R) r s *
      (relocate encodedRadiationBasis ((multiProgram nativeSelectiveProgram).op h ())) a b =
    (1 : CMatrix R R) r s * outgoingRecord.effect (nativeSelectiveHistory h) a b
  exact congrArg (fun z : ℂ => (1 : CMatrix R R) r s * z) ho

theorem native_selective_reference_branch (R : Type*) [Fintype R] [DecidableEq R]
    (h : MultiHistory nativeSelectiveProgram)
    (P : CMatrix (R × Basis (Radiation bellPartnerOrder 2))
      (R × Basis (Radiation bellPartnerOrder 2))) :
    relocate (Equiv.prodCongr (Equiv.refl R) encodedRadiationBasis)
      (((multiProgram nativeSelectiveProgram).withReference R).branch h P) =
      (luders (liftedOutgoingRecord (A:=R)) lifted_outgoing_projective).branch
        (nativeSelectiveHistory h)
        (relocate (Equiv.prodCongr (Equiv.refl R) encodedRadiationBasis) P) := by
  simp only [Instrument.branch, krausMap, Fintype.sum_unique, relocate_mul,
    relocate_adjoint]
  change relocate (Equiv.prodCongr (Equiv.refl R) encodedRadiationBasis)
      (((multiProgram nativeSelectiveProgram).withReference R).op h ()) *
    relocate (Equiv.prodCongr (Equiv.refl R) encodedRadiationBasis) P *
      (relocate (Equiv.prodCongr (Equiv.refl R) encodedRadiationBasis)
        (((multiProgram nativeSelectiveProgram).withReference R).op h ()))ᴴ =
    (liftedOutgoingRecord (A:=R)).effect (nativeSelectiveHistory h) *
      relocate (Equiv.prodCongr (Equiv.refl R) encodedRadiationBasis) P *
      ((liftedOutgoingRecord (A:=R)).effect (nativeSelectiveHistory h))ᴴ
  rw [native_selective_reference_operator]

/-- The selective program's recorded-channel identity is valid with an
arbitrary untouched, possibly entangled, finite reference. -/
theorem native_selective_reference_recorded_return (R : Type*) [Fintype R] [DecidableEq R]
    (ρ : Density (R × Basis (Radiation bellPartnerOrder 2))) :
    (((multiProgram nativeSelectiveProgram).withReference R).recorded.apply ρ).reindex
        (Equiv.prodCongr nativeSelectiveHistory
          (Equiv.prodCongr (Equiv.refl R) encodedRadiationBasis)) =
      (luders (liftedOutgoingRecord (A:=R)) lifted_outgoing_projective).recorded.apply
        (ρ.reindex (Equiv.prodCongr (Equiv.refl R) encodedRadiationBasis)) := by
  apply density_ext
  ext ⟨t,r⟩ ⟨s,q⟩
  simp only [Density.reindex, Matrix.submatrix_apply, Equiv.prodCongr_symm,
    Equiv.prodCongr_apply, Prod.map_apply]
  rw [Instrument.recorded_entry, Instrument.recorded_entry]
  simp only [nativeSelectiveHistory.symm.injective.eq_iff]
  split_ifs
  · exact congrArg (fun P => P r q)
      (native_selective_reference_branch R (nativeSelectiveHistory.symm t) ρ.matrix)
  · rfl

def nativeSelectiveReferenceSource :
    Density (Qubit × Basis (Radiation bellPartnerOrder 2)) :=
  (encodedPartnerSchedule.atCut (phaseInitial false) 2).reindex
    ((Equiv.prodCongr (Equiv.refl _) encodedComplementBasis).trans (Equiv.prodComm _ _))

theorem native_selective_reference_source_return :
    nativeSelectiveReferenceSource.reindex
        (Equiv.prodCongr (Equiv.refl Qubit) encodedRadiationBasis) =
      (encodedPartnerSchedule.atCut (phaseInitial false) 2).reindex encodedCutChart := by
  unfold nativeSelectiveReferenceSource
  rw [density_reindex_trans]
  rfl

/-- Full original-cut source return: the complement remains present while
the actual selective instruction acts on the original radiation wires only. -/
theorem native_selective_original_cut_recorded :
    (luders (liftedEarlyTarget phasePartnerUnitary phase_partner_isometry)
      (lifted_early_projective phasePartnerUnitary phase_partner_isometry)).recorded.apply
        ((encodedPartnerSchedule.atCut (phaseInitial false) 2).reindex encodedCutChart) =
      (((multiProgram nativeSelectiveProgram).withReference Qubit).recorded.apply
        nativeSelectiveReferenceSource).reindex
          (Equiv.prodCongr nativeSelectiveHistory
            (Equiv.prodCongr (Equiv.refl Qubit) encodedRadiationBasis)) := by
  rw [native_selective_reference_recorded_return, native_selective_reference_source_return]
  exact native_partner_recorded_shortcut

end SixBirdsBH.Access
