import SixBirdsBH.Access.Quantum.SharedBCompatibility
import SixBirdsBH.Access.Quantum.OriginalCoherentPartner
import SixBirdsBH.Access.Quantum.LocalQuantumCompatibility

/-! Canonical original quantum-instrument access formulation and return.
Author Root. Actual complete source readout channels retain ONE physical B.
The selective bare-Luders CQ/AB output and coherent BC partner output have
no joint shared-B realizer; a fixed channel cannot return both for all d.
Both readouts separately factor through identity, demonstrating why quantum
factorization alone does not supply compatible readout instruments.
Ordinary disjoint local output compatibility remains positive on arbitrary
correlated external references. The coherent readout uses its actual original
gate-only G2/M0/native2 code, not a free quantum postprocessing oracle. -/
noncomputable section
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Access.QuantumInstruments
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
  SixBirdsBH.Instruments SixBirdsBH.Decoding
open SixBirdsBH.Exploration.PartnerHistory
open SixBirdsBH.P3OriginalLudersG0History
open SixBirdsBH.P3SharedBCompatibility

private theorem trace_apply {I O T : Type*}
    [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    [Fintype T] [DecidableEq T] (e : I ≃ (O × T)) (ρ : Density I) :
    (traceFamily e).apply ρ=(ρ.reindex e).marginalRight := by
  apply density_ext
  change krausMap (traceFamily e).op ρ.matrix=_
  rw [traceFamily_map]
  rfl

private theorem tensor_other_port {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (σ : Density I) (τ : Density J) :
    ((σ.tensor τ).reindex (Equiv.prodComm I J)).marginalRight=τ := by
  apply density_ext
  ext i j
  change (∑ a,σ.matrix a a*τ.matrix i j)=τ.matrix i j
  rw [← Finset.sum_mul]
  change Matrix.trace σ.matrix*τ.matrix i j=τ.matrix i j
  rw [σ.trace_one,one_mul]

/-- Actual complete channel: discard CD, retain the full selective binary
record and AB output. The infalling observation is fixed independently. -/
def infallingFamily : KrausFamily Quad CQAB (EarlyZOutcome × (Bool × Unit)) :=
  (traceFamily (Equiv.refl Quad)).comp bare.recorded

/-- Keep the SAME outgoing B and decoded C; discard only formation A. -/
def bcChart : (BellOutcome × Qubit) ≃ ((Qubit × Qubit) × Qubit) where
  toFun p := ((p.1.2,p.2),p.1.1)
  invFun p := ((p.2,p.1.1),p.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Actual coherent exterior channel with B retained, not a free density
description or a classical partner measurement. Its decoder has a G2 code. -/
def coherentFamily : KrausFamily Quad (Qubit × Qubit) ((Unit × Qubit) × Qubit) :=
  (earlyDecoder.withReference BellOutcome).comp (traceFamily bcChart)

/-- The actual original gate-only code implements this retained B-C port on
every input, with only the specified output chart and partial trace. The
separate exact_code_bill charges its CX,H word as G2/M0/native2. -/
theorem costed_coherent_readout_return (cap : ℕ) (ρ : Density Quad) :
    ((SixBirdsBH.P3OriginalCoherentPartner.run cap ρ).reindex bcChart).marginalRight=
      coherentFamily.apply ρ := by
  rw [SixBirdsBH.P3OriginalCoherentPartner.code_reference_return,
    coherentFamily,KrausFamily.comp_apply,trace_apply]

theorem actual_infalling_port (d : Bool) :
    infallingFamily.apply (preparedPhysical d)=bareCQAB := by
  rw [infallingFamily,KrausFamily.comp_apply,trace_apply]
  change bare.recorded.apply (preparedPhysical d).marginalRight=bareCQAB
  rw [SixBirdsBH.P3OriginalCoherentPartner.actual_AB_marginal]
  rfl

/-- One input-independent decoder returns the actual phase for BOTH d.
The benchmark is not changed to Bell00 by granting an unknown-d correction. -/
theorem actual_coherent_port (d : Bool) :
    coherentFamily.apply (preparedPhysical d)=SixBirdsBH.P3OriginalCoherentPartner.phaseBell d := by
  rw [coherentFamily,KrausFamily.comp_apply,trace_apply]
  have hc : bcChart=(Equiv.prodAssoc Qubit Qubit Qubit).trans
      (Equiv.prodComm Qubit (Qubit × Qubit)) := rfl
  rw [hc,← density_reindex_trans,
    SixBirdsBH.P3OriginalCoherentPartner.actual_decoded_source]
  exact tensor_other_port _ _

/-- Original source-specific quantum incompatibility: no one shared-B output
can return BOTH actual physical quantum instruments on the false source. -/
theorem original_shared_quantum_incompatible :
    ¬SharedCompatible (infallingFamily.apply (preparedPhysical false))
      (coherentFamily.apply (preparedPhysical false)) := by
  rw [actual_infalling_port,actual_coherent_port,
    SixBirdsBH.P3OriginalCoherentPartner.phaseBell_false]
  exact no_shared_bare_bell

/-- Both actual quantum channels factor through one identity carrier, yet
their shared-B joint output does not exist. Separate quantum factors are
therefore not a compatible joint instrument. This is an unbounded control:
the post-channels are not declared free in any circuit budget. -/
theorem separate_factors_not_joint :
    ∃ Id : KrausFamily Quad Quad Unit,
      (∀ ρ : Density Quad,Id.apply ρ=ρ) ∧
      (∀ ρ : Density Quad,infallingFamily.apply (Id.apply ρ)=infallingFamily.apply ρ) ∧
      (∀ ρ : Density Quad,coherentFamily.apply (Id.apply ρ)=coherentFamily.apply ρ) ∧
      ¬SharedCompatible (infallingFamily.apply (preparedPhysical false))
        (coherentFamily.apply (preparedPhysical false)) := by
  let Id : KrausFamily Quad Quad Unit := isometryFamily 1 (by simp [IsEncoding])
  have hid (ρ : Density Quad) : Id.apply ρ=ρ := by
    apply density_ext
    simp [Id,KrausFamily.apply,krausMap,isometryFamily]
  exact ⟨Id,hid,fun ρ=>by rw [hid],fun ρ=>by rw [hid],original_shared_quantum_incompatible⟩

/-- A complete quantum realizer, at any circuit cost, cannot supply the two
specified shared-B source ports. This is not a circuit minimum theorem. -/
theorem no_original_joint_channel {K : Type*} [Fintype K]
    (M : KrausFamily Quad SharedOutput K) :
    ¬(cqABPort (M.apply (preparedPhysical false))=
        infallingFamily.apply (preparedPhysical false) ∧
      bcPort (M.apply (preparedPhysical false))=
        coherentFamily.apply (preparedPhysical false)) := by
  intro h
  exact original_shared_quantum_incompatible ⟨M.apply (preparedPhysical false),h⟩

/-- One physical channel is fixed before the original source input. Failure
at false therefore excludes a realizer returning both ports uniformly in d. -/
theorem no_uniform_original_joint_channel {K : Type*} [Fintype K]
    (M : KrausFamily Quad SharedOutput K) :
    ¬∀ d : Bool,
      cqABPort (M.apply (preparedPhysical d))=infallingFamily.apply (preparedPhysical d) ∧
      bcPort (M.apply (preparedPhysical d))=coherentFamily.apply (preparedPhysical d) := by
  intro h
  exact no_original_joint_channel M (h false)

/-- All outcomes of a genuine instrument are included. Postselection cannot
be substituted for this complete quantum-output realizer. -/
theorem no_original_joint_instrument {Ω K : Type*}
    [Fintype Ω] [DecidableEq Ω] [Fintype K]
    (M : Instrument Quad SharedOutput Ω K) :
    ¬(cqABPort (M.forget.apply (preparedPhysical false))=
        infallingFamily.apply (preparedPhysical false) ∧
      bcPort (M.forget.apply (preparedPhysical false))=
        coherentFamily.apply (preparedPhysical false)) :=
  no_original_joint_channel M.forget

/-- Retaining any extra reference/formation purifier cannot fix inconsistent
shared physical ports. It is traced only to read the physical output. -/
theorem no_original_external_extension {R : Type*} [Fintype R] [DecidableEq R]
    (ω : Density (R × SharedOutput)) :
    let physical := (ω.reindex (Equiv.prodComm R SharedOutput)).marginalRight
    ¬(cqABPort physical=infallingFamily.apply (preparedPhysical false) ∧
      bcPort physical=coherentFamily.apply (preparedPhysical false)) := by
  dsimp only
  intro h
  exact original_shared_quantum_incompatible ⟨_,h⟩

/-- Positive boundary: the reduced LOCAL quantum outputs do coexist on
arbitrary entangled inputs, with all external R correlations retained.
R excludes B, because B is owned and acted on by the infalling instrument. -/
theorem ordinary_local_outputs_compatible {R : Type*}
    [Fintype R] [DecidableEq R] [Nonempty R]
    (ρ : Density (R × Quad)) :
    ∃ τ : Density ((R × CQAB) × Qubit),
      τ.marginalRight=(bare.recorded.withReference R).apply
        (SixBirdsBH.QuantumAccess.LocalQuantumCompatibility.sourceN ρ) ∧
      (τ.reindex (SixBirdsBH.QuantumAccess.LocalQuantumCompatibility.middleSwap
        R CQAB Qubit)).marginalRight=(earlyDecoder.withReference R).apply
          (SixBirdsBH.QuantumAccess.LocalQuantumCompatibility.sourceD ρ) :=
  SixBirdsBH.QuantumAccess.LocalQuantumCompatibility.local_quantum_compatibility
    bare earlyDecoder ρ

end SixBirdsBH.Access.QuantumInstruments
