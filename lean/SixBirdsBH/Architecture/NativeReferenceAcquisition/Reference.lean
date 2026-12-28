import SixBirdsBH.Architecture.NativeReferenceAcquisition.Effect

noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder
namespace SixBirdsBH.Architecture.NativeReferenceAcquisition
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
open SixBirdsBH.Access SixBirdsBH.Architecture SixBirdsBH.Decoding SixBirdsBH.Instruments
open SixBirdsBH.Architecture.NativeTomography SixBirdsBH.Architecture.LocalAcquisition
set_option maxHeartbeats 1800000
variable {W R : Type*} [Fintype W] [DecidableEq W] [Fintype R] [DecidableEq R] {k : ℕ}

/-- The actual coarse native instrument retains Bool and the whole untouched
reference; ALL measured radiation outputs are traced. Its hidden Kraus index
is NativeHistory p, never a coherent single sum of histories. -/
def nativeReferenceRecord (p : LocalProbe W k) (ρ : Density (R × Basis W)) : Density (Bool × R) :=
  ((((nativeEventInstrument p).withReference R).recorded.apply ρ).reindex
    (Equiv.prodAssoc Bool R (Basis W)).symm).marginalRight

theorem native_reference_entry (p : LocalProbe W k) (ρ : Density (R × Basis W))
    (b c : Bool) (r s : R) :
    (nativeReferenceRecord p ρ).matrix (b,r) (c,s)=
      if b=c then Matrix.trace ((nativeEventInstrument p).branch b (referenceBlock ρ r s)) else 0 := by
  change (∑ i,(((nativeEventInstrument p).withReference R).recorded.apply ρ).matrix
    (b,(r,i)) (c,(s,i)))=_
  simp_rw [Instrument.withReference_recorded_entry,Instrument.recorded_reference_entry]
  by_cases h : b=c
  · subst c
    simp only [ite_true,Matrix.trace,Matrix.diag,Instrument.branch_entry,referenceBlock]
  · simp [h]

/-- Equality of the ENTIRE cq density, including all off-diagonal reference
entries. No retained measured-radiation poststate is compared. -/
theorem native_reference_return (p : LocalProbe W k) (ρ : Density (R × Basis W)) :
    nativeReferenceRecord p ρ=referenceRecord (squareRootInstrument (localBinaryPOVM p)) ρ := by
  apply density_ext
  ext ⟨b,r⟩ ⟨c,s⟩
  rw [native_reference_entry,native_branch_trace,square_root_reference_entry]

theorem native_reference_effect_entry (p : LocalProbe W k) (ρ : Density (R × Basis W))
    (b c : Bool) (r s : R) :
    (nativeReferenceRecord p ρ).matrix (b,r) (c,s)=
      if b=c then Matrix.trace ((localBinaryPOVM p).effect b*referenceBlock ρ r s) else 0 := by
  rw [native_reference_entry,native_branch_trace]

/-- Externally selected contexts reproduce the canonical tagged cq record.
Each RHS context uses its own actual native word. This is NOT one compiled
native setting-coin program and assigns no bill to the canonical square root. -/
theorem external_tagged_native_return (π : FiniteLaw (LocalProbe W k))
    (ρ : Density (R × Basis W)) (p q : LocalProbe W k) (b c : Bool) (r s : R) :
    (referenceRecord (taggedLocalInstrument π) ρ).matrix ((p,b),r) ((q,c),s)=
      if p=q then π.mass p • (nativeReferenceRecord p ρ).matrix (b,r) (c,s) else 0 := by
  rw [tagged_reference_entry,native_reference_effect_entry]
  by_cases hp : p=q
  · subst q
    by_cases hb : b=c <;> simp [hb]
  · simp [hp]

variable {P E : Type*} {n : ℕ} [Fintype P] [DecidableEq P]
  [Fintype E] [DecidableEq E] {order : P ≃ Fin n}

/-- Arbitrary correlated ORIGINAL source, current radiation only as runtime
input, with the actual Hole/Ref/E_F complement retained in the returned cq law. -/
theorem original_native_reference_return (S : LegalSchedule order)
    (ρ₀ : Density (Basis P × Basis E)) (t : ℕ) (p : LocalProbe (Radiation order t) k) :
    nativeReferenceRecord p (originalTaggedInput S ρ₀ t)=
      referenceRecord (squareRootInstrument (localBinaryPOVM p)) (originalTaggedInput S ρ₀ t) :=
  native_reference_return p _

theorem original_native_reference_entry (S : LegalSchedule order)
    (ρ₀ : Density (Basis P × Basis E)) (t : ℕ) (p : LocalProbe (Radiation order t) k)
    (b c : Bool) (r s : Basis (Hole order t) × Basis E) :
    (nativeReferenceRecord p (originalTaggedInput S ρ₀ t)).matrix (b,r) (c,s)=
      if b=c then Matrix.trace ((localBinaryPOVM p).effect b*
        referenceBlock (originalTaggedInput S ρ₀ t) r s) else 0 :=
  native_reference_effect_entry p _ b c r s

theorem original_external_tagged_native_return (S : LegalSchedule order)
    (ρ₀ : Density (Basis P × Basis E)) (t : ℕ)
    (π : FiniteLaw (LocalProbe (Radiation order t) k)) (p q : LocalProbe (Radiation order t) k)
    (b c : Bool) (r s : Basis (Hole order t) × Basis E) :
    (referenceRecord (taggedLocalInstrument π) (originalTaggedInput S ρ₀ t)).matrix ((p,b),r) ((q,c),s)=
      if p=q then π.mass p • (nativeReferenceRecord p (originalTaggedInput S ρ₀ t)).matrix (b,r) (c,s) else 0 :=
  external_tagged_native_return π _ p q b c r s

end SixBirdsBH.Architecture.NativeReferenceAcquisition
#print axioms SixBirdsBH.Architecture.NativeReferenceAcquisition.native_reference_entry
#print axioms SixBirdsBH.Architecture.NativeReferenceAcquisition.native_reference_return
#print axioms SixBirdsBH.Architecture.NativeReferenceAcquisition.native_reference_effect_entry
#print axioms SixBirdsBH.Architecture.NativeReferenceAcquisition.external_tagged_native_return
#print axioms SixBirdsBH.Architecture.NativeReferenceAcquisition.original_native_reference_return
#print axioms SixBirdsBH.Architecture.NativeReferenceAcquisition.original_native_reference_entry
#print axioms SixBirdsBH.Architecture.NativeReferenceAcquisition.original_external_tagged_native_return
