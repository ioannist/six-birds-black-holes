import SixBirdsBH.Architecture.LocalAcquisition.Sampler
import SixBirdsBH.Instruments.ReferenceProjective
import SixBirdsBH.Architecture.PhysicalRetention

noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder
namespace SixBirdsBH.Architecture.LocalAcquisition
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
open SixBirdsBH.Architecture SixBirdsBH.Access SixBirdsBH.Instruments
set_option maxHeartbeats 1800000
variable {I R Ω : Type*} [Fintype I] [DecidableEq I]
  [Fintype R] [DecidableEq R] [Fintype Ω] [DecidableEq Ω]

/-- Arbitrary complex input blocks, including off-diagonal reference blocks. -/
theorem square_root_branch_trace (M : FinitePOVM I Ω) (ω : Ω) (P : CMatrix I I) :
    Matrix.trace ((squareRootInstrument M).branch ω P)=Matrix.trace (M.effect ω*P) := by
  unfold Instrument.branch krausMap
  simp only [Fintype.sum_unique]
  rw [Matrix.trace_mul_cycle,(square_root_positive M ω).isHermitian.eq,square_root_square]

/-- Only the measured output is discarded. The classical record and arbitrary
untouched reference, including all its coherences, remain. -/
def referenceRecord (M : Instrument I I Ω Unit) (ρ : Density (R × I)) : Density (Ω × R) :=
  (((M.withReference R).recorded.apply ρ).reindex (Equiv.prodAssoc Ω R I).symm).marginalRight

theorem reference_record_entry (M : Instrument I I Ω Unit) (ρ : Density (R × I))
    (ω ψ : Ω) (r s : R) :
    (referenceRecord M ρ).matrix (ω,r) (ψ,s)=
      if ω=ψ then Matrix.trace (M.branch ω (referenceBlock ρ r s)) else 0 := by
  change (∑ i,((M.withReference R).recorded.apply ρ).matrix (ω,(r,i)) (ψ,(s,i)))=_
  simp_rw [Instrument.withReference_recorded_entry,Instrument.recorded_reference_entry]
  by_cases h : ω=ψ
  · subst ψ
    simp only [ite_true,Matrix.trace,Matrix.diag,Instrument.branch_entry,referenceBlock]
  · simp [h]

theorem square_root_reference_entry (M : FinitePOVM I Ω) (ρ : Density (R × I))
    (ω ψ : Ω) (r s : R) :
    (referenceRecord (squareRootInstrument M) ρ).matrix (ω,r) (ψ,s)=
      if ω=ψ then Matrix.trace (M.effect ω*referenceBlock ρ r s) else 0 := by
  rw [reference_record_entry,square_root_branch_trace]

theorem square_root_reference_probability (M : FinitePOVM I Ω) (ρ : Density (R × I)) (ω : Ω) :
    ((squareRootInstrument M).withReference R).probability ω ρ=
      outcomeProbability M ω (localMarginal ρ) := by
  rw [← reference_povm_probability M ω ρ]
  unfold Instrument.probability Instrument.branch krausMap
  simp only [Fintype.sum_unique]
  rw [Matrix.trace_mul_cycle]
  change (Matrix.trace (((1 : CMatrix R R) ⊗ₖ (squareRootInstrument M).op ω ())ᴴ*
    ((1 : CMatrix R R) ⊗ₖ (squareRootInstrument M).op ω ())*ρ.matrix)).re=_
  rw [Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,← Matrix.mul_kronecker_mul,
    Matrix.one_mul,(square_root_positive M ω).isHermitian.eq,square_root_square]
  rfl

variable {W : Type*} [Fintype W] [DecidableEq W] {k : ℕ}

theorem tagged_reference_entry (π : FiniteLaw (LocalProbe W k))
    (ρ : Density (R × Basis W)) (p q : LocalProbe W k) (b c : Bool) (r s : R) :
    (referenceRecord (taggedLocalInstrument π) ρ).matrix ((p,b),r) ((q,c),s)=
      if (p,b)=(q,c) then
        π.mass p • Matrix.trace ((localBinaryPOVM p).effect b*referenceBlock ρ r s) else 0 := by
  rw [taggedLocalInstrument,square_root_reference_entry]
  simp only [taggedLocalPOVM,Matrix.smul_mul,Matrix.trace_smul]

variable {P E : Type*} {n : ℕ} [Fintype P] [DecidableEq P]
  [Fintype E] [DecidableEq E] {order : P ≃ Fin n}

/-- Actual original source, with the entire Hole/E complement untouched. The
runtime measurement input is precisely the current radiation wire subtype. -/
def originalTaggedInstrument (t : ℕ) (π : FiniteLaw (LocalProbe (Radiation order t) k)) :=
  (taggedLocalInstrument π).withReference (Basis (Hole order t) × Basis E)

def originalTaggedInput (S : LegalSchedule order) (ρ₀ : Density (Basis P × Basis E)) (t : ℕ) :=
  (S.atCut ρ₀ t).reindex (Equiv.prodComm _ _)

theorem original_tagged_probability (S : LegalSchedule order) (ρ₀ : Density (Basis P × Basis E))
    (t : ℕ) (π : FiniteLaw (LocalProbe (Radiation order t) k))
    (p : LocalProbe (Radiation order t) k) (b : Bool) :
    (originalTaggedInstrument (E:=E) t π).probability (p,b) (originalTaggedInput S ρ₀ t)=
      π.mass p*outcomeProbability (localBinaryPOVM p) b (S.atCut ρ₀ t).marginalRight := by
  rw [originalTaggedInstrument,taggedLocalInstrument,square_root_reference_probability]
  have he : localMarginal (originalTaggedInput S ρ₀ t)=(S.atCut ρ₀ t).marginalRight := by
    apply density_ext
    rfl
  rw [he,← square_root_probability,← taggedLocalInstrument,tagged_probability]

theorem original_tagged_true (S : LegalSchedule order) (ρ₀ : Density (Basis P × Basis E))
    (t : ℕ) (π : FiniteLaw (LocalProbe (Radiation order t) k)) (p : LocalProbe (Radiation order t) k) :
    (originalTaggedInstrument (E:=E) t π).probability (p,true) (originalTaggedInput S ρ₀ t)=
      π.mass p*localProbeProbability p (S.atCut ρ₀ t).marginalRight := by
  rw [original_tagged_probability,local_binary_true]

end SixBirdsBH.Architecture.LocalAcquisition
#print axioms SixBirdsBH.Architecture.LocalAcquisition.square_root_branch_trace
#print axioms SixBirdsBH.Architecture.LocalAcquisition.reference_record_entry
#print axioms SixBirdsBH.Architecture.LocalAcquisition.square_root_reference_entry
#print axioms SixBirdsBH.Architecture.LocalAcquisition.square_root_reference_probability
#print axioms SixBirdsBH.Architecture.LocalAcquisition.tagged_reference_entry
#print axioms SixBirdsBH.Architecture.LocalAcquisition.original_tagged_probability
#print axioms SixBirdsBH.Architecture.LocalAcquisition.original_tagged_true
