import SixBirdsBH.Decoding.PartialCut.SingleBit.Native

noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder
namespace SixBirdsBH.Decoding.PartialCut.SingleBit
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Decoding
/-- The phase correction is a finite integer calculation on the declared
Pauli word, rather than a test involving the unknown input density. -/
theorem signBit_finite {W : Type*} [Fintype W] [DecidableEq W] (p : Pauli W) :
    signBit p=decide ((p.phaseIndex.val+3*(ySet p).card)%4=2) := by
  let k := p.phaseIndex.val+3*(ySet p).card
  have hf : signedFactor p=Complex.I^(k%4) := by
    unfold signedFactor phase
    rw [show -Complex.I=Complex.I^3 by norm_num [pow_succ,Complex.I_sq]]
    rw [← pow_mul,← pow_add]
    exact Complex.I_pow_eq_pow_mod k
  have hm : k%4=0 ∨ k%4=1 ∨ k%4=2 ∨ k%4=3 := by omega
  rcases hm with he|he|he|he <;>
    norm_num [signBit,hf,he,show p.phaseIndex.val+3*(ySet p).card=k from rfl,
      pow_succ,Complex.I_sq,Complex.ext_iff]

variable {D F Z : Type*} [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]
  [Fintype Z] [DecidableEq Z] {n : ℕ} {order : ClassicalWires D F Z ≃ Fin n}

/-- One fixed literal native code for the requested diary bit on the original
successful cut. Its free whole-history parity map does not depend on the
unknown diary or formation input. -/
def sourceBitCode (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (hs : ClassicalSuccess S c J) (d : D) :
    MultiCode (Selected (accessSet (order:=order) c J)) Bool 0 2 :=
  nativeCode (classicalRadiationZ S c J hs d)

theorem sourceBitCode_readout (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (hs : ClassicalSuccess S c J) (d : D)
    (diary : D → Bool) (formation : F → Bool) :
    codeReadout (sourceBitCode S c J hs d) (classicalAccessDensity S c J diary formation)=
      FiniteLaw.point (diary d) := by
  apply nativeCode_point _ (classicalRadiationZ_hermitian S c J hs d)
  exact classicalRadiationZ_source_eigen S c J hs d diary formation

theorem sourceBitCode_bill (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (hs : ClassicalSuccess S c J) (d : D) :
    (sourceBitCode S c J hs d).1.val=0 ∧
    multiGateDepth (sourceBitCode S c J hs d).2.1.val≤1 ∧
    multiMeasurementRounds (sourceBitCode S c J hs d).2.1.val≤1 ∧
    multiDepth (sourceBitCode S c J hs d).2.1.val≤2 ∧
    multiGateCount (sourceBitCode S c J hs d).2.1.val≤
      Fintype.card (Selected (accessSet (order:=order) c J)) ∧
    multiTCount (sourceBitCode S c J hs d).2.1.val=0 := by
  exact ⟨rfl,nativeWord_bill (classicalRadiationZ S c J hs d)⟩

/-- The operational premise is the existing original full (diary,formation)
catalogue criterion. No coherent-success assumption is introduced. -/
theorem original_operational_single_bit_native (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z))
    (hs : OperationalClassicalRecovery
      (fun l : (D → Bool) × (F → Bool) => classicalAccessDensity S c J l.1 l.2) Prod.fst)
    (d : D) :
    ∃ code : MultiCode (Selected (accessSet (order:=order) c J)) Bool 0 2,
      (∀ diary formation,codeReadout code (classicalAccessDensity S c J diary formation)=
        FiniteLaw.point (diary d)) ∧
      multiGateDepth code.2.1.val≤1 ∧ multiMeasurementRounds code.2.1.val≤1 ∧
      multiGateCount code.2.1.val≤Fintype.card (Selected (accessSet (order:=order) c J)) ∧
      multiTCount code.2.1.val=0 := by
  let hc : ClassicalSuccess S c J := (classical_descriptive_iff_operational S c J).mpr hs
  refine ⟨sourceBitCode S c J hc d,?_,?_,?_,?_,?_⟩
  · exact fun diary formation => sourceBitCode_readout S c J hc d diary formation
  · exact (sourceBitCode_bill S c J hc d).2.1
  · exact (sourceBitCode_bill S c J hc d).2.2.1
  · exact (sourceBitCode_bill S c J hc d).2.2.2.2.1
  · exact (sourceBitCode_bill S c J hc d).2.2.2.2.2

end SixBirdsBH.Decoding.PartialCut.SingleBit
#print axioms SixBirdsBH.Decoding.PartialCut.SingleBit.sourceBitCode_readout
#print axioms SixBirdsBH.Decoding.PartialCut.SingleBit.sourceBitCode_bill
#print axioms SixBirdsBH.Decoding.PartialCut.SingleBit.original_operational_single_bit_native

#print axioms SixBirdsBH.Decoding.PartialCut.SingleBit.signBit_finite
