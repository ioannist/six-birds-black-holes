import SixBirdsBH.Architecture.NativeTomography.Return

noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder
namespace SixBirdsBH.Architecture.NativeReferenceAcquisition
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
open SixBirdsBH.Access SixBirdsBH.Architecture SixBirdsBH.Decoding SixBirdsBH.Instruments
open SixBirdsBH.Architecture.NativeTomography
set_option maxHeartbeats 1600000
variable {W : Type*} [Fintype W] [DecidableEq W] {k : ℕ}

def contextWord (p : LocalProbe W k) := nativeWord (extendSetting p.1.val p.2.1)
abbrev NativeHistory (p : LocalProbe W k) := MultiHistory (contextWord p)
def eventDecode (p : LocalProbe W k) (h : NativeHistory p) : Bool :=
  decide (restrictOutcome p.1.val (nativeOutcome (extendSetting p.1.val p.2.1) h)=p.2.2)
def nativeKraus (p : LocalProbe W k) (h : NativeHistory p) := (multiProgram (contextWord p)).op h ()

/-- The physical word is unchanged. Only its classical history is coarsened;
every native history belongs to exactly one visible Bool branch. -/
def nativeEventInstrument (p : LocalProbe W k) :
    Instrument (Basis W) (Basis W) Bool (NativeHistory p) where
  op b h := if eventDecode p h=b then nativeKraus p h else 0
  complete := by
    rw [Fintype.sum_bool]
    rw [← Finset.sum_add_distrib]
    have he (h : NativeHistory p) :
        (if eventDecode p h=true then nativeKraus p h else 0)ᴴ*
          (if eventDecode p h=true then nativeKraus p h else 0)+
        (if eventDecode p h=false then nativeKraus p h else 0)ᴴ*
          (if eventDecode p h=false then nativeKraus p h else 0)=
        (nativeKraus p h)ᴴ*nativeKraus p h := by
      cases hd : eventDecode p h <;> simp [hd]
    simp_rw [he]
    simpa only [Fintype.sum_unique,nativeKraus] using (multiProgram (contextWord p)).complete

theorem native_event_probability (p : LocalProbe W k) (ρ : Density (Basis W)) (b : Bool) :
    (nativeEventInstrument p).probability b ρ=(codeReadout (binaryProbeCode p) ρ).mass b := by
  rw [binaryProbeCode,codeOfWord_readout]
  change (Matrix.trace (∑ h : NativeHistory p,
    (if eventDecode p h=b then nativeKraus p h else 0)*ρ.matrix*
      (if eventDecode p h=b then nativeKraus p h else 0)ᴴ)).re=_
  rw [Matrix.trace_sum,Complex.re_sum]
  have he (h : NativeHistory p) :
      (Matrix.trace ((if eventDecode p h=b then nativeKraus p h else 0)*ρ.matrix*
        (if eventDecode p h=b then nativeKraus p h else 0)ᴴ)).re=
      if eventDecode p h=b then (multiProgram (contextWord p)).probability h ρ else 0 := by
    by_cases hd : eventDecode p h=b
    · simp [hd,nativeKraus,Instrument.probability,Instrument.branch,krausMap]
    · simp [hd]
  simp_rw [he]
  rfl

theorem native_event_true (p : LocalProbe W k) (ρ : Density (Basis W)) :
    (nativeEventInstrument p).probability true ρ=localProbeProbability p ρ := by
  rw [native_event_probability,binaryProbeCode_true]

theorem native_event_false (p : LocalProbe W k) (ρ : Density (Basis W)) :
    (nativeEventInstrument p).probability false ρ=1-localProbeProbability p ρ := by
  rw [native_event_probability,binaryProbeCode_false]

end SixBirdsBH.Architecture.NativeReferenceAcquisition
#print axioms SixBirdsBH.Architecture.NativeReferenceAcquisition.nativeEventInstrument
#print axioms SixBirdsBH.Architecture.NativeReferenceAcquisition.native_event_probability
#print axioms SixBirdsBH.Architecture.NativeReferenceAcquisition.native_event_true
#print axioms SixBirdsBH.Architecture.NativeReferenceAcquisition.native_event_false
