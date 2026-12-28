import SixBirdsBH.Horizon.Quotients

noncomputable section
namespace SixBirdsBH.Horizon
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Architecture SixBirdsBH.Decoding
variable {K S : Type*} [Fintype K] [DecidableEq K]
  [Fintype S] [DecidableEq S] [Nonempty S]

/-- Explicitly adjoining the identity/current observation leaves the derived
predictive equivalence unchanged. An empty gate suffix with further emissions
is a different experiment from identity at the fixed current access cut. -/
theorem horizon_identity_augmented_iff (cap : ℕ) (sector : K → S) (h j : K) :
    (sectorCurrentRadiation sector h=sectorCurrentRadiation sector j ∧
      TerminalLawEq cap (sectorSchedule sector) (sectorInitial (S:=S) h) (sectorInitial (S:=S) j)) ↔
    TerminalLawEq cap (sectorSchedule sector) (sectorInitial (S:=S) h) (sectorInitial (S:=S) j) := by
  constructor
  · exact And.right
  · intro he
    have hh := (sector_native_future_iff cap sector h j).mp he
    exact ⟨hh ▸ rfl,he⟩

def horizonFutureCodeReturn {B : Type*} [Fintype B] [DecidableEq B] {cap a d : ℕ}
    (sector : K → S) (c : MultiCode (K ⊕ S) B a d)
    (y : Quotient (horizonPredictiveSetoid cap sector)) :=
  codeReadout c (terminalPhysicalRadiation sectorEmissionOrder (sectorSchedule sector)
    (sectorInitial (S:=S) ((horizonPredictiveEquiv cap sector) y)))

/-- Each admitted terminal test, at any output alphabet or grade, returns
through the same predictive quotient. The quotient itself was fixed by the
independent binary grade-two law family; this statement adds no data oracle. -/
theorem horizon_future_code_return {B : Type*} [Fintype B] [DecidableEq B] {cap a d : ℕ}
    (sector : K → S) (c : MultiCode (K ⊕ S) B a d) (h : K) :
    horizonFutureCodeReturn (cap:=cap) sector c (Quotient.mk _ h)=
      codeReadout c (terminalPhysicalRadiation sectorEmissionOrder (sectorSchedule sector)
        (sectorInitial (S:=S) h)) := rfl

/-- Coarsest future sufficiency in the original quotient codomain, including
unique factorization on the reached image of every sufficient description. -/
theorem horizon_predictive_minimal_quotient {Q : Type*} (cap : ℕ) (sector : K → S) (s : K → Q)
    (hs : ∀ h j,s h=s j → TerminalLawEq cap (sectorSchedule sector)
      (sectorInitial (S:=S) h) (sectorInitial (S:=S) j)) :
    ∃! f : Set.range s → Quotient (horizonPredictiveSetoid cap sector),
      ∀ h,f ⟨s h,Set.mem_range_self h⟩=Quotient.mk _ h := by
  let f : Set.range s → Quotient (horizonPredictiveSetoid cap sector) :=
    fun y => Quotient.mk _ (Classical.choose y.property)
  have hf (h : K) : f ⟨s h,Set.mem_range_self h⟩=Quotient.mk _ h :=
    Quotient.sound (hs _ h (Classical.choose_spec (Set.mem_range_self h)))
  refine ⟨f,hf,?_⟩
  intro g hg
  funext y
  obtain ⟨h,he⟩ := y.property
  have hy : (⟨s h,Set.mem_range_self h⟩ : Set.range s)=y := Subtype.ext he
  rw [← hy,hg,hf]

end SixBirdsBH.Horizon
