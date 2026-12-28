import SixBirdsBH.Recovery.TwoCoordinate.Prediction
import SixBirdsBH.Recovery.CoherentBudgets
import SixBirdsBH.Decoding.QuantumCode

noncomputable section
open scoped BigOperators Matrix
namespace SixBirdsBH.Recovery.TwoCoordinate
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Prediction SixBirdsBH.Recovery SixBirdsBH.Decoding
variable {D F Z A : Type*} [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]
  [Fintype Z] [DecidableEq Z] [Fintype A] [DecidableEq A]
  {n : ℕ} {order : ClassicalWires D F Z ≃ Fin n}

abbrev AdviceIndex (n : ℕ) (A : Type*) [Fintype A] :=
  (EvaporationClock n × A) × FiniteLaw (EvaporationClock n × A)

/-- A genuinely advice-indexed family of physical measurements. The advice
contains only the original spectral observation and its proposed law row. -/
def LawClassicalRecovery (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (rounding : ℝ → A)
    (K : (EvaporationClock n × A) → FiniteLaw (EvaporationClock n × A)) : Prop :=
  ∃ M : AdviceIndex n A → FinitePOVM (Basis (Selected (accessSet (order:=order) c J))) (Option (D → Bool)),
    ∀ l : ClassicalLabel D F,∀ diary,
      outcomeProbability (M (classicalAdvice S rounding c K l)) (some diary)
        (classicalAccessDensity S c J l.1 l.2)=if l.1=diary then 1 else 0

theorem law_classical_recovery_iff (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (rounding : ℝ → A)
    (K : (EvaporationClock n × A) → FiniteLaw (EvaporationClock n × A)) :
    LawClassicalRecovery S c J rounding K ↔ ClassicalOperational S c J := by
  constructor
  · rintro ⟨M,hM⟩
    let l0 : ClassicalLabel D F := (fun _ => false,fun _ => false)
    refine ⟨M (classicalAdvice S rounding c K l0),?_⟩
    intro l diary
    have h := hM l diary
    rw [classicalAdvice_constant S rounding c K l l0] at h
    exact h
  · rintro ⟨M,hM⟩
    exact ⟨fun _ => M,hM⟩

/-- Even when the law advice is appended to the actual access density, its
fiber relation remains exactly the original physical density fiber relation. -/
theorem law_advised_descriptive_iff (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (rounding : ℝ → A)
    (K : (EvaporationClock n × A) → FiniteLaw (EvaporationClock n × A)) :
    (∀ l l' : ClassicalLabel D F,
      (classicalAccessDensity S c J l.1 l.2,classicalAdvice S rounding c K l)=
        (classicalAccessDensity S c J l'.1 l'.2,classicalAdvice S rounding c K l') → l.1=l'.1) ↔
      ClassicalDescriptive S c J := by
  constructor
  · intro h l l' he
    exact h l l' (Prod.ext he (classicalAdvice_constant S rounding c K l l'))
  · intro h l l' he
    exact h l l' (congrArg Prod.fst he)

/-- The entire reference/Bell criterion is retained; formation-dependent
advice may choose a channel only through the actual original quantum lens. -/
def LawCoherentRecovery (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (rounding : ℝ → A)
    (K : (EvaporationClock n × A) → FiniteLaw (EvaporationClock n × A)) : Prop :=
  ∃ k : AdviceIndex n A → ℕ,∃ M : ∀ advice : AdviceIndex n A,
      KrausFamily (Basis (Selected (accessSet (order:=order) c J))) (Basis D) (Fin (k advice)),
    ∀ f : F → Bool,((M (quantumAdvice S rounding c K f)).withReference (Basis D)).apply
      (conditionedReferenceAccess S c J f)=bellDensity (Basis D)

theorem law_coherent_recovery_iff (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (rounding : ℝ → A)
    (K : (EvaporationClock n × A) → FiniteLaw (EvaporationClock n × A)) :
    LawCoherentRecovery S c J rounding K ↔ CoherentSuccess S c J := by
  constructor
  · rintro ⟨k,M,hM⟩
    apply (coherent_schedule_uniform_iff S c J).mpr
    let f0 : F → Bool := fun _ => false
    refine ⟨k (quantumAdvice S rounding c K f0),M (quantumAdvice S rounding c K f0),?_⟩
    intro f
    have h := hM f
    rw [quantumAdvice_constant S rounding c K f f0] at h
    exact h
  · intro hs
    obtain ⟨k,M,hM⟩ := (coherent_schedule_uniform_iff S c J).mp hs
    exact ⟨fun _ => k,fun _ => M,hM⟩

/-- Fixed declared caps/depths are preserved by eliminating law advice.
This is an equivalence of existence at each grade, not a compiler at every cap. -/
theorem law_classical_code_family_iff (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (rounding : ℝ → A)
    (K : (EvaporationClock n × A) → FiniteLaw (EvaporationClock n × A)) (cap depth : ℕ) :
    (∃ codes : AdviceIndex n A → MultiCode (Selected (accessSet (order:=order) c J)) (D → Bool) cap depth,
      ∀ l : ClassicalLabel D F,codeReadout (codes (classicalAdvice S rounding c K l))
        (classicalAccessDensity S c J l.1 l.2)=FiniteLaw.point l.1) ↔
    (∃ code : MultiCode (Selected (accessSet (order:=order) c J)) (D → Bool) cap depth,
      ∀ l : ClassicalLabel D F,codeReadout code (classicalAccessDensity S c J l.1 l.2)=FiniteLaw.point l.1) := by
  constructor
  · rintro ⟨codes,hcodes⟩
    let l0 : ClassicalLabel D F := (fun _ => false,fun _ => false)
    refine ⟨codes (classicalAdvice S rounding c K l0),?_⟩
    intro l
    have h := hcodes l
    rw [classicalAdvice_constant S rounding c K l l0] at h
    exact h
  · rintro ⟨code,hcode⟩
    exact ⟨fun _ => code,hcode⟩

theorem law_coherent_code_family_iff (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (rounding : ℝ → A)
    (K : (EvaporationClock n × A) → FiniteLaw (EvaporationClock n × A)) (cap depth : ℕ) :
    (∃ codes : AdviceIndex n A → QuantumCode (Selected (accessSet (order:=order) c J)) D cap depth,
      ∀ f : F → Bool,QuantumExactSuccess (conditionedReferenceAccess S c J f)
        (codes (quantumAdvice S rounding c K f))) ↔
    (∃ code : QuantumCode (Selected (accessSet (order:=order) c J)) D cap depth,
      ∀ f : F → Bool,QuantumExactSuccess (conditionedReferenceAccess S c J f) code) := by
  constructor
  · rintro ⟨codes,hcodes⟩
    let f0 : F → Bool := fun _ => false
    refine ⟨codes (quantumAdvice S rounding c K f0),?_⟩
    intro f
    have h := hcodes f
    rw [quantumAdvice_constant S rounding c K f f0] at h
    exact h
  · rintro ⟨code,hcode⟩
    exact ⟨fun _ => code,hcode⟩

/-- Two actual full-access original source densities, not arbitrary labels or
an assumed split. The recovery theorem supplies physical distinctness. -/
theorem original_catalog_spectral_law_split [Nonempty D]
    (S : LegalSchedule order) (c : EvaporationClock n) (rounding : ℝ → A)
    (K : (EvaporationClock n × A) → FiniteLaw (EvaporationClock n × A)) :
    ∃ l l' : ClassicalLabel D F,l.1≠l'.1 ∧
      classicalObservationAt S rounding c l=classicalObservationAt S rounding c l' ∧
      classicalAdvice S rounding c K l=classicalAdvice S rounding c K l' ∧
      classicalAccessDensity S c (interiorSet (order:=order) c) l.1 l.2 ≠
        classicalAccessDensity S c (interiorSet (order:=order) c) l'.1 l'.2 := by
  let w : D := Classical.choice inferInstance
  let l0 : ClassicalLabel D F := (fun _ => false,fun _ => false)
  let l1 : ClassicalLabel D F := (fun q => decide (q=w),fun _ => false)
  have hd : l0.1≠l1.1 := by
    intro he
    have h := congrFun he w
    simp [l0,l1] at h
  refine ⟨l0,l1,hd,classicalObservationAt_constant S rounding c l0 l1,
    classicalAdvice_constant S rounding c K l0 l1,?_⟩
  intro he
  exact hd (classical_full_access S c l0 l1 he)

theorem diary_not_function_of_law_lens [Nonempty D]
    (S : LegalSchedule order) (c : EvaporationClock n) (rounding : ℝ → A)
    (K : (EvaporationClock n × A) → FiniteLaw (EvaporationClock n × A)) :
    ¬∃ decode : AdviceIndex n A → (D → Bool),
      ∀ l : ClassicalLabel D F,decode (classicalAdvice S rounding c K l)=l.1 := by
  rintro ⟨decode,hdecode⟩
  obtain ⟨l,l',hd,_,he,_⟩ := original_catalog_spectral_law_split S c rounding K
  have h := congrArg decode he
  rw [hdecode,hdecode] at h
  exact hd h

end SixBirdsBH.Recovery.TwoCoordinate
#print axioms SixBirdsBH.Recovery.TwoCoordinate.law_classical_recovery_iff
#print axioms SixBirdsBH.Recovery.TwoCoordinate.law_advised_descriptive_iff
#print axioms SixBirdsBH.Recovery.TwoCoordinate.law_coherent_recovery_iff
#print axioms SixBirdsBH.Recovery.TwoCoordinate.law_classical_code_family_iff
#print axioms SixBirdsBH.Recovery.TwoCoordinate.law_coherent_code_family_iff
#print axioms SixBirdsBH.Recovery.TwoCoordinate.original_catalog_spectral_law_split
#print axioms SixBirdsBH.Recovery.TwoCoordinate.diary_not_function_of_law_lens
