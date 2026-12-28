import Mathlib

/-! Written, UNCOMPILED P3.STATUS proof starter. Four mathematical outcomes
of ONE fixed unbounded code language at ONE declared budget predicate.
Unknown-at-grade is deliberately absent: it describes missing accepted
knowledge, not a fifth mathematical alternative. No minimum scalar resource
or decidability of unbounded code existence is assumed. -/
namespace SixBirdsBH.Decoding.Status.Core
variable {Code : Type*}

def HasCode (correct : Code → Prop) : Prop := ∃ c,correct c
def AtBudget (correct fits : Code → Prop) : Prop := ∃ c,correct c ∧ fits c

inductive MathematicalStatus where
  | noSemantic | noCode | overBudget | accessible
  deriving DecidableEq

def Holds (semantic : Prop) (correct fits : Code → Prop) : MathematicalStatus → Prop
  | .noSemantic => ¬semantic
  | .noCode => semantic ∧ ¬HasCode correct
  | .overBudget => HasCode correct ∧ ¬AtBudget correct fits
  | .accessible => AtBudget correct fits

/-- Classical exhaustiveness and uniqueness is NOT an executable unbounded
code-search or an inference from failure of a finite bounded enumeration. -/
theorem mathematical_partition (semantic : Prop) (correct fits : Code → Prop)
    (sound : ∀ c,correct c → semantic) : ∃! status,Holds semantic correct fits status := by
  classical
  have hcode : HasCode correct → semantic := by
    rintro ⟨c,hc⟩
    exact sound c hc
  have hbudget : AtBudget correct fits → HasCode correct := by
    rintro ⟨c,hc,_⟩
    exact ⟨c,hc⟩
  by_cases hs : semantic
  · by_cases hc : HasCode correct
    · by_cases hb : AtBudget correct fits
      · refine ⟨.accessible,hb,?_⟩
        intro status hstatus
        cases status <;> simp_all [Holds]
      · refine ⟨.overBudget,⟨hc,hb⟩,?_⟩
        intro status hstatus
        cases status <;> simp_all [Holds]
    · refine ⟨.noCode,⟨hs,hc⟩,?_⟩
      intro status hstatus
      cases status <;> simp_all [Holds]
  · refine ⟨.noSemantic,hs,?_⟩
    intro status hstatus
    cases status <;> simp_all [Holds]

/-- A proved completeness theorem empties NoCode on its exact scope. The
premise must be CONSTRUCTED for an actual language, not used as its proof. -/
theorem completeness_empties_noCode (semantic : Prop) (correct fits : Code → Prop)
    (complete : semantic → HasCode correct) : ¬Holds semantic correct fits .noCode := by
  rintro ⟨hs,hn⟩
  exact hn (complete hs)

/-- Over-budget contains both a genuine finite existence witness and a
universal bounded exclusion in the SAME language and convention. -/
theorem overBudget_iff (semantic : Prop) (correct fits : Code → Prop) :
    Holds semantic correct fits .overBudget ↔
      (∃ c,correct c) ∧ (∀ c,fits c → ¬correct c) := by
  simp only [Holds,HasCode,AtBudget]
  aesop

#print axioms mathematical_partition
#print axioms completeness_empties_noCode
#print axioms overBudget_iff
end SixBirdsBH.Decoding.Status.Core
