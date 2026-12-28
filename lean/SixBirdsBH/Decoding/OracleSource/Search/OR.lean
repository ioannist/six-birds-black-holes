import SixBirdsBH.Decoding.OracleSource.Search.FiniteWitness

namespace SixBirdsBH.Decoding.OracleSource.Search.OR

abbrev BoolVector (n : Nat) := Fin n → Bool

/-- A positive OR certificate is one actual true coordinate. -/
structure PositiveCertificate {n : Nat} (x : BoolVector n) : Type where
  index : Fin n
  trueAt : x index = true

/-- The checker reads exactly the named coordinate. -/
def verifyPositive {n : Nat} (x : BoolVector n) (i : Fin n) : Bool := x i

@[simp] theorem verifyPositive_sound {n : Nat} {x : BoolVector n}
    {i : Fin n} (h : verifyPositive x i = true) : ∃ j, x j = true :=
  ⟨i, h⟩

/-- The declared query cost of checking a supplied positive certificate. -/
def positiveVerificationQueries : Nat := 1

/-- The all-false input. -/
def allFalse (n : Nat) : BoolVector n := fun _ => false

/-- The one-hot input at coordinate `i`. -/
def oneHot {n : Nat} (i : Fin n) : BoolVector n :=
  fun j => if j = i then true else false

/-- Abstract deterministic query decider, restricted only by what its output
on the all-false execution may depend on.  `zeroTrace_sound` is the formal
information-flow condition: an input agreeing with zero on every queried
coordinate must receive the same answer. -/
structure ExactORDecider (n : Nat) where
  decide : BoolVector n → Bool
  zeroTrace : List (Fin n)
  zeroTrace_sound :
    ∀ x, (∀ i, i ∈ zeroTrace → x i = false) → decide x = decide (allFalse n)
  accepts_positive : ∀ x, (∃ i, x i = true) → decide x = true
  rejects_zero : ∀ x, (∀ i, x i = false) → decide x = false

/-- Every coordinate must occur on the all-false trace of an exact OR decider.
Otherwise a one-hot input at an unqueried coordinate is indistinguishable from
zero but has the opposite correct answer. -/
theorem exactOR_zeroTrace_covers {n : Nat} (D : ExactORDecider n) :
    ∀ i : Fin n, i ∈ D.zeroTrace := by
  intro i
  by_contra hMissing
  have hTraceZero : ∀ j, j ∈ D.zeroTrace → oneHot i j = false := by
    intro j hj
    by_cases hji : j = i
    · subst j
      exact False.elim (hMissing hj)
    · simp [oneHot, hji]
  have hSame := D.zeroTrace_sound (oneHot i) hTraceZero
  have hPositive : D.decide (oneHot i) = true := by
    apply D.accepts_positive
    exact ⟨i, by simp [oneHot]⟩
  have hZero : D.decide (allFalse n) = false :=
    D.rejects_zero (allFalse n) (by intro j; rfl)
  rw [hPositive, hZero] at hSame
  cases hSame

/-- The adversary theorem is recorded in its representation-independent finite
form: all `n` distinct input positions must be queried on one execution.  The
numeric `n`-query corollary is computed and independently checked in the exact
finite engine. -/
def RequiresAllInputCoordinates {n : Nat} (D : ExactORDecider n) : Prop :=
  ∀ i : Fin n, i ∈ D.zeroTrace

/-- RGA finite OR lower-bound core. -/
theorem exactOR_requires_all_coordinates {n : Nat} (D : ExactORDecider n) :
    RequiresAllInputCoordinates D := exactOR_zeroTrace_covers D

/-- Numerical form of the deterministic OR lower bound.  Repeated queries do
not help: a trace containing every element of `Fin n` has length at least `n`. -/
theorem exactOR_zeroTrace_length_ge {n : Nat} (D : ExactORDecider n) :
    n ≤ D.zeroTrace.length := by
  classical
  have hAll : D.zeroTrace.toFinset = Finset.univ := by
    ext i
    simp [exactOR_zeroTrace_covers D i]
  calc
    n = (Finset.univ : Finset (Fin n)).card := by simp
    _ = D.zeroTrace.toFinset.card := by rw [hAll]
    _ ≤ D.zeroTrace.length := List.toFinset_card_le D.zeroTrace

/-- Executable exhaustive OR scan used for the matching upper bound. -/
def fullScanDecision {n : Nat} (x : BoolVector n) : Bool :=
  decide (∃ i, x i = true)

/-- The full coordinate list, equipped with the exact OR specification. -/
def fullScanExactORDecider (n : Nat) : ExactORDecider n where
  decide := fullScanDecision
  zeroTrace := List.ofFn id
  zeroTrace_sound := by
    intro x hZero
    have hEveryZero : ∀ i, x i = false := by
      intro i
      exact hZero i (by simp)
    have hNoPositive : ¬ ∃ i, x i = true := by
      rintro ⟨i, hi⟩
      simpa [hEveryZero i] using hi
    simp [fullScanDecision, hNoPositive, allFalse]
  accepts_positive := by
    intro x hPositive
    simp [fullScanDecision, hPositive]
  rejects_zero := by
    intro x hZero
    have hNoPositive : ¬ ∃ i, x i = true := by
      rintro ⟨i, hi⟩
      simpa [hZero i] using hi
    simp [fullScanDecision, hNoPositive]

/-- The exhaustive decider attains the lower bound exactly. -/
theorem fullScan_zeroTrace_length (n : Nat) :
    (fullScanExactORDecider n).zeroTrace.length = n := by
  simp [fullScanExactORDecider]

end SixBirdsBH.Decoding.OracleSource.Search.OR
