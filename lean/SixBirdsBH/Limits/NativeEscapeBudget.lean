import SixBirdsBH.Limits.NativeTimeReturn
import SixBirdsBH.Limits.RecoveryFailure.Static
import Mathlib.Data.Fintype.Powerset

/-!
Conditional composition of an independent universal quartic-escape input
with constructed native loci, retained-suffix disintegration, and actual
finite physical budgets/times. Becker--Breuillard is NOT proved by this
file: its precise independent input is displayed below. No GoodEvent tail
or physical profile is supplied as a premise of the final source return.
-/

noncomputable section
open scoped BigOperators Matrix

namespace SixBirdsBH.Limits.NativeEscapeBudget
attribute [local instance] Classical.propDecidable
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
open SixBirdsBH.Limits.NativeWordSource SixBirdsBH.Limits.NativeAlgebraicLoci
open SixBirdsBH.Limits.NativeCutPolynomials SixBirdsBH.Limits.EarlyClassical

/-- Independent universal SOURCE input, intended for Becker--Breuillard
Theorem 1.3 after its separately recorded density/degree applicability.
It concerns every quartic with a concrete nonzero point in the actual SU
group. It is neither a Lean BB theorem nor a target good-event/profile field. -/
def QuarticEscapeInput (W : Type*) [Fintype W] [DecidableEq W] [Nonempty W]
    (L : ℕ) (B decay : ℝ) : Prop :=
  ∀ p : Polynomial (Basis W), p.totalDegree ≤ 4 →
    (∃ U : Matrix.specialUnitaryGroup (Basis W) ℂ,
      MvPolynomial.eval (coordinates (U : CMatrix (Basis W) (Basis W))) p ≠ 0) →
    eventMass (nativeWordLaw W L)
      (fun u => MvPolynomial.eval (coordinates (nativeWordMatrix u)) p = 0) ≤
        B * Real.exp (-decay * (L : ℝ) /
          ((Fintype.card W * (Fintype.card W+2) : ℕ) : ℝ))

def escapeRate (W : Type*) [Fintype W] (L : ℕ) (B decay : ℝ) : ℝ :=
  B * Real.exp (-decay * (L : ℝ) /
    ((Fintype.card W * (Fintype.card W+2) : ℕ) : ℝ))

theorem escapeRate_nonneg (W : Type*) [Fintype W] (L : ℕ)
    (B decay : ℝ) (hB : 0 ≤ B) : 0 ≤ escapeRate W L B decay :=
  mul_nonneg hB (Real.exp_pos _).le

private theorem event_mono {T : Type*} [Fintype T] (μ : FiniteLaw T)
    (P Q : T → Prop) (h : ∀ x, P x → Q x) : eventMass μ P ≤ eventMass μ Q := by
  unfold eventMass
  apply Finset.sum_le_sum
  intro x _
  by_cases hp : P x
  · simp only [if_pos hp, if_pos (h x hp)]
    exact le_rfl
  · simp only [if_neg hp]
    split_ifs <;> first | exact μ.nonneg x | exact le_rfl

def zeroFlags (T : Type*) : T → Bool := fun _ => false

def oneDiaryBit {D : Type*} [DecidableEq D] (p : D) : D → Bool :=
  fun q => decide (q=p)

theorem canonical_diary_ne {D : Type*} [DecidableEq D] (p : D) :
    zeroFlags D ≠ oneDiaryBit p := by
  intro h
  have hp := congrFun h p
  simp [zeroFlags, oneDiaryBit] at hp

variable {D F Z : Type*} [Fintype D] [DecidableEq D] [Nonempty D]
  [Fintype F] [DecidableEq F] [Fintype Z] [DecidableEq Z]
variable {n : ℕ} (order : ClassicalWires D F Z ≃ Fin (n+1))

theorem canonical_input_agreement (p : D) (w : ClassicalWires D F Z)
    (hw : w ≠ Sum.inl p) :
    flagWord (classicalFlags (Z:=Z) (zeroFlags D) (zeroFlags F)) w =
      flagWord (classicalFlags (Z:=Z) (oneDiaryBit p) (zeroFlags F)) w := by
  rcases w with d | f | z
  · have hd : d ≠ p := fun h => hw (congrArg Sum.inl h)
    simp [flagWord, classicalFlags, zeroFlags, oneDiaryBit, hd]
  · rfl
  · rfl

abbrev ProperCut (W : Type*) [Fintype W] :=
  {A : Finset W // A ≠ Finset.univ}

abbrev NonemptyCut (W : Type*) := {A : Finset W // A.Nonempty}

abbrev CrossPair (D F : Type*) :=
  {l : ((D → Bool) × (F → Bool)) × ((D → Bool) × (F → Bool)) // l.1.1 ≠ l.2.1}

/-- Fin N represents the N positive clocks by i↦i+1, exactly once. -/
abbrev LocusIndex (n : ℕ) (D F Z : Type*) [Fintype D] [Fintype F] [Fintype Z] :=
  (Fin (n+1) × ProperCut (ClassicalWires D F Z)) ⊕
    (Fin (n+1) × NonemptyCut (ClassicalWires D F Z) × CrossPair D F)

def locusPolynomial {depth : Fin n → ℕ} (s : NativeSuffix order depth) (p : D) :
    LocusIndex n D F Z → Polynomial (Basis (ClassicalWires D F Z))
  | .inl i => sourceOverlap order s (i.1.val+1) i.2.val
      (flagWord (classicalFlags (Z:=Z) (zeroFlags D) (zeroFlags F)))
      (flagWord (classicalFlags (Z:=Z) (oneDiaryBit p) (zeroFlags F)))
  | .inr i => sourceCollision order s (i.1.val+1) i.2.1.val
      (flagWord (classicalFlags (Z:=Z) i.2.2.val.1.1 i.2.2.val.1.2))
      (flagWord (classicalFlags (Z:=Z) i.2.2.val.2.1 i.2.2.val.2.2))

theorem locusPolynomial_degree {depth : Fin n → ℕ}
    (s : NativeSuffix order depth) (p : D) (i : LocusIndex n D F Z) :
    (locusPolynomial order s p i).totalDegree ≤ 4 := by
  cases i with
  | inl i => exact sourceOverlap_degree _ _ _ _ _ _
  | inr i => exact sourceCollision_degree _ _ _ _ _ _

/-- Each properness witness is obtained from actual native SU points.
For collisions the differing diary coordinate is derived from the labels. -/
theorem locusPolynomial_proper {depth : Fin n → ℕ}
    (s : NativeSuffix order depth) (p : D)
    (hW : 4 ≤ Fintype.card (ClassicalWires D F Z)) (i : LocusIndex n D F Z) :
    ∃ U : Matrix.specialUnitaryGroup (Basis (ClassicalWires D F Z)) ℂ,
      MvPolynomial.eval (coordinates (U : CMatrix _ _)) (locusPolynomial order s p i) ≠ 0 := by
  cases i with
  | inl i =>
    exact sourceOverlap_proper order s (i.1.val+1) hW i.2.val i.2.property (Sum.inl p)
      _ _ (canonical_input_agreement p)
  | inr i =>
    obtain ⟨q,hq⟩ : ∃ q : D, i.2.2.val.1.1 q ≠ i.2.2.val.2.1 q := by
      by_contra hn
      push_neg at hn
      exact i.2.2.property (funext hn)
    have hi :
        flagWord (classicalFlags (Z:=Z) i.2.2.val.1.1 i.2.2.val.1.2) (Sum.inl q) ≠
        flagWord (classicalFlags (Z:=Z) i.2.2.val.2.1 i.2.2.val.2.2) (Sum.inl q) := by
      cases hx : i.2.2.val.1.1 q <;> cases hy : i.2.2.val.2.1 q <;>
        simp_all [flagWord, classicalFlags]
    exact sourceCollision_proper order s (i.1.val+1) hW i.2.1.val i.2.1.property
      (Sum.inl q) _ _ hi

theorem crossPair_card_bound (order : ClassicalWires D F Z ≃ Fin (n+1)) :
    Fintype.card (CrossPair D F) ≤ 2^(2*(n+1)) := by
  have hN : Fintype.card D + (Fintype.card F + Fintype.card Z) = n+1 := by
    simpa [ClassicalWires] using Fintype.card_congr order
  calc
    _ ≤ Fintype.card (((D → Bool) × (F → Bool)) × ((D → Bool) × (F → Bool))) :=
      Fintype.card_subtype_le _
    _ = 2^((Fintype.card D+Fintype.card F)+(Fintype.card D+Fintype.card F)) := by
      simp [Fintype.card_fun, ← pow_add]
    _ ≤ 2^(2*(n+1)) := pow_le_pow_right' (by decide) (by omega)

theorem locusIndex_card_bound (order : ClassicalWires D F Z ≃ Fin (n+1)) :
    Fintype.card (LocusIndex n D F Z) ≤
    2*(n+1)*2^(3*(n+1)) := by
  have hN : Fintype.card (ClassicalWires D F Z) = n+1 := by
    simpa using Fintype.card_congr order
  have hP : Fintype.card (ProperCut (ClassicalWires D F Z)) ≤ 2^(n+1) := by
    simpa only [Fintype.card_finset, hN] using
      (Fintype.card_subtype_le (fun A : Finset (ClassicalWires D F Z) => A ≠ Finset.univ))
  have hE : Fintype.card (NonemptyCut (ClassicalWires D F Z)) ≤ 2^(n+1) := by
    simpa only [Fintype.card_finset, hN] using
      (Fintype.card_subtype_le (fun A : Finset (ClassicalWires D F Z) => A.Nonempty))
  have hC := crossPair_card_bound order
  have hp : 1 ≤ 2^(2*(n+1)) := Nat.succ_le_of_lt (pow_pos (by decide) _)
  have he : 2^(n+1) * 2^(2*(n+1)) = (2 : ℕ)^(3*(n+1)) := by
    rw [← pow_add]
    congr 1
    omega
  calc
    _ = (n+1)*Fintype.card (ProperCut (ClassicalWires D F Z)) +
        (n+1)*(Fintype.card (NonemptyCut (ClassicalWires D F Z))*Fintype.card (CrossPair D F)) := by
      simp only [LocusIndex, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    _ ≤ (n+1)*2^(n+1) + (n+1)*(2^(n+1)*2^(2*(n+1))) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ hP)
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul hE hC))
    _ ≤ (n+1)*2^(n+1)*2^(2*(n+1)) + (n+1)*(2^(n+1)*2^(2*(n+1))) := by
      exact Nat.add_le_add_right (by
        simpa only [Nat.mul_one] using
          (Nat.mul_le_mul_left ((n+1)*2^(n+1)) hp)) _
    _ = 2*(n+1)*(2^(n+1)*2^(2*(n+1))) := by ring
    _ = 2*(n+1)*2^(3*(n+1)) := by rw [he]

theorem no_locus_zero_good {L : ℕ} {depth : Fin n → ℕ}
    (s : NativeSuffix order depth) (u : NativeWord (ClassicalWires D F Z) L) (p : D)
    (hn : ∀ i : LocusIndex n D F Z,
      MvPolynomial.eval (coordinates (nativeWordMatrix u)) (locusPolynomial order s p i) ≠ 0) :
    NativeBudgetReturn.GoodEvent (order:=order) (u,s)
      (zeroFlags D) (oneDiaryBit p) (zeroFlags F) := by
  intro c hc
  let i : Fin (n+1) := ⟨c.val-1,by have ht:=c.isLt; omega⟩
  have hi : i.val+1=c.val := by dsimp [i]; omega
  constructor
  · intro A hA
    have h := hn (.inl (i,⟨A,hA⟩))
    change MvPolynomial.eval (coordinates (nativeWordMatrix u))
      (sourceOverlap order s (i.val+1) A _ _) ≠ 0 at h
    rwa [hi] at h
  · intro A hA d e f g hde
    have h := hn (.inr (i,⟨A,hA⟩,⟨((d,f),(e,g)),hde⟩))
    change MvPolynomial.eval (coordinates (nativeWordMatrix u))
      (sourceCollision order s (i.val+1) A _ _) ≠ 0 at h
    rwa [hi] at h

/-- Finite union bound in each retained suffix slice. No cuts are resampled. -/
theorem fixed_suffix_failure_bound {L : ℕ} {depth : Fin n → ℕ}
    (s : NativeSuffix order depth) (p : D)
    (hW : 4 ≤ Fintype.card (ClassicalWires D F Z))
    (B decay : ℝ) (hB : 0 ≤ B)
    (hEscape : QuarticEscapeInput (ClassicalWires D F Z) L B decay) :
    eventMass (nativeWordLaw (ClassicalWires D F Z) L)
      (fun u => ¬NativeBudgetReturn.GoodEvent (order:=order) (u,s)
        (zeroFlags D) (oneDiaryBit p) (zeroFlags F)) ≤
      ((2*(n+1)*2^(3*(n+1)) : ℕ) : ℝ) *
        escapeRate (ClassicalWires D F Z) L B decay := by
  let μ := nativeWordLaw (ClassicalWires D F Z) L
  have each (i : LocusIndex n D F Z) :
      eventMass μ (fun u => MvPolynomial.eval (coordinates (nativeWordMatrix u))
        (locusPolynomial order s p i) = 0) ≤ escapeRate (ClassicalWires D F Z) L B decay :=
    hEscape _ (locusPolynomial_degree order s p i) (locusPolynomial_proper order s p hW i)
  have hi := locusIndex_card_bound order
  have hir : (Fintype.card (LocusIndex n D F Z) : ℝ) ≤
      ((2*(n+1)*2^(3*(n+1)) : ℕ) : ℝ) := by exact_mod_cast hi
  calc
    _ ≤ eventMass μ (fun u => ∃ i : LocusIndex n D F Z,
        MvPolynomial.eval (coordinates (nativeWordMatrix u)) (locusPolynomial order s p i) = 0) := by
      apply event_mono
      intro u hu
      by_contra hz
      apply hu
      exact no_locus_zero_good order s u p (fun i he => hz ⟨i,he⟩)
    _ ≤ ∑ i : LocusIndex n D F Z, eventMass μ (fun u =>
        MvPolynomial.eval (coordinates (nativeWordMatrix u)) (locusPolynomial order s p i) = 0) :=
      SixBirdsBH.Limits.RecoveryFailure.finite_union_bound μ _
    _ ≤ ∑ _i : LocusIndex n D F Z, escapeRate (ClassicalWires D F Z) L B decay :=
      Finset.sum_le_sum (fun i _ => each i)
    _ = (Fintype.card (LocusIndex n D F Z) : ℝ) *
        escapeRate (ClassicalWires D F Z) L B decay := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hir (escapeRate_nonneg _ _ B decay hB)

theorem retained_suffix_disintegration {L : ℕ} {depth : Fin n → ℕ}
    (P : NativeHistory order L depth → Prop) :
    eventMass (nativeHistoryLaw order L depth) P =
      ∑ s : NativeSuffix order depth, (nativeSuffixLaw order depth).mass s *
        eventMass (nativeWordLaw (ClassicalWires D F Z) L) (fun u => P (u,s)) := by
  have h := native_history_average order L depth (fun x => if P x then (1 : ℝ) else 0)
  simpa only [eventMass, mul_ite, mul_one, mul_zero] using h

/-- Actual whole-history probability, retaining the original iid source and
its independent suffix law. The only analytic premise is universal quartic escape. -/
theorem native_good_failure_bound {L : ℕ} {depth : Fin n → ℕ}
    (p : D) (hW : 4 ≤ Fintype.card (ClassicalWires D F Z))
    (B decay : ℝ) (hB : 0 ≤ B)
    (hEscape : QuarticEscapeInput (ClassicalWires D F Z) L B decay) :
    eventMass (nativeHistoryLaw order L depth) (fun h =>
      ¬NativeBudgetReturn.GoodEvent h (zeroFlags D) (oneDiaryBit p) (zeroFlags F)) ≤
      ((2*(n+1)*2^(3*(n+1)) : ℕ) : ℝ) *
        escapeRate (ClassicalWires D F Z) L B decay := by
  rw [retained_suffix_disintegration]
  calc
    _ ≤ ∑ s : NativeSuffix order depth, (nativeSuffixLaw order depth).mass s *
        (((2*(n+1)*2^(3*(n+1)) : ℕ) : ℝ) *
          escapeRate (ClassicalWires D F Z) L B decay) := by
      apply Finset.sum_le_sum
      intro s _
      exact mul_le_mul_of_nonneg_left
        (fixed_suffix_failure_bound order s p hW B decay hB hEscape)
        ((nativeSuffixLaw order depth).nonneg s)
    _ = _ := by rw [← Finset.sum_mul, (nativeSuffixLaw order depth).total, one_mul]

/-- Output predicate for the actual physical minima and actual first-zero
times. It is a conclusion below and never an independent source hypothesis. -/
def PhysicalReturn {L : ℕ} {depth : Fin n → ℕ} (h : NativeHistory order L depth) : Prop :=
  (∀ c : EvaporationClock (n+1), 0 < c.val →
    NativeBudgetReturn.descriptiveBudget (nativeSampledSchedule order h) c = 0 ∧
    NativeBudgetReturn.classicalBudget (nativeSampledSchedule order h) c = n+1-c.val ∧
    NativeBudgetReturn.coherentBudget (nativeSampledSchedule order h) c = n+1-c.val) ∧
  NativeTimeReturn.descriptiveCollapse (nativeSampledSchedule order h)=1 ∧
  NativeTimeReturn.classicalCollapse (nativeSampledSchedule order h)=n+1 ∧
  NativeTimeReturn.coherentCollapse (nativeSampledSchedule order h)=n+1

theorem good_physical_return {L : ℕ} {depth : Fin n → ℕ}
    (p : D) (h : NativeHistory order L depth)
    (hg : NativeBudgetReturn.GoodEvent h (zeroFlags D) (oneDiaryBit p) (zeroFlags F)) :
    PhysicalReturn order h := by
  refine ⟨?_, ?_⟩
  · intro c hc
    exact NativeBudgetReturn.good_positive_budget_profile h _ _ _ (canonical_diary_ne p) hg c hc
  · exact NativeTimeReturn.good_collapse_times h _ _ _ (canonical_diary_ne p) hg

/-- Conditional finite physical-budget return under one universal independent
source theorem. This is not a formalized BB theorem or native asymptotic landing. -/
theorem native_physical_failure_bound {L : ℕ} {depth : Fin n → ℕ}
    (p : D) (hW : 4 ≤ Fintype.card (ClassicalWires D F Z))
    (B decay : ℝ) (hB : 0 ≤ B)
    (hEscape : QuarticEscapeInput (ClassicalWires D F Z) L B decay) :
    eventMass (nativeHistoryLaw order L depth) (fun h => ¬PhysicalReturn order h) ≤
      ((2*(n+1)*2^(3*(n+1)) : ℕ) : ℝ) *
        escapeRate (ClassicalWires D F Z) L B decay := by
  apply le_trans (event_mono _ _ _ ?_) (native_good_failure_bound order p hW B decay hB hEscape)
  intro h hh hg
  exact hh (good_physical_return order p h hg)

#print axioms QuarticEscapeInput
#print axioms escapeRate
#print axioms escapeRate_nonneg
#print axioms zeroFlags
#print axioms oneDiaryBit
#print axioms canonical_diary_ne
#print axioms canonical_input_agreement
#print axioms ProperCut
#print axioms NonemptyCut
#print axioms CrossPair
#print axioms LocusIndex
#print axioms locusPolynomial
#print axioms locusPolynomial_degree
#print axioms locusPolynomial_proper
#print axioms crossPair_card_bound
#print axioms locusIndex_card_bound
#print axioms no_locus_zero_good
#print axioms fixed_suffix_failure_bound
#print axioms retained_suffix_disintegration
#print axioms native_good_failure_bound
#print axioms PhysicalReturn
#print axioms good_physical_return
#print axioms native_physical_failure_bound

end SixBirdsBH.Limits.NativeEscapeBudget
