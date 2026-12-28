import SixBirdsBH.Limits.Refinement.Coupling

/-! Returns to a specified ORIGINAL readout. All statements are finite.
A changed lens or ensemble is not identified with the target by definition. -/
noncomputable section
open scoped BigOperators
namespace SixBirdsBH.Limits.Refinement

variable {A B C V : Type*} [Fintype A] [Fintype B] [Fintype C]
  {p : FiniteLaw A} {q : FiniteLaw B} {r : FiniteLaw C}

def mismatch (c : Coupling p q) (original : A → V) (changed : B → V) : ℝ :=
  eventMass c.joint (fun z => original z.1 ≠ changed z.2)

def readoutCost (c : Coupling p q) (X : A → ℝ) (Y : B → ℝ) : ℝ :=
  expect c.joint (fun z => |Y z.2 - X z.1|)

/-- Pointwise transport outside a charged exception derives an event bound. -/
theorem event_le_of_support (law : FiniteLaw A) (P Q E : A → Prop)
    (h : ∀ a, 0 < law.mass a → Q a → P a ∨ E a) :
    eventMass law Q ≤ eventMass law P + eventMass law E := by
  classical
  unfold eventMass
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro a _
  by_cases hz : law.mass a = 0
  · simp [hz]
  · have hpos : 0 < law.mass a := lt_of_le_of_ne (law.nonneg a) (Ne.symm hz)
    have hcase := h a hpos
    have hn := law.nonneg a
    by_cases hp : P a <;> by_cases hq : Q a <;> by_cases he : E a <;>
      simp_all <;> linarith

/-- Forward stability for the actual two marginals of the coupling. -/
theorem bad_event_le (c : Coupling p q) (original : A → V) (changed : B → V)
    (Bad : V → Prop) :
    eventMass q (fun b => Bad (changed b)) ≤
      eventMass p (fun a => Bad (original a)) + mismatch c original changed := by
  have ht := event_le_of_support c.joint
    (fun z => Bad (original z.1)) (fun z => Bad (changed z.2))
    (fun z => original z.1 ≠ changed z.2) (by
      rintro ⟨a,b⟩ _ hb
      by_cases he : original a = changed b
      · left
        change Bad (original a)
        rw [he]
        exact hb
      · exact Or.inr he)
  rw [← c.right_eventMass (fun b => Bad (changed b)),
    ← c.left_eventMass (fun a => Bad (original a))]
  exact ht

/-- A successful comparison returns to the ORIGINAL target with its actual
mismatch probability charged. The original target is the FIRST readout. -/
theorem original_bad_event_le (c : Coupling p q) (original : A → V) (changed : B → V)
    (Bad : V → Prop) :
    eventMass p (fun a => Bad (original a)) ≤
      eventMass q (fun b => Bad (changed b)) + mismatch c original changed := by
  have ht := event_le_of_support c.joint
    (fun z => Bad (changed z.2)) (fun z => Bad (original z.1))
    (fun z => original z.1 ≠ changed z.2) (by
      rintro ⟨a,b⟩ _ ha
      by_cases he : original a = changed b
      · left
        change Bad (changed b)
        rw [← he]
        exact ha
      · exact Or.inr he)
  rw [← c.left_eventMass (fun a => Bad (original a)),
    ← c.right_eventMass (fun b => Bad (changed b))]
  exact ht

theorem mismatch_zero (c : Coupling p q) (original : A → V) (changed : B → V)
    (h : ∀ a b, 0 < c.weight a b → original a = changed b) :
    mismatch c original changed = 0 := by
  apply (eventMass_zero_iff c.joint _).mpr
  rintro ⟨a,b⟩ hab hne
  exact hne (h a b hab)

theorem expect_eq_of_support (c : Coupling p q) (X : A → ℝ) (Y : B → ℝ)
    (h : ∀ a b, 0 < c.weight a b → X a = Y b) : expect p X = expect q Y := by
  calc
    expect p X = expect c.joint (fun z => X z.1) := (c.left_expect X).symm
    _ = expect c.joint (fun z => Y z.2) := by
      unfold expect
      apply Finset.sum_congr rfl
      rintro ⟨a,b⟩ _
      change c.weight a b * X a = c.weight a b * Y b
      by_cases hz : c.weight a b = 0
      · simp [hz]
      · rw [h a b (lt_of_le_of_ne (c.nonneg a b) (Ne.symm hz))]
    _ = expect q Y := c.right_expect Y

/-- Exact identification of whole readout laws, with no marginal-law premise. -/
theorem exact_readout_law [Fintype V] [DecidableEq V]
    (c : Coupling p q) (original : A → V) (changed : B → V)
    (h : ∀ a b, 0 < c.weight a b → original a = changed b) :
    p.push original = q.push changed := by
  classical
  apply FiniteLaw.ext
  intro v
  let I : V → ℝ := eventIndicator (fun z => z = v)
  calc
    (p.push original).mass v = expect (p.push original) I := by
      simp [I, expect, eventIndicator]
    _ = expect p (I ∘ original) := expect_push p original I
    _ = expect q (I ∘ changed) := expect_eq_of_support c _ _ (by
      intro a b hab
      simp only [Function.comp_apply, h a b hab])
    _ = expect (q.push changed) I := (expect_push q changed I).symm
    _ = (q.push changed).mass v := by simp [I, expect, eventIndicator]

theorem certificate_preserved (c : Coupling p q) (original : A → V) (changed : B → V)
    (Cert : V → Prop) (h : ∀ a b, 0 < c.weight a b → original a = changed b)
    (hc : ∀ a, 0 < p.mass a → Cert (original a)) :
    ∀ b, 0 < q.mass b → Cert (changed b) := by
  classical
  have hp : eventMass p (fun a => ¬ Cert (original a)) = 0 :=
    (eventMass_zero_iff p _).mpr (fun a ha hn => hn (hc a ha))
  have hm := mismatch_zero c original changed h
  have hle := bad_event_le c original changed (fun v => ¬ Cert v)
  have hq : eventMass q (fun b => ¬ Cert (changed b)) = 0 :=
    le_antisymm (by simpa only [hp, hm, zero_add] using hle) (eventMass_nonneg q _)
  intro b hb
  by_contra hn
  exact (eventMass_zero_iff q _).mp hq b hb hn

/-- A quantitative expectation return from actual coupling-weighted errors. -/
theorem abs_expect_readout_le (c : Coupling p q) (X : A → ℝ) (Y : B → ℝ) :
    |expect q Y - expect p X| ≤ readoutCost c X Y := by
  calc
    |expect q Y - expect p X| = |expect c.joint (fun z => Y z.2 - X z.1)| := by
      rw [expect_sub, c.right_expect, c.left_expect]
    _ ≤ readoutCost c X Y := abs_expect_le c.joint _

theorem abs_expect_readout_le_of_support (c : Coupling p q) (X : A → ℝ) (Y : B → ℝ)
    (ε : ℝ) (h : ∀ a b, 0 < c.weight a b → |Y b - X a| ≤ ε) :
    |expect q Y - expect p X| ≤ ε := by
  apply (abs_expect_readout_le c X Y).trans
  calc
    readoutCost c X Y ≤ expect c.joint (fun _ => ε) := by
      unfold readoutCost expect
      apply Finset.sum_le_sum
      rintro ⟨a,b⟩ _
      change c.weight a b * |Y b - X a| ≤ c.weight a b * ε
      by_cases hz : c.weight a b = 0
      · simp [hz]
      · exact mul_le_mul_of_nonneg_left
          (h a b (lt_of_le_of_ne (c.nonneg a b) (Ne.symm hz))) (c.nonneg a b)
    _ = ε := expect_const c.joint ε

/-- Threshold failures return to the original real readout, with an explicit
transport-error event rather than a desired aggregate failure inequality. -/
theorem original_threshold_failure_le (c : Coupling p q) (X : A → ℝ) (Y : B → ℝ)
    (threshold ε : ℝ) :
    eventMass p (fun a => threshold + ε < X a) ≤
      eventMass q (fun b => threshold < Y b) +
        eventMass c.joint (fun z => ε < |Y z.2 - X z.1|) := by
  have ht := event_le_of_support c.joint
    (fun z => threshold < Y z.2) (fun z => threshold + ε < X z.1)
    (fun z => ε < |Y z.2 - X z.1|) (by
      rintro ⟨a,b⟩ _ hx
      by_cases hy : threshold < Y b
      · exact Or.inl hy
      · right
        by_contra he
        have hd : |Y b - X a| ≤ ε := le_of_not_gt he
        have hl := neg_le_abs (Y b - X a)
        have hyt : Y b ≤ threshold := le_of_not_gt hy
        linarith)
  rw [← c.left_eventMass (fun a => threshold + ε < X a),
    ← c.right_eventMass (fun b => threshold < Y b)]
  exact ht

theorem two_step_failure_return (c : Coupling p q) (d : Coupling q r)
    (original : A → V) (middle : B → V) (changed : C → V) (Bad : V → Prop) :
    eventMass p (fun a => Bad (original a)) ≤ eventMass r (fun z => Bad (changed z)) +
      mismatch c original middle + mismatch d middle changed := by
  have h1 := original_bad_event_le c original middle Bad
  have h2 := original_bad_event_le d middle changed Bad
  linarith

theorem two_step_expectation_return (c : Coupling p q) (d : Coupling q r)
    (X : A → ℝ) (Y : B → ℝ) (Z : C → ℝ) :
    |expect r Z - expect p X| ≤ readoutCost c X Y + readoutCost d Y Z := by
  calc
    |expect r Z - expect p X| =
        |(expect q Y - expect p X) + (expect r Z - expect q Y)| := by
      congr 1
      ring
    _ ≤ |expect q Y - expect p X| + |expect r Z - expect q Y| := abs_add_le _ _
    _ ≤ _ := add_le_add (abs_expect_readout_le c X Y) (abs_expect_readout_le d Y Z)

/-- A finite telescoping bound. Only the n stated edges are hypotheses;
there is no countable coupling, limit law or assertion beyond this prefix. -/
theorem finite_telescope_le (value error : ℕ → ℝ) (n : ℕ)
    (h : ∀ i, i < n → value i ≤ value (i+1) + error i) :
    value 0 ≤ value n + ∑ i ∈ Finset.range n, error i := by
  suffices hall : ∀ n, (∀ i, i < n → value i ≤ value (i+1) + error i) →
      value 0 ≤ value n + ∑ i ∈ Finset.range n, error i from hall n h
  intro n
  induction n with
  | zero => intro _; simp
  | succ n ih =>
    intro hs
    have hprev := ih (fun i hi => hs i (Nat.lt_succ_of_lt hi))
    have hlast := hs n (Nat.lt_succ_self n)
    rw [Finset.sum_range_succ]
    linarith

/-- Finite original-target failure accumulation with per-edge constructed
couplings and local mismatch bounds, not a final failure bound as input. -/
theorem finite_failure_accumulation {State : ℕ → Type*} [∀ i, Fintype (State i)]
    (laws : ∀ i, FiniteLaw (State i)) (readout : ∀ i, State i → V)
    (Bad : V → Prop) (error : ℕ → ℝ) (n : ℕ)
    (h : ∀ i, i < n → ∃ c : Coupling (laws i) (laws (i+1)),
      mismatch c (readout i) (readout (i+1)) ≤ error i) :
    eventMass (laws 0) (fun a => Bad (readout 0 a)) ≤
      eventMass (laws n) (fun a => Bad (readout n a)) + ∑ i ∈ Finset.range n, error i := by
  refine finite_telescope_le (fun i => eventMass (laws i) (fun a => Bad (readout i a))) error n ?_
  intro i hi
  obtain ⟨c, hc⟩ := h i hi
  exact (original_bad_event_le c (readout i) (readout (i+1)) Bad).trans
    (add_le_add le_rfl hc)

/-- Finite expectation accumulation also permits changing finite carriers.
Only the n local coupling-cost bounds are consumed. -/
theorem finite_expectation_accumulation {State : ℕ → Type*} [∀ i, Fintype (State i)]
    (laws : ∀ i, FiniteLaw (State i)) (X : ∀ i, State i → ℝ)
    (error : ℕ → ℝ) (n : ℕ)
    (h : ∀ i, i < n → ∃ c : Coupling (laws i) (laws (i+1)),
      readoutCost c (X i) (X (i+1)) ≤ error i) :
    |expect (laws n) (X n) - expect (laws 0) (X 0)| ≤
      ∑ i ∈ Finset.range n, error i := by
  let value : ℕ → ℝ := fun i => |expect (laws n) (X n) - expect (laws i) (X i)|
  have hstep : ∀ i, i < n → value i ≤ value (i+1) + error i := by
    intro i hi
    obtain ⟨c, hc⟩ := h i hi
    have hlocal := (abs_expect_readout_le c (X i) (X (i+1))).trans hc
    calc
      value i = |(expect (laws n) (X n) - expect (laws (i+1)) (X (i+1))) +
          (expect (laws (i+1)) (X (i+1)) - expect (laws i) (X i))| := by
        unfold value
        congr 1
        ring
      _ ≤ value (i+1) + |expect (laws (i+1)) (X (i+1)) - expect (laws i) (X i)| :=
        abs_add_le _ _
      _ ≤ value (i+1) + error i := add_le_add le_rfl hlocal
  simpa only [value, sub_self, abs_zero, zero_add] using finite_telescope_le value error n hstep

/-- Exact coarse-law refinement does not preserve an incompatible readout:
the changed false certificate has mass1 while the original has mass0. -/
theorem incompatible_readout_control :
    let p : FiniteLaw Bool := FiniteLaw.point true
    let coarse : Bool → Unit := fun _ => ()
    eventMass (p.push coarse) (fun _ => (false : Bool) = false) = 1 ∧
    eventMass p (fun b => b = false) = 0 ∧
      (p.push coarse).push (fun _ : Unit => false) ≠ p := by
  classical
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · simpa [eventMass] using
      ((FiniteLaw.point true).push (fun _ : Bool => ())).total
  · simp [eventMass, FiniteLaw.point]
  · intro he
    have hm := congrArg (fun law : FiniteLaw Bool => law.mass true) he
    norm_num [FiniteLaw.push, FiniteLaw.point] at hm

end SixBirdsBH.Limits.Refinement
