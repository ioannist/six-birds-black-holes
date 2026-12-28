import SixBirdsBH.Limits.OptimizedBudget.Classical
import SixBirdsBH.Recovery.CoherentClassicalOrder
import SixBirdsBH.Limits.Refinement.Returns

/-! One-diary coherent optimized-budget return on the ACTUAL current prefix.

The two logical axes may use different blank-Z corrections, but their interior
supports are acquired in ONE union. Every event below refers to those actual
supports on the same sampled schedule; no independence of the axes is assumed.
Uniform-current-prefix applicability and per-axis occurrence estimates are
separate proved inputs. No final-channel interior transfer, depth bound,
large-system limit or probability estimate is asserted by this module alone.
Source construction only; Root owns compiler checks and acceptance.
-/
noncomputable section
namespace SixBirdsBH.Limits.OptimizedBudget
open SixBirdsBH.Evaporation SixBirdsBH.Recovery
open SixBirdsBH.Recovery.CosetOptimization
universe u v
variable {D F Z : Type u} [Fintype D] [DecidableEq D] [Unique D]
  [Fintype F] [DecidableEq F] [Fintype Z] [DecidableEq Z]
  {n : ℕ} {order : ClassicalWires D F Z ≃ Fin n}

private theorem coherent_union_one_diary (S : LegalSchedule order)
    (c : EvaporationClock n) (eta : Bool → Z → ZMod 2) :
    coherentUnion S c (fun axis _ => eta axis) =
      axisInteriorSupport S c false (default : D) (eta false) ∪
        axisInteriorSupport S c true (default : D) (eta true) := by
  classical
  unfold coherentUnion
  ext w
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]
  constructor
  · rintro ⟨⟨axis,d⟩,hw⟩
    have hd : d = (default : D) := Subsingleton.elim _ _
    subst d
    cases axis
    · exact Or.inl hw
    · exact Or.inr hw
  · intro hw
    rcases hw with hw | hw
    · exact ⟨(false, (default : D)), hw⟩
    · exact ⟨(true, (default : D)), hw⟩

/-- Actual coherent recovery needs at most the UNION of the two corrected
logical supports. Radiation is free and formation-Z is never a correction. -/
theorem coherentBudget_le_axis_support_sum (S : LegalSchedule order)
    (c : EvaporationClock n) (eta : Bool → Z → ZMod 2) :
    coherentBudget S c ≤
      (axisInteriorSupport S c false (default : D) (eta false)).card +
        (axisInteriorSupport S c true (default : D) (eta true)).card := by
  rw [original_coherent_budget]
  calc
    coherentMinimum S c ≤ (coherentUnion S c (fun axis _ => eta axis)).card :=
      coherent_minimum_le S c _
    _ = (axisInteriorSupport S c false (default : D) (eta false) ∪
          axisInteriorSupport S c true (default : D) (eta true)).card :=
      congrArg Finset.card (coherent_union_one_diary S c eta)
    _ ≤ _ := Finset.card_union_le _ _

/-- Both occurrence events are ACTUAL blank-coset support events at this same
prefix. Their supports need not be disjoint or probabilistically independent. -/
theorem coherentBudget_le_two_mul_of_axes (S : LegalSchedule order)
    (c : EvaporationClock n) (b : ℕ)
    (h : ∀ axis : Bool, axisSmall S c axis (default : D) b) :
    coherentBudget S c ≤ 2*b := by
  classical
  have hex : ∀ axis : Bool, ∃ eta : Z → ZMod 2,
      (axisInteriorSupport S c axis (default : D) eta).card ≤ b := h
  choose eta he using hex
  have hb := coherentBudget_le_axis_support_sum S c eta
  have hfalse := he false
  have htrue := he true
  omega

/-- The original classical descriptive/operational budgets inherit the SAME
coherent bound by the accepted original-source recovery comparison. -/
theorem all_budgets_le_two_mul_of_axes (S : LegalSchedule order)
    (c : EvaporationClock n) (b : ℕ)
    (h : ∀ axis : Bool, axisSmall S c axis (default : D) b) :
    descriptiveBudget S c ≤ 2*b ∧ operationalBudget S c ≤ 2*b ∧
      coherentBudget S c ≤ 2*b := by
  have hb := coherentBudget_le_two_mul_of_axes S c b h
  have horder := classical_budget_le_coherent S c
  exact ⟨horder.1.trans hb, horder.2.trans hb, hb⟩

/-- Failure of the optimized quantum budget forces at least one actual
corrected-logical-axis support occurrence to fail. -/
theorem coherent_budget_failure_implies_axis_failure (S : LegalSchedule order)
    (c : EvaporationClock n) (b : ℕ) (hbad : 2*b < coherentBudget S c) :
    (¬ axisSmall S c false (default : D) b) ∨
      (¬ axisSmall S c true (default : D) b) := by
  classical
  by_cases hfalse : axisSmall S c false (default : D) b
  · right
    intro htrue
    have hb := coherentBudget_le_two_mul_of_axes S c b (fun axis => by
      cases axis
      · exact hfalse
      · exact htrue)
    exact Nat.not_lt_of_ge hb hbad
  · exact Or.inl hfalse

/-- Any actual COMMON sample law of schedules/clocks admits this union bound.
The same sample drives both axes; no independent resampling is permitted. -/
theorem coherent_budget_tail_le_axis_failures {I : Type v} [Fintype I]
    (mu : FiniteLaw I) (S : I → LegalSchedule order)
    (clock : I → EvaporationClock n) (b : ℕ) :
    EarlyClassical.eventMass mu (fun i => 2*b < coherentBudget (S i) (clock i)) ≤
      EarlyClassical.eventMass mu
        (fun i => ¬ axisSmall (S i) (clock i) false (default : D) b) +
      EarlyClassical.eventMass mu
        (fun i => ¬ axisSmall (S i) (clock i) true (default : D) b) := by
  have h := Refinement.event_le_of_support mu
    (fun i => ¬ axisSmall (S i) (clock i) false (default : D) b)
    (fun i => 2*b < coherentBudget (S i) (clock i))
    (fun i => ¬ axisSmall (S i) (clock i) true (default : D) b)
    (fun i _ hi => coherent_budget_failure_implies_axis_failure (S i) (clock i) b hi)
  simpa only [EarlyClassical.eventMass, Refinement.eventMass] using h

/-- Local axis-failure estimates can be supplied by the current-prefix
second-moment return. The final budget estimate is derived, never a field. -/
theorem coherent_budget_tail_le_of_axis_tail_bounds {I : Type v} [Fintype I]
    (mu : FiniteLaw I) (S : I → LegalSchedule order)
    (clock : I → EvaporationClock n) (b : ℕ) (error : Bool → ℝ)
    (h : ∀ axis : Bool,
      EarlyClassical.eventMass mu
        (fun i => ¬ axisSmall (S i) (clock i) axis (default : D) b) ≤ error axis) :
    EarlyClassical.eventMass mu (fun i => 2*b < coherentBudget (S i) (clock i)) ≤
      error false + error true :=
  (coherent_budget_tail_le_axis_failures mu S clock b).trans
    (add_le_add (h false) (h true))

end SixBirdsBH.Limits.OptimizedBudget

#print axioms SixBirdsBH.Limits.OptimizedBudget.coherentBudget_le_axis_support_sum
#print axioms SixBirdsBH.Limits.OptimizedBudget.coherentBudget_le_two_mul_of_axes
#print axioms SixBirdsBH.Limits.OptimizedBudget.all_budgets_le_two_mul_of_axes
#print axioms SixBirdsBH.Limits.OptimizedBudget.coherent_budget_failure_implies_axis_failure
#print axioms SixBirdsBH.Limits.OptimizedBudget.coherent_budget_tail_le_axis_failures
#print axioms SixBirdsBH.Limits.OptimizedBudget.coherent_budget_tail_le_of_axis_tail_bounds
