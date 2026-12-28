import SixBirdsBH.Limits.Depth.NativeDecoderExistence

/-!
An attained minimum in the actual coherent language. Resource regrading keeps
the same ancilla count, instruction word, output wires and wire chart; it does
not synthesize a new channel. At full radiation, the literal native inverse
constructs existence for every finite ancilla cap, including cap zero.
-/

noncomputable section
open scoped BigOperators Matrix

namespace SixBirdsBH.Limits.Depth.NativeDepthMinimum
attribute [local instance] Classical.propDecidable

open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Decoding
open CoherentCircuit NativeWordSource NativeDecoderExistence

variable {W D : Type*} [Fintype W] [DecidableEq W] [Fintype D] [DecidableEq D]
  {cap depth cap' depth' : ℕ}

/-- Change only resource-bound proofs. Even a smaller bound is allowed when
the actual ancilla count and literal instruction bill already satisfy it. -/
def regrade (c : Code W D cap depth)
    (ha : c.val.1.1.val ≤ cap') (hd : multiDepth c.val.1.2.1.val ≤ depth') :
    Code W D cap' depth' :=
  ⟨⟨⟨⟨c.val.1.1.val,Nat.lt_succ_of_le ha⟩,
      ⟨c.val.1.2.1.val,(mem_multiBoundedWords _ _).mpr hd⟩,
      c.val.1.2.2.1,c.val.1.2.2.2⟩,c.val.2⟩,c.property⟩

theorem regrade_run (c : Code W D cap depth)
    (ha : c.val.1.1.val ≤ cap') (hd : multiDepth c.val.1.2.1.val ≤ depth')
    (ρ : Density (Basis D × Basis W)) : run (regrade c ha hd) ρ = run c ρ := rfl

theorem regrade_exact (c : Code W D cap depth)
    (ha : c.val.1.1.val ≤ cap') (hd : multiDepth c.val.1.2.1.val ≤ depth')
    (ρ : Density (Basis D × Basis W)) :
    ExactSuccess (regrade c ha hd) ρ ↔ ExactSuccess c ρ := Iff.rfl

/-- Existence concerns actual native gate-only codes, rather than arbitrary
abstract channels or an unrestricted classical output function. -/
def HasFiniteDecoder (cap : ℕ) (ρ : Density (Basis D × Basis W)) : Prop :=
  ∃ d : ℕ, ∃ c : Code W D cap d, ExactSuccess c ρ

def minimumDepth (cap : ℕ) (ρ : Density (Basis D × Basis W))
    (hex : HasFiniteDecoder cap ρ) : ℕ := Nat.find hex

theorem minimumDepth_attained (cap : ℕ) (ρ : Density (Basis D × Basis W))
    (hex : HasFiniteDecoder cap ρ) :
    ∃ c : Code W D cap (minimumDepth cap ρ hex), ExactSuccess c ρ :=
  Nat.find_spec hex

theorem minimumDepth_le_of_success (cap : ℕ) (ρ : Density (Basis D × Basis W))
    (hex : HasFiniteDecoder cap ρ) {d : ℕ} (c : Code W D cap d)
    (hs : ExactSuccess c ρ) : minimumDepth cap ρ hex ≤ d :=
  Nat.find_min' hex ⟨c,hs⟩

/-- The minimum is a minimum actual gate-layer bill, not just a minimum
declared upper bound containing arbitrary resource padding. -/
theorem minimumDepth_actual_bill (cap : ℕ) (ρ : Density (Basis D × Basis W))
    (hex : HasFiniteDecoder cap ρ) :
    ∃ c : Code W D cap (minimumDepth cap ρ hex),
      ExactSuccess c ρ ∧ multiGateDepth c.val.1.2.1.val = minimumDepth cap ρ hex := by
  obtain ⟨c,hc⟩ := minimumDepth_attained cap ρ hex
  have hb := code_bill c
  let c' := regrade c hb.1 (le_refl (multiDepth c.val.1.2.1.val))
  have hc' : ExactSuccess c' ρ := (regrade_exact c _ _ ρ).mpr hc
  have hm := minimumDepth_le_of_success cap ρ hex c' hc'
  refine ⟨c,hc,?_⟩
  exact hb.2.2.1.trans (Nat.le_antisymm hb.2.2.2 hm)

theorem code_at_budget_iff (cap budget : ℕ) (ρ : Density (Basis D × Basis W))
    (hex : HasFiniteDecoder cap ρ) :
    (∃ c : Code W D cap budget, ExactSuccess c ρ) ↔ minimumDepth cap ρ hex ≤ budget := by
  constructor
  · rintro ⟨c,hc⟩
    exact minimumDepth_le_of_success cap ρ hex c hc
  · intro hmin
    obtain ⟨c,hc⟩ := minimumDepth_attained cap ρ hex
    have hb := code_bill c
    refine ⟨regrade c hb.1 (hb.2.2.2.trans hmin),?_⟩
    exact (regrade_exact c _ _ ρ).mpr hc

theorem no_code_iff_over_budget (cap budget : ℕ) (ρ : Density (Basis D × Basis W))
    (hex : HasFiniteDecoder cap ρ) :
    (¬ ∃ c : Code W D cap budget, ExactSuccess c ρ) ↔ budget < minimumDepth cap ρ hex := by
  rw [code_at_budget_iff]
  exact Nat.not_le

section Terminal
variable {F Z : Type*} [Fintype F] [DecidableEq F] [Fintype Z] [DecidableEq Z]
  {n : ℕ} {order : ClassicalWires D F Z ≃ Fin (n+1)}

/-- The actual inverse needs zero fresh ancillas and therefore fits EVERY
finite cap. Its source is the original terminal reference/radiation marginal. -/
theorem terminal_finite_decoder (S : NativeSchedule order) (cap : ℕ) :
    HasFiniteDecoder cap (terminalSource S) := by
  let c := terminalDecoder S
  have hb := code_bill c
  have ha : c.val.1.1.val ≤ cap := by
    rw [(terminalDecoder_bill S).1]
    exact Nat.zero_le cap
  refine ⟨7*(S.prefixWord (n+1)).length,regrade c ha hb.2.2.2,?_⟩
  exact (regrade_exact c _ _ _).mpr (terminalDecoder_exact S)

def terminalMinimum (S : NativeSchedule order) (cap : ℕ) : ℕ :=
  minimumDepth cap (terminalSource S) (terminal_finite_decoder S cap)

theorem terminalMinimum_attained (S : NativeSchedule order) (cap : ℕ) :
    ∃ c : Code (ClassicalWires D F Z) D cap (terminalMinimum S cap),
      ExactSuccess c (terminalSource S) ∧
      multiGateDepth c.val.1.2.1.val = terminalMinimum S cap :=
  minimumDepth_actual_bill cap (terminalSource S) (terminal_finite_decoder S cap)

theorem terminalMinimum_upper (S : NativeSchedule order) (cap : ℕ) :
    terminalMinimum S cap ≤ 7*(S.prefixWord (n+1)).length := by
  let c := terminalDecoder S
  have hb := code_bill c
  have ha : c.val.1.1.val ≤ cap := by
    rw [(terminalDecoder_bill S).1]
    exact Nat.zero_le cap
  exact minimumDepth_le_of_success cap _ (terminal_finite_decoder S cap)
    (regrade c ha hb.2.2.2) ((regrade_exact c _ _ _).mpr (terminalDecoder_exact S))

theorem terminal_code_at_budget_iff (S : NativeSchedule order) (cap budget : ℕ) :
    (∃ c : Code (ClassicalWires D F Z) D cap budget, ExactSuccess c (terminalSource S)) ↔
      terminalMinimum S cap ≤ budget :=
  code_at_budget_iff cap budget (terminalSource S) (terminal_finite_decoder S cap)

theorem terminal_no_code_iff_over_budget (S : NativeSchedule order) (cap budget : ℕ) :
    (¬ ∃ c : Code (ClassicalWires D F Z) D cap budget, ExactSuccess c (terminalSource S)) ↔
      budget < terminalMinimum S cap :=
  no_code_iff_over_budget cap budget (terminalSource S) (terminal_finite_decoder S cap)

end Terminal

#print axioms regrade
#print axioms regrade_run
#print axioms regrade_exact
#print axioms HasFiniteDecoder
#print axioms minimumDepth
#print axioms minimumDepth_attained
#print axioms minimumDepth_le_of_success
#print axioms minimumDepth_actual_bill
#print axioms code_at_budget_iff
#print axioms no_code_iff_over_budget
#print axioms terminal_finite_decoder
#print axioms terminalMinimum
#print axioms terminalMinimum_attained
#print axioms terminalMinimum_upper
#print axioms terminal_code_at_budget_iff
#print axioms terminal_no_code_iff_over_budget

end SixBirdsBH.Limits.Depth.NativeDepthMinimum
