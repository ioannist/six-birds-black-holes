import SixBirdsBH.Closure.Approximate.NativeStatus

/-! The tolerance-indexed minimum is taken in the SAME paid native language.
Its existence is supplied by an actual code, never by channel existence alone.
The source construction supplies the separate positive-gap compiler return. -/
noncomputable section
open scoped BigOperators Matrix

namespace SixBirdsBH.Closure.Approximate.NativeMinimum
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Decoding
open SixBirdsBH.Limits.Depth.NativeDepthMinimum (regrade)
open NativeStatus
attribute [local instance] Classical.propDecidable

variable {W : Type} [Fintype W] [DecidableEq W]

def HasFiniteDecoder (cap : ℕ) (rho : Density (Basis Unit × Basis W))
    (epsilon : ℝ) : Prop :=
  ∃ depth : ℕ, ∃ c : CoherentCircuit.Code W Unit cap depth,
    CoherentCircuit.ApproxSuccess c rho epsilon

def minimumDepth (cap : ℕ) (rho : Density (Basis Unit × Basis W)) (epsilon : ℝ)
    (hex : HasFiniteDecoder cap rho epsilon) : ℕ := Nat.find hex

def optionalDepth (cap : ℕ) (rho : Density (Basis Unit × Basis W))
    (epsilon : ℝ) : Option ℕ :=
  if hex : HasFiniteDecoder cap rho epsilon then some (minimumDepth cap rho epsilon hex)
  else none

theorem minimum_attained (cap : ℕ) (rho : Density (Basis Unit × Basis W))
    (epsilon : ℝ) (hex : HasFiniteDecoder cap rho epsilon) :
    ∃ c : CoherentCircuit.Code W Unit cap (minimumDepth cap rho epsilon hex),
      CoherentCircuit.ApproxSuccess c rho epsilon := Nat.find_spec hex

theorem minimum_le_success (cap : ℕ) (rho : Density (Basis Unit × Basis W))
    (epsilon : ℝ) (hex : HasFiniteDecoder cap rho epsilon) {depth : ℕ}
    (c : CoherentCircuit.Code W Unit cap depth)
    (hc : CoherentCircuit.ApproxSuccess c rho epsilon) :
    minimumDepth cap rho epsilon hex ≤ depth := Nat.find_min' hex ⟨c,hc⟩

/-- Regrading changes only bound proofs; fidelity and source stay fixed. -/
theorem at_budget_minimum (cap budget : ℕ) (rho : Density (Basis Unit × Basis W))
    (epsilon : ℝ) (hex : HasFiniteDecoder cap rho epsilon) :
    (∃ c : CoherentCircuit.Code W Unit cap budget,
      CoherentCircuit.ApproxSuccess c rho epsilon) ↔
        minimumDepth cap rho epsilon hex ≤ budget := by
  constructor
  · rintro ⟨c,hc⟩
    exact minimum_le_success cap rho epsilon hex c hc
  · intro hb
    obtain ⟨c,hc⟩ := minimum_attained cap rho epsilon hex
    have hbill := CoherentCircuit.code_bill c
    exact ⟨regrade c hbill.1 (hbill.2.2.2.trans hb),hc⟩

/-- The attained minimum is the literal instruction bill, not resource padding. -/
theorem minimum_actual_bill (cap : ℕ) (rho : Density (Basis Unit × Basis W))
    (epsilon : ℝ) (hex : HasFiniteDecoder cap rho epsilon) :
    ∃ c : CoherentCircuit.Code W Unit cap (minimumDepth cap rho epsilon hex),
      CoherentCircuit.ApproxSuccess c rho epsilon ∧
      multiGateDepth c.val.1.2.1.val = minimumDepth cap rho epsilon hex ∧
      ∀ b, b < minimumDepth cap rho epsilon hex →
        ¬∃ d : CoherentCircuit.Code W Unit cap b,
          CoherentCircuit.ApproxSuccess d rho epsilon := by
  obtain ⟨c,hc⟩ := minimum_attained cap rho epsilon hex
  have hb := CoherentCircuit.code_bill c
  let c' := regrade c hb.1 (le_refl (multiDepth c.val.1.2.1.val))
  have hc' : CoherentCircuit.ApproxSuccess c' rho epsilon := hc
  have hm := minimum_le_success cap rho epsilon hex c' hc'
  refine ⟨c,hc,hb.2.2.1.trans (Nat.le_antisymm hb.2.2.2 hm),?_⟩
  intro b hlt hs
  exact (not_le_of_gt hlt) ((at_budget_minimum cap b rho epsilon hex).mp hs)

private theorem has_code_iff (cap : ℕ) (rho : Density (Basis Unit × Basis W))
    (epsilon : ℝ) :
    Status.Core.HasCode (Correct (cap:=cap) rho epsilon) ↔
      HasFiniteDecoder cap rho epsilon := by
  constructor
  · rintro ⟨⟨depth,c⟩,hc⟩
    exact ⟨depth,c,hc⟩
  · rintro ⟨depth,c,hc⟩
    exact ⟨⟨depth,c⟩,hc⟩

/-- Below the computed minimum, finite existence makes the status over-budget. -/
theorem over_budget_iff (cap budget : ℕ) (rho : Density (Basis Unit × Basis W))
    (epsilon : ℝ) (hex : HasFiniteDecoder cap rho epsilon) :
    status cap budget rho epsilon .overBudget ↔
      budget < minimumDepth cap rho epsilon hex := by
  change Status.Core.HasCode (Correct (cap:=cap) rho epsilon) ∧
    ¬Status.Core.AtBudget (Correct (cap:=cap) rho epsilon) (Fits budget) ↔ _
  rw [has_code_iff,NativeStatus.at_budget_iff,
    at_budget_minimum cap budget rho epsilon hex]
  simp [hex]

theorem accessible_iff (cap budget : ℕ) (rho : Density (Basis Unit × Basis W))
    (epsilon : ℝ) (hex : HasFiniteDecoder cap rho epsilon) :
    status cap budget rho epsilon .accessible ↔
      minimumDepth cap rho epsilon hex ≤ budget := by
  change Status.Core.AtBudget (Correct (cap:=cap) rho epsilon) (Fits budget) ↔ _
  rw [NativeStatus.at_budget_iff,at_budget_minimum cap budget rho epsilon hex]

theorem optional_none_iff (cap : ℕ) (rho : Density (Basis Unit × Basis W))
    (epsilon : ℝ) : optionalDepth cap rho epsilon=none ↔
      ¬HasFiniteDecoder cap rho epsilon := by
  unfold optionalDepth
  split_ifs <;> simp_all

/-- A separately earned compiler completeness return excludes no-code gaps.
The actual algebraic-source construction earns it at theta=pi/10 and cap4;
it is not an implication of native density at an arbitrary zero-margin optimum. -/
theorem semantic_iff_native (cap : ℕ) (rho : Density (Basis Unit × Basis W))
    (epsilon : ℝ)
    (hcompiler : Translation.RecoveryTolerance.ChannelTarget rho epsilon →
      HasFiniteDecoder cap rho epsilon) :
    Translation.RecoveryTolerance.ChannelTarget rho epsilon ↔
      HasFiniteDecoder cap rho epsilon := by
  constructor
  · exact hcompiler
  · rintro ⟨depth,c,hc⟩
    exact code_channel_sound c rho epsilon hc

#print axioms minimum_attained
#print axioms minimum_le_success
#print axioms at_budget_minimum
#print axioms minimum_actual_bill
#print axioms over_budget_iff
#print axioms accessible_iff
#print axioms optional_none_iff
#print axioms semantic_iff_native

end SixBirdsBH.Closure.Approximate.NativeMinimum
