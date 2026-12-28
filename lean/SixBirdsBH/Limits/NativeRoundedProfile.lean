import SixBirdsBH.Limits.NativeRoundedSaturation
import SixBirdsBH.Limits.NativeSaturationProfile

/-!
Source candidate only; no compiler receipt is asserted.

Original FIXED nearest-up precision j>=1: actual rounded classical/quantum
first-hit clocks converge jointly, after division by N, to 1/2. The length
family is arbitrary above the constructed native mixing depth, so a maximum
with a native exact-recovery depth uses the SAME original L-word history.

The rounded clocks inherit their genuine bounded minimum, zero/terminal
semantics and typed finite-grid readout from NativeRoundedSaturation. No new
quantizer, probability-limit field, persistence assumption or worst-case
formation-catalogue quantifier is introduced.
-/

noncomputable section
open scoped BigOperators Topology

namespace SixBirdsBH.Limits.NativeRoundedProfile

open Filter SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Prediction
open NativeWordSource NativeSaturationReturn NativeSaturationTime
open NativeRoundedSaturation NativeSaturationProfile
open PurityProfileBound UniformPurity

section ActualDeviation

universe u
variable {D F Z : Type u} [Fintype D] [DecidableEq D]
  [Fintype F] [DecidableEq F] [Fintype Z] [DecidableEq Z] {n : ℕ}

/-- The actual two rounded saturation observables on the SAME original
formation member and retained history. This predicate is available for a
same-source union with operational/descriptive recovery events. -/
def roundedJointOutside (j : ℕ) (hj : 0 < j)
    (order : ClassicalWires D F Z ≃ Fin (n+1)) {L : ℕ} {depth : Fin n → ℕ}
    (d : D → Bool) (ε : ℝ) (x : (F → Bool) × NativeHistory order L depth) : Prop := by
  letI : Nonempty (ClassicalWires D F Z) := orderedWires_nonempty order
  exact
    ε < |(roundedClassicalTime j hj order x.2 d x.1 : ℝ) / ((n+1 : ℕ) : ℝ) - 1/2| ∨
    ε < |(roundedQuantumTime j hj order x.2 x.1 : ℝ) / ((n+1 : ℕ) : ℝ) - 1/2|

/-- Original uniform catalogue/history probability at the declared ACTUAL
initial word length L. It does not replace L by its minimum mixing depth. -/
def roundedJointDeviationProbability (j : ℕ) (hj : 0 < j)
    (order : ClassicalWires D F Z ≃ Fin (n+1)) (L : ℕ) (depth : Fin n → ℕ)
    (d : D → Bool) (ε : ℝ) : ℝ := by
  letI : Nonempty (ClassicalWires D F Z) := orderedWires_nonempty order
  exact eventMass (formationHistoryLaw (F := F) order L depth)
    (roundedJointOutside j hj order d ε)

/-- The constructed mixing-depth requirement, with carrier nonemptiness
earned from its positive physical order. -/
def requiredMixingDepth (order : ClassicalWires D F Z ≃ Fin (n+1)) : ℕ := by
  letI : Nonempty (ClassicalWires D F Z) := orderedWires_nonempty order
  exact nativeMixingDepth (ClassicalWires D F Z)

theorem roundedJointDeviationProbability_nonneg (j : ℕ) (hj : 0 < j)
    (order : ClassicalWires D F Z ≃ Fin (n+1)) (L : ℕ) (depth : Fin n → ℕ)
    (d : D → Bool) (ε : ℝ) : 0 ≤ roundedJointDeviationProbability j hj order L depth d ε := by
  letI : Nonempty (ClassicalWires D F Z) := orderedWires_nonempty order
  exact RecoveryFailure.event_mass_nonneg _ _

theorem roundedJointDeviationProbability_antitone (j : ℕ) (hj : 0 < j)
    (order : ClassicalWires D F Z ≃ Fin (n+1)) (L : ℕ) (depth : Fin n → ℕ)
    (d : D → Bool) (ε η : ℝ) (hεη : ε ≤ η) :
    roundedJointDeviationProbability j hj order L depth d η ≤
      roundedJointDeviationProbability j hj order L depth d ε := by
  letI : Nonempty (ClassicalWires D F Z) := orderedWires_nonempty order
  apply finite_event_mass_mono
  intro x hx
  exact hx.elim
    (fun h => Or.inl (lt_of_le_of_lt hεη h))
    (fun h => Or.inr (lt_of_le_of_lt hεη h))

section PositiveCarrier
variable [Nonempty (ClassicalWires D F Z)]

/-- Actual joint finite radius at ANY chosen sufficient native word length.
The precision bill is explicit and comes from the literal nearest-up scalar.
No event monotonicity in L or independent circuit redraw is used. -/
theorem rounded_joint_finite_radius (j : ℕ) (hj : 0 < j)
    (order : ClassicalWires D F Z ≃ Fin (n+1)) (L : ℕ) (depth : Fin n → ℕ)
    (hL : nativeMixingDepth (ClassicalWires D F Z) ≤ L) (d : D → Bool) (w : ℕ) :
    roundedJointDeviationProbability j hj order L depth d
      (profileRadius (n+1) (Fintype.card D) w) ≤
        precisionCost j * profileFailure (n+1) w := by
  let μ := formationHistoryLaw (F := F) order L depth
  let A := fun x : (F → Bool) × NativeHistory order L depth =>
    profileRadius (n+1) (Fintype.card D) w <
      |(roundedClassicalTime j hj order x.2 d x.1 : ℝ) / ((n+1 : ℕ) : ℝ) - 1/2|
  let B := fun x : (F → Bool) × NativeHistory order L depth =>
    profileRadius (n+1) (Fintype.card D) w <
      |(roundedQuantumTime j hj order x.2 x.1 : ℝ) / ((n+1 : ℕ) : ℝ) - 1/2|
  have ha : eventMass μ A ≤ precisionCost j *
      ((4 : ℝ) ^ (-(w : ℤ)) + (2 : ℝ) ^ (-3 * ((n+1 : ℕ) : ℤ))) := by
    apply (finite_event_mass_mono μ A _ ?_).trans
      (roundedClassicalTime_formation_window j hj order L depth hL w d)
    intro x hx
    exact deviation_outside_window (n+1) 0 w (roundedClassicalTime j hj order x.2 d x.1)
      (by omega) ((profileRadius_mono (n+1) 0 (Fintype.card D) w (Nat.zero_le _)).trans_lt hx)
  have hb : eventMass μ B ≤ precisionCost j *
      ((4 : ℝ) ^ (-(w : ℤ)) + (2 : ℝ) ^ (-3 * ((n+1 : ℕ) : ℤ))) := by
    apply (finite_event_mass_mono μ B _ ?_).trans
      (roundedQuantumTime_formation_window j hj order L depth hL w)
    intro x hx
    exact deviation_outside_window (n+1) (Fintype.card D) w
      (roundedQuantumTime j hj order x.2 x.1) (by omega) hx
  have hu := RecoveryTime.event_mass_or_le μ A B
  change eventMass μ (fun x => A x ∨ B x) ≤ eventMass μ A + eventMass μ B at hu
  change eventMass μ (fun x => A x ∨ B x) ≤ _
  calc
    _ ≤ precisionCost j * ((4 : ℝ) ^ (-(w : ℤ)) + (2 : ℝ) ^ (-3 * ((n+1 : ℕ) : ℤ))) +
        precisionCost j * ((4 : ℝ) ^ (-(w : ℤ)) + (2 : ℝ) ^ (-3 * ((n+1 : ℕ) : ℤ))) :=
      hu.trans (add_le_add ha hb)
    _ = precisionCost j * profileFailure (n+1) w := by unfold profileFailure; ring

end PositiveCarrier
end ActualDeviation

/-- Fixed precision multiplies the already earned vanishing failure bill
by the explicit finite constant C_j, rather than supplying a new limit. -/
theorem rounded_failure_sqrt_limit (j : ℕ) (hj : 0 < j)
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop) :
    Tendsto (fun r => precisionCost j * profileFailure (N r) (Nat.sqrt (N r)))
      atTop (𝓝 0) := by
  simpa only [mul_zero] using (profileFailure_sqrt_limit N hN).const_mul (precisionCost j)

section ActualGrowingFamilies

universe u
variable {D : Type u} [Fintype D] [DecidableEq D]
  {F Z : ℕ → Type u} [∀ r, Fintype (F r)] [∀ r, DecidableEq (F r)]
  [∀ r, Fintype (Z r)] [∀ r, DecidableEq (Z r)]

/-- ORIGINAL fixed-grid normalized convergence for the ACTUAL joint rounded
classical/quantum first hitting times, under their original formation prior.
The same arbitrary sufficient initial word length family L is retained, so a
maximum BB+moment depth does not change the source between coordinates.
No formation-ratio assumption is imposed. -/
theorem rounded_fixed_diary_saturation_convergence (j : ℕ) (hj : 0 < j)
    (n : ℕ → ℕ) (order : ∀ r, ClassicalWires D (F r) (Z r) ≃ Fin (n r+1))
    (L : ℕ → ℕ) (depth : ∀ r, Fin (n r) → ℕ)
    (hL : ∀ r, requiredMixingDepth (order r) ≤ L r) (d : D → Bool)
    (hN : Tendsto (fun r => n r+1) atTop atTop) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun r => roundedJointDeviationProbability j hj (order r) (L r) (depth r) d ε)
      atTop (𝓝 0) := by
  let R := fun r => profileRadius (n r+1) (Fintype.card D) (Nat.sqrt (n r+1))
  have hR : Tendsto R atTop (𝓝 0) :=
    profileRadius_sqrt_limit (fun r => n r+1) (Fintype.card D)
      (fun r => Nat.succ_pos (n r)) hN
  have hsmall : ∀ᶠ r in atTop, R r ≤ ε :=
    (hR.eventually (eventually_lt_nhds hε)).mono (fun _ hr => hr.le)
  have htail := rounded_failure_sqrt_limit j hj (fun r => n r+1) hN
  apply squeeze_zero'
    (Eventually.of_forall (fun r => roundedJointDeviationProbability_nonneg
      j hj (order r) (L r) (depth r) d ε)) ?_ htail
  apply hsmall.mono
  intro r hr
  letI : Nonempty (ClassicalWires D (F r) (Z r)) := orderedWires_nonempty (order r)
  have hLr : nativeMixingDepth (ClassicalWires D (F r) (Z r)) ≤ L r := hL r
  exact (roundedJointDeviationProbability_antitone j hj (order r) (L r) (depth r) d
    (R r) ε hr).trans
      (rounded_joint_finite_radius j hj (order r) (L r) (depth r) hLr d (Nat.sqrt (n r+1)))

end ActualGrowingFamilies

#print axioms roundedJointDeviationProbability_nonneg
#print axioms roundedJointDeviationProbability_antitone
#print axioms rounded_joint_finite_radius
#print axioms rounded_failure_sqrt_limit
#print axioms rounded_fixed_diary_saturation_convergence

end SixBirdsBH.Limits.NativeRoundedProfile
