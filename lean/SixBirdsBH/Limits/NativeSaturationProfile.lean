import SixBirdsBH.Limits.NativeSaturationTime
import SixBirdsBH.Limits.RegimeJointTimes

/-!
Source candidate only; no compiler receipt is asserted.

Normalized convergence in probability for ACTUAL constructed-depth native
first-saturation clocks. The independent original formation prior and ONE
retained native history are used at each size; no common probability space
across sizes is required. The diary is fixed, while formation, blanks, actual
physical orders and native suffix depths may vary arbitrarily.

Scope: the original unrounded Renyi-2 scalar. The proposal specifies nearest
grid rounding with upward ties, but the inspected source has no instantiated
nearest-grid quantizer: `pauli_catalog_rounded` accepts an arbitrary function.
Constructing that specific quantizer and its first-hit return is a separate
unpaid step; no arbitrary rounding hypothesis is identified with it here.
-/

noncomputable section
open scoped BigOperators Topology

namespace SixBirdsBH.Limits.NativeSaturationProfile

open Filter SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Prediction
open NativeWordSource NativeSaturationReturn NativeSaturationTime
open PurityProfileBound UniformPurity

def profileRadius (N m w : ℕ) : ℝ :=
  ((m : ℝ) + 3 + 2 * (w : ℝ)) / (2 * (N : ℝ))

def profileFailure (N w : ℕ) : ℝ :=
  2 * ((4 : ℝ) ^ (-(w : ℤ)) + (2 : ℝ) ^ (-3 * (N : ℤ)))

theorem profileRadius_mono (N m k w : ℕ) (hmk : m ≤ k) :
    profileRadius N m w ≤ profileRadius N k w := by
  unfold profileRadius
  apply div_le_div_of_nonneg_right
  · have hmkR : (m : ℝ) ≤ (k : ℝ) := by exact_mod_cast hmk
    linarith
  · positivity

/-- Deterministic return from normalized deviation to the already earned
integer clock window. -/
theorem deviation_outside_window (N m w k : ℕ) (hN : 0 < N)
    (hbad : profileRadius N m w < |(k : ℝ) / (N : ℝ) - 1 / 2|) :
    k < (N+m)/2 ∨ windowUpper N m w < k := by
  by_contra houtside
  push_neg at houtside
  exact not_lt_of_ge (normalized_window_bound N m w k hN houtside.1 houtside.2) hbad

section ActualProbability

universe u
variable {D F Z : Type u} [Fintype D] [DecidableEq D]
  [Fintype F] [DecidableEq F] [Fintype Z] [DecidableEq Z] {n : ℕ}

/-- Actual joint normalized deviation probability. Nonemptiness is earned
from the declared positive physical order, not imposed on a formation regime.
Both times use the same formation member and the same retained native sample. -/
def nativeJointDeviationProbability (order : ClassicalWires D F Z ≃ Fin (n+1))
    (depth : Fin n → ℕ) (d : D → Bool) (ε : ℝ) : ℝ := by
  letI : Nonempty (ClassicalWires D F Z) := orderedWires_nonempty order
  exact eventMass
    (formationHistoryLaw (F := F) order (nativeMixingDepth (ClassicalWires D F Z)) depth)
    (fun x =>
      ε < |(nativeClassicalTime order x.2 d x.1 : ℝ) / ((n+1 : ℕ) : ℝ) - 1/2| ∨
      ε < |(nativeQuantumTime order x.2 x.1 : ℝ) / ((n+1 : ℕ) : ℝ) - 1/2|)

theorem nativeJointDeviationProbability_nonneg
    (order : ClassicalWires D F Z ≃ Fin (n+1)) (depth : Fin n → ℕ)
    (d : D → Bool) (ε : ℝ) : 0 ≤ nativeJointDeviationProbability order depth d ε := by
  letI : Nonempty (ClassicalWires D F Z) := orderedWires_nonempty order
  exact RecoveryFailure.event_mass_nonneg _ _

theorem nativeJointDeviationProbability_antitone
    (order : ClassicalWires D F Z ≃ Fin (n+1)) (depth : Fin n → ℕ)
    (d : D → Bool) (ε η : ℝ) (hεη : ε ≤ η) :
    nativeJointDeviationProbability order depth d η ≤
      nativeJointDeviationProbability order depth d ε := by
  letI : Nonempty (ClassicalWires D F Z) := orderedWires_nonempty order
  apply finite_event_mass_mono
  intro x hx
  exact hx.elim
    (fun h => Or.inl (lt_of_le_of_lt hεη h))
    (fun h => Or.inr (lt_of_le_of_lt hεη h))

/-- Actual finite rate around the constant center 1/2, uniform over every
formation catalogue. Neither a source probability nor a mixing bound is an
input: the native source depth was constructed by Nat.find from actual q<1. -/
theorem native_joint_finite_radius
    (order : ClassicalWires D F Z ≃ Fin (n+1)) (depth : Fin n → ℕ)
    (d : D → Bool) (w : ℕ) :
    nativeJointDeviationProbability order depth d (profileRadius (n+1) (Fintype.card D) w) ≤
      profileFailure (n+1) w := by
  letI : Nonempty (ClassicalWires D F Z) := orderedWires_nonempty order
  let μ := formationHistoryLaw (F := F) order (nativeMixingDepth (ClassicalWires D F Z)) depth
  let A := fun x : (F → Bool) × NativeHistory order (nativeMixingDepth (ClassicalWires D F Z)) depth =>
    profileRadius (n+1) (Fintype.card D) w <
      |(nativeClassicalTime order x.2 d x.1 : ℝ) / ((n+1 : ℕ) : ℝ) - 1/2|
  let B := fun x : (F → Bool) × NativeHistory order (nativeMixingDepth (ClassicalWires D F Z)) depth =>
    profileRadius (n+1) (Fintype.card D) w <
      |(nativeQuantumTime order x.2 x.1 : ℝ) / ((n+1 : ℕ) : ℝ) - 1/2|
  have ha : eventMass μ A ≤
      (4 : ℝ) ^ (-(w : ℤ)) + (2 : ℝ) ^ (-3 * ((n+1 : ℕ) : ℤ)) := by
    apply (finite_event_mass_mono μ A _ ?_).trans
      (nativeClassicalTime_formation_window order depth w d)
    intro x hx
    exact deviation_outside_window (n+1) 0 w (nativeClassicalTime order x.2 d x.1)
      (by omega) ((profileRadius_mono (n+1) 0 (Fintype.card D) w (Nat.zero_le _)).trans_lt hx)
  have hb : eventMass μ B ≤
      (4 : ℝ) ^ (-(w : ℤ)) + (2 : ℝ) ^ (-3 * ((n+1 : ℕ) : ℤ)) := by
    apply (finite_event_mass_mono μ B _ ?_).trans
      (nativeQuantumTime_formation_window order depth w)
    intro x hx
    exact deviation_outside_window (n+1) (Fintype.card D) w
      (nativeQuantumTime order x.2 x.1) (by omega) hx
  have hu := RecoveryTime.event_mass_or_le μ A B
  change eventMass μ (fun x => A x ∨ B x) ≤ eventMass μ A + eventMass μ B at hu
  change eventMass μ (fun x => A x ∨ B x) ≤ _
  unfold profileFailure
  linarith

end ActualProbability

section EarnedAsymptotics

/-- The native failure bill vanishes for the declared square-root window.
Only actual size divergence is supplied; no probability convergence is a field. -/
theorem profileFailure_sqrt_limit (N : ℕ → ℕ) (hN : Tendsto N atTop atTop) :
    Tendsto (fun j => profileFailure (N j) (Nat.sqrt (N j))) atTop (𝓝 0) := by
  have hs := RegimeJointTimes.sqrt_window_depth_limit N hN
  have h4 := tendsto_inv_atTop_zero.comp
    ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 4)).comp hs)
  have h3N : Tendsto (fun j => 3 * N j) atTop atTop :=
    tendsto_atTop_mono (fun j => by omega) hN
  have h2 := tendsto_inv_atTop_zero.comp
    ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).comp h3N)
  have hsum : Tendsto (fun j => 2 * (((4 : ℝ) ^ Nat.sqrt (N j))⁻¹ +
      ((2 : ℝ) ^ (3 * N j))⁻¹)) atTop (𝓝 0) := by
    simpa only [add_zero, mul_zero] using (h4.add h2).const_mul (2 : ℝ)
  apply hsum.congr
  intro j
  unfold profileFailure
  have he : -3 * (N j : ℤ) = -((3 * N j : ℕ) : ℤ) := by push_cast; ring
  rw [he, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]

/-- Actual normalized clock radius tends to zero for any fixed diary size.
The reused square-root asymptotic is an accepted scalar theorem, not a new
assumption about the physical source. -/
theorem profileRadius_sqrt_limit (N : ℕ → ℕ) (m : ℕ)
    (hpos : ∀ j, 0 < N j) (hN : Tendsto N atTop atTop) :
    Tendsto (fun j => profileRadius (N j) m (Nat.sqrt (N j))) atTop (𝓝 0) := by
  have hw := RegimeJointTimes.sqrt_window_width_limit N hpos hN
  have hi : Tendsto (fun j => (N j : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hN)
  have hc : Tendsto (fun j => (((m : ℝ) + 1) / 2) * (N j : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero] using hi.const_mul (((m : ℝ) + 1) / 2)
  have hsum : Tendsto (fun j => (((m : ℝ) + 1) / 2) * (N j : ℝ)⁻¹ +
      ((Nat.sqrt (N j)+1 : ℕ) : ℝ) / (N j : ℝ)) atTop (𝓝 0) := by
    simpa only [add_zero] using hc.add hw
  apply hsum.congr
  intro j
  have hn : (N j : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (hpos j)
  unfold profileRadius
  push_cast
  field_simp [hn]
  ring

end EarnedAsymptotics

section ActualGrowingFamilies

universe u
variable {D : Type u} [Fintype D] [DecidableEq D]
  {F Z : ℕ → Type u} [∀ j, Fintype (F j)] [∀ j, DecidableEq (F j)]
  [∀ j, Fintype (Z j)] [∀ j, DecidableEq (Z j)]

/-- Joint convergence in probability of the ACTUAL normalized classical and
conditioned quantum first-saturation times to 1/2. Formation and blanks may
grow in ANY regime; only the fixed diary and actual physical-size divergence
are required. Each size uses its own original catalogue/history law. -/
theorem native_fixed_diary_saturation_convergence (n : ℕ → ℕ)
    (order : ∀ j, ClassicalWires D (F j) (Z j) ≃ Fin (n j+1))
    (depth : ∀ j, Fin (n j) → ℕ) (d : D → Bool)
    (hN : Tendsto (fun j => n j+1) atTop atTop) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun j => nativeJointDeviationProbability (order j) (depth j) d ε)
      atTop (𝓝 0) := by
  let R := fun j => profileRadius (n j+1) (Fintype.card D) (Nat.sqrt (n j+1))
  have hR : Tendsto R atTop (𝓝 0) :=
    profileRadius_sqrt_limit (fun j => n j+1) (Fintype.card D)
      (fun j => Nat.succ_pos (n j)) hN
  have hsmall : ∀ᶠ j in atTop, R j ≤ ε :=
    (hR.eventually (eventually_lt_nhds hε)).mono (fun _ hj => hj.le)
  have htail := profileFailure_sqrt_limit (fun j => n j+1) hN
  apply squeeze_zero'
    (Eventually.of_forall (fun j => nativeJointDeviationProbability_nonneg (order j) (depth j) d ε))
    ?_ htail
  apply hsmall.mono
  intro j hj
  exact (nativeJointDeviationProbability_antitone (order j) (depth j) d (R j) ε hj).trans
    (native_joint_finite_radius (order j) (depth j) d (Nat.sqrt (n j+1)))

end ActualGrowingFamilies

#print axioms profileRadius_mono
#print axioms deviation_outside_window
#print axioms nativeJointDeviationProbability_nonneg
#print axioms nativeJointDeviationProbability_antitone
#print axioms native_joint_finite_radius
#print axioms profileFailure_sqrt_limit
#print axioms profileRadius_sqrt_limit
#print axioms native_fixed_diary_saturation_convergence

end SixBirdsBH.Limits.NativeSaturationProfile
