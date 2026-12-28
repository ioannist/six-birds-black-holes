import SixBirdsBH.SoftHair.BMS.Automaton
import SixBirds.PathObservation

/-! The protocol trap on the SAME finite BMS edge automaton. One phase is
the physical angular half-turn; the other is the symmetric plus/minus
single-edge translation. The autonomous clock/state random-scan mechanism is
reversible at its actual uniform stationary law, despite noncommuting phases.
No P3 value or entropy result from the older independent finite toy is used. -/
noncomputable section
open scoped BigOperators ENNReal

namespace SixBirdsBH.SoftHair.BMS.Protocol

open Matrix MemoryMonoid SixBirds
attribute [local instance] Classical.propDecidable

variable {I : Type} [Fintype I] [DecidableEq I] {q : ℕ} [NeZero q]

/-- A sign coin chooses a plus/minus translation in the translation phase;
the angular phase applies the same half-turn for either sign. -/
def phaseMove (sigma : I ≃ I) (i : I) (p sign : Bool) : Transformation (Carrier I q) :=
  if p then translation (singleEdge i (if sign then -1 else 1)) else angular sigma

def K (sigma : I ≃ I) (i : I) (p : Bool) : Matrix (Carrier I q) (Carrier I q) ℝ :=
  fun x y => if p then
    ((if translation (singleEdge i (1:ZMod q)) x = y then 1 else 0) +
      (if translation (singleEdge i (-1)) x = y then 1 else 0))/2
    else if angular sigma x = y then 1 else 0

theorem phaseKernel_mechanism (sigma : I ≃ I) (i : I) (p : Bool) (x y : Carrier I q) :
    K (q:=q) sigma i p x y =
      ∑ sign : Bool, (1/2:ℝ)*(if phaseMove sigma i p sign x = y then 1 else 0) := by
  cases p <;> simp [K, phaseMove, Fintype.sum_bool] <;> split_ifs <;> norm_num

theorem phaseMove_admitted (sigma : I ≃ I) (hs : Function.Involutive sigma)
    (i : I) (p sign : Bool) : (affineMonoid sigma hs).Mem (phaseMove (q:=q) sigma i p sign) := by
  cases p
  · exact ⟨true,0,angular_eq_affine sigma⟩
  · exact ⟨false,_,translation_eq_affine sigma _⟩

theorem phaseMove_current_trivial (sigma : I ≃ I) (hs : Function.Involutive sigma)
    (i : I) (p sign : Bool) : FiberPreserving (current (I:=I) (q:=q)) (phaseMove sigma i p sign) :=
  affine_preserves_current sigma hs _ (phaseMove_admitted sigma hs i p sign)

def π : Carrier I q → ℝ := fun _ => 1/(Fintype.card (Carrier I q):ℝ)
def s : Bool → ℝ := fun _ => 1/2
def clock : Matrix Bool Bool ℝ := fun p r => if (!p) = r then 1 else 0
def μ : (Carrier I q × Bool) → ℝ := fun z => π z.1*s z.2

/-- The actual autonomous random-scan lift: a fair choice between phase-clock
motion and the current phase's angular/translation state motion. -/
def chain (sigma : I ≃ I) (i : I) : Matrix (Carrier I q × Bool) (Carrier I q × Bool) ℝ :=
  lifted (1/2) clock (K (q:=q) sigma i)

theorem stochastic_K (sigma : I ≃ I) (i : I) (p : Bool) : stochastic (K (q:=q) sigma i p) := by
  constructor
  · intro x y
    cases p <;> simp only [K, Bool.false_eq_true, if_false, if_true] <;>
      split_ifs <;> norm_num
  · intro x
    cases p
    · simp [K]
    · change (∑ y : Carrier I q,
        ((if translation (singleEdge i (1 : ZMod q)) x = y then (1 : ℝ) else 0) +
          (if translation (singleEdge i (-1)) x = y then 1 else 0))/2) = 1
      rw [← Finset.sum_div, Finset.sum_add_distrib]
      simp

theorem probability_π : probability (π (I:=I) (q:=q)) := by
  have hc : (0:ℝ) < Fintype.card (Carrier I q) := by
    exact_mod_cast (Fintype.card_pos_iff.mpr (show Nonempty (Carrier I q) from ⟨(false,0)⟩))
  constructor
  · intro x
    dsimp [π]
    positivity
  · simp only [π, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, one_div]
    exact mul_inv_cancel₀ (ne_of_gt hc)

theorem probability_s : probability s := by
  constructor
  · intro p; norm_num [s]
  · norm_num [s, Fintype.sum_bool]

theorem stochastic_clock : stochastic clock := by
  constructor
  · intro p r; unfold clock; split <;> norm_num
  · intro p; cases p <;> norm_num [clock, Fintype.sum_bool]

/-- Inverse pairing is derived from the actual additive edge action. -/
theorem edge_translation_reverse (i : I) (a : ZMod q) (x y : Carrier I q) :
    translation (singleEdge i a) x = y ↔ translation (singleEdge i (-a)) y = x := by
  constructor
  · intro h
    rw [← h]
    apply Prod.ext
    · rfl
    · funext k
      by_cases hk : k=i <;> simp [translation, singleEdge, hk]
  · intro h
    rw [← h]
    apply Prod.ext
    · rfl
    · funext k
      by_cases hk : k=i <;> simp [translation, singleEdge, hk]

theorem phase_detailed_balance (sigma : I ≃ I) (hs : Function.Involutive sigma)
    (i : I) (p : Bool) : detailedBalance (π (I:=I) (q:=q)) (K (q:=q) sigma i p) := by
  intro x y
  cases p
  · have he : angular sigma x = y ↔ angular sigma y = x := by
      constructor
      · intro h
        have h' := congrArg (angular sigma) h
        simpa only [angular_involution sigma hs x] using h'.symm
      · intro h
        have h' := congrArg (angular sigma) h
        simpa only [angular_involution sigma hs y] using h'.symm
    simp [K, π, he]
  · have hp := edge_translation_reverse i (1:ZMod q) x y
    have hm : translation (singleEdge i (-1:ZMod q)) x = y ↔
        translation (singleEdge i 1) y = x := by
      simpa only [neg_neg] using edge_translation_reverse i (-1:ZMod q) x y
    simp only [K, if_true, π, hp, hm]
    ring

theorem clock_detailed_balance : detailedBalance s clock := by
  intro p r
  cases p <;> cases r <;> norm_num [s, clock]

theorem autonomous_reversible_stationary (sigma : I ≃ I) (hs : Function.Involutive sigma)
    (i : I) : stochastic (chain (q:=q) sigma i) ∧ probability (μ (I:=I) (q:=q)) ∧
      stationary μ (chain (q:=q) sigma i) ∧ detailedBalance μ (chain (q:=q) sigma i) := by
  exact protocol_trap (1/2) (by norm_num) (by norm_num) clock (K (q:=q) sigma i) π s
    probability_π probability_s stochastic_clock (stochastic_K (q:=q) sigma i)
    clock_detailed_balance (phase_detailed_balance sigma hs i)

/-- Direct product evaluation of the same deterministic angular phase. -/
theorem rotation_then_translation_entry (sigma : I ≃ I) (i : I) (x y : Carrier I q) :
    (K (q:=q) sigma i false*K (q:=q) sigma i true) x y = K (q:=q) sigma i true (angular sigma x) y := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (angular sigma x)]
  · simp [K]
  · intro z _ hne
    have hn : angular sigma x ≠ z := Ne.symm hne
    simp [K, hn]
  · simp

theorem translation_then_rotation_entry (sigma : I ≃ I) (i : I) (x y : Carrier I q) :
    (K (q:=q) sigma i true*K (q:=q) sigma i false) x y =
      ((if angular sigma (translation (singleEdge i (1:ZMod q)) x) = y then 1 else 0) +
        (if angular sigma (translation (singleEdge i (-1)) x) = y then 1 else 0))/2 := by
  rw [Matrix.mul_apply]
  have ht (z : Carrier I q) : K (q:=q) sigma i true x z*K (q:=q) sigma i false z y =
      ((if translation (singleEdge i (1:ZMod q)) x = z then K (q:=q) sigma i false z y else 0) +
        (if translation (singleEdge i (-1)) x = z then K (q:=q) sigma i false z y else 0))/2 := by
    simp only [K, if_true, Bool.false_eq_true, if_false]
    split_ifs <;> norm_num
  simp_rw [ht]
  rw [← Finset.sum_div, Finset.sum_add_distrib]
  simp [K, eq_comm]

/-- The actual commutator entry is positive at the moved edge. The q>=3
gate keeps plus and minus single-edge increments distinct. -/
theorem commutator_entry (sigma : I ≃ I) (hs : Function.Involutive sigma)
    (i : I) (hq : 3 ≤ q) (hi : sigma i ≠ i) :
    (K (q:=q) sigma i false*K (q:=q) sigma i true) (false,0) (false,singleEdge i (1:ZMod q)) -
      (K (q:=q) sigma i true*K (q:=q) sigma i false) (false,0) (false,singleEdge i 1) = 1/2 := by
  letI : Fact (1 < q) := ⟨by omega⟩
  letI : Fact (2 < q) := ⟨by omega⟩
  have hz : angular sigma (false, (0:Memory I q)) = (false,0) := by
    apply Prod.ext
    · rfl
    · funext k; simp [angular, rotate]
  have hp : translation (singleEdge i (1:ZMod q)) (false,0) = (false,singleEdge i 1) := by
    simp [translation]
  have hm : translation (singleEdge i (-1:ZMod q)) (false,0) ≠ (false,singleEdge i 1) := by
    intro h
    have hv := congrArg (fun x : Carrier I q => x.2 i) h
    exact ZMod.neg_one_ne_one (by simpa [translation, singleEdge] using hv)
  have hr (a : ZMod q) : angular sigma (translation (singleEdge i a) (false,0)) ≠
      (false,singleEdge i (1:ZMod q)) := by
    intro h
    have hv := congrArg (fun x : Carrier I q => x.2 i) h
    simpa [angular, translation, rotate, singleEdge, hi] using hv
  have hrp : angular sigma (false,singleEdge i (1 : ZMod q)) ≠
      (false,singleEdge i (1 : ZMod q)) := by
    simpa only [hp] using hr 1
  rw [rotation_then_translation_entry, translation_then_rotation_entry, hz]
  simp [K, hp, hm, hr, hrp]

def P3 (sigma : I ≃ I) (i : I) : ℝ :=
  |(K (q:=q) sigma i false*K (q:=q) sigma i true) (false,0) (false,singleEdge i (1:ZMod q)) -
    (K (q:=q) sigma i true*K (q:=q) sigma i false) (false,0) (false,singleEdge i 1)|

theorem P3_eq_half (sigma : I ≃ I) (hs : Function.Involutive sigma)
    (i : I) (hq : 3 ≤ q) (hi : sigma i ≠ i) : P3 (q:=q) sigma i = (1/2:ℝ) := by
  rw [P3, commutator_entry sigma hs i hq hi]
  norm_num

theorem autonomous_EPR_zero (sigma : I ≃ I) (hs : Function.Involutive sigma) (i : I) :
    extendedEPR (μ (I:=I) (q:=q)) (chain (q:=q) sigma i) = 0 := by
  have hdb := (autonomous_reversible_stationary (q:=q) sigma hs i).2.2.2
  rw [extendedEPR_eq_ofReal μ (chain (q:=q) sigma i) (reciprocalSupport_of_detailedBalance _ _ hdb),
    finiteEPR_zero_of_detailedBalance _ _ hdb]
  simp

theorem autonomous_path_KL_zero (sigma : I ≃ I) (hs : Function.Involutive sigma)
    (i : I) (T : ℕ) : extendedPathKL (μ (I:=I) (q:=q)) (chain (q:=q) sigma i) T = 0 := by
  have hdb := (autonomous_reversible_stationary (q:=q) sigma hs i).2.2.2
  rw [extendedPathKL_eq_ofReal μ (chain (q:=q) sigma i) (reciprocalSupport_of_detailedBalance _ _ hdb),
    finitePathKL_zero_of_detailedBalance _ _ hdb]
  simp

/-- P3>0 and P6=0 for the SAME BMS angular/translation mechanism at its
actual stationary law, for every path horizon including zero. -/
theorem exact_protocol_separation (sigma : I ≃ I) (hs : Function.Involutive sigma)
    (i : I) (hq : 3 ≤ q) (hi : sigma i ≠ i) :
    0 < P3 (q:=q) sigma i ∧ extendedEPR (μ (I:=I) (q:=q)) (chain (q:=q) sigma i) = 0 ∧
      ∀ T, extendedPathKL μ (chain (q:=q) sigma i) T = 0 := by
  refine ⟨?_, autonomous_EPR_zero sigma hs i, autonomous_path_KL_zero sigma hs i⟩
  rw [P3_eq_half sigma hs i hq hi]
  norm_num

#print axioms phaseMove
#print axioms K
#print axioms phaseKernel_mechanism
#print axioms phaseMove_admitted
#print axioms phaseMove_current_trivial
#print axioms π
#print axioms s
#print axioms clock
#print axioms μ
#print axioms chain
#print axioms stochastic_K
#print axioms probability_π
#print axioms probability_s
#print axioms stochastic_clock
#print axioms edge_translation_reverse
#print axioms phase_detailed_balance
#print axioms clock_detailed_balance
#print axioms autonomous_reversible_stationary
#print axioms rotation_then_translation_entry
#print axioms translation_then_rotation_entry
#print axioms commutator_entry
#print axioms P3
#print axioms P3_eq_half
#print axioms autonomous_EPR_zero
#print axioms autonomous_path_KL_zero
#print axioms exact_protocol_separation

end SixBirdsBH.SoftHair.BMS.Protocol
