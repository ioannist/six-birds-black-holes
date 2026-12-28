import SixBirdsBH.Foundation.FiniteLaw
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Finite probability returns for actual refinement maps. No limit or
identification of a changed ensemble with an original ensemble is assumed. -/
noncomputable section
open scoped BigOperators
namespace SixBirdsBH.Limits.Refinement

variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]

def expect (p : FiniteLaw A) (X : A → ℝ) : ℝ := ∑ a, p.mass a * X a

def eventMass (p : FiniteLaw A) (P : A → Prop) : ℝ := by
  classical
  exact ∑ a, if P a then p.mass a else 0

def eventIndicator (P : A → Prop) (a : A) : ℝ := by
  classical
  exact if P a then 1 else 0

theorem expect_const (p : FiniteLaw A) (r : ℝ) : expect p (fun _ => r) = r := by
  simp only [expect, ← Finset.sum_mul, p.total, one_mul]

theorem expect_sub (p : FiniteLaw A) (X Y : A → ℝ) :
    expect p (fun a => X a - Y a) = expect p X - expect p Y := by
  simp only [expect, mul_sub, Finset.sum_sub_distrib]

theorem expect_mono (p : FiniteLaw A) {X Y : A → ℝ}
    (h : ∀ a, X a ≤ Y a) : expect p X ≤ expect p Y := by
  exact Finset.sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left (h a) (p.nonneg a))

theorem abs_expect_le (p : FiniteLaw A) (X : A → ℝ) :
    |expect p X| ≤ expect p (fun a => |X a|) := by
  calc
    |expect p X| ≤ ∑ a, |p.mass a * X a| := Finset.abs_sum_le_sum_abs _ _
    _ = expect p (fun a => |X a|) := by
      simp only [abs_mul, abs_of_nonneg (p.nonneg _), expect]

theorem push_id [DecidableEq A] (p : FiniteLaw A) : p.push id = p := by
  apply FiniteLaw.ext
  intro a
  simp [FiniteLaw.push]

theorem push_comp [DecidableEq B] [DecidableEq C]
    (p : FiniteLaw A) (f : A → B) (g : B → C) :
    (p.push f).push g = p.push (g ∘ f) := by
  apply FiniteLaw.ext
  intro c
  change (∑ b, if g b = c then ∑ a, if f a = b then p.mass a else 0 else 0) =
    ∑ a, if g (f a) = c then p.mass a else 0
  calc
    _ = ∑ b, ∑ a, if f a = b then (if g b = c then p.mass a else 0) else 0 := by
      apply Finset.sum_congr rfl
      intro b _
      by_cases h : g b = c <;> simp [h]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      simp

/-- The expectation is returned through the actual map, not a supplied mean. -/
theorem expect_push [DecidableEq B] (p : FiniteLaw A) (f : A → B) (X : B → ℝ) :
    expect (p.push f) X = expect p (X ∘ f) := by
  classical
  change (∑ b, (∑ a, if f a = b then p.mass a else 0) * X b) = _
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  simp [ite_mul, Function.comp_apply]

theorem eventMass_eq_expect (p : FiniteLaw A) (P : A → Prop) :
    eventMass p P = expect p (eventIndicator P) := by
  classical
  unfold eventMass expect eventIndicator
  apply Finset.sum_congr rfl
  intro a _
  split_ifs <;> simp

theorem eventMass_nonneg (p : FiniteLaw A) (P : A → Prop) : 0 ≤ eventMass p P := by
  classical
  unfold eventMass
  exact Finset.sum_nonneg (fun a _ => by split_ifs; exact p.nonneg a; exact le_rfl)

theorem eventMass_mono (p : FiniteLaw A) {P Q : A → Prop}
    (h : ∀ a, P a → Q a) : eventMass p P ≤ eventMass p Q := by
  classical
  unfold eventMass
  apply Finset.sum_le_sum
  intro a _
  by_cases hp : P a
  · simp [hp, h a hp]
  · by_cases hq : Q a <;> simp [hp, hq, p.nonneg a]

theorem eventMass_push [DecidableEq B] (p : FiniteLaw A) (f : A → B) (P : B → Prop) :
    eventMass (p.push f) P = eventMass p (P ∘ f) := by
  classical
  rw [eventMass_eq_expect, expect_push, eventMass_eq_expect]
  rfl

theorem eventMass_zero_iff (p : FiniteLaw A) (P : A → Prop) :
    eventMass p P = 0 ↔ ∀ a, 0 < p.mass a → ¬ P a := by
  classical
  constructor
  · intro hz a ha hp
    have hle : p.mass a ≤ eventMass p P := by
      unfold eventMass
      calc
        p.mass a = (if P a then p.mass a else 0) := by simp [hp]
        _ ≤ _ := Finset.single_le_sum (f := fun b : A => if P b then p.mass b else 0)
          (fun b _ => by dsimp only; split_ifs; exact p.nonneg b; exact le_rfl) (Finset.mem_univ a)
    rw [hz] at hle
    exact (not_lt_of_ge hle) ha
  · intro h
    unfold eventMass
    apply Finset.sum_eq_zero
    intro a _
    by_cases hp : P a
    · have hn : ¬ 0 < p.mass a := fun ha => h a ha hp
      have hm : p.mass a = 0 := le_antisymm (le_of_not_gt hn) (p.nonneg a)
      simp [hp, hm]
    · simp [hp]

/-- Zero-mass fibers are never promoted to supported targets. -/
theorem support_push [DecidableEq B] (p : FiniteLaw A) (f : A → B) (b : B) :
    0 < (p.push f).mass b ↔ ∃ a, 0 < p.mass a ∧ f a = b := by
  classical
  constructor
  · intro hb
    by_contra h
    have hz : (p.push f).mass b = 0 := by
      change (∑ a, if f a = b then p.mass a else 0) = 0
      apply Finset.sum_eq_zero
      intro a _
      by_cases hab : f a = b
      · have hn : ¬ 0 < p.mass a := fun ha => h ⟨a, ha, hab⟩
        have hm := le_antisymm (le_of_not_gt hn) (p.nonneg a)
        simp [hab, hm]
      · simp [hab]
    exact (ne_of_gt hb) hz
  · rintro ⟨a, ha, rfl⟩
    exact lt_of_lt_of_le ha (p.mass_le_push f a)

end SixBirdsBH.Limits.Refinement
