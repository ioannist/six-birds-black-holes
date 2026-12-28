import SixBirdsBH.Limits.Refinement.Law
import Mathlib.Algebra.BigOperators.Field

noncomputable section
open scoped BigOperators
namespace SixBirdsBH.Limits.Refinement

variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]

/-- Marginal constraints on primitive nonnegative weights. Readout returns are
proved later; they are not fields of this object. -/
structure Coupling (p : FiniteLaw A) (q : FiniteLaw B) where
  weight : A → B → ℝ
  nonneg : ∀ a b, 0 ≤ weight a b
  left_marginal : ∀ a, ∑ b, weight a b = p.mass a
  right_marginal : ∀ b, ∑ a, weight a b = q.mass b

namespace Coupling
variable {p : FiniteLaw A} {q : FiniteLaw B} {r : FiniteLaw C}

/-- The actual normalized joint law derived from the primitive weights. -/
def joint (c : Coupling p q) : FiniteLaw (A × B) where
  mass z := c.weight z.1 z.2
  nonneg z := c.nonneg z.1 z.2
  total := by
    rw [Fintype.sum_prod_type]
    simp_rw [c.left_marginal]
    exact p.total

theorem joint_push_left [DecidableEq A] (c : Coupling p q) :
    c.joint.push Prod.fst = p := by
  apply FiniteLaw.ext
  intro a
  change (∑ z : A × B, if z.1 = a then c.weight z.1 z.2 else 0) = p.mass a
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simpa using c.left_marginal a

theorem joint_push_right [DecidableEq B] (c : Coupling p q) :
    c.joint.push Prod.snd = q := by
  apply FiniteLaw.ext
  intro b
  change (∑ z : A × B, if z.2 = b then c.weight z.1 z.2 else 0) = q.mass b
  rw [Fintype.sum_prod_type]
  simpa using c.right_marginal b

theorem left_expect (c : Coupling p q) (X : A → ℝ) :
    expect c.joint (fun z => X z.1) = expect p X := by
  classical
  simpa only [joint_push_left, Function.comp_apply] using
    (expect_push c.joint Prod.fst X).symm

theorem right_expect (c : Coupling p q) (Y : B → ℝ) :
    expect c.joint (fun z => Y z.2) = expect q Y := by
  classical
  simpa only [joint_push_right, Function.comp_apply] using
    (expect_push c.joint Prod.snd Y).symm

theorem left_eventMass (c : Coupling p q) (P : A → Prop) :
    eventMass c.joint (fun z => P z.1) = eventMass p P := by
  classical
  simpa only [joint_push_left, Function.comp_apply] using
    (eventMass_push c.joint Prod.fst P).symm

theorem right_eventMass (c : Coupling p q) (P : B → Prop) :
    eventMass c.joint (fun z => P z.2) = eventMass q P := by
  classical
  simpa only [joint_push_right, Function.comp_apply] using
    (eventMass_push c.joint Prod.snd P).symm

/-- A map gives a coupling with its ACTUAL pushforward, including zero fibers. -/
def graph [DecidableEq B] (p : FiniteLaw A) (f : A → B) : Coupling p (p.push f) where
  weight a b := if f a = b then p.mass a else 0
  nonneg a b := by split_ifs; exact p.nonneg a; exact le_rfl
  left_marginal a := by simp
  right_marginal b := rfl

/-- Existence of an unrelated joint law does not identify either readout. -/
def independent (p : FiniteLaw A) (q : FiniteLaw B) : Coupling p q where
  weight a b := p.mass a * q.mass b
  nonneg a b := mul_nonneg (p.nonneg a) (q.nonneg b)
  left_marginal a := by rw [← Finset.mul_sum, q.total, mul_one]
  right_marginal b := by rw [← Finset.sum_mul, p.total, one_mul]

theorem left_zero (c : Coupling p q) (a : A) (ha : p.mass a = 0) (b : B) :
    c.weight a b = 0 := by
  have hle : c.weight a b ≤ ∑ z, c.weight a z :=
    Finset.single_le_sum (fun z _ => c.nonneg a z) (Finset.mem_univ b)
  rw [c.left_marginal, ha] at hle
  exact le_antisymm hle (c.nonneg a b)

theorem right_zero (c : Coupling p q) (b : B) (hb : q.mass b = 0) (a : A) :
    c.weight a b = 0 := by
  have hle : c.weight a b ≤ ∑ z, c.weight z b :=
    Finset.single_le_sum (fun z _ => c.nonneg z b) (Finset.mem_univ a)
  rw [c.right_marginal, hb] at hle
  exact le_antisymm hle (c.nonneg a b)

/-- Finite gluing uses a common actual middle law. Zero middle masses are
harmless: both adjacent fibers are proved zero, rather than normalized. -/
def bridgeWeight (c : Coupling p q) (d : Coupling q r) (a : A) (b : B) (z : C) : ℝ :=
  c.weight a b * d.weight b z / q.mass b

theorem bridge_nonneg (c : Coupling p q) (d : Coupling q r) (a : A) (b : B) (z : C) :
    0 ≤ bridgeWeight c d a b z :=
  div_nonneg (mul_nonneg (c.nonneg a b) (d.nonneg b z)) (q.nonneg b)

theorem bridge_sum_right (c : Coupling p q) (d : Coupling q r) (a : A) (b : B) :
    ∑ z, bridgeWeight c d a b z = c.weight a b := by
  unfold bridgeWeight
  rw [← Finset.sum_div, ← Finset.mul_sum, d.left_marginal]
  by_cases hb : q.mass b = 0
  · simp [hb, c.right_zero b hb a]
  · exact mul_div_cancel_right₀ _ hb

theorem bridge_sum_left (c : Coupling p q) (d : Coupling q r) (b : B) (z : C) :
    ∑ a, bridgeWeight c d a b z = d.weight b z := by
  unfold bridgeWeight
  rw [← Finset.sum_div, ← Finset.sum_mul, c.right_marginal]
  by_cases hb : q.mass b = 0
  · simp [hb, d.left_zero b hb z]
  · exact mul_div_cancel_left₀ _ hb

/-- A constructed endpoint coupling; its marginal return is derived by sums. -/
def comp (c : Coupling p q) (d : Coupling q r) : Coupling p r where
  weight a z := ∑ b, bridgeWeight c d a b z
  nonneg a z := Finset.sum_nonneg (fun b _ => bridge_nonneg c d a b z)
  left_marginal a := by
    rw [Finset.sum_comm]
    simp_rw [bridge_sum_right]
    exact c.left_marginal a
  right_marginal z := by
    rw [Finset.sum_comm]
    simp_rw [bridge_sum_left]
    exact d.right_marginal z

end Coupling
end SixBirdsBH.Limits.Refinement
