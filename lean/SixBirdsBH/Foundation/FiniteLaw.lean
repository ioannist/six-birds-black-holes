import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.ENNReal.BigOperators

noncomputable section
open scoped BigOperators

namespace SixBirdsBH

/-- A finite probability law, including zero-mass states. -/
structure FiniteLaw (α : Type*) [Fintype α] where
  mass : α → ℝ
  nonneg : ∀ x, 0 ≤ mass x
  total : ∑ x, mass x = 1

namespace FiniteLaw
variable {α : Type*} [Fintype α]

@[ext] theorem ext {p q : FiniteLaw α} (h : ∀ x, p.mass x = q.mass x) : p = q := by
  cases p with
  | mk pm pn pt =>
    cases q with
    | mk qm qn qt =>
      have hm : pm = qm := funext h
      cases hm
      rfl

theorem mass_le_one (p : FiniteLaw α) (x : α) : p.mass x ≤ 1 := by
  rw [← p.total]
  exact Finset.single_le_sum (fun y _ => p.nonneg y) (Finset.mem_univ x)

def point [DecidableEq α] (a : α) : FiniteLaw α where
  mass x := if x = a then 1 else 0
  nonneg _ := by split <;> norm_num
  total := by simp

/-- Nats. Circuit entropy in bits divides this quantity by `log 2`. -/
def entropy (p : FiniteLaw α) : ℝ := -∑ x, p.mass x * Real.log (p.mass x)

@[simp] theorem entropy_point [DecidableEq α] (a : α) : (point a).entropy = 0 := by
  simp [entropy, point]

def push {β : Type*} [Fintype β] [DecidableEq β] (p : FiniteLaw α) (f : α → β) :
    FiniteLaw β where
  mass y := ∑ x, if f x = y then p.mass x else 0
  nonneg _ := Finset.sum_nonneg fun x _ => by split; exact p.nonneg x; exact le_rfl
  total := by rw [Finset.sum_comm]; simpa using p.total

def mixture {β : Type*} [Fintype β] (p : FiniteLaw α) (rows : α → FiniteLaw β) :
    FiniteLaw β where
  mass z := ∑ x, p.mass x * (rows x).mass z
  nonneg _ := Finset.sum_nonneg fun x _ => mul_nonneg (p.nonneg x) ((rows x).nonneg _)
  total := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, (rows _).total, mul_one]
    exact p.total

theorem mass_le_push {β : Type*} [Fintype β] [DecidableEq β]
    (p : FiniteLaw α) (f : α → β) (x : α) : p.mass x ≤ (p.push f).mass (f x) := by
  change p.mass x ≤ ∑ a, if f a = f x then p.mass a else 0
  calc
    p.mass x = (if f x = f x then p.mass x else 0) := by simp
    _ ≤ _ := Finset.single_le_sum (f := fun a : α => if f a = f x then p.mass a else 0)
      (fun a _ => by dsimp only; split; exact p.nonneg a; exact le_rfl) (Finset.mem_univ x)

/-- Constructed finite Bayes law. Unsupported observations use the original
law as an arbitrary total row; no conclusion charges that row. -/
def posterior {β : Type*} [Fintype β] [DecidableEq β]
    (p : FiniteLaw α) (f : α → β) (y : β) : FiniteLaw α :=
  if h : (p.push f).mass y = 0 then p else
  { mass := fun x => (if f x = y then p.mass x else 0) / (p.push f).mass y
    nonneg := fun x => div_nonneg (by split; exact p.nonneg x; exact le_rfl) ((p.push f).nonneg y)
    total := by
      simp_rw [div_eq_mul_inv]
      rw [← Finset.sum_mul]
      change (p.push f).mass y * ((p.push f).mass y)⁻¹ = 1
      exact mul_inv_cancel₀ h }

def conditional {β γ : Type*} [Fintype β] [DecidableEq β] [Fintype γ]
    (p : FiniteLaw α) (f : α → β) (rows : α → FiniteLaw γ) (y : β) : FiniteLaw γ :=
  (p.posterior f y).mixture rows

/-- Finite disintegration is derived from the actual sums, not carried as a
field of an abstract profile. Zero-weight rows are included in the equality. -/
theorem weighted_conditional {β γ : Type*} [Fintype β] [DecidableEq β] [Fintype γ]
    (p : FiniteLaw α) (f : α → β) (rows : α → FiniteLaw γ) (y : β) (z : γ) :
    (p.push f).mass y * (p.conditional f rows y).mass z =
      ∑ x, if f x = y then p.mass x * (rows x).mass z else 0 := by
  by_cases hy : (p.push f).mass y = 0
  · rw [hy, zero_mul]
    symm
    apply Finset.sum_eq_zero
    intro x _
    split_ifs with hx
    · have hle := p.mass_le_push f x
      rw [hx, hy] at hle
      have hz : p.mass x = 0 := le_antisymm hle (p.nonneg x)
      simp [hz]
    · rfl
  · unfold conditional mixture posterior
    simp only [dif_neg hy]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    split_ifs with hx
    · field_simp
    · simp

end FiniteLaw
end SixBirdsBH
