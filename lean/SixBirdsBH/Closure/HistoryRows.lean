import SixBirdsBH.Foundation.FiniteLaw
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Actual finite history disintegration through retained prefixes. Rows are
conditioned on WHOLE prefixes, not only current macro observations. The actual
full history law supplies the rows; no autonomy, Markov or desired path-law
premise is used. Null rows retain the existing original-prior fallback and
have zero exposure in every earned weighted/chain return. -/
noncomputable section
open scoped BigOperators

namespace SixBirdsBH.Closure.HistoryRows

attribute [local instance] Classical.propDecidable

variable {H : Type*} [Fintype H]
  {Prefix : ℕ → Type*} [∀ t, Fintype (Prefix t)] [∀ t, DecidableEq (Prefix t)]

variable (mu : FiniteLaw H) (project : ∀ t, H → Prefix t)

def prefixLaw (t : ℕ) : FiniteLaw (Prefix t) := mu.push (project t)

/-- Total conditional next-prefix law, built from the actual full-history
law. On a null prefix the posterior is the original prior. -/
def row (t : ℕ) (x : Prefix t) : FiniteLaw (Prefix (t+1)) :=
  mu.conditional (project t) (fun h => FiniteLaw.point (project (t+1) h)) x

theorem row_stochastic (t : ℕ) (x : Prefix t) :
    (∀ y, 0 ≤ (row mu project t x).mass y) ∧
      (∑ y, (row mu project t x).mass y) = 1 :=
  ⟨(row mu project t x).nonneg, (row mu project t x).total⟩

theorem row_null (t : ℕ) (x : Prefix t) (hx : (prefixLaw mu project t).mass x = 0) :
    row mu project t x = prefixLaw mu project (t+1) := by
  change (mu.push (project t)).mass x = 0 at hx
  have hpost : mu.posterior (project t) x=mu := by
    simp only [FiniteLaw.posterior,dif_pos hx]
  change (mu.posterior (project t) x).mixture
    (fun h => FiniteLaw.point (project (t+1) h))=mu.push (project (t+1))
  rw [hpost]
  apply FiniteLaw.ext
  intro y
  change (∑ h,mu.mass h*(if y=project (t+1) h then 1 else 0))=
    ∑ h,if project (t+1) h=y then mu.mass h else 0
  apply Finset.sum_congr rfl
  intro h _
  by_cases he : project (t+1) h=y
  · simp [he]
  · simp [he,Ne.symm he]

/-- Actual adjacent-prefix JOINT mass, including null current rows. This is
finite disintegration, not a supplied transition/product-law field. -/
theorem prefix_joint_mass (t : ℕ) (x : Prefix t) (y : Prefix (t+1)) :
    (mu.push (fun h => (project t h, project (t+1) h))).mass (x,y) =
      (prefixLaw mu project t).mass x*(row mu project t x).mass y := by
  symm
  change (mu.push (project t)).mass x*
    (mu.conditional (project t) (fun h => FiniteLaw.point (project (t+1) h)) x).mass y = _
  rw [mu.weighted_conditional]
  change (∑ h, if project t h=x then
    mu.mass h*(FiniteLaw.point (project (t+1) h)).mass y else 0) =
      ∑ h, if (project t h,project (t+1) h)=(x,y) then mu.mass h else 0
  apply Finset.sum_congr rfl
  intro h _
  by_cases hx : project t h=x
  · by_cases hy : project (t+1) h=y
    · simp [FiniteLaw.point,hx,hy]
    · simp [FiniteLaw.point,hx,hy,Ne.symm hy]
  · simp [FiniteLaw.point,hx,Ne.symm hx,Prod.mk.injEq]

variable (truncate : ∀ t, Prefix (t+1) → Prefix t)
  (coherent : ∀ t h, project t h = truncate t (project (t+1) h))

include coherent in
/-- Whole-prefix retention gives the exact compatible-prefix propagation
identity. Incompatible transitions have zero weighted mass, even when a null
row's total fallback itself assigns them positive probability. -/
theorem weighted_row (t : ℕ) (x : Prefix t) (y : Prefix (t+1)) :
    (prefixLaw mu project t).mass x*(row mu project t x).mass y =
      if truncate t y=x then (prefixLaw mu project (t+1)).mass y else 0 := by
  rw [← prefix_joint_mass]
  change (∑ h, if (project t h,project (t+1) h)=(x,y) then mu.mass h else 0) = _
  have he (h : H) :
      (if (project t h,project (t+1) h)=(x,y) then mu.mass h else 0) =
        if truncate t y=x then (if project (t+1) h=y then mu.mass h else 0) else 0 := by
    by_cases hy : project (t+1) h=y
    · have hx : project t h=truncate t y :=
        (coherent t h).trans (congrArg (truncate t) hy)
      simp [hy, hx]
    · simp [hy,Ne.symm hy]
  simp_rw [he]
  by_cases hx : truncate t y=x <;> simp [hx, prefixLaw, FiniteLaw.push]

/-- Product of the actually constructed history-conditioned entries along
the complete prefixes of h. It is not iteration of a current macro table. -/
def chainWeight (h : H) (n : ℕ) : ℝ :=
  ∏ t ∈ Finset.range n, (row mu project t (project t h)).mass (project (t+1) h)

include truncate coherent in
/-- The initial empty prefix is constant; prefix retention then earns every
finite prefix mass by induction, without division or positive-history input. -/
theorem chain_prefix_mass
    (initial_constant : ∀ a b, project 0 a = project 0 b) (h : H) (n : ℕ) :
    (prefixLaw mu project n).mass (project n h) = chainWeight mu project h n := by
  induction n with
  | zero =>
    change (∑ a, if project 0 a=project 0 h then mu.mass a else 0) = _
    have he (a : H) : (if project 0 a=project 0 h then mu.mass a else 0) = mu.mass a :=
      if_pos (initial_constant a h)
    simp_rw [he]
    simpa [chainWeight] using mu.total
  | succ n ih =>
    have he := weighted_row mu project truncate coherent n (project n h) (project (n+1) h)
    rw [if_pos (coherent n h).symm] at he
    rw [← he, ih]
    simp only [chainWeight, Finset.prod_range_succ]

include truncate coherent in
/-- A faithful final prefix returns the ACTUAL full history mass, for every
history including zero-mass histories and every null intermediate prefix. -/
theorem chain_return
    (initial_constant : ∀ a b, project 0 a = project 0 b)
    (T : ℕ) (final_faithful : Function.Injective (project T)) (h : H) :
    chainWeight mu project h T = mu.mass h := by
  rw [← chain_prefix_mass mu project truncate coherent initial_constant h T]
  simp [prefixLaw, FiniteLaw.push, final_faithful.eq_iff]

/-- Normalization is earned from the full history return; no desired chain
law is installed in the row definition or supplied as a record field. -/
def chainLaw
    (initial_constant : ∀ a b, project 0 a = project 0 b)
    (T : ℕ) (final_faithful : Function.Injective (project T)) : FiniteLaw H where
  mass h := chainWeight mu project h T
  nonneg h := Finset.prod_nonneg (fun t _ => (row mu project t (project t h)).nonneg _)
  total := by
    simp_rw [chain_return mu project truncate coherent initial_constant T final_faithful]
    exact mu.total

theorem chainLaw_eq
    (initial_constant : ∀ a b, project 0 a = project 0 b)
    (T : ℕ) (final_faithful : Function.Injective (project T)) :
    chainLaw mu project truncate coherent initial_constant T final_faithful = mu := by
  apply FiniteLaw.ext
  intro h
  exact chain_return mu project truncate coherent initial_constant T final_faithful h

#print axioms prefixLaw
#print axioms row
#print axioms row_stochastic
#print axioms row_null
#print axioms prefix_joint_mass
#print axioms weighted_row
#print axioms chainWeight
#print axioms chain_prefix_mass
#print axioms chain_return
#print axioms chainLaw
#print axioms chainLaw_eq

end SixBirdsBH.Closure.HistoryRows
