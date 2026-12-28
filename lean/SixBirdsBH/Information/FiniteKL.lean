import SixBirdsBH.Foundation.FiniteLaw
import Mathlib.InformationTheory.KullbackLeibler.KLFun

noncomputable section
open scoped BigOperators ENNReal

namespace SixBirdsBH.Information

/-- Nonnegative scalar f-divergence term. The affine correction cancels for
probability laws. It avoids incorrectly clipping negative individual log terms. -/
def klTerm (p q : ℝ) : ℝ≥0∞ :=
  if q = 0 then (if p = 0 then 0 else ∞)
  else ENNReal.ofReal (q * InformationTheory.klFun (p / q))

@[simp] theorem klTerm_zero_zero : klTerm 0 0 = 0 := by simp [klTerm]

theorem klTerm_zero_right {p : ℝ} (hp : p ≠ 0) : klTerm p 0 = ∞ := by
  simp [klTerm, hp]

theorem klTerm_self (p : ℝ) : klTerm p p = 0 := by
  by_cases h : p = 0
  · simp [h]
  · simp [klTerm, h, InformationTheory.klFun_one]

theorem klTerm_nonneg_real {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    0 ≤ q * InformationTheory.klFun (p / q) :=
  mul_nonneg hq (InformationTheory.klFun_nonneg (div_nonneg hp hq))

theorem klTerm_eq_zero_iff {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    klTerm p q = 0 ↔ p = q := by
  by_cases hq0 : q = 0
  · by_cases hp0 : p = 0 <;> simp [klTerm, hq0, hp0]
  · have hqpos : 0 < q := lt_of_le_of_ne hq (Ne.symm hq0)
    rw [klTerm, if_neg hq0, ENNReal.ofReal_eq_zero]
    constructor
    · intro h
      have hz : q * InformationTheory.klFun (p / q) = 0 :=
        le_antisymm h (klTerm_nonneg_real hp hq)
      have hfun : InformationTheory.klFun (p / q) = 0 :=
        (mul_eq_zero.mp hz).resolve_left hq0
      have hd : p / q = 1 :=
        (InformationTheory.klFun_eq_zero_iff (div_nonneg hp hq)).mp hfun
      exact (div_eq_one_iff_eq hq0).mp hd
    · intro h
      subst p
      simp [hq0, InformationTheory.klFun_one]

theorem klTerm_eq_top_iff {p q : ℝ} :
    klTerm p q = ∞ ↔ q = 0 ∧ p ≠ 0 := by
  by_cases hq : q = 0 <;> by_cases hp : p = 0 <;> simp [klTerm, hq, hp]

/-- Full finite KL, valued in extended nonnegative reals, with support loss
charged infinity. This is not a sum of clipped signed logarithm terms. -/
def kl {α : Type*} [Fintype α] (p q : FiniteLaw α) : ℝ≥0∞ :=
  ∑ x, klTerm (p.mass x) (q.mass x)

variable {α : Type*} [Fintype α]

@[simp] theorem kl_self (p : FiniteLaw α) : kl p p = 0 := by
  simp [kl, klTerm_self]

theorem kl_eq_zero_iff (p q : FiniteLaw α) : kl p q = 0 ↔ p = q := by
  rw [kl, Finset.sum_eq_zero_iff]
  constructor
  · intro h
    exact FiniteLaw.ext fun x => (klTerm_eq_zero_iff (p.nonneg x) (q.nonneg x)).mp
      (h x (Finset.mem_univ x))
  · intro h
    subst q
    intro x _
    exact klTerm_self _

theorem kl_eq_top_iff (p q : FiniteLaw α) :
    kl p q = ∞ ↔ ∃ x, 0 < p.mass x ∧ q.mass x = 0 := by
  simp only [kl, ENNReal.sum_eq_top, Finset.mem_univ, true_and, klTerm_eq_top_iff]
  constructor
  · rintro ⟨x, hxq, hxp⟩
    exact ⟨x, lt_of_le_of_ne (p.nonneg x) (Ne.symm hxp), hxq⟩
  · rintro ⟨x, hp, hq⟩
    exact ⟨x, hq, ne_of_gt hp⟩

/-- The actual scalar identity connecting the nonnegative f-divergence term
to the signed log formula, including a zero numerator. -/
theorem corrected_log_identity {p q : ℝ} (_hp : 0 ≤ p) (hq : 0 < q) :
    q * InformationTheory.klFun (p / q) = p * Real.log (p / q) + q - p := by
  unfold InformationTheory.klFun
  field_simp [ne_of_gt hq]

/-- Absolute continuity on the finite alphabet. -/
def SupportedBy (p q : FiniteLaw α) : Prop := ∀ x, q.mass x = 0 → p.mass x = 0

/-- Signed finite log sum. It represents KL only under `SupportedBy`; otherwise
the extended-real divergence is infinity, despite Real.log's value at zero. -/
def logSum (p q : FiniteLaw α) : ℝ :=
  ∑ x, p.mass x * Real.log (p.mass x / q.mass x)

theorem klTerm_eq_ofReal_corrected {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hs : q = 0 → p = 0) :
    klTerm p q = ENNReal.ofReal (p * Real.log (p / q) + q - p) := by
  by_cases hz : q = 0
  · simp [hz, hs hz]
  · rw [klTerm, if_neg hz, corrected_log_identity hp (lt_of_le_of_ne hq (Ne.symm hz))]

theorem corrected_nonneg {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hs : q = 0 → p = 0) : 0 ≤ p * Real.log (p / q) + q - p := by
  by_cases hz : q = 0
  · simp [hz, hs hz]
  · rw [← corrected_log_identity hp (lt_of_le_of_ne hq (Ne.symm hz))]
    exact klTerm_nonneg_real hp hq

theorem sum_corrected (p q : FiniteLaw α) :
    (∑ x, (p.mass x * Real.log (p.mass x / q.mass x) + q.mass x - p.mass x)) =
      logSum p q := by
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, p.total, q.total, logSum]
  ring

theorem logSum_nonneg_of_supported (p q : FiniteLaw α) (hs : SupportedBy p q) :
    0 ≤ logSum p q := by
  rw [← sum_corrected]
  exact Finset.sum_nonneg fun x _ => corrected_nonneg (p.nonneg x) (q.nonneg x) (hs x)

/-- Exact return to the ordinary finite KL formula, including zero numerator
entries and zero/zero entries. No positive-kernel assumption is needed. -/
theorem kl_eq_ofReal_logSum (p q : FiniteLaw α) (hs : SupportedBy p q) :
    kl p q = ENNReal.ofReal (logSum p q) := by
  unfold kl
  simp_rw [klTerm_eq_ofReal_corrected (p.nonneg _) (q.nonneg _) (hs _)]
  rw [← ENNReal.ofReal_sum_of_nonneg
    (fun x _ => corrected_nonneg (p.nonneg x) (q.nonneg x) (hs x)), sum_corrected]

theorem kl_ne_top_iff (p q : FiniteLaw α) : kl p q ≠ ∞ ↔ SupportedBy p q := by
  simp only [ne_eq, kl_eq_top_iff, SupportedBy, not_exists, not_and]
  constructor
  · intro h x hq
    by_contra hp
    exact h x (lt_of_le_of_ne (p.nonneg x) (Ne.symm hp)) hq
  · intro h x hp hq
    exact (ne_of_gt hp) (h x hq)

theorem kl_toReal_of_supported (p q : FiniteLaw α) (hs : SupportedBy p q) :
    (kl p q).toReal = logSum p q := by
  rw [kl_eq_ofReal_logSum p q hs, ENNReal.toReal_ofReal (logSum_nonneg_of_supported p q hs)]

theorem kl_point_of_pos [DecidableEq α] (a : α) (q : FiniteLaw α)
    (hq : 0 < q.mass a) :
    kl (FiniteLaw.point a) q = ENNReal.ofReal (-Real.log (q.mass a)) := by
  have hs : SupportedBy (FiniteLaw.point a) q := by
    intro x hx
    by_cases hxa : x = a
    · subst x
      exact False.elim ((ne_of_gt hq) hx)
    · simp [FiniteLaw.point, hxa]
  rw [kl_eq_ofReal_logSum _ _ hs]
  simp [logSum, FiniteLaw.point, Real.log_inv, one_div]

end SixBirdsBH.Information
