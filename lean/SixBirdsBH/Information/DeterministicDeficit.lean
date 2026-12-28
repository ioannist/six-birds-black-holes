import SixBirdsBH.Information.MarkovDecomposition

noncomputable section
open scoped BigOperators ENNReal

namespace SixBirdsBH.Information
variable {X Y Z : Type*} [Fintype X] [Fintype Y] [DecidableEq Y] [Fintype Z]

/-- Zero deficit is the supported Kemeny-Snell row-constancy condition. -/
theorem intrinsicDeficit_zero_iff_fiber_constant (μ : FiniteLaw X) (q : X → Y)
    (P : X → FiniteLaw Z) :
    intrinsicDeficit μ q P = 0 ↔
      ∀ x x', 0 < μ.mass x → 0 < μ.mass x' → q x = q x' → P x = P x' := by
  rw [intrinsicDeficit_zero_iff]
  constructor
  · intro h x x' hx hx' hq
    rw [h x hx, h x' hx', hq]
  · intro h x hx
    apply FiniteLaw.ext
    intro z
    have hy : (μ.push q).mass (q x) ≠ 0 :=
      ne_of_gt (lt_of_lt_of_le hx (μ.mass_le_push q x))
    have hmul : (μ.push q).mass (q x) * (μ.conditional q P (q x)).mass z =
        (μ.push q).mass (q x) * (P x).mass z := by
      rw [FiniteLaw.weighted_conditional]
      change (∑ i, if q i = q x then μ.mass i * (P i).mass z else 0) =
        (∑ i, if q i = q x then μ.mass i else 0) * (P x).mass z
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      split_ifs with hq
      · by_cases hi : μ.mass i = 0
        · simp [hi]
        · rw [h i x (lt_of_le_of_ne (μ.nonneg i) (Ne.symm hi)) hx hq]
      · simp
    exact (mul_left_cancel₀ hy hmul).symm

variable [DecidableEq Z]

theorem point_laws_equal_iff (a b : Z) :
    FiniteLaw.point a = FiniteLaw.point b ↔ a = b := by
  constructor
  · intro h
    by_contra hab
    have hm := congrArg (fun p : FiniteLaw Z => p.mass a) h
    simp [FiniteLaw.point, hab] at hm
  · rintro rfl
    rfl

/-- Intrinsic deficit is positive precisely when a supported predictive split
pair exists. No diary target or decoder claim is substituted for next readout. -/
theorem deterministic_deficit_pos_iff_split_pair (μ : FiniteLaw X) (q : X → Y)
    (next : X → Z) :
    0 < intrinsicDeficit μ q (fun x => FiniteLaw.point (next x)) ↔
      ∃ x x', 0 < μ.mass x ∧ 0 < μ.mass x' ∧ q x = q x' ∧ next x ≠ next x' := by
  rw [pos_iff_ne_zero]
  simp only [ne_eq, intrinsicDeficit_zero_iff_fiber_constant, point_laws_equal_iff,
    not_forall]
  tauto

def conditionalEntropy (μ : FiniteLaw X) (q : X → Y)
    (P : X → FiniteLaw Z) : ℝ :=
  ∑ y, (μ.push q).mass y * (μ.conditional q P y).entropy

theorem deterministic_weightedLog_entropy (μ : FiniteLaw X) (q : X → Y)
    (next : X → Z) :
    weightedLog μ (fun x => FiniteLaw.point (next x))
      (fun x => μ.conditional q (fun a => FiniteLaw.point (next a)) (q x)) =
      conditionalEntropy μ q (fun x => FiniteLaw.point (next x)) := by
  have h := conditional_expectation μ q (fun x => FiniteLaw.point (next x))
    (fun y z => -Real.log ((μ.conditional q (fun x => FiniteLaw.point (next x)) y).mass z))
  simpa [weightedLog, logSum, conditionalEntropy, FiniteLaw.entropy,
    FiniteLaw.point, mul_neg, Finset.sum_neg_distrib, one_div] using h

/-- Lemma 1 on actual finite laws: deterministic intrinsic deficit is the
conditional Shannon entropy, with natural logarithms and zero-mass rows. -/
theorem deterministic_deficit_eq_entropy (μ : FiniteLaw X) (q : X → Y)
    (next : X → Z) :
    intrinsicDeficit μ q (fun x => FiniteLaw.point (next x)) =
      ENNReal.ofReal (conditionalEntropy μ q (fun x => FiniteLaw.point (next x))) := by
  unfold intrinsicDeficit predictiveLoss
  rw [weightedKL_eq_ofReal μ _ _ (micro_supported_by_conditional μ q _),
    deterministic_weightedLog_entropy]

end SixBirdsBH.Information
