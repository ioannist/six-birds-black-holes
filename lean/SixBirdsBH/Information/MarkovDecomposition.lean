import SixBirdsBH.Information.WeightedKL

noncomputable section
open scoped BigOperators ENNReal

namespace SixBirdsBH.Information
variable {X Y Z : Type*} [Fintype X] [Fintype Y] [DecidableEq Y] [Fintype Z]

def predictiveLoss (μ : FiniteLaw X) (q : X → Y)
    (P : X → FiniteLaw Z) (K : Y → FiniteLaw Z) : ℝ≥0∞ :=
  weightedKL μ P (fun x => K (q x))

/-- Conditional information from the primitive source law, micro-future laws
and current observation. Its conditional rows are constructed finite laws. -/
def intrinsicDeficit (μ : FiniteLaw X) (q : X → Y)
    (P : X → FiniteLaw Z) : ℝ≥0∞ :=
  predictiveLoss μ q P (μ.conditional q P)

def misspecification (μ : FiniteLaw X) (q : X → Y)
    (P : X → FiniteLaw Z) (K : Y → FiniteLaw Z) : ℝ≥0∞ :=
  weightedKL (μ.push q) (μ.conditional q P) K

theorem intrinsicDeficit_ne_top (μ : FiniteLaw X) (q : X → Y)
    (P : X → FiniteLaw Z) : intrinsicDeficit μ q P ≠ ∞ :=
  (weightedKL_ne_top_iff _ _ _).mpr (micro_supported_by_conditional μ q P)

theorem weighted_log_row_split (μ : FiniteLaw X) (q : X → Y)
    (P : X → FiniteLaw Z) (K : Y → FiniteLaw Z)
    (hs : ∀ x, 0 < μ.mass x → SupportedBy (P x) (K (q x))) (x : X) :
    μ.mass x * logSum (P x) (K (q x)) =
      μ.mass x * logSum (P x) (μ.conditional q P (q x)) +
        μ.mass x * ∑ z, (P x).mass z *
          Real.log ((μ.conditional q P (q x)).mass z / (K (q x)).mass z) := by
  by_cases hx : μ.mass x = 0
  · simp [hx]
  · have hxpos := lt_of_le_of_ne (μ.nonneg x) (Ne.symm hx)
    unfold logSum
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro z _
    by_cases hp : (P x).mass z = 0
    · simp [hp]
    · have hc : (μ.conditional q P (q x)).mass z ≠ 0 :=
        ne_of_gt (conditional_pos_of_micro_pos μ q P x z hxpos
          (lt_of_le_of_ne ((P x).nonneg z) (Ne.symm hp)))
      have hk : (K (q x)).mass z ≠ 0 := fun h => hp (hs x hxpos z h)
      rw [Real.log_div hp hk, Real.log_div hp hc, Real.log_div hc hk]
      ring

theorem weightedLog_decomposition (μ : FiniteLaw X) (q : X → Y)
    (P : X → FiniteLaw Z) (K : Y → FiniteLaw Z)
    (hs : ∀ x, 0 < μ.mass x → SupportedBy (P x) (K (q x))) :
    weightedLog μ P (fun x => K (q x)) =
      weightedLog μ P (fun x => μ.conditional q P (q x)) +
        weightedLog (μ.push q) (μ.conditional q P) K := by
  unfold weightedLog
  calc
    _ = ∑ x, (μ.mass x * logSum (P x) (μ.conditional q P (q x)) +
        μ.mass x * ∑ z, (P x).mass z *
          Real.log ((μ.conditional q P (q x)).mass z / (K (q x)).mass z)) := by
      apply Finset.sum_congr rfl
      intro x _
      exact weighted_log_row_split μ q P K hs x
    _ = _ := by
      rw [Finset.sum_add_distrib, conditional_expectation μ q P
        (fun y z => Real.log ((μ.conditional q P y).mass z / (K y).mass z))]
      rfl

/-- The full finite predictive KL decomposition, in extended nonnegative
reals. Zeros, unsupported rows and infinite misspecification are admitted.
No conditional-expectation or logarithm law is assumed as a record field. -/
theorem markov_kl_decomposition (μ : FiniteLaw X) (q : X → Y)
    (P : X → FiniteLaw Z) (K : Y → FiniteLaw Z) :
    predictiveLoss μ q P K = intrinsicDeficit μ q P + misspecification μ q P K := by
  unfold predictiveLoss intrinsicDeficit misspecification
  change weightedKL μ P (fun x => K (q x)) =
    weightedKL μ P (fun x => μ.conditional q P (q x)) +
      weightedKL (μ.push q) (μ.conditional q P) K
  by_cases hs : ∀ x, 0 < μ.mass x → SupportedBy (P x) (K (q x))
  · have hc := micro_supported_by_conditional μ q P
    have hk := conditional_supported_by_kernel μ q P K hs
    rw [weightedKL_eq_ofReal μ P _ hs, weightedKL_eq_ofReal μ P _ hc,
      weightedKL_eq_ofReal (μ.push q) _ K hk, weightedLog_decomposition μ q P K hs,
      ENNReal.ofReal_add (weightedLog_nonneg μ P _ hc)
        (weightedLog_nonneg (μ.push q) _ K hk)]
  · have hloss : weightedKL μ P (fun x => K (q x)) = ∞ := by
      by_contra h
      exact hs ((weightedKL_ne_top_iff _ _ _).mp h)
    have hmis : weightedKL (μ.push q) (μ.conditional q P) K = ∞ := by
      by_contra h
      exact hs ((micro_supported_by_kernel_iff μ q P K).mpr
        ((weightedKL_ne_top_iff _ _ _).mp h))
    rw [hloss, hmis, add_top]

@[simp] theorem misspecification_true (μ : FiniteLaw X) (q : X → Y)
    (P : X → FiniteLaw Z) : misspecification μ q P (μ.conditional q P) = 0 := by
  simp [misspecification, weightedKL]

theorem true_kernel_attains (μ : FiniteLaw X) (q : X → Y)
    (P : X → FiniteLaw Z) :
    predictiveLoss μ q P (μ.conditional q P) = intrinsicDeficit μ q P := rfl

theorem intrinsicDeficit_le_loss (μ : FiniteLaw X) (q : X → Y)
    (P : X → FiniteLaw Z) (K : Y → FiniteLaw Z) :
    intrinsicDeficit μ q P ≤ predictiveLoss μ q P K := by
  rw [markov_kl_decomposition]
  exact le_add_of_nonneg_right (zero_le _)

/-- Optimal kernels are unique exactly on positive-current-mass rows. -/
theorem loss_eq_minimum_iff (μ : FiniteLaw X) (q : X → Y)
    (P : X → FiniteLaw Z) (K : Y → FiniteLaw Z) :
    predictiveLoss μ q P K = intrinsicDeficit μ q P ↔
      ∀ y, 0 < (μ.push q).mass y → μ.conditional q P y = K y := by
  rw [markov_kl_decomposition]
  have hc := intrinsicDeficit_ne_top μ q P
  have hzero : intrinsicDeficit μ q P + misspecification μ q P K = intrinsicDeficit μ q P ↔
      misspecification μ q P K = 0 := by
    conv_lhs => rhs; rw [← add_zero (intrinsicDeficit μ q P)]
    exact ENNReal.add_right_inj hc
  rw [hzero]
  exact weightedKL_eq_zero_iff _ _ _

theorem intrinsicDeficit_zero_iff (μ : FiniteLaw X) (q : X → Y)
    (P : X → FiniteLaw Z) :
    intrinsicDeficit μ q P = 0 ↔
      ∀ x, 0 < μ.mass x → P x = μ.conditional q P (q x) :=
  weightedKL_eq_zero_iff _ _ _

end SixBirdsBH.Information
