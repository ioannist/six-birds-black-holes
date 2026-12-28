import SixBirdsBH.Replica.Gravitational.WallDriftTerms

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.WallInverse
open Filter MeasureTheory MeasureTheory.Measure Set Real
open scoped ENNReal Topology Interval
set_option maxHeartbeats 650000

open BohrThermalEmissionContinuumReturn BohrBeyEquilibrium
variable {lam : ℝ} {f g : ℝ → ℝ}

open BohrSpectralQuantiles
variable {D : ℕ} {a b C K : ℝ} (hl : 0 < lam) (hd : 0 < D)

variable {X : Fin D → ℝ}

variable {V v : ℝ → ℝ}

open BohrBeyRigidity

variable (bey : BeyTheorem24)


variable {b₀ : ℝ} (hb₀ : 0 < b₀) (m : ℕ)

variable {P Q : ℕ → ℝ} {R : ℝ}

open Polynomial.Chebyshev

variable {U : ℕ → ℝ} (hU : control lam b₀ U) (n : ℕ) {x : ℝ} (hx : |x| ≤ bohrRawRadius lam)


def weightedTerm (μ : Measure ℝ) (F G : ℕ → ℝ → ℝ) (m n : ℕ) :=
  ∫ x, F m x * G n x ∂μ

def weightedSum (μ : Measure ℝ) (F G : ℕ → ℝ → ℝ) (m : ℕ) :=
  ∑' n, weightedTerm μ F G m n

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {F G : ℕ → ℝ → ℝ}
  (hF : familyGrowth a F) (hFc : ∀ m, Continuous (F m)) (hG : ∀ n, Measurable (G n))
  (hμ : ∀ᵐ x ∂μ, |x| ≤ a) (hs : Summable U) (hu : ∀ n x, |x| ≤ a → |G n x| ≤ U n)

include hF hFc hG hμ hs hu in
theorem weighted_growth :
    safeGrowth (weightedSum μ F G) ∧
    (∀ m n, Integrable (fun x => F m x * G n x) μ) ∧
    ∀ m, Summable (weightedTerm μ F G m) := by
  obtain ⟨P,hP,hp⟩ := hF
  have ha (m n : ℕ) : ∀ᵐ x ∂μ, ‖F m x * G n x‖ ≤ P m * U n := by
    refine hμ.mono fun x hx => ?_
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul (hp m x hx) (hu n x hx) (abs_nonneg _) ((abs_nonneg _).trans (hp m x hx))
  have hb (m n : ℕ) : ‖weightedTerm μ F G m n‖ ≤ P m * U n :=
    (norm_integral_le_of_norm_le_const (ha m n)).trans_eq (by rw [probReal_univ,mul_one])
  have hc (m : ℕ) := Summable.of_norm_bounded (hs.mul_left (P m)) (hb m)
  refine ⟨(hP.mul (growth_const (∑' n, U n))).dominate ?_,?_,hc⟩
  · intro j
    rw [weightedSum,←Real.norm_eq_abs]
    refine (norm_tsum_le_tsum_norm (hc j).norm).trans
      (((hc j).norm.tsum_le_tsum (hb j) (hs.mul_left _)).trans ?_)
    rw [tsum_mul_left]
    exact le_abs_self _
  · intro j i
    exact (integrable_const _).mono' (((hFc j).measurable.mul (hG i)).aestronglyMeasurable) (ha j i)

#print axioms weightedTerm
#print axioms weightedSum
#print axioms weighted_growth
end SixBirdsBH.Replica.Gravitational.WallInverse
