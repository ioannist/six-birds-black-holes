import SixBirdsBH.Replica.Gravitational.WallMehlerEquality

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

variable {q d R u x y L : ℝ} {z : Plane}

variable (p : Tags) (hΦ : 0 < p.Φ) (hΩ : 0 < p.Ω)
  (h₁ : ContDiff ℝ 2 p.χ₁) (h₂ : ContDiff ℝ 2 p.χ₂)
  {χ : ℝ → ℝ}

def oneTag (lam : ℝ) (X : Fin D → ℝ) :=
  ((D:ℝ)⁻¹ * ∑ j, ∑ i, thermal p lam (X i) * weightTag p lam p.χ₁ (X i) (X j)) /
    ∑ i, thermal p lam (X i)

def twoTags (lam : ℝ) (X : Fin D → ℝ) :=
  ((D:ℝ)⁻¹^2 * ∑ j, ∑ i, ∑ k, thermal p lam (X i) * weightTag p lam p.χ₁ (X i) (X j) *
    weightTag p lam p.χ₂ (X j) (X k)) / ∑ i, thermal p lam (X i)

theorem one_sum (hD : 0 < D) (lam : ℝ) (X : Fin D → ℝ) :
    observed X (incoming p lam) (fun _ _ => 1) (thermal p lam) = oneTag p lam X := by
  have hn : (D:ℝ) ≠ 0 := by positivity
  simp only [observed,shared,sample,insideRow,incoming,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,mul_one,inv_mul_cancel₀ hn,←Finset.mul_sum,oneTag]
  exact mul_div_mul_left _ _ (inv_ne_zero hn)

theorem two_sum (hD : 0 < D) (lam : ℝ) (X : Fin D → ℝ) :
    observed X (incoming p lam) (outgoing p lam) (thermal p lam) = twoTags p lam X := by
  have hn : (D:ℝ) ≠ 0 := by positivity
  have he (j : Fin D) : insideRow X (incoming p lam) (X j) * insideRow X (outgoing p lam) (X j) =
      (D:ℝ)⁻¹^2 * (∑ i, ∑ k, incoming p lam (X j) (X i) * outgoing p lam (X j) (X k)) := by
    simp only [insideRow,sample,←Finset.mul_sum,←Finset.sum_mul]
    ring
  simp only [observed,shared,sample,he,←Finset.mul_sum,incoming,outgoing,twoTags]
  exact mul_div_mul_left _ _ (inv_ne_zero hn)

#print axioms oneTag
#print axioms twoTags
#print axioms one_sum
#print axioms two_sum
end SixBirdsBH.Replica.Gravitational.WallInverse
