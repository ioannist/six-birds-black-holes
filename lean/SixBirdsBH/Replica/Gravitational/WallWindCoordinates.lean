import SixBirdsBH.Replica.Gravitational.WallWindTransfer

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

variable {x x' y y' A B U L r m : ℝ} {Y : Fin D → ℝ}
  {F G : ℝ → ℝ → ℝ} {R : ℕ → ℝ → ℝ → ℝ}

variable (h : Kink b A F) (k : Kink b B G)
  (hX : ∀ i, |X i| ≤ b) (hY : ∀ i, |Y i| ≤ b) (hR : ∀ i, |X i-Y i| ≤ r)

variable (hg : Row b C g) (hm : 0 < m) (hj : ∀ x, |x| ≤ b → m ≤ g x)

variable {P : ℕ → ℝ} (t : WindControl lam b R P)
  {Z : (Fin D → ℝ) → (Fin D → ℝ)}

variable {b₀ : ℝ} (hb₀ : 0 < b₀)
  {vD : ℕ → ℝ → ℝ} (hv : driftSmall lam vD) (hw : wall lam < b)

variable {F' G' : ℝ → ℝ → ℝ}
  (hF : matchOn b F F') (hG : matchOn b G G')

variable (p : Tags) (hΦ : 0 < p.Φ) (hΩ : 0 < p.Ω)
  (h₁ : ContDiff ℝ 2 p.χ₁) (h₂ : ContDiff ℝ 2 p.χ₂)

def flipWind (R : ℕ → ℝ → ℝ → ℝ) (n : ℕ) (u v : ℝ) := R n v u

theorem WindControl.flip (t : WindControl lam b R P) :
    WindControl lam b (flipWind R) P where
  meas n := (t.meas n).comp measurable_swap
  bound n := (t.bound n).swap
  prices := t.prices

include hd
theorem single_sum (Y : Fin D → ℝ) (F : ℝ → ℝ → ℝ) (g : ℝ → ℝ) :
    observed Y F (fun _ _ => 1) g =
      ((D:ℝ)⁻¹ * ∑ j, ∑ i, F (Y j) (Y i)) / ∑ i, g (Y i) := by
  have hn : (D:ℝ) ≠ 0 := by positivity
  simp only [observed,shared,sample,insideRow,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,mul_one,inv_mul_cancel₀ hn,←Finset.mul_sum]
  exact mul_div_mul_left _ _ (inv_ne_zero hn)

theorem double_sum (Y : Fin D → ℝ) (F G : ℝ → ℝ → ℝ) (g : ℝ → ℝ) :
    observed Y F G g =
      ((D:ℝ)⁻¹^2 * ∑ j, ∑ i, ∑ k, F (Y j) (Y i)*G (Y j) (Y k)) / ∑ i, g (Y i) := by
  have hn : (D:ℝ) ≠ 0 := by positivity
  have he (j : Fin D) : insideRow Y F (Y j) * insideRow Y G (Y j) =
      (D:ℝ)⁻¹^2 * (∑ i, ∑ k, F (Y j) (Y i) * G (Y j) (Y k)) := by
    simp only [insideRow,sample,←Finset.mul_sum,←Finset.sum_mul]
    ring
  simp only [observed,shared,sample,he,←Finset.mul_sum]
  exact mul_div_mul_left _ _ (inv_ne_zero hn)

#print axioms flipWind
#print axioms WindControl.flip
#print axioms single_sum
#print axioms double_sum
end SixBirdsBH.Replica.Gravitational.WallInverse
