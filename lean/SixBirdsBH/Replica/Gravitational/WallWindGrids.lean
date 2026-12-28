import SixBirdsBH.Replica.Gravitational.WallWindCoordinates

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

def affineFirst (lam : ℝ) (R : ℕ → ℝ → ℝ → ℝ) (X Y : Fin D → ℝ) :=
  ((D:ℝ)⁻¹ * ∑ j, ∑ i, incoming p lam (Y j) (Y i) *
    (1+2*wind lam R X (Y i) (Y j))) / ∑ i, thermal p lam (Y i)
def affineSecond (lam : ℝ) (R : ℕ → ℝ → ℝ → ℝ) (X Y : Fin D → ℝ) :=
  ((D:ℝ)⁻¹^2 * ∑ j, ∑ i, ∑ k, incoming p lam (Y j) (Y i) * outgoing p lam (Y j) (Y k) *
    (1+2*wind lam R X (Y i) (Y j)+2*wind lam R X (Y j) (Y k))) / ∑ i, thermal p lam (Y i)

theorem wind_flip (lam : ℝ) (R : ℕ → ℝ → ℝ → ℝ) (X : Fin D → ℝ) (y x : ℝ) :
    wind lam (flipWind R) X y x = wind lam R X x y := rfl

include hd
theorem affine_first (X : Fin D → ℝ) :
    affineFirst p lam R X (Z X) =
    observed (Z X) (incoming p lam) (fun _ _ => 1) (thermal p lam) +
    2 * weighed lam (flipWind R) (incoming p lam) (fun _ _ => 1) (thermal p lam) Z X := by
  rw [affineFirst,single_sum hd,weighed,single_sum hd]
  rw [←mul_div_assoc,←add_div,mul_left_comm (2:ℝ),←mul_add]
  refine congrArg (· / _) (congrArg ((D:ℝ)⁻¹ * ·) ?_)
  simp only [Finset.mul_sum,←Finset.sum_add_distrib,wind_flip]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

theorem affine_second (X : Fin D → ℝ) :
    affineSecond p lam R X (Z X) =
    observed (Z X) (incoming p lam) (outgoing p lam) (thermal p lam) +
    2 * weighed lam (flipWind R) (incoming p lam) (outgoing p lam) (thermal p lam) Z X +
    2 * weighed lam R (outgoing p lam) (incoming p lam) (thermal p lam) Z X := by
  rw [affineSecond,double_sum hd,weighed,double_sum hd,weighed,double_sum hd]
  simp only [← mul_div_assoc,← add_div]
  rw [mul_left_comm (2:ℝ),←mul_add,mul_left_comm (2:ℝ),←mul_add]
  refine congrArg (· / _) (congrArg ((D:ℝ)⁻¹^2 * ·) ?_)
  simp only [Finset.mul_sum,←Finset.sum_add_distrib,wind_flip]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i k =>
    2 * (outgoing p lam (Z X j) (Z X i) * wind lam R X (Z X j) (Z X i) *
      incoming p lam (Z X j) (Z X k)))]
  simp only [←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  ring

#print axioms affineFirst
#print axioms affineSecond
#print axioms wind_flip
#print axioms affine_first
#print axioms affine_second
end SixBirdsBH.Replica.Gravitational.WallInverse
