import SixBirdsBH.Replica.Gravitational.WallRampBath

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

variable {r M L : ℝ} {ψ : ℝ → ℝ}

variable {x x' y y' : ℝ} {F G : ℝ → ℝ → ℝ} {A B : ℝ}

theorem price_mul {u v : ℝ} (hu : |u| ≤ A) (hv : |v| ≤ B) :
    |u*v| ≤ A*B := by
  rw [abs_mul]
  exact mul_le_mul hu hv (abs_nonneg _) ((abs_nonneg _).trans hu)

theorem price_add {u v : ℝ} (hu : |u| ≤ A) (hv : |v| ≤ B) :
    |u+v| ≤ A+B := (abs_add_le _ _).trans (add_le_add hu hv)

theorem price_sub {u v : ℝ} (hu : |u| ≤ A) (hv : |v| ≤ B) :
    |u-v| ≤ A+B := (abs_sub _ _).trans (add_le_add hu hv)

theorem price_rect {u v : ℝ} (hu : |u| ≤ A*|x-x'|) (hv : |v| ≤ B*|y-y'|)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (r : ℝ) :
    |u*v| ≤ A*B*(|x-x'| * |y-y'| + |r|) := by
  refine (price_mul hu hv).trans ?_
  rw [mul_add]
  exact le_add_of_le_of_nonneg (by apply le_of_eq;ring) (by positivity)

theorem product_lip (hf : Lip b A f) (hg : Lip b B g) (hs : ∀ x, |x| ≤ b → |f x| ≤ A)
    (ht : ∀ x, |x| ≤ b → |g x| ≤ B) :
    Lip b (2*A*B) (fun x => f x * g x) := by
  intro x hx y hy
  rw [show f x*g x - f y*g y = f x*(g x-g y)+(f x-f y)*g y by ring]
  exact (price_add (price_mul (hs x hx) (hg _ hx _ hy))
    (price_mul (hf _ hx _ hy) (ht y hy))).trans_eq (by ring)

theorem lip_enlarge (h : Lip b A f) (hAB : A ≤ B) : Lip b B f := fun x hx y hy =>
  (h x hx y hy).trans (mul_le_mul_of_nonneg_right hAB (abs_nonneg _))

#print axioms price_mul
#print axioms price_add
#print axioms price_sub
#print axioms price_rect
#print axioms product_lip
#print axioms lip_enlarge
end SixBirdsBH.Replica.Gravitational.WallInverse
