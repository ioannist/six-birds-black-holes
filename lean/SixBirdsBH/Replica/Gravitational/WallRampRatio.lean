import SixBirdsBH.Replica.Gravitational.WallRampCoarse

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

variable {m : ℝ}

theorem divide_bound {u z l : ℝ} (hu : |u| ≤ A) (hl : 0 < l) (hz : l ≤ z) :
    |u / z| ≤ A / l := by
  rw [abs_div,abs_of_pos (hl.trans_le hz)]
  exact (div_le_div_of_nonneg_right hu (hl.trans_le hz).le).trans
    (div_le_div_of_nonneg_left ((abs_nonneg _).trans hu) hl hz)

def ratePrice (A B C m : ℝ) :=
  5*A*B/m + 4*A*B*C/m^2 + A*B*C^2/m^3

theorem ratio_price {N z n Z p t : ℝ} (hm : 0 < m) (hz : m ≤ z) (hZ : m ≤ Z)
    (ht : |n| ≤ A*B) (he : |N-n| ≤ 4*A*B*t) (hd : |Z-z| ≤ C*t)
    (hk : |N-n-p| ≤ 5*A*B*t^2) :
    |N/Z - n/z - (p/z - n*(Z-z)/z^2)| ≤ ratePrice A B C m * t^2 := by
  have haz := (hm.trans_le hz).ne'
  have haZ := (hm.trans_le hZ).ne'
  have hj : m^2 ≤ z*Z := by rw [sq];exact mul_le_mul hz hZ hm.le (hm.le.trans hz)
  have hc : m^3 ≤ z^2*Z := by
    rw [pow_succ]
    exact mul_le_mul (pow_le_pow_left₀ hm.le hz 2) hZ hm.le (sq_nonneg _)
  have hv := divide_bound hk hm hz
  have hu := divide_bound (price_mul he hd) (pow_pos hm 2) hj
  have hw := divide_bound (price_mul ht (price_mul hd hd)) (pow_pos hm 3) hc
  rw [show N/Z - n/z - (p/z - n*(Z-z)/z^2) =
    ((N-n-p)/z - (N-n)*(Z-z)/(z*Z)) + n*((Z-z)*(Z-z))/(z^2*Z) by field_simp;ring]
  exact (price_add (price_sub hv hu) hw).trans_eq (by unfold ratePrice;ring)

#print axioms divide_bound
#print axioms ratePrice
#print axioms ratio_price
end SixBirdsBH.Replica.Gravitational.WallInverse
