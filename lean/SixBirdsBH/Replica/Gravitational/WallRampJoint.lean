import SixBirdsBH.Replica.Gravitational.WallRampPointwise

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

variable (hab : bohrRawRadius lam ≤ b) (hX : ∀ i, |X i| ≤ b)
  (hx : close hl X r) (hM : ceiling lam M) (hr : 0 ≤ r)

variable {m : ℝ} (h : Kink b A F) (k : Kink b B G) (hg : Row b C g)
   (hm : 0 < m) (hj : ∀ x, |x| ≤ b → m ≤ g x)

theorem radius_fee (h : order lam X) : close hl X (√(fee hl X)) :=
  fun i => Real.le_sqrt_of_sq_le (fee_rank hl h i)

include hd in
theorem fee_min : (D:ℝ)⁻¹ ≤ √(fee hl X) := by
  have ha := radius_pos hl
  have ht : (D:ℝ)⁻¹ ≤ (D:ℝ)^(-5/8:ℝ) := by
    rw [←Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hd) (by norm_num)
  refine ht.trans ((le_mul_of_one_le_left (by positivity)
    (show 1 ≤ 1+2*bohrRawRadius lam by linarith)).trans ?_)
  exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_right
    (indicator_nonneg (fun _ _ => sq_nonneg _) _))

def tollFactor (lam M L : ℝ) := L + 2*bohrRawRadius lam + (M*(2*L)+2)

include hd hM in
theorem toll_fee (hL : 0 ≤ L) :
    toll lam M (L*√(fee hl X)) D ^ 2 ≤ tollFactor lam M L ^ 2 * fee hl X := by
  let e := √(fee hl X)
  have he : 0 ≤ e := Real.sqrt_nonneg _
  have hs : (D:ℝ)⁻¹ ≤ e := fee_min hl hd
  have ha := radius_pos hl
  have hn := hM.1
  have hu : toll lam M (L*e) D ≤ tollFactor lam M L * e := by
    unfold toll tollFactor
    nlinarith
  refine (pow_le_pow_left₀ (by unfold toll;positivity) hu 2).trans_eq ?_
  rw [mul_pow,show e^2 = fee hl X from Real.sq_sqrt (fee_nn hl _)]

include h k hg hm hj hd hX hab hM in
theorem pointwise_fee {Z : Fin D → ℝ} (hL : 0 ≤ L)
    (hz : close hl X (L*√(fee hl Z))) :
    |observed X F G g - population hl F G g - delta hl X (rateDerivative hl F G g)| ≤
      (ratePrice A B C m * tollFactor lam M L ^ 2) * fee hl Z := by
  have ha := h.nn
  have hb := k.nn
  have hc := hg.nn
  exact (pointwise hl hd hab hX hz hM (by positivity) h k hg hm hj).trans
    ((mul_le_mul_of_nonneg_left (toll_fee hl hd hM hL)
      (by unfold ratePrice;positivity)).trans_eq (by ring))

#print axioms radius_fee
#print axioms fee_min
#print axioms tollFactor
#print axioms toll_fee
#print axioms pointwise_fee
end SixBirdsBH.Replica.Gravitational.WallInverse
