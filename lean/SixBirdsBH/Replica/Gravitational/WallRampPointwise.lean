import SixBirdsBH.Replica.Gravitational.WallRampCap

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

include h k hg hm hj hd hX hx hab hM hr

theorem pointwise :
    |observed X F G g - population hl F G g - delta hl X (rateDerivative hl F G g)| ≤
      ratePrice A B C m * toll lam M r D ^ 2 := by
  rw [slope_change hl h k hg,observed,population]
  have ht := cost_toll hl hd hx hM hr
  have hn := h.nn
  have hp := k.nn
  exact ratio_price hm (lower_cap hl hab hg hj) (sample_cap hd hX hj)
    (h.population hl hab k)
    ((h.coarse hl hd hab hX k).trans (mul_le_mul_of_nonneg_left ht (by positivity)))
    (pay hl hd hx hM hr hg hab hX) (h.rest hl hd hab hX hx hM hr k)

#print axioms pointwise
end SixBirdsBH.Replica.Gravitational.WallInverse
