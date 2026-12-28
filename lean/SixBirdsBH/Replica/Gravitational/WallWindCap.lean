import SixBirdsBH.Replica.Gravitational.WallWindCompare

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

variable (h : PairLip b A F) (k : PairLip b B G)
  (hX : ∀ i, |X i| ≤ b) (hY : ∀ i, |Y i| ≤ b) (hR : ∀ i, |X i-Y i| ≤ r)

variable (hg : Row b C g) (hm : 0 < m) (hj : ∀ x, |x| ≤ b → m ≤ g x)

def capMove (A B C m : ℝ) := 4*A*B/m + A*B*C/m^2

include h k hd hX hm hj

theorem PairLip.bounded_ratio : |observed X F G g| ≤ A*B/m :=
  divide_bound (h.bounded hd k hX) hm (sample_cap hd hX hj)

include hg hY hR

theorem PairLip.ratio_move :
    |observed X F G g - observed Y F G g| ≤ capMove A B C m * r := by
  have ha := sample_cap hd hX hj
  have hb := sample_cap hd hY hj
  have hz := (hm.trans_le ha).ne'
  have hw := (hm.trans_le hb).ne'
  have h₂ : m^2 ≤ sample Y g * sample X g := by
    rw [sq]; exact mul_le_mul hb ha hm.le (hm.le.trans hb)
  have he : |sample X g - sample Y g| ≤ C*r :=
    sample_move hd fun i => (hg.lip _ (hX i) _ (hY i)).trans
      (mul_le_mul_of_nonneg_left (hR i) hg.nn)
  have hu := divide_bound (h.shared_move hd k hX hY hR) hm ha
  have hv := divide_bound (price_mul (h.bounded hd k hY) he) (pow_pos hm 2) h₂
  rw [observed,observed,show shared X F G / sample X g - shared Y F G / sample Y g =
    (shared X F G - shared Y F G) / sample X g -
    shared Y F G * (sample X g - sample Y g) / (sample Y g * sample X g) by field_simp;ring]
  exact (price_sub hu hv).trans_eq (by unfold capMove;ring)

theorem weighted_move {H : ℝ → ℝ → ℝ} (t : PairLip b U H) :
    |observed X (fun x y => F x y * H x y) G g -
      observed Y (fun x y => F x y * H x y) G g| ≤
        capMove (2*A) B C m * (U*r) := by
  exact ((h.product t).ratio_move hd k hX hY hR hg hm hj).trans_eq (by unfold capMove;ring)

#print axioms capMove
#print axioms PairLip.bounded_ratio
#print axioms PairLip.ratio_move
#print axioms weighted_move
end SixBirdsBH.Replica.Gravitational.WallInverse
