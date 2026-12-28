import SixBirdsBH.Replica.Gravitational.WallWindMean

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

theorem price_diff_mul {u u' v v' R S : ℝ} (hu : |u| ≤ A) (hv : |v'| ≤ B)
    (du : |u-u'| ≤ R) (dv : |v-v'| ≤ S) :
    |u*v-u'*v'| ≤ A*S + R*B := by
  rw [show u*v-u'*v' = u*(v-v')+(u-u')*v' by ring]
  exact price_add (price_mul hu dv) (price_mul du hv)

include h k in
theorem PairLip.product : PairLip b (2*A*B) (fun x y => F x y * G x y) := by
  have hn := mul_nonneg h.nn k.nn
  refine ⟨by linarith,?_,?_⟩
  · intro x hx y hy
    exact (price_mul (h.size x hx y hy) (k.size x hx y hy)).trans (by linarith)
  · intro x hx y hy x' hx' y' hy'
    exact (price_diff_mul (h.size x hx y hy) (k.size x' hx' y' hy')
      (h.move x hx y hy x' hx' y' hy') (k.move x hx y hy x' hx' y' hy')).trans_eq (by ring)

include hd in
theorem sample_move (ha : ∀ i, |f (X i) - g (Y i)| ≤ K) :
    |sample X f - sample Y g| ≤ K := by
  unfold sample
  rw [←mul_sub,← Finset.sum_sub_distrib]
  exact sample_price (f := fun i : ℝ => i) (X := fun i => f (X i) - g (Y i)) hd ha

include h hd hX

theorem PairLip.row (i : Fin D) : |insideRow X F (X i)| ≤ A :=
  sample_price hd fun j => h.size _ (hX i) _ (hX j)

include hY hR in
theorem PairLip.row_move (i : Fin D) :
    |insideRow X F (X i) - insideRow Y F (Y i)| ≤ A*(r+r) := by
  refine sample_move hd fun j => ?_
  exact (h.move _ (hX i) _ (hX j) _ (hY i) _ (hY j)).trans
    (mul_le_mul_of_nonneg_left (add_le_add (hR i) (hR j)) h.nn)

include k

theorem PairLip.bounded : |shared X F G| ≤ A*B :=
  sample_price hd fun i => price_mul (h.row hd hX i) (k.row hd hX i)

include hY hR in
theorem PairLip.shared_move : |shared X F G - shared Y F G| ≤ 4*A*B*r :=
  sample_move hd fun i => (price_diff_mul (h.row hd hX i) (k.row hd hY i)
    (h.row_move hd hX hY hR i) (k.row_move hd hX hY hR i)).trans_eq (by ring)

#print axioms price_diff_mul
#print axioms PairLip.product
#print axioms sample_move
#print axioms PairLip.row
#print axioms PairLip.row_move
#print axioms PairLip.bounded
#print axioms PairLip.shared_move
end SixBirdsBH.Replica.Gravitational.WallInverse
