import SixBirdsBH.Replica.Gravitational.WallLatentNear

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

variable {vD : ℕ → ℝ → ℝ} {S : ℝ} {x y z : ℝ}

variable (hf : ContDiff ℝ 2 f) (hr : Row b K (deriv f))

variable (hS : spatial lam b₀ S) (hv : ∀ x, |x| ≤ wall lam → |vD D x| ≤ (D:ℝ)^(1/4:ℝ))
  (hg : grain D S ≤ 1) (hx : order lam X)


def rankTerm (b₀ : ℝ) (f : ℝ → ℝ) (i : Fin D) (X : Fin D → ℝ) :=
  deriv f (classicalLocation hl i)*shiftField lam b₀ X (classicalLocation hl i)
def frozen (b₀ : ℝ) (f : ℝ → ℝ) (X : Fin D → ℝ) :=
  (D:ℝ)⁻¹ * ∑ i, rankTerm hl b₀ f i X

include hf hr hS hv hg hx hd in
theorem rank_price (hm : wall lam + 2*grain D S ≤ b) (i : Fin D) :
    |f (displaced lam b₀ vD D X i) - f (X i) - rankTerm hl b₀ f i X| ≤
      6*K*(grain D S^2 + |X i - classicalLocation hl i|^2) := by
  have hw : wall lam ≤ b := by linarith [grain_nn hS.1 D]
  have hy := (raw_locations hl i).1.trans (band_inside hl).le
  exact point_shift hf hr ((hx i).trans hw) (hy.trans hw) (shift_inside hd hS hv hg hx hm i)
    (grain_nn hS.1 D) (shift_size hd hS hv hg hx i)
    ((hS.2 D hd X).1 _ (hx i)) (drift_residual hS hv hx i)
    ((hS.2 D hd X).2 _ (hx i) _ hy)

include hf hr hS hv hg hx hd in
theorem frozen_price (hm : wall lam + 2*grain D S ≤ b) :
    |delta hl (displaced lam b₀ vD D X) f - delta hl X f - frozen hl b₀ f X| ≤
      6*K*(grain D S^2 + distance2 hl X) := by
  have hp : (D:ℝ) ≠ 0 := by positivity
  rw [delta,delta,sub_sub_sub_cancel_right,sample,sample,frozen,←mul_sub,←mul_sub,
    ←Finset.sum_sub_distrib,←Finset.sum_sub_distrib,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (D:ℝ)⁻¹)]
  refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum (fun i _ => rank_price hl hd hf hr hS hv hg hx hm i)))
    (by positivity)).trans_eq ?_
  rw [←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,distance2]
  field_simp <;> ring

#print axioms rankTerm
#print axioms frozen
#print axioms rank_price
#print axioms frozen_price
end SixBirdsBH.Replica.Gravitational.WallInverse
