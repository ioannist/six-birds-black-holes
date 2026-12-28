import SixBirdsBH.Replica.Gravitational.WallMehlerMargin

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

theorem factor_split (u x y : ℝ) :
    bohrMehlerDenomFactor u x y =
      (1-u)^2*((1+u)^2-4*u*(x*y)) + 4*u^2*(x-y)^2 := by
  unfold bohrMehlerDenomFactor
  ring

theorem lower_factor (hL : 1 ≤ L) (hu : 0 ≤ u) (huq : u ≤ q) (hq : q < 1)
    (hx : |x| ≤ L) (hy : |y| ≤ L) (hm : 0 < margin q L) :
    margin q L ≤ bohrMehlerDenomFactor u x y := by
  have he : x*y ≤ L^2 := by rw [sq];exact (le_abs_self _).trans (price_mul hx hy)
  have hg : 0 ≤ gapPolynomial q L :=
    (pos_of_mul_pos_right hm (sq_nonneg _)).le
  rw [factor_split]
  refine le_add_of_le_of_nonneg ?_ (by positivity)
  refine mul_le_mul (pow_le_pow_left₀ (sub_nonneg.mpr hq.le) (by linarith) 2)
    ((gap_monotone hL hu huq hq.le).trans ?_) hg (sq_nonneg _)
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left he (by positivity)) _

theorem margin_small (hL : 1 ≤ L) (hq : 0 ≤ q) (hq' : q < 1) (hm : 0 < margin q L) :
    margin q L ≤ 1 := by
  have ht := lower_factor hL le_rfl hq hq' (x := 0) (y := 0)
    (by simpa using zero_le_one.trans hL) (by simpa using zero_le_one.trans hL) hm
  simpa [bohrMehlerDenomFactor] using ht

def term (a R d u : ℝ) (z : Plane) :=
  mask R z * logFloor d (bohrMehlerDenomFactor u (z.1/a) (z.2/a))

theorem term_regular (a R : ℝ) (hd : 0 < d) :
    ContDiff ℝ 3 (Function.uncurry (term a R d)) := by
  have hm := mask_reg R
  have hl := logFloor_reg hd
  unfold Function.uncurry term bohrMehlerDenomFactor
  fun_prop

theorem term_local (a : ℝ) (hR : 0 ≤ R) (hd : 0 < d) (hd' : d ≤ 1) :
    LocalSeries (R+1) (term a R d) := by
  constructor
  · intro z
    simp [term,bohrMehlerDenomFactor,logFloor_eq hd hd']
  · intro u z hz
    rw [term,masked_out hR hz,zero_mul]

#print axioms factor_split
#print axioms lower_factor
#print axioms margin_small
#print axioms term
#print axioms term_regular
#print axioms term_local
end SixBirdsBH.Replica.Gravitational.WallInverse
