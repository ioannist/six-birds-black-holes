import SixBirdsBH.Replica.Gravitational.WallMehlerCut
import SixBirdsBH.Replica.Gravitational.BohrMehlerSchur
import SixBirdsBH.Replica.Gravitational.HawkingDropKernel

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

def gapPolynomial (u L : ℝ) := (1+u)^2 - 4*u*L^2
def margin (q L : ℝ) := (1-q)^2 * gapPolynomial q L

theorem cosh_identity (lam : ℝ) :
    4 * canonicalHeatQ lam * (cosh (lam/2))^2 = (1+canonicalHeatQ lam)^2 := by
  have he : canonicalHeatQ lam = (exp (lam/2))⁻¹ ^ 2 := by
    rw [canonicalHeatQ,exp_neg,inv_pow,sq,←exp_add];ring_nf
  rw [he,cosh_eq,exp_neg]
  have hp := (exp_pos (lam/2)).ne'
  field_simp
  <;> ring

theorem room (hl : 0 < lam) : wall lam < bohrRawRadius lam * cosh (lam/2) := by
  change bohrRawRadius lam * bohrRawWallFactor (canonicalHeatQ lam) < _
  apply mul_lt_mul_of_pos_left _ (radius_pos hl)
  have he := one_lt_cosh.mpr (div_pos hl two_pos).ne'
  rw [bohrRawWallFactor,canonicalHeatQ,log_exp,neg_neg]
  linarith [min_le_left ((cosh (lam/2)-1)/4) (lam^2/32)]

theorem positive_margin (hl : 0 < lam) (hL : 1 ≤ L) (hx : L < cosh (lam/2)) :
    0 < margin (canonicalHeatQ lam) L := by
  have hq : 0 < canonicalHeatQ lam := exp_pos _
  have hq' : canonicalHeatQ lam < 1 := exp_lt_one_iff.mpr (neg_lt_zero.mpr hl)
  have hh : L^2 < cosh (lam/2)^2 := by nlinarith
  unfold margin gapPolynomial
  refine mul_pos (pow_pos (sub_pos.mpr hq') _) (sub_pos.mpr ?_)
  rw [←cosh_identity lam]
  exact mul_lt_mul_of_pos_left hh (by positivity)

theorem gap_monotone (hL : 1 ≤ L) (hu : 0 ≤ u) (huq : u ≤ q) (hq : q ≤ 1) :
    gapPolynomial q L ≤ gapPolynomial u L := by
  have hv : 0 ≤ 4*L^2-2-u-q := by nlinarith
  unfold gapPolynomial
  nlinarith only [mul_nonneg (sub_nonneg.mpr huq) hv]

#print axioms gapPolynomial
#print axioms margin
#print axioms cosh_identity
#print axioms room
#print axioms positive_margin
#print axioms gap_monotone
end SixBirdsBH.Replica.Gravitational.WallInverse
