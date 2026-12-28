import SixBirdsBH.Replica.Gravitational.WallMehlerProduct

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

variable (ha : 0 < a) (hq : 0 ≤ q) (hq' : q < 1) (hR : a ≤ R)
    (hm : 0 < margin q (R/a))

include ha hq hq' hR hm in
theorem denom_eq (hx : |x| ≤ R) (hy : |y| ≤ R) :
    (∏' j : ℕ, bohrMehlerDenomFactor (q^2*q^j) (x/a) (y/a)) =
      exp (sumLogs a q R (x,y)) := by
  have hc : ContDiff ℝ (2+1 : ℕ) (Function.uncurry (term a R (margin q (R/a)))) :=
    by simpa using term_regular a R hm
  have hs := (logs_local ha hq hq' hR hm).converges (powers_in hq hq') (powers_sum hq hq') hc (x,y)
  refine logs_product hs fun j => ?_
  have hn := lower_factor ((one_le_div ha).mpr hR) (powers_in hq hq' j).1
    (powers_le hq hq' j) hq' (x := x/a) (y := y/a)
    (by rw [abs_div,abs_of_pos ha];exact div_le_div_of_nonneg_right hx ha.le)
    (by rw [abs_div,abs_of_pos ha];exact div_le_div_of_nonneg_right hy ha.le) hm
  simp only [term,mask,fade_center hx,fade_center hy,one_mul,logFloor_eq hm hn,
    Real.exp_log (hm.trans_le hn)]
  rfl

def patchK (lam R x y : ℝ) :=
  let q := canonicalHeatQ lam
  (∏' j : ℕ, (1 - (q^2)^2*q^j)) / exp (sumLogs (bohrRawRadius lam) q R (x,y))

def window (lam : ℝ) := (wall lam + bohrRawRadius lam*cosh (lam/2))/2

include hl

theorem window_large : wall lam < window lam := by unfold window;linarith [room hl]

theorem window_margin :
    0 < margin (canonicalHeatQ lam) (window lam / bohrRawRadius lam) := by
  refine positive_margin hl ((one_le_div (radius_pos hl)).mpr
    ((band_inside hl).trans (window_large hl)).le) ?_
  rw [div_lt_iff₀ (radius_pos hl)]
  unfold window
  linarith [room hl]

theorem patch_smooth : Smooth (patchK lam (window lam)) := by
  have hh := logs_smooth (radius_pos hl) (show 0 ≤ canonicalHeatQ lam from (exp_pos _).le)
    (exp_lt_one_iff.mpr (neg_lt_zero.mpr hl)) ((band_inside hl).trans (window_large hl)).le
    (window_margin hl)
  exact contDiff_const.div hh.exp (fun _ => (exp_pos _).ne')

theorem patch_matches (hx : |x| ≤ window lam) (hy : |y| ≤ window lam) :
    patchK lam (window lam) x y = bohrMehlerKernel lam x y := by
  have he := denom_eq (radius_pos hl) (show 0 ≤ canonicalHeatQ lam from (exp_pos _).le)
    (exp_lt_one_iff.mpr (neg_lt_zero.mpr hl)) ((band_inside hl).trans (window_large hl)).le
    (window_margin hl) hx hy
  simp only [patchK,bohrMehlerKernel,he]

#print axioms denom_eq
#print axioms patchK
#print axioms window
#print axioms window_large
#print axioms window_margin
#print axioms patch_smooth
#print axioms patch_matches
end SixBirdsBH.Replica.Gravitational.WallInverse
