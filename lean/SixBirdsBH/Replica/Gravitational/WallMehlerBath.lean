import SixBirdsBH.Replica.Gravitational.WallMehlerSource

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

variable (p : Tags) (hΦ : 0 < p.Φ) (hΩ : 0 < p.Ω)
  (h₁ : ContDiff ℝ 2 p.χ₁) (h₂ : ContDiff ℝ 2 p.χ₂)
  {χ : ℝ → ℝ}

def positivePartRatio (Ω w : ℝ) :=
  (Ω+w) / ((Ω+w)^2 + smoothTransition (-w))

theorem ratio_smooth {Ω : ℝ} (h : 0 < Ω) : ContDiff ℝ 2 (positivePartRatio Ω) := by
  have hh : ContDiff ℝ 2 smoothTransition := smoothTransition.contDiff (n := 2)
  refine ContDiff.div (by fun_prop) (by fun_prop) fun w => ?_
  rcases le_or_gt 0 w with hw|hw
  · rw [smoothTransition.zero_of_nonpos (neg_nonpos.mpr hw),add_zero]
    positivity
  · exact (add_pos_of_nonneg_of_pos (sq_nonneg _)
      (smoothTransition.pos_of_pos (neg_pos.mpr hw))).ne'

theorem bath_identity {Ω k : ℝ} (h : 0 < Ω) (hk : 0 < k) (s : ℝ) :
    emissionBath Ω (k*s) = k * positivePartRatio Ω (k*s) * max s 0 := by
  unfold emissionBath
  rcases le_or_gt 0 s with hs|hs
  · rw [max_eq_left (mul_nonneg hk.le hs),max_eq_left hs,positivePartRatio,
      smoothTransition.zero_of_nonpos (neg_nonpos.mpr (mul_nonneg hk.le hs)),add_zero]
    have hn : 0 < Ω+k*s := by positivity
    field_simp
  · rw [max_eq_right (mul_neg_of_pos_of_neg hk hs).le,max_eq_right hs.le,zero_div,mul_zero]

def extendedTag (lam : ℝ) (χ : ℝ → ℝ) (x y : ℝ) :=
  let w := unitDrop p lam * (y-x)
  priceFactor p lam * patchK lam (window lam) x y *
    (unitDrop p lam * positivePartRatio p.Ω w) * χ w

include hl hΩ in
theorem extended_smooth (hc : ContDiff ℝ 2 χ) : Smooth (extendedTag p lam χ) := by
  have hh := ratio_smooth hΩ
  have hf := patch_smooth hl
  have hw : ContDiff ℝ 2 (fun z : Plane => unitDrop p lam * (z.2-z.1)) := by fun_prop
  exact ((contDiff_const.mul hf).mul (contDiff_const.mul (hh.comp hw))).mul (hc.comp hw)

include hl hΦ hΩ in
theorem tag_matches (hx : |x| ≤ window lam) (hy : |y| ≤ window lam) :
    extendedTag p lam χ x y * rise x y = weightTag p lam χ x y := by
  unfold weightTag extendedTag
  simp only [drop_eq,patch_matches hl hx hy,bath_identity hΩ (drop_pos hl p hΦ),rise]
  ring

#print axioms positivePartRatio
#print axioms ratio_smooth
#print axioms bath_identity
#print axioms extendedTag
#print axioms extended_smooth
#print axioms tag_matches
end SixBirdsBH.Replica.Gravitational.WallInverse
