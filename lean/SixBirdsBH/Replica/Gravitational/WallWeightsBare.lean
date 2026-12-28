import SixBirdsBH.Replica.Gravitational.WallFeatureReturn

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.WallInverse
open Filter MeasureTheory MeasureTheory.Measure Set Real
open scoped ENNReal Topology Interval
set_option maxHeartbeats 650000

open Joint BohrThermalEmissionContinuumReturn
variable {lam b₀ B R x y z S K A L m : ℝ} (hl : 0 < lam) (h₀ : 0 < b₀)
variable {d : ℕ} (X Y : Fin d → ℝ)
variable (p : Tags) (hΩ : 0 < p.Ω) (h₁ : ContDiff ℝ 2 p.χ₁) (h₂ : ContDiff ℝ 2 p.χ₂)
variable {χ : ℝ → ℝ}

def bareEntry (lam : ℝ) (χ : ℝ → ℝ) (x y : ℝ) :=
  priceFactor p lam * bohrMehlerKernel lam x y * χ (energy p lam x - energy p lam y)

def bareExtension (lam : ℝ) (χ : ℝ → ℝ) (x y : ℝ) :=
  priceFactor p lam * patchK lam (window lam) x y * χ (unitDrop p lam * (y-x))

def firstBare (lam x y : ℝ) := thermal p lam x * bareEntry p lam p.χ₁ x y
def secondBare (lam : ℝ) := bareEntry p lam p.χ₂

theorem weight_factor (lam x y : ℝ) (χ : ℝ → ℝ) :
    weightTag p lam χ x y = bareEntry p lam χ x y *
      response p.Ω (fun _ => 1) (energy p lam x - energy p lam y) := by
  unfold weightTag bareEntry response
  ring

theorem incoming_factor (lam x y : ℝ) :
    incoming p lam y x = firstBare p lam x y *
      response p.Ω (fun _ => 1) (energy p lam x - energy p lam y) := by
  rw [incoming,weight_factor,firstBare,mul_assoc]

theorem outgoing_factor (lam y z : ℝ) :
    outgoing p lam y z = secondBare p lam y z *
      response p.Ω (fun _ => 1) (energy p lam y - energy p lam z) := weight_factor p _ _ _ _

include hl

theorem bare_match (χ : ℝ → ℝ) (hx : |x| ≤ chamber lam) (hy : |y| ≤ chamber lam) :
    bareEntry p lam χ x y = bareExtension p lam χ x y := by
  rw [bareEntry,bareExtension,drop_eq,
    patch_matches hl (hx.trans (chamber_fits _)) (hy.trans (chamber_fits _))]

theorem bare_smooth (hc : ContDiff ℝ 2 χ) : Smooth (bareExtension p lam χ) := by
  have hw : ContDiff ℝ 2 (fun z : Plane => unitDrop p lam * (z.2-z.1)) := by fun_prop
  exact (contDiff_const.mul (patch_smooth hl)).mul (hc.comp hw)

#print axioms bareEntry
#print axioms bareExtension
#print axioms firstBare
#print axioms secondBare
#print axioms weight_factor
#print axioms incoming_factor
#print axioms outgoing_factor
#print axioms bare_match
#print axioms bare_smooth
end SixBirdsBH.Replica.Gravitational.WallInverse
