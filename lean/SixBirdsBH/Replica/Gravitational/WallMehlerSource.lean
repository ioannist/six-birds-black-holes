import SixBirdsBH.Replica.Gravitational.WallMehlerWindow
import SixBirdsBH.Replica.Gravitational.BohrClockCoupling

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

/-- The fixed physical parameters and the two tag functions.
No support, smoothness or limiting assertions are stored. -/
structure Tags where
  Φ : ℝ
  Ω : ℝ
  β : ℝ
  Mref : ℝ
  coupling : ℝ
  χ₁ : ℝ → ℝ
  χ₂ : ℝ → ℝ


variable (p : Tags) (hΦ : 0 < p.Φ) (hΩ : 0 < p.Ω)
  (h₁ : ContDiff ℝ 2 p.χ₁) (h₂ : ContDiff ℝ 2 p.χ₂)
  {χ : ℝ → ℝ}

def energy (lam x : ℝ) := p.Mref + bohrSpectralEnergy p.Φ lam x
def thermal (lam x : ℝ) := exp (-p.β * energy p lam x)
def priceFactor (lam : ℝ) := p.coupling^2 * selectedBohrCouplingScale (canonicalHeatQ lam)^2
def unitDrop (lam : ℝ) := (1 / bohrRawRadius lam) / (2 * p.Φ * lam^2)
def weightTag (lam : ℝ) (χ : ℝ → ℝ) (x y : ℝ) :=
  let w := energy p lam x - energy p lam y
  priceFactor p lam * bohrMehlerKernel lam x y * emissionBath p.Ω w * χ w

def incoming (lam y x : ℝ) := thermal p lam x * weightTag p lam p.χ₁ x y
def outgoing (lam y z : ℝ) := weightTag p lam p.χ₂ y z

theorem drop_eq (lam x y : ℝ) :
    energy p lam x - energy p lam y = unitDrop p lam * (y-x) := by
  unfold energy bohrSpectralEnergy unitDrop;ring

include hΦ hl in
theorem drop_pos : 0 < unitDrop p lam := by
  have ha := radius_pos hl
  have ht := hΦ
  unfold unitDrop;positivity

theorem thermal_reg (lam : ℝ) : ContDiff ℝ 2 (thermal p lam) := by
  unfold thermal energy bohrSpectralEnergy;fun_prop

theorem thermal_pos (lam x : ℝ) : 0 < thermal p lam x := exp_pos _

#print axioms Tags
#print axioms energy
#print axioms thermal
#print axioms priceFactor
#print axioms unitDrop
#print axioms weightTag
#print axioms incoming
#print axioms outgoing
#print axioms drop_eq
#print axioms drop_pos
#print axioms thermal_reg
#print axioms thermal_pos
end SixBirdsBH.Replica.Gravitational.WallInverse
