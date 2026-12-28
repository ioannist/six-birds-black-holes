import SixBirdsBH.Thermodynamics.Normalization

/-! Shared definitions for the stationary RN shell thermodynamic first law.
Mass is the accepted independent `Shells.rnMass`. Entropy has the source-derived
free coefficient; the displayed reference is constant across charge in this
extension. Charge-dependent reference changes require their own work correction.
Units are G=c=kB=1 as in the accepted RN source. J is fixed to zero. -/
noncomputable section

namespace SixBirdsBH.Thermodynamics.Work

def entropyExtension (lambda S0 r : ℝ) : ℝ :=
  4 * Real.pi * lambda * r ^ 2 + S0

def temperature (lambda r Q : ℝ) : ℝ :=
  (r ^ 2 - Q ^ 2) / (16 * Real.pi * lambda * r ^ 3)

def inverseTemperature (lambda r Q : ℝ) : ℝ :=
  (16 * Real.pi * lambda * r ^ 3) / (r ^ 2 - Q ^ 2)

def potential (r Q : ℝ) : ℝ := Q / r

def radialCoefficient (r Q : ℝ) : ℝ := (r ^ 2 - Q ^ 2) / (2 * r ^ 2)

/-- Exact radial chord coefficient, not a lower-end derivative. -/
def finiteTemperature (lambda r0 r1 Q : ℝ) : ℝ :=
  (1 - Q ^ 2 / (r0 * r1)) / (8 * Real.pi * lambda * (r0 + r1))

/-- Exact charge chord coefficient at the declared fixed radius. -/
def finitePotential (r Q0 Q1 : ℝ) : ℝ := (Q0 + Q1) / (2 * r)

#print axioms entropyExtension
#print axioms temperature
#print axioms inverseTemperature
#print axioms potential
#print axioms radialCoefficient
#print axioms finiteTemperature
#print axioms finitePotential

end SixBirdsBH.Thermodynamics.Work
