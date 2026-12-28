import SixBirdsBH.Replica.Gravitational.Preparation

/-! Return the finite catalog-row theorem to the actual normalized EOW block
coefficients and intrinsic von Neumann readouts. Bins are declared observations
of the computed matrix entropy. No entropy path or conditional row is an input
field. The outer Gaussian concentration theorem is a separately derived
mathematical source, not a kernel-formalized probability claim in this file. -/
noncomputable section
open scoped BigOperators ComplexOrder
open SixBirdsQGGR
namespace SixBirdsBH.Replica.Gravitational

structure EowInstance (U V H L : Type*) [Fintype U] [Fintype V] [Fintype H] where
  coefficients : L → ((U × V) × H) → ℂ
  nonzero : ∀ label, 0 < coefficientNorm (coefficients label)

variable {U V H L Y Z : Type*} [Fintype U] [Fintype V] [Fintype H]
  [DecidableEq U] [DecidableEq V] [DecidableEq H]
  [Fintype L] [Nonempty L] [DecidableEq L]
  [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]

def eowCurrent (bin : ℝ → Y) (alpha : EowInstance U V H L) (label : L) : Y :=
  bin (vonNeumannEntropy (eowA (alpha.coefficients label) (alpha.nonzero label)).matrix)

def eowNext (bin : ℝ → Z) (alpha : EowInstance U V H L) (label : L) : Z :=
  bin (vonNeumannEntropy (eowAB (alpha.coefficients label) (alpha.nonzero label)).matrix)

/-- The actual two-time binned intrinsic-entropy law inside one retained alpha. -/
def eowJoint (alpha : EowInstance U V H L) (binA : ℝ → Y) (binAB : ℝ → Z) :
    FiniteLaw (Y × Z) := catalogJoint alpha (eowCurrent binA) (eowNext binAB)

def eowRow (alpha : EowInstance U V H L) (binA : ℝ → Y) (binAB : ℝ → Z)
    (y : Y) : FiniteLaw Z := catalogRow alpha (eowCurrent binA) (eowNext binAB) y

/-- A joint-error certificate applies to the computed EOW entropies and gives
supported actual catalog rows, with its denominator and rare-row scope intact. -/
theorem eow_nonrare_row_return (alpha : EowInstance U V H L)
    (binA : ℝ → Y) (binAB : ℝ → Z) (nu : FiniteLaw (Y × Z))
    (y : Y) (p0 eta : ℝ) (hpop : p0 ≤ (populationCurrent nu).mass y)
    (hgap : eta < p0)
    (hjoint : (∑ pair : Y × Z, |(eowJoint alpha binA binAB).mass pair - nu.mass pair|) ≤ eta) :
    p0 - eta ≤ (catalogCurrent alpha (eowCurrent binA)).mass y ∧
      0 < (catalogCurrent alpha (eowCurrent binA)).mass y ∧
      SixBirdsBH.Singularity.Crowding.TV (eowRow alpha binA binAB y) (populationRow nu y) ≤
        min 1 (eta / (p0 - eta)) :=
  catalog_nonrare_row_stability_of_single_budget alpha (eowCurrent binA) (eowNext binAB)
    nu y p0 eta hpop hgap hjoint

/-- Both continuation orders apply to the SAME actual normalized preparation
catalog, at both nested external subsystems. -/
theorem eow_catalog_continuation_return (alpha : EowInstance U V H L) :
    deriv (fun n => Real.log (annealedMoment (FiniteLaw.uniform L)
      (fun label => eowA (alpha.coefficients label) (alpha.nonzero label)) n)) 1 =
      deriv (quenchedLogMoment (FiniteLaw.uniform L)
        (fun label => eowA (alpha.coefficients label) (alpha.nonzero label))) 1 ∧
    deriv (fun n => Real.log (annealedMoment (FiniteLaw.uniform L)
      (fun label => eowAB (alpha.coefficients label) (alpha.nonzero label)) n)) 1 =
      deriv (quenchedLogMoment (FiniteLaw.uniform L)
        (fun label => eowAB (alpha.coefficients label) (alpha.nonzero label))) 1 :=
  ⟨annealed_quenched_vonNeumann_derivatives_equal _ _,
   annealed_quenched_vonNeumann_derivatives_equal _ _⟩

#print axioms EowInstance
#print axioms eowCurrent
#print axioms eowNext
#print axioms eowJoint
#print axioms eowRow
#print axioms eow_nonrare_row_return
#print axioms eow_catalog_continuation_return

end SixBirdsBH.Replica.Gravitational
