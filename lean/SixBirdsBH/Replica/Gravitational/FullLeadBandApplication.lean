import SixBirdsBH.Replica.Gravitational.FullLeadAllTests
import SixBirdsBH.Replica.Gravitational.FullLeadSector

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.FullLead
open SixBirdsQGGR SixBirdsBH.Replica.Scrambling Filter Set
open scoped Matrix Matrix.Norms.L2Operator Topology InnerProductSpace
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1300000
variable {Λ I R E G : Type} [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    {l : Filter Λ}

open MeasureTheory FourierTransform SchwartzMap
open scoped SchwartzMap Real ComplexConjugate ContDiff

def pick (A : CMatrix (Atom × Bool) Atom) (b : Bool) : System :=
  Matrix.of fun i j => A (i,b) j

namespace Gap
variable (d : Gap)
theorem slice (x : ℝ) (b : Bool) : pick (d.form x) b = d.v x • flip b := rfl

/-- All operator tests of Assumption 4.4. This is the literal
multiplication representation of V* (S ⊗ 1) exp(-it(K+h)) V. -/
def kernel (S : System) (t : ℝ) : System :=
  ∫ x, ∑ b, star (pick (d.form x) b) * S * d.atomTime t *
    (phase t x • pick (d.form x) b)

theorem tested_full (S : System) : d.kernel S = d.fullTest S := rfl

/-- Assumptions 4.2–4.4 in the constant two-polarization
Lebesgue representation on the whole line. Only the common
Fock carrier uses this representation. -/
structure Admissible : Prop where
  energies : ∀ z, (∃ i j, z = d.energy i - d.energy j) ↔ ∃ b, z = d.center b
  covers : ∀ b, IsOpen (d.band b) ∧ d.center b ∈ d.band b
  apart : Pairwise fun i j => Disjoint (d.band i) (d.band j)
  formFactor : ∀ b, ContinuousAt d.form (d.center b) ∧
    MeasurableSet (d.band b) ∧ StronglyMeasurable d.form
  bounded : IntegrableOn (fun x => ‖d.v x‖^2) (Ioi 0)
  noNegative : ∀ x ≤ 0, d.form x = 0
  absolute : ∀ S, IntegrableOn (fun t => ‖d.kernel S t‖) (Ioi 0)

theorem applicable : d.Admissible where
  energies := d.bohr
  covers := d.interior
  apart := d.separate
  formFactor b := ⟨d.form_cont.continuousAt,(d.interior b).1.measurableSet,
    d.form_cont.stronglyMeasurable⟩
  bounded := d.squared
  noNegative _ h := d.silent h
  absolute S := (d.every_test S).norm

/-- Forward convention, as selected by the interaction-picture
creator phase. No upper-level excitation of the vacuum. -/
theorem transition (i j : Atom) (b : Bool) (x : ℝ) :
    (x + d.energy j - d.energy i = 0 ∧ d.form x (j,b) i ≠ 0) ↔
      x = d.val ∧ j = none ∧ i = some b := by
  constructor
  · rintro ⟨h,hv⟩
    have hx : 0 < x := by
      by_contra! h0
      rw [d.silent h0] at hv
      exact hv rfl
    obtain ⟨rfl,rfl,c,rfl⟩ := (d.resonance hx).mp h
    have hc : c = b := by
      by_contra hne
      apply hv
      simp [form,twinColumn,flip,hne]
    exact ⟨rfl,rfl,congrArg some hc⟩
  · rintro ⟨rfl,rfl,rfl⟩
    exact ⟨by simp [energy],by simpa [form,twinColumn,flip] using d.active⟩
end Gap

#print axioms pick
#print axioms Gap.slice
#print axioms Gap.kernel
#print axioms Gap.tested_full
#print axioms Gap.Admissible
#print axioms Gap.applicable
#print axioms Gap.transition
end SixBirdsBH.Replica.Gravitational.FullLead
