import SixBirdsBH.Replica.Gravitational.FullLeadAtom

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

def signOf : Atom → ℝ
  | none => 0
  | some true => 1
  | some false => -1

namespace Gap
variable (d : Gap)
def center (b : Atom) := signOf b * d.val
def band (b : Atom) := Ioo (d.center b - d.val/4) (d.center b + d.val/4)

theorem bohr (z : ℝ) :
    (∃ i j, z = d.energy i - d.energy j) ↔ ∃ b, z = d.center b := by
  constructor
  · rintro ⟨i,j,rfl⟩
    cases i <;> cases j
    · exact ⟨none,by simp [energy,center,signOf]⟩
    · exact ⟨some false,by simp [energy,center,signOf]⟩
    · exact ⟨some true,by simp [energy,center,signOf]⟩
    · exact ⟨none,by simp [energy,center,signOf]⟩
  · rintro ⟨b,rfl⟩
    rcases b with _ | (_ | _)
    · exact ⟨none,none,by simp [energy,center,signOf]⟩
    · exact ⟨none,some false,by simp [energy,center,signOf]⟩
    · exact ⟨some false,none,by simp [energy,center,signOf]⟩

theorem interior (b : Atom) : IsOpen (d.band b) ∧ d.center b ∈ d.band b := by
  have := d.pos
  exact ⟨isOpen_Ioo,by constructor <;> linarith⟩

theorem separate : Pairwise fun i j => Disjoint (d.band i) (d.band j) := by
  rintro i j h
  apply Set.disjoint_left.mpr
  rintro x ⟨h₁,h₂⟩ ⟨h₃,h₄⟩
  rcases i with _|(_|_) <;> rcases j with _|(_|_) <;>
    simp [center,signOf] at h h₁ h₂ h₃ h₄ <;> linarith [d.pos]

theorem physical_band : d.band (some true) ⊆ Ioi 0 := by
  intro x hx
  have := hx.1
  simp [center,signOf] at this
  exact show 0 < x by linarith [d.pos]

/-- The secular condition uses the creator phase with final
atomic level j and initial level i, in that order. -/
theorem resonance {i j : Atom} {x : ℝ} (hx : 0 < x) :
    x + d.energy j - d.energy i = 0 ↔
      x = d.val ∧ j = none ∧ (∃ b, i = some b) := by
  cases i <;> cases j <;> simp [energy,sub_eq_zero] <;> linarith [d.pos]
end Gap

#print axioms signOf
#print axioms Gap.center
#print axioms Gap.band
#print axioms Gap.bohr
#print axioms Gap.interior
#print axioms Gap.separate
#print axioms Gap.physical_band
#print axioms Gap.resonance
end SixBirdsBH.Replica.Gravitational.FullLead
