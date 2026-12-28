import SixBirdsBH.Closure.BranchState
import SixBirdsBH.Closure.RecordSource
import SixBirdsBH.Closure.ClockDescriptions
import SixBirdsBH.Architecture.PhysicalRetention
import SixBirdsBH.Instruments.ReferenceProjective

/-! Coupled post-history quantum states, their actual radiation marginals,
and the clock/spectrum/few-body description of those SAME states. Context
selection cancels only on supported branches; weighted identities include null
branches. No future prediction or native/infaller record is asserted to factor
through the coarse view. Each input instrument is a COMPLETED context: any
ancilla discard belongs at its declared end, not at a resumed prefix. -/
noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder

namespace SixBirdsBH.Closure.OperationalView

open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Instruments
open SixBirdsBH.Architecture
open SixBirdsBH.Closure.TaggedInstrument
open SixBirdsBH.Closure.ClockDescriptions
attribute [local instance] Classical.propDecidable

variable {C P R : Type*} [Fintype C] [DecidableEq C]
  [Fintype P] [DecidableEq P] [Fintype R] [DecidableEq R]
  {Ω K : C → Type*} [∀ c,Fintype (Ω c)] [∀ c,DecidableEq (Ω c)]
  [∀ c,Fintype (K c)]

variable (pi : FiniteLaw C)
  (M : ∀ c, Instrument (Basis P) (Basis P) (Ω c) (K c))

theorem tagged_reference_probability (rho : Density (R × Basis P)) (c : C) (r : Ω c) :
    ((tagInstrument pi M).withReference R).probability ⟨c,r⟩ rho =
      pi.mass c*((M c).withReference R).probability r rho := by
  rw [Instrument.probability, tagged_reference_branch, Matrix.trace_smul, Complex.smul_re]
  rfl

/-- Earned cancellation of the independent setting weight in the actual
conditional quantum state, retaining the full untouched reference. -/
theorem tag_state_supported (rho : Density (R × Basis P)) (c : C) (r : Ω c)
    (hc : 0 < pi.mass c) (hr : ((M c).withReference R).probability r rho ≠ 0) :
    BranchState.state ((tagInstrument pi M).withReference R) rho ⟨c,r⟩ =
      BranchState.state ((M c).withReference R) rho r := by
  have ht : ((tagInstrument pi M).withReference R).probability ⟨c,r⟩ rho ≠ 0 := by
    rw [tagged_reference_probability]
    exact mul_ne_zero (ne_of_gt hc) hr
  apply density_ext
  rw [BranchState.state_supported_matrix _ _ _ ht,
    BranchState.state_supported_matrix _ _ _ hr,
    tagged_reference_branch, smul_smul, tagged_reference_probability]
  have he : (pi.mass c*((M c).withReference R).probability r rho)⁻¹*pi.mass c =
      (((M c).withReference R).probability r rho)⁻¹ := by
    field_simp [ne_of_gt hc, hr]
  rw [he]

/-- Null outcomes are retained by a weighted-state equality, rather than
an invalid cancellation or an assumed equality of fallback states. -/
theorem tag_weighted_state (rho : Density (R × Basis P)) (c : C) (r : Ω c) :
    ((tagInstrument pi M).withReference R).probability ⟨c,r⟩ rho •
      (BranchState.state ((tagInstrument pi M).withReference R) rho ⟨c,r⟩).matrix =
      pi.mass c • ((M c).withReference R).branch r rho.matrix := by
  rw [BranchState.weighted_state_matrix, tagged_reference_branch]

variable {n : ℕ}

/-- Explicit actual cut: the exterior is the first factor and the entire
untouched reference plus remaining Hole is the second factor. -/
def cutChart (order : P ≃ Fin n) (t : Fin (n+1)) :
    (R × Basis P) ≃ (Basis (Radiation order t.val) × (R × Basis (Hole order t.val))) where
  toFun x :=
    ((cutBasisEquiv (physicalCut order t.val) x.2).1,
      (x.1,(cutBasisEquiv (physicalCut order t.val) x.2).2))
  invFun y :=
    (y.2.1,(cutBasisEquiv (physicalCut order t.val)).symm (y.1,y.2.2))
  left_inv := by rintro ⟨r,p⟩; simp
  right_inv := by rintro ⟨b,⟨r,h⟩⟩; simp

def radiation (order : P ≃ Fin n) (t : Fin (n+1)) (rho : Density (R × Basis P)) :
    Density (Basis (Radiation order t.val)) :=
  (rho.reindex (cutChart order t)).marginalRight

theorem radiation_entry (order : P ≃ Fin n) (t : Fin (n+1))
    (rho : Density (R × Basis P)) (b c : Basis (Radiation order t.val)) :
    (radiation order t rho).matrix b c =
      ∑ r : R, ∑ h : Basis (Hole order t.val),
        rho.matrix (r,(cutBasisEquiv (physicalCut order t.val)).symm (b,h))
          (r,(cutBasisEquiv (physicalCut order t.val)).symm (c,h)) := by
  change (∑ z : R × Basis (Hole order t.val),
    rho.matrix (z.1,(cutBasisEquiv (physicalCut order t.val)).symm (b,z.2))
      (z.1,(cutBasisEquiv (physicalCut order t.val)).symm (c,z.2))) = _
  rw [Fintype.sum_prod_type]

/-- The genuine current radiation partial trace, with the same Ref/Hole
summands, agrees with the accepted physical-current readout. -/
theorem radiation_of_localMarginal (order : P ≃ Fin n) (t : Fin (n+1))
    (rho : Density (R × Basis P)) :
    radiation order t rho = radiationOfPhysical order t.val (localMarginal rho) := by
  apply density_ext
  ext b c
  rw [radiation_entry]
  change (∑ r : R, ∑ h : Basis (Hole order t.val),
    rho.matrix (r,(cutBasisEquiv (physicalCut order t.val)).symm (b,h))
      (r,(cutBasisEquiv (physicalCut order t.val)).symm (c,h))) =
    ∑ h : Basis (Hole order t.val), ∑ r : R,
      rho.matrix (r,(cutBasisEquiv (physicalCut order t.val)).symm (b,h))
        (r,(cutBasisEquiv (physicalCut order t.val)).symm (c,h))
  exact Finset.sum_comm

variable {H : Type*} [Fintype H] [DecidableEq H]
  (source : H → Density (R × Basis P))

/-- Actual prior-weighted full record law, using the reference-extended
physical instruments. The source index remains a latent coordinate. -/
def jointLaw (mu : FiniteLaw H) : FiniteLaw (H × Sigma Ω) :=
  RecordSource.law mu pi (fun c => (M c).withReference R) source

def postState (x : H × Sigma Ω) : Density (R × Basis P) :=
  BranchState.state ((tagInstrument pi M).withReference R) (source x.1) x.2

theorem joint_mass (mu : FiniteLaw H) (h : H) (c : C) (r : Ω c) :
    (jointLaw pi M source mu).mass (h,⟨c,r⟩) =
      mu.mass h*((tagInstrument pi M).withReference R).probability ⟨c,r⟩ (source h) := by
  rw [jointLaw, RecordSource.law_mass, tagged_reference_probability]
  ring

/-- Host law and actual post-history state recover every full quantum branch,
including zero-probability carrier points and all off-diagonal Ref/E_F blocks. -/
theorem joint_weighted_state (mu : FiniteLaw H) (h : H) (c : C) (r : Ω c) :
    (jointLaw pi M source mu).mass (h,⟨c,r⟩) • (postState pi M source (h,⟨c,r⟩)).matrix =
      (mu.mass h*pi.mass c) • ((M c).withReference R).branch r (source h).matrix := by
  rw [joint_mass, mul_smul]
  change mu.mass h •
    (((tagInstrument pi M).withReference R).probability ⟨c,r⟩ (source h) •
      (BranchState.state ((tagInstrument pi M).withReference R) (source h) ⟨c,r⟩).matrix) = _
  rw [tag_weighted_state, smul_smul]

abbrev Supported (mu : FiniteLaw H) :=
  {x : H × Sigma Ω // 0 < (jointLaw pi M source mu).mass x}

theorem joint_support_nonempty (mu : FiniteLaw H) : Nonempty (Supported pi M source mu) :=
  RecordSource.supported_carrier_nonempty mu pi (fun c => (M c).withReference R) source

theorem supported_state_return (mu : FiniteLaw H) (hpi : ∀ c, 0 < pi.mass c)
    (x : Supported pi M source mu) :
    postState pi M source x.val =
      BranchState.state ((M x.val.2.1).withReference R) (source x.val.1) x.val.2.2 := by
  rcases x with ⟨⟨h,⟨c,r⟩⟩,hx⟩
  have hr : ((M c).withReference R).probability r (source h) ≠ 0 := by
    intro hz
    have hm := hx
    change 0 < (RecordSource.law mu pi (fun c => (M c).withReference R) source).mass (h,⟨c,r⟩) at hm
    rw [RecordSource.law_mass, hz, mul_zero] at hm
    exact (lt_irrefl 0) hm
  exact tag_state_supported pi M (source h) c r (hpi c) hr

def postRadiation (order : P ≃ Fin n) (t : Fin (n+1)) (x : H × Sigma Ω) :
    Density (Basis (Radiation order t.val)) := radiation order t (postState pi M source x)

theorem supported_radiation_return (order : P ≃ Fin n) (clock : C → Fin (n+1))
    (mu : FiniteLaw H) (hpi : ∀ c, 0 < pi.mass c) (x : Supported pi M source mu) :
    postRadiation pi M source order (clock x.val.2.1) x.val =
      radiation order (clock x.val.2.1)
        (BranchState.state ((M x.val.2.1).withReference R) (source x.val.1) x.val.2.2) := by
  unfold postRadiation
  rw [supported_state_return pi M source mu hpi x]

abbrev PostSpectrum (order : P ≃ Fin n) (t : Fin (n+1)) : Type _ :=
  ReachedSpectrum (postRadiation pi M source order t)

/-- The decoder's ONLY input is actual clock, faithful spectrum and declared
local bins of the same post-history radiation. Context/private/source labels
are absent from the runtime view. Other cut arguments only totalize its
semantic source family; this view selects exactly the declared context clock. -/
def view (order : P ≃ Fin n) (clock : C → Fin (n+1)) (k N : ℕ) (x : H × Sigma Ω) :
    ClockView (fun t : Fin (n+1) => Radiation order t.val) (PostSpectrum pi M source order) k N :=
  sourceClockView (postRadiation pi M source order)
    (fun t => reachedSpectralEncoding (postRadiation pi M source order t))
    (fun x => clock x.2.1) k N x

theorem view_coordinates (order : P ≃ Fin n) (clock : C → Fin (n+1))
    (k N : ℕ) (x : H × Sigma Ω) :
    (view pi M source order clock k N x).1 = clock x.2.1 ∧
    (view pi M source order clock k N x).2.2.1.val =
      (postRadiation pi M source order (clock x.2.1) x).matrix.charpoly ∧
    (view pi M source order clock k N x).2.2.2 =
      localProfile k N (postRadiation pi M source order (clock x.2.1) x) := ⟨rfl,rfl,rfl⟩

/-- Actual reached supported-view saturation, using the existing independent
description grammar. No claim says every operational record has this factor. -/
theorem supported_implementable_iff_fiber {B : Type*}
    (order : P ≃ Fin n) (clock : C → Fin (n+1)) (k N : ℕ)
    (mu : FiniteLaw H) (fallback : B) (q : Supported pi M source mu → B) :
    (∃ code : ClockCode (fun t : Fin (n+1) => Radiation order t.val)
      (PostSpectrum pi M source order) B k N,
      ∀ x, run code (view pi M source order clock k N x.val) = q x) ↔
    ∀ x y, view pi M source order clock k N x.val =
      view pi M source order clock k N y.val → q x = q y :=
  implementable_iff_fiber
    (fun x : Supported pi M source mu => view pi M source order clock k N x.val) fallback q

#print axioms tagged_reference_probability
#print axioms tag_state_supported
#print axioms tag_weighted_state
#print axioms cutChart
#print axioms radiation
#print axioms radiation_entry
#print axioms radiation_of_localMarginal
#print axioms jointLaw
#print axioms postState
#print axioms joint_mass
#print axioms joint_weighted_state
#print axioms Supported
#print axioms joint_support_nonempty
#print axioms supported_state_return
#print axioms postRadiation
#print axioms supported_radiation_return
#print axioms PostSpectrum
#print axioms view
#print axioms view_coordinates
#print axioms supported_implementable_iff_fiber

end SixBirdsBH.Closure.OperationalView
